module

public import PaperLib.Probability.Distributions.BlackScholesBasket
public import PaperLib.Probability.Distributions.DirichletEntropy
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Finance.BlackScholes.Basic
import TauCeti.Probability.Finance.BlackScholes.Extension
import TauCeti.Probability.Finance.BlackScholes.Greeks

/-!
# Dirichlet Aggregation, Multinomial Conjugacy, and Black–Scholes Basket Convexity Bridge

This module provides a unified interoperability layer connecting the Dirichlet distribution
(`TauCeti.Probability.dirichletMeasure`, `TauCeti.Probability.dirichletChartPDFReal`) and the
multivariate Beta function (`ProbabilityTheory.mvBeta`) with partition aggregation,
Dirichlet–multinomial Bayesian conjugacy, and Black–Scholes European option pricing
(`TauCeti.BlackScholes`, `ProbabilityTheory.basketCallPrice`). All results are proved under
standard Lean axioms.

## Main definitions

* `Probability.DirichletCholeskyInterop.dirichletNormConst`: the reciprocal multivariate Beta
  normalizing constant `(ProbabilityTheory.mvBeta a)⁻¹`.
* `Probability.DirichletCholeskyInterop.dirichletLikelihoodTilt`: the normalized multinomial
  likelihood ratio `ENNReal.ofReal ((∏ i, x i ^ k i) / (mvBeta (a + k) / mvBeta a))`.

## Main results

* `Probability.DirichletCholeskyInterop.dirichletChartPDF_normConst_eq_mvBetaInv`: exact
  factorization of the real and `ℝ≥0∞` Dirichlet chart densities in terms of `(mvBeta a)⁻¹` and
  evaluation of the simplex kernel integral as `mvBeta a`.
* `Probability.DirichletCholeskyInterop.dirichlet_mixedMoment_eq_mvBeta_div` and
  `Probability.DirichletCholeskyInterop.dirichlet_natMixedMoment_eq_mvBeta_div`: exact real and
  natural-exponent mixed moments as multivariate Beta ratios.
* `Probability.DirichletCholeskyInterop.dirichlet_mean_covariance_formula`: exact mean, variance,
  and negative off-diagonal covariance identities for `dirichletMeasure`, together with Beta
  marginals.
* `Probability.DirichletCholeskyInterop.dirichlet_blockAggregation_law`: pushforward invariance of
  the Dirichlet law under surjective block aggregation, its functoriality under composition,
  reindexing invariance, and aggregated block moments.
* `Probability.DirichletCholeskyInterop.dirichlet_multinomial_posteriorConjugacy`: exact
  Dirichlet–multinomial Bayes posterior measure identity, multinomial marginal likelihood,
  posterior predictive mean shrinkage, and sequential updating.
* `Probability.DirichletCholeskyInterop.blackScholes_putCallParity_greeksBridge`: risk-neutral and
  closed-form put–call parity, Delta bounds and parity, and strict positivity and put–call equality
  of Gamma and Vega.
* `Probability.DirichletCholeskyInterop.basketCallPrice_le_weighted_sum_singleCallValue` and
  `Probability.DirichletCholeskyInterop.dirichlet_basketCallPrice_jensen_sandwich`: payoff
  subadditivity on the simplex, basket-vs-single-asset convexity bounds, and the two-sided
  expectation sandwich for a Dirichlet-weighted random portfolio.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Probability.DirichletCholeskyInterop

/-! ### 1. Simplex Chart Density Normalization and Multivariate Beta Bridge -/

section SimplexChartNormalization

variable {ι : Type*} [Fintype ι]

/-- Normalizing constant `(ProbabilityTheory.mvBeta a)⁻¹ = Γ(∑ i, a i) / ∏ i, Γ(a i)` of the
Dirichlet chart density for shape parameters `a : ι → ℝ`. -/
def dirichletNormConst (a : ι → ℝ) : ℝ :=
  (ProbabilityTheory.mvBeta a)⁻¹

/-- Definitional unfolding of `dirichletNormConst`. -/
theorem dirichletNormConst_def (a : ι → ℝ) :
    dirichletNormConst a = (ProbabilityTheory.mvBeta a)⁻¹ := by
  unfold dirichletNormConst; rfl

/-- Explicit Gamma-function expression for `dirichletNormConst`. -/
theorem dirichletNormConst_eq_gamma_div_prod (a : ι → ℝ) :
    dirichletNormConst a = Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i) := by
  rw [dirichletNormConst_def, ProbabilityTheory.mvBeta_def, inv_div]

/-- For positive shape parameters on a nonempty finite index type, `dirichletNormConst a` is
strictly positive. -/
theorem dirichletNormConst_pos [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    0 < dirichletNormConst a :=
  inv_pos.mpr (ProbabilityTheory.mvBeta_pos ha)

/-- For positive shape parameters on a nonempty finite index type, `dirichletNormConst a` is
nonzero. -/
theorem dirichletNormConst_ne_zero [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletNormConst a ≠ 0 :=
  (dirichletNormConst_pos ha).ne'

/-- Cancellation identity `dirichletNormConst a * mvBeta a = 1` for positive parameters. -/
theorem dirichletNormConst_mul_mvBeta [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletNormConst a * ProbabilityTheory.mvBeta a = 1 :=
  inv_mul_cancel₀ (ProbabilityTheory.mvBeta_ne_zero ha)

/-- On `Fin 2`, `dirichletNormConst ![α, β]` reduces to `(ProbabilityTheory.beta α β)⁻¹`. -/
@[simp]
theorem dirichletNormConst_fin_two (α β : ℝ) :
    dirichletNormConst (![α, β] : Fin 2 → ℝ) = (ProbabilityTheory.beta α β)⁻¹ := by
  rw [dirichletNormConst_def, ProbabilityTheory.mvBeta_fin_two]

/-- On the open simplex chart region, the real-valued Dirichlet chart density factors with
leading constant `(mvBeta a)⁻¹`. -/
theorem dirichletChartPDFReal_eq_mvBetaInv_mul [DecidableEq ι] (a : ι → ℝ) (i₀ : ι)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    TauCeti.Probability.dirichletChartPDFReal a i₀ x =
      (ProbabilityTheory.mvBeta a)⁻¹ * (∏ j, x j ^ (a j - 1)) * (1 - ∑ j, x j) ^ (a i₀ - 1) := by
  rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx,
    ← dirichletNormConst_eq_gamma_div_prod, dirichletNormConst_def]

/-- On the open simplex chart region, the `ℝ≥0∞`-valued Dirichlet chart density factors as
`ENNReal.ofReal` of the `(mvBeta a)⁻¹`-normalized simplex kernel. -/
theorem dirichletChartPDF_eq_ofReal_mvBetaInv_mul [DecidableEq ι] (a : ι → ℝ) (i₀ : ι)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    TauCeti.Probability.dirichletChartPDF a i₀ x =
      ENNReal.ofReal ((ProbabilityTheory.mvBeta a)⁻¹ * (∏ j, x j ^ (a j - 1)) *
        (1 - ∑ j, x j) ^ (a i₀ - 1)) := by
  rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
    dirichletChartPDFReal_eq_mvBetaInv_mul a i₀ hx]

/-- The real-valued Dirichlet chart density integrates to `1` over `{i // i ≠ i₀} → ℝ`. -/
theorem integral_dirichletChartPDFReal_eq_one [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∫ x, TauCeti.Probability.dirichletChartPDFReal a i₀ x = 1 := by
  have hint := TauCeti.Probability.integrable_dirichletChartPDFReal ha i₀
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.dirichletChartPDFReal a i₀ :=
    Filter.Eventually.of_forall (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀)
  have hofReal :
      ENNReal.ofReal (∫ x, TauCeti.Probability.dirichletChartPDFReal a i₀ x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    simpa only [← TauCeti.Probability.dirichletChartPDF_eq_ofReal] using
      TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha i₀
  have hnn_int : 0 ≤ ∫ x, TauCeti.Probability.dirichletChartPDFReal a i₀ x :=
    integral_nonneg (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_int zero_le_one).mp (by simpa using hofReal)

/-- The real-valued Dirichlet chart density integrates to `1` over the open simplex chart region. -/
theorem setIntegral_dirichletChartPDFReal_eq_one [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∫ x in TauCeti.Probability.dirichletChartRegion i₀,
      TauCeti.Probability.dirichletChartPDFReal a i₀ x = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ TauCeti.Probability.dirichletChartPDFReal_of_notMem a hx]
  exact integral_dirichletChartPDFReal_eq_one ha i₀

/-- The unnormalized Dirichlet simplex kernel integrates over `dirichletChartRegion i₀` to the
multivariate Beta value `mvBeta a`. -/
theorem setIntegral_simplexKernel_eq_mvBeta [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    ∫ x in TauCeti.Probability.dirichletChartRegion i₀,
      (∏ j, x j ^ (a j - 1)) * (1 - ∑ j, x j) ^ (a i₀ - 1) = ProbabilityTheory.mvBeta a := by
  have : Nonempty ι := ⟨i₀⟩
  have hcongr :
      ∫ x in TauCeti.Probability.dirichletChartRegion i₀,
        TauCeti.Probability.dirichletChartPDFReal a i₀ x =
      ∫ x in TauCeti.Probability.dirichletChartRegion i₀,
        (ProbabilityTheory.mvBeta a)⁻¹ *
          ((∏ j, x j ^ (a j - 1)) * (1 - ∑ j, x j) ^ (a i₀ - 1)) := by
    refine setIntegral_congr_fun (TauCeti.Probability.measurableSet_dirichletChartRegion i₀)
      fun x hx ↦ ?_
    rw [dirichletChartPDFReal_eq_mvBetaInv_mul a i₀ hx, mul_assoc]
  rw [integral_const_mul, setIntegral_dirichletChartPDFReal_eq_one ha i₀] at hcongr
  have hne : ProbabilityTheory.mvBeta a ≠ 0 := ProbabilityTheory.mvBeta_ne_zero ha
  have hmul := congrArg (ProbabilityTheory.mvBeta a * ·) hcongr.symm
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at hmul
  exact hmul

/-- Master normalization bridge between `TauCeti.Probability.dirichletChartPDFReal`,
`TauCeti.Probability.dirichletChartPDF`, and `ProbabilityTheory.mvBeta`: the chart density
normalizing constant equals `(mvBeta a)⁻¹`, both the real and `ℝ≥0∞` chart densities factor
accordingly on `dirichletChartRegion i₀`, and the unnormalized simplex kernel integrates to
`mvBeta a`. -/
theorem dirichletChartPDF_normConst_eq_mvBetaInv [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    dirichletNormConst a = (ProbabilityTheory.mvBeta a)⁻¹ ∧
    (∀ x ∈ TauCeti.Probability.dirichletChartRegion i₀,
      TauCeti.Probability.dirichletChartPDFReal a i₀ x =
        (ProbabilityTheory.mvBeta a)⁻¹ * (∏ j, x j ^ (a j - 1)) *
          (1 - ∑ j, x j) ^ (a i₀ - 1)) ∧
    (∀ x ∈ TauCeti.Probability.dirichletChartRegion i₀,
      TauCeti.Probability.dirichletChartPDF a i₀ x =
        ENNReal.ofReal ((ProbabilityTheory.mvBeta a)⁻¹ * (∏ j, x j ^ (a j - 1)) *
          (1 - ∑ j, x j) ^ (a i₀ - 1))) ∧
    (∫ x in TauCeti.Probability.dirichletChartRegion i₀,
      (∏ j, x j ^ (a j - 1)) * (1 - ∑ j, x j) ^ (a i₀ - 1) = ProbabilityTheory.mvBeta a) :=
  ⟨dirichletNormConst_def a,
   fun _ hx ↦ dirichletChartPDFReal_eq_mvBetaInv_mul a i₀ hx,
   fun _ hx ↦ dirichletChartPDF_eq_ofReal_mvBetaInv_mul a i₀ hx,
   setIntegral_simplexKernel_eq_mvBeta ha i₀⟩

/-- Exact real-exponent mixed moment of the Dirichlet distribution as a multivariate Beta ratio:
`∫ x, ∏ i, x i ^ r i ∂dirichletMeasure a = mvBeta (a + r) / mvBeta a`. -/
theorem dirichlet_mixedMoment_eq_mvBeta_div [Nonempty ι] {a r : ι → ℝ}
    (ha : ∀ i, 0 < a i) (har : ∀ i, 0 < a i + r i) :
    ∫ x, (∏ i, x i ^ r i) ∂TauCeti.Probability.dirichletMeasure a =
      ProbabilityTheory.mvBeta (fun i ↦ a i + r i) / ProbabilityTheory.mvBeta a := by
  rw [TauCeti.Probability.integral_prod_rpow_dirichletMeasure ha har,
    ProbabilityTheory.mvBeta_def, ProbabilityTheory.mvBeta_def,
    Finset.prod_div_distrib, Finset.sum_add_distrib]
  have hΓa_prod : (∏ i, Real.Gamma (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
  have hΓa_sum : Real.Gamma (∑ i, a i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)).ne'
  have hΓar_sum : Real.Gamma ((∑ i, a i) + ∑ i, r i) ≠ 0 := by
    have hpos : 0 < ∑ i, (a i + r i) :=
      Finset.sum_pos (fun i _ ↦ har i) Finset.univ_nonempty
    rw [Finset.sum_add_distrib] at hpos
    exact (Real.Gamma_pos_of_pos hpos).ne'
  field_simp

/-- Exact natural-exponent mixed moment of the Dirichlet distribution as a multivariate Beta ratio:
`∫ x, ∏ i, x i ^ k i ∂dirichletMeasure a = mvBeta (a + k) / mvBeta a`. -/
theorem dirichlet_natMixedMoment_eq_mvBeta_div [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    ∫ x, (∏ i, x i ^ k i) ∂TauCeti.Probability.dirichletMeasure a =
      ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a := by
  have hak : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure ha k,
    ProbabilityTheory.mvBeta_def, ProbabilityTheory.mvBeta_def,
    Finset.prod_div_distrib, Finset.sum_add_distrib]
  have hΓa_prod : (∏ i, Real.Gamma (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
  have hΓa_sum : Real.Gamma (∑ i, a i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)).ne'
  have hΓak_sum : Real.Gamma ((∑ i, a i) + ∑ i, (k i : ℝ)) ≠ 0 := by
    have hpos : 0 < ∑ i, (a i + (k i : ℝ)) :=
      Finset.sum_pos (fun i _ ↦ hak i) Finset.univ_nonempty
    rw [Finset.sum_add_distrib] at hpos
    exact (Real.Gamma_pos_of_pos hpos).ne'
  field_simp

/-- Every natural-exponent mixed moment of a valid Dirichlet distribution is strictly positive. -/
theorem dirichlet_natMixedMoment_pos [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    0 < ∫ x, (∏ i, x i ^ k i) ∂TauCeti.Probability.dirichletMeasure a := by
  rw [dirichlet_natMixedMoment_eq_mvBeta_div ha k]
  have hak : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  exact div_pos (ProbabilityTheory.mvBeta_pos hak) (ProbabilityTheory.mvBeta_pos ha)

private lemma ae_coord_mem_Ioc_dirichletMeasure {a : ι → ℝ} :
    ∀ᵐ x ∂TauCeti.Probability.dirichletMeasure a, ∀ i, 0 < x i ∧ x i ≤ 1 := by
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with x hxpos hxsum i
  refine ⟨hxpos i, ?_⟩
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ ↦ (hxpos j).le) (Finset.mem_univ i)
  linarith

/-- Every natural-exponent mixed moment of a valid Dirichlet distribution is at most `1`. -/
theorem dirichlet_natMixedMoment_le_one [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    ∫ x, (∏ i, x i ^ k i) ∂TauCeti.Probability.dirichletMeasure a ≤ 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure_iff.mpr ⟨inferInstance, ha⟩
  have hle :
      (fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ k i) ≤ᵐ[TauCeti.Probability.dirichletMeasure a]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_coord_mem_Ioc_dirichletMeasure (a := a)] with x hx
    exact Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hx i).1.le _)
      (fun i _ ↦ pow_le_one₀ (hx i).1.le (hx i).2)
  calc ∫ x, (∏ i, x i ^ k i) ∂TauCeti.Probability.dirichletMeasure a
      ≤ ∫ _, (1 : ℝ) ∂TauCeti.Probability.dirichletMeasure a :=
        integral_mono_ae (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a k)
          (integrable_const 1) hle
    _ = 1 := by simp

/-- Natural-exponent mixed moments of a Dirichlet distribution are antitone in the exponent
multi-index `k`. -/
theorem dirichlet_natMixedMoment_anti (a : ι → ℝ)
    {k₁ k₂ : ι → ℕ} (hk : ∀ i, k₁ i ≤ k₂ i) :
    ∫ x, (∏ i, x i ^ k₂ i) ∂TauCeti.Probability.dirichletMeasure a ≤
      ∫ x, (∏ i, x i ^ k₁ i) ∂TauCeti.Probability.dirichletMeasure a := by
  have hle :
      (fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ k₂ i) ≤ᵐ[TauCeti.Probability.dirichletMeasure a]
      (fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ k₁ i) := by
    filter_upwards [ae_coord_mem_Ioc_dirichletMeasure (a := a)] with x hx
    exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx i).1.le _)
      (fun i _ ↦ pow_le_pow_of_le_one (hx i).1.le (hx i).2 (hk i))
  exact integral_mono_ae (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a k₂)
    (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a k₁) hle

end SimplexChartNormalization

/-! ### 2. Moments, Covariance, Beta Marginals, and Partition Aggregation -/

section MomentsAndAggregation

variable {ι : Type*} [Fintype ι]

/-- Exact second moment `E[X_i^2] = a_i (a_i + 1) / (S (S + 1))` of a Dirichlet coordinate. -/
theorem dirichlet_secondMoment_eq [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    ∫ x, x i ^ 2 ∂TauCeti.Probability.dirichletMeasure a =
      a i * (a i + 1) / ((∑ k, a k) * ((∑ k, a k) + 1)) := by
  have hS : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  have hmul := TauCeti.Probability.integral_mul_eval_dirichletMeasure ha i i
  have hsq : (fun x : EuclideanSpace ℝ ι ↦ x i ^ 2) = fun x ↦ x i * x i := by
    ext x; ring
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i)
      (TauCeti.Probability.dirichletMeasure a) :=
    (EuclideanSpace.proj i).continuous.measurable.aemeasurable
  rw [hsq, hmul, covariance_self hmeas,
    TauCeti.Probability.variance_eval_dirichletMeasure ha i]
  have hS_ne : ∑ k, a k ≠ 0 := hS.ne'
  have hS1_ne : (∑ k, a k) + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact cross second moment `E[X_i X_j] = a_i a_j / (S (S + 1))` for distinct Dirichlet
coordinates `i ≠ j`. -/
theorem dirichlet_crossMoment_eq_of_ne [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {i j : ι} (hij : i ≠ j) :
    ∫ x, x i * x j ∂TauCeti.Probability.dirichletMeasure a =
      a i * a j / ((∑ k, a k) * ((∑ k, a k) + 1)) := by
  have hS : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  rw [TauCeti.Probability.integral_mul_eval_dirichletMeasure ha i j,
    TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hij]
  have hS_ne : ∑ k, a k ≠ 0 := hS.ne'
  have hS1_ne : (∑ k, a k) + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Distinct coordinates of a Dirichlet random vector are strictly negatively correlated. -/
theorem dirichlet_negativelyCorrelated_of_ne [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {i j : ι} (hij : i ≠ j) :
    cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x : EuclideanSpace ℝ ι ↦ x j;
      TauCeti.Probability.dirichletMeasure a] < 0 := by
  rw [TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hij]
  have hS : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  have hnum : -(a i * a j) < 0 := neg_lt_zero.mpr (mul_pos (ha i) (ha j))
  have hden : 0 < (∑ k, a k) ^ 2 * ((∑ k, a k) + 1) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- Exact mean, variance, and off-diagonal covariance formulas for `dirichletMeasure a` with
total concentration `S = ∑ k, a k`. -/
theorem dirichlet_mean_covariance_formula [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (∀ i, ∫ x, x i ∂TauCeti.Probability.dirichletMeasure a = a i / ∑ k, a k) ∧
    (∀ i, Var[fun x : EuclideanSpace ℝ ι ↦ x i; TauCeti.Probability.dirichletMeasure a] =
      a i * ((∑ k, a k) - a i) / ((∑ k, a k) ^ 2 * ((∑ k, a k) + 1))) ∧
    (∀ i j, i ≠ j →
      cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x : EuclideanSpace ℝ ι ↦ x j;
        TauCeti.Probability.dirichletMeasure a] =
        -(a i * a j) / ((∑ k, a k) ^ 2 * ((∑ k, a k) + 1))) :=
  ⟨fun i ↦ TauCeti.Probability.integral_eval_dirichletMeasure ha i,
   fun i ↦ TauCeti.Probability.variance_eval_dirichletMeasure ha i,
   fun _ _ hij ↦ TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hij⟩

/-- Single-coordinate Beta marginalization of a Dirichlet distribution on a nontrivial index
set. -/
theorem dirichlet_marginal_coord_eq_betaMeasure [DecidableEq ι] [Nontrivial ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i : ι) :
    (TauCeti.Probability.dirichletMeasure a).map (fun x : EuclideanSpace ℝ ι ↦ x i) =
      ProbabilityTheory.betaMeasure (a i) (∑ j with j ≠ i, a j) :=
  TauCeti.Probability.map_eval_dirichletMeasure ha i

/-- Subset-sum Beta marginalization of a Dirichlet distribution for any proper nonempty subset
`s` of coordinates. -/
theorem dirichlet_marginal_subset_eq_betaMeasure [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {s : Finset ι} (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    (TauCeti.Probability.dirichletMeasure a).map (fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, x i) =
      ProbabilityTheory.betaMeasure (∑ i ∈ s, a i) (∑ i ∈ sᶜ, a i) :=
  TauCeti.Probability.map_sum_dirichletMeasure ha hs hsc

private lemma euclideanFiberSum_eq_symm_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    (fun x : EuclideanSpace ℝ ι ↦
      (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ i with f i = j, x i)) =
    TauCeti.euclideanFiberSum f := by
  ext x j
  simp [TauCeti.euclideanFiberSum_apply]

/-- Block aggregation law for the Dirichlet distribution: pushing forward `dirichletMeasure a`
by any surjective partition map `f : ι → κ` (summing coordinates over each fiber of `f`) yields
`dirichletMeasure (fun j ↦ ∑ i with f i = j, a i)`. -/
theorem dirichlet_blockAggregation_law {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Surjective f) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (TauCeti.Probability.dirichletMeasure a).map
      (fun x : EuclideanSpace ℝ ι ↦
        (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ i with f i = j, x i)) =
      TauCeti.Probability.dirichletMeasure (fun j ↦ ∑ i with f i = j, a i) := by
  rw [euclideanFiberSum_eq_symm_sum f]
  exact TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hf ha

/-- Pointwise functoriality of block aggregation maps under composition `g ∘ f`. -/
theorem blockAggregation_map_comp {κ ν : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ν] (f : ι → κ) (g : κ → ν) (x : EuclideanSpace ℝ ι) :
    (EuclideanSpace.equiv ν ℝ).symm
      (fun l ↦ ∑ j with g j = l,
        ((EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ i with f i = j, x i)) j) =
      (EuclideanSpace.equiv ν ℝ).symm (fun l ↦ ∑ i with g (f i) = l, x i) := by
  ext l
  change ∑ j ∈ Finset.univ.filter (fun j ↦ g j = l), ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j),
      x i = ∑ i ∈ Finset.univ.filter (fun i ↦ g (f i) = l), x i
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := f) (s := Finset.univ.filter (fun i ↦ g (f i) = l))
    (t := Finset.univ.filter (fun j ↦ g j = l))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hgj : g j = l := (Finset.mem_filter.mp hj).2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hgj, h⟩, fun h ↦ h.2⟩

/-- Functoriality of Dirichlet block aggregation under composition of surjective maps `g ∘ f`. -/
theorem dirichlet_blockAggregation_comp {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] {f : ι → κ} {g : κ → ν}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ((TauCeti.Probability.dirichletMeasure a).map
      (fun x : EuclideanSpace ℝ ι ↦
        (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ i with f i = j, x i))).map
      (fun y : EuclideanSpace ℝ κ ↦
        (EuclideanSpace.equiv ν ℝ).symm (fun l ↦ ∑ j with g j = l, y j)) =
      TauCeti.Probability.dirichletMeasure (fun l ↦ ∑ i with g (f i) = l, a i) := by
  have hm₁ : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ i with f i = j, x i)) := by
    rw [euclideanFiberSum_eq_symm_sum f]
    exact TauCeti.measurable_euclideanFiberSum f
  have hm₂ : Measurable (fun y : EuclideanSpace ℝ κ ↦
      (EuclideanSpace.equiv ν ℝ).symm (fun l ↦ ∑ j with g j = l, y j)) := by
    rw [euclideanFiberSum_eq_symm_sum g]
    exact TauCeti.measurable_euclideanFiberSum g
  rw [Measure.map_map hm₂ hm₁]
  have hcomp :
      ((fun y : EuclideanSpace ℝ κ ↦
          (EuclideanSpace.equiv ν ℝ).symm (fun l ↦ ∑ j with g j = l, y j)) ∘
        (fun x : EuclideanSpace ℝ ι ↦
          (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ i with f i = j, x i))) =
      (fun x : EuclideanSpace ℝ ι ↦
        (EuclideanSpace.equiv ν ℝ).symm (fun l ↦ ∑ i with g (f i) = l, x i)) := by
    ext x l
    exact congrFun (congrArg WithLp.ofLp (blockAggregation_map_comp f g x)) l
  rw [hcomp]
  exact dirichlet_blockAggregation_law (hg.comp hf) ha

/-- Reindexing invariance of `dirichletMeasure` under any equivalence `e : ι ≃ κ`. -/
theorem dirichlet_reindex_invariance {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (TauCeti.Probability.dirichletMeasure a).map
      (fun x : EuclideanSpace ℝ ι ↦
        (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ x (e.symm j))) =
      TauCeti.Probability.dirichletMeasure (a ∘ e.symm) := by
  have heq :
      (fun x : EuclideanSpace ℝ ι ↦
        (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ x (e.symm j))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e := by
    ext x j
    rfl
  let _ := ha
  rw [heq]
  exact TauCeti.Probability.map_reindex_dirichletMeasure

/-- Exact expectation of an aggregated Dirichlet block `∑ i with f i = j, X_i`. -/
theorem dirichlet_blockAggregation_mean {κ : Type*} [DecidableEq κ]
    {f : ι → κ} (hf : Function.Surjective f) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (j : κ) :
    ∫ x, (∑ i with f i = j, x i) ∂TauCeti.Probability.dirichletMeasure a =
      (∑ i with f i = j, a i) / ∑ i, a i := by
  have : Finite κ := Finite.of_surjective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have : Nonempty κ := ⟨j⟩
  have ha' : ∀ l : κ, 0 < ∑ i with f i = l, a i := fun l ↦ by
    rcases hf l with ⟨i, rfl⟩
    exact Finset.sum_pos (fun k _ ↦ ha k) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hm : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (EuclideanSpace.equiv κ ℝ).symm (fun l ↦ ∑ i with f i = l, x i)) := by
    rw [euclideanFiberSum_eq_symm_sum f]
    exact TauCeti.measurable_euclideanFiberSum f
  have hlaw := dirichlet_blockAggregation_law hf ha
  have hint := integral_map (μ := TauCeti.Probability.dirichletMeasure a) hm.aemeasurable
    (f := fun y : EuclideanSpace ℝ κ ↦ y j) (EuclideanSpace.proj j).continuous.aestronglyMeasurable
  rw [hlaw, TauCeti.Probability.integral_eval_dirichletMeasure ha' j] at hint
  have hsum : (∑ l : κ, ∑ i with f i = l, a i) = ∑ i, a i :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) a
  rw [hsum] at hint
  simpa using hint.symm

/-- Exact variance of an aggregated Dirichlet block `∑ i with f i = j, X_i`. -/
theorem dirichlet_blockAggregation_variance {κ : Type*} [DecidableEq κ]
    {f : ι → κ} (hf : Function.Surjective f) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (j : κ) :
    Var[fun x : EuclideanSpace ℝ ι ↦ ∑ i with f i = j, x i;
      TauCeti.Probability.dirichletMeasure a] =
      (∑ i with f i = j, a i) * ((∑ i, a i) - ∑ i with f i = j, a i) /
        ((∑ i, a i) ^ 2 * ((∑ i, a i) + 1)) := by
  have : Finite κ := Finite.of_surjective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have : Nonempty κ := ⟨j⟩
  have ha' : ∀ l : κ, 0 < ∑ i with f i = l, a i := fun l ↦ by
    rcases hf l with ⟨i, rfl⟩
    exact Finset.sum_pos (fun k _ ↦ ha k) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hm : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (EuclideanSpace.equiv κ ℝ).symm (fun l ↦ ∑ i with f i = l, x i)) := by
    rw [euclideanFiberSum_eq_symm_sum f]
    exact TauCeti.measurable_euclideanFiberSum f
  have hlaw := dirichlet_blockAggregation_law hf ha
  have hvar := variance_map (μ := TauCeti.Probability.dirichletMeasure a)
    (X := fun y : EuclideanSpace ℝ κ ↦ y j)
    (EuclideanSpace.proj j).continuous.measurable.aemeasurable hm.aemeasurable
  rw [hlaw, TauCeti.Probability.variance_eval_dirichletMeasure ha' j] at hvar
  have hsum : (∑ l : κ, ∑ i with f i = l, a i) = ∑ i, a i :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) a
  rw [hsum] at hvar
  simpa [Function.comp_def] using hvar.symm

end MomentsAndAggregation

/-! ### 3. Dirichlet–Multinomial Bayesian Conjugacy -/

section MultinomialConjugacy

variable {ι : Type*} [Fintype ι]

/-- Normalized multinomial likelihood tilt `(∏ i, x i ^ k i) / (mvBeta (a + k) / mvBeta a)` as an
`ℝ≥0∞`-valued density on `EuclideanSpace ℝ ι`. -/
def dirichletLikelihoodTilt (a : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((∏ i, x i ^ k i) /
      (ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a))

/-- Definitional unfolding of `dirichletLikelihoodTilt`. -/
@[simp]
theorem dirichletLikelihoodTilt_def (a : ι → ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    dirichletLikelihoodTilt a k x =
      ENNReal.ofReal
        ((∏ i, x i ^ k i) /
          (ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a)) := by
  unfold dirichletLikelihoodTilt; rfl

/-- Measurability of the multinomial likelihood tilt density on `EuclideanSpace ℝ ι`. -/
theorem measurable_dirichletLikelihoodTilt (a : ι → ℝ) (k : ι → ℕ) :
    Measurable (dirichletLikelihoodTilt a k) := by
  have hprod : Measurable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ k i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ((EuclideanSpace.proj i).continuous.measurable).pow_const (k i)
  exact (hprod.div_const _).ennreal_ofReal

/-- The normalized multinomial likelihood tilt has Lebesgue integral `1` under
`dirichletMeasure a`. -/
theorem lintegral_dirichletLikelihoodTilt_eq_one [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    ∫⁻ x, dirichletLikelihoodTilt a k x ∂TauCeti.Probability.dirichletMeasure a = 1 := by
  have hak : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  let c : ℝ := ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a
  have hc_pos : 0 < c :=
    div_pos (ProbabilityTheory.mvBeta_pos hak) (ProbabilityTheory.mvBeta_pos ha)
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ (∏ i, x i ^ k i) / c)
      (TauCeti.Probability.dirichletMeasure a) :=
    (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a k).div_const c
  have hnn : 0 ≤ᵐ[TauCeti.Probability.dirichletMeasure a]
      fun x : EuclideanSpace ℝ ι ↦ (∏ i, x i ^ k i) / c := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with x hx
    exact div_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i).le _) hc_pos.le
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  have heval : ∫ x, (∏ i, x i ^ k i) / c ∂TauCeti.Probability.dirichletMeasure a = 1 := by
    rw [integral_div, dirichlet_natMixedMoment_eq_mvBeta_div ha k]
    exact div_self hc_pos.ne'
  rw [heval, ENNReal.ofReal_one] at hofReal
  exact hofReal.symm

private lemma prod_dirichletChart_pow [DecidableEq ι] (i₀ : ι) (k : ι → ℕ)
    (x : {i // i ≠ i₀} → ℝ) :
    (∏ i, (TauCeti.Probability.dirichletChart i₀ x i) ^ k i) =
      (∏ j : {i // i ≠ i₀}, x j ^ k j) * (1 - ∑ j, x j) ^ k i₀ := by
  rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (TauCeti.Probability.dirichletChart i₀ x i) ^ k i) (Finset.mem_univ i₀),
    TauCeti.Probability.dirichletChart_apply_self, mul_comm]
  congr 1
  refine Finset.prod_bij (fun i hi ↦ (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i // i ≠ i₀}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, Subtype.ext rfl⟩)
    fun i hi ↦ ?_
  rw [TauCeti.Probability.dirichletChart_apply_of_ne i₀ x (Finset.mem_erase.mp hi).1]

private lemma dirichletChartPDF_mul_likelihoodTilt [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    TauCeti.Probability.dirichletChartPDF a i₀ x *
        dirichletLikelihoodTilt a k (TauCeti.Probability.dirichletChart i₀ x) =
      TauCeti.Probability.dirichletChartPDF (fun i ↦ a i + (k i : ℝ)) i₀ x := by
  have : Nonempty ι := ⟨i₀⟩
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · have hx_pos : ∀ j, 0 < x j := (TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx).1
    have hx_sum : 0 < 1 - ∑ j, x j :=
      sub_pos.mpr (TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx).2
    have hak : ∀ i, 0 < a i + (k i : ℝ) :=
      fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
    have hBa_pos : 0 < ProbabilityTheory.mvBeta a := ProbabilityTheory.mvBeta_pos ha
    have hBak_pos : 0 < ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) :=
      ProbabilityTheory.mvBeta_pos hak
    rw [dirichletChartPDF_eq_ofReal_mvBetaInv_mul a i₀ hx,
      dirichletChartPDF_eq_ofReal_mvBetaInv_mul (fun i ↦ a i + (k i : ℝ)) i₀ hx,
      dirichletLikelihoodTilt_def]
    have hA_nn : 0 ≤ (ProbabilityTheory.mvBeta a)⁻¹ * (∏ j, x j ^ (a j - 1)) *
        (1 - ∑ j, x j) ^ (a i₀ - 1) := by
      refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hBa_pos.le)
        (Finset.prod_nonneg fun j _ ↦ (Real.rpow_pos_of_pos (hx_pos j) _).le))
        (Real.rpow_pos_of_pos hx_sum _).le
    rw [← ENNReal.ofReal_mul hA_nn]
    congr 1
    rw [prod_dirichletChart_pow i₀ k x]
    have hprod_combine :
        (∏ j : {i // i ≠ i₀}, x j ^ (a j - 1)) * (∏ j : {i // i ≠ i₀}, x j ^ k j) =
        ∏ j : {i // i ≠ i₀}, x j ^ (a j + (k j : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (x j) (k j), ← Real.rpow_add (hx_pos j)]
      congr 1; ring
    have hlast_combine :
        (1 - ∑ j, x j) ^ (a i₀ - 1) * (1 - ∑ j, x j) ^ k i₀ =
        (1 - ∑ j, x j) ^ (a i₀ + (k i₀ : ℝ) - 1) := by
      rw [← Real.rpow_natCast (1 - ∑ j, x j) (k i₀), ← Real.rpow_add hx_sum]
      congr 1; ring
    have hBa_ne : ProbabilityTheory.mvBeta a ≠ 0 := hBa_pos.ne'
    have hBak_ne : ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) ≠ 0 := hBak_pos.ne'
    calc (ProbabilityTheory.mvBeta a)⁻¹ * (∏ j, x j ^ (a j - 1)) *
            (1 - ∑ j, x j) ^ (a i₀ - 1) *
            (((∏ j, x j ^ k j) * (1 - ∑ j, x j) ^ k i₀) /
              (ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a))
        = ((ProbabilityTheory.mvBeta a)⁻¹ /
            (ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a)) *
            ((∏ j, x j ^ (a j - 1)) * (∏ j, x j ^ k j)) *
            ((1 - ∑ j, x j) ^ (a i₀ - 1) * (1 - ∑ j, x j) ^ k i₀) := by ring
      _ = (ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)))⁻¹ *
            (∏ j, x j ^ (a j + (k j : ℝ) - 1)) *
            (1 - ∑ j, x j) ^ (a i₀ + (k i₀ : ℝ) - 1) := by
          rw [hprod_combine, hlast_combine]
          congr 2
          field_simp
  · rw [TauCeti.Probability.dirichletChartPDF_of_notMem a hx,
      TauCeti.Probability.dirichletChartPDF_of_notMem (fun i ↦ a i + (k i : ℝ)) hx, zero_mul]

/-- Exact Bayes posterior measure update under a multinomial likelihood tilt:
`(dirichletMeasure a).withDensity (dirichletLikelihoodTilt a k) = dirichletMeasure (a + k)`. -/
theorem dirichlet_withDensity_likelihoodTilt [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    (TauCeti.Probability.dirichletMeasure a).withDensity (dirichletLikelihoodTilt a k) =
      TauCeti.Probability.dirichletMeasure (fun i ↦ a i + (k i : ℝ)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hak : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have hDa : TauCeti.Probability.dirichletMeasure a =
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF a i₀)).map
        (TauCeti.Probability.dirichletChart i₀) :=
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀
  have hDak : TauCeti.Probability.dirichletMeasure (fun i ↦ a i + (k i : ℝ)) =
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (fun i ↦ a i + (k i : ℝ)) i₀)).map
        (TauCeti.Probability.dirichletChart i₀) :=
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF hak i₀
  ext s hs
  have hs' : MeasurableSet (TauCeti.Probability.dirichletChart i₀ ⁻¹' s) :=
    TauCeti.Probability.measurable_dirichletChart hs
  rw [withDensity_apply _ hs, hDa, hDak,
    Measure.map_apply TauCeti.Probability.measurable_dirichletChart hs,
    setLIntegral_map hs (measurable_dirichletLikelihoodTilt a k)
      TauCeti.Probability.measurable_dirichletChart,
    withDensity_apply _ hs']
  rw [setLIntegral_withDensity_eq_setLIntegral_mul
    (volume : Measure ({i // i ≠ i₀} → ℝ))
    (TauCeti.Probability.measurable_dirichletChartPDF a i₀)
    (g := fun x ↦ dirichletLikelihoodTilt a k (TauCeti.Probability.dirichletChart i₀ x))
    ((measurable_dirichletLikelihoodTilt a k).comp TauCeti.Probability.measurable_dirichletChart)
    hs']
  refine setLIntegral_congr_fun hs' fun x _ ↦ ?_
  exact dirichletChartPDF_mul_likelihoodTilt ha k i₀ x

/-- Exact Dirichlet–multinomial Bayesian conjugacy theorem:
(a) tilting `dirichletMeasure a` by `dirichletLikelihoodTilt a k` produces the updated Dirichlet
posterior `dirichletMeasure (fun i ↦ a i + k i)`;
(b) the marginal multinomial predictive likelihood equals
`(Nat.multinomial Finset.univ k : ℝ) * (mvBeta (a + k) / mvBeta a)`. -/
theorem dirichlet_multinomial_posteriorConjugacy [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    (TauCeti.Probability.dirichletMeasure a).withDensity (dirichletLikelihoodTilt a k) =
      TauCeti.Probability.dirichletMeasure (fun i ↦ a i + (k i : ℝ)) ∧
    ∫ x, (Nat.multinomial Finset.univ k : ℝ) * (∏ i, x i ^ k i)
        ∂TauCeti.Probability.dirichletMeasure a =
      (Nat.multinomial Finset.univ k : ℝ) *
        (ProbabilityTheory.mvBeta (fun i ↦ a i + (k i : ℝ)) / ProbabilityTheory.mvBeta a) := by
  refine ⟨dirichlet_withDensity_likelihoodTilt ha k, ?_⟩
  rw [integral_const_mul, dirichlet_natMixedMoment_eq_mvBeta_div ha k]

/-- Posterior predictive mean shrinkage formula: the posterior expectation of coordinate `x i`
after observing multinomial counts `k` is `(a i + k i) / (∑ j, a j + ∑ j, k j)`. -/
theorem dirichlet_posterior_predictive_mean [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) (i : ι) :
    ∫ x, x i ∂((TauCeti.Probability.dirichletMeasure a).withDensity
        (dirichletLikelihoodTilt a k)) =
      (a i + (k i : ℝ)) / ((∑ j, a j) + ∑ j, (k j : ℝ)) := by
  have hak : ∀ j, 0 < a j + (k j : ℝ) := fun j ↦ add_pos_of_pos_of_nonneg (ha j) (Nat.cast_nonneg _)
  rw [dirichlet_withDensity_likelihoodTilt ha k,
    TauCeti.Probability.integral_eval_dirichletMeasure hak i, Finset.sum_add_distrib]

/-- Convex-combination shrinkage representation of the posterior predictive mean when at least one
observation has been recorded (`0 < ∑ j, k j`). -/
theorem dirichlet_posterior_predictive_mean_shrinkage [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {k : ι → ℕ} (hk : 0 < ∑ j, k j) (i : ι) :
    let S : ℝ := ∑ j, a j
    let N : ℝ := ∑ j, (k j : ℝ)
    ∫ x, x i ∂((TauCeti.Probability.dirichletMeasure a).withDensity
        (dirichletLikelihoodTilt a k)) =
      (S / (S + N)) * (a i / S) + (N / (S + N)) * ((k i : ℝ) / N) := by
  dsimp only
  rw [dirichlet_posterior_predictive_mean ha k i]
  have hS : 0 < ∑ j, a j := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have hN : 0 < ∑ j, (k j : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hk
  have hSN : (∑ j, a j) + ∑ j, (k j : ℝ) ≠ 0 := by linarith
  field_simp

/-- Sequential Bayesian updating consistency: tilting sequentially by counts `k₁` and then `k₂`
equals a single batch tilt by `k₁ + k₂`. -/
theorem dirichlet_posterior_sequential_update [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k₁ k₂ : ι → ℕ) :
    ((TauCeti.Probability.dirichletMeasure a).withDensity
        (dirichletLikelihoodTilt a k₁)).withDensity
        (dirichletLikelihoodTilt (fun i ↦ a i + (k₁ i : ℝ)) k₂) =
      (TauCeti.Probability.dirichletMeasure a).withDensity
        (dirichletLikelihoodTilt a (fun i ↦ k₁ i + k₂ i)) := by
  have hak₁ : ∀ i, 0 < a i + (k₁ i : ℝ) :=
    fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  rw [dirichlet_withDensity_likelihoodTilt ha k₁,
    dirichlet_withDensity_likelihoodTilt hak₁ k₂,
    dirichlet_withDensity_likelihoodTilt ha (fun i ↦ k₁ i + k₂ i)]
  congr 1
  ext i
  push_cast
  ring

end MultinomialConjugacy

/-! ### 4. Black–Scholes Put–Call Parity, Greeks, and Dirichlet Basket Convexity Bridge -/

section BlackScholesBridge

/-- Fundamental Black–Scholes identity `d_+ - d_- = σ √τ`. -/
theorem dPlus_sub_dMinus_eq (s r σ K τ : ℝ) :
    TauCeti.BlackScholes.dPlus s r σ K τ - TauCeti.BlackScholes.dMinus s r σ K τ = σ * √τ := by
  rw [TauCeti.BlackScholes.dMinus_def]
  ring

/-- Strict ordering `d_- < d_+` for positive volatility `σ > 0` and maturity `τ > 0`. -/
theorem dPlus_gt_dMinus (s r K : ℝ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    TauCeti.BlackScholes.dMinus s r σ K τ < TauCeti.BlackScholes.dPlus s r σ K τ := by
  have hpos : 0 < σ * √τ := mul_pos hσ (Real.sqrt_pos.mpr hτ)
  linarith [dPlus_sub_dMinus_eq s r σ K τ]

/-- Put–call Delta parity `Δ_C - Δ_P = 1` for European Black–Scholes options. -/
theorem blackScholes_call_sub_put_delta {s r σ K τ : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσ : σ ≠ 0) (hτ : 0 < τ) :
    deriv (fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s -
      deriv (fun x ↦ TauCeti.BlackScholes.putPrice x r σ K τ) s = 1 := by
  rw [TauCeti.BlackScholes.deriv_callPrice_spot hs hK hσ hτ,
    TauCeti.BlackScholes.deriv_putPrice_spot hs hK hσ hτ,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Put–call Vega equality `ν_P = ν_C` for European Black–Scholes options. -/
theorem blackScholes_put_vega_eq_call_vega {s r σ K τ : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσ : σ ≠ 0) (hτ : 0 < τ) :
    deriv (fun v ↦ TauCeti.BlackScholes.putPrice s r v K τ) σ =
      deriv (fun v ↦ TauCeti.BlackScholes.callPrice s r v K τ) σ := by
  let _ := hτ
  rw [(TauCeti.BlackScholes.hasDerivAt_putPrice_volatility hs hK hσ).deriv,
    (TauCeti.BlackScholes.hasDerivAt_callPrice_volatility hs hK hσ).deriv]

/-- Combined Black–Scholes put–call parity and Greeks bridge: for `s, K, σ, τ > 0`, establishes
both risk-neutral and closed-form put–call parity, Call Delta in `(0, 1)`, Put–Call Delta parity
`Δ_C - Δ_P = 1`, strict Gamma positivity with call–put Gamma equality, and strict Vega positivity
with call–put Vega equality. -/
theorem blackScholes_putCallParity_greeksBridge {s r σ K τ : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    (TauCeti.BlackScholes.riskNeutralPrice (fun x ↦ (x - K)⁺) s r σ τ -
        TauCeti.BlackScholes.riskNeutralPrice (fun x ↦ (K - x)⁺) s r σ τ =
        s - K * Real.exp (-r * τ)) ∧
    (TauCeti.BlackScholes.callPrice s r σ K τ -
        TauCeti.BlackScholes.putPrice s r σ K τ = s - K * Real.exp (-r * τ)) ∧
    (deriv (fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s ∈ Set.Ioo 0 1) ∧
    (deriv (fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s -
        deriv (fun x ↦ TauCeti.BlackScholes.putPrice x r σ K τ) s = 1) ∧
    (0 < deriv (deriv fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s ∧
      deriv (deriv fun x ↦ TauCeti.BlackScholes.putPrice x r σ K τ) s =
        deriv (deriv fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s) ∧
    (0 < deriv (fun v ↦ TauCeti.BlackScholes.callPrice s r v K τ) σ ∧
      deriv (fun v ↦ TauCeti.BlackScholes.putPrice s r v K τ) σ =
        deriv (fun v ↦ TauCeti.BlackScholes.callPrice s r v K τ) σ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.BlackScholes.riskNeutralPrice_call hs hσ hK hτ,
      TauCeti.BlackScholes.riskNeutralPrice_put hs hσ hK hτ]
    exact TauCeti.BlackScholes.callPrice_sub_putPrice s r σ K τ
  · exact TauCeti.BlackScholes.callPrice_sub_putPrice s r σ K τ
  · exact TauCeti.BlackScholes.deriv_callPrice_spot_mem_Ioo hs hK hσ.ne' hτ
  · exact blackScholes_call_sub_put_delta hs hK hσ.ne' hτ
  · exact ⟨TauCeti.BlackScholes.deriv_deriv_callPrice_spot_pos hs hK hσ hτ,
      TauCeti.BlackScholes.deriv_deriv_putPrice_spot hs hK hσ.ne' hτ⟩
  · exact ⟨TauCeti.BlackScholes.deriv_callPrice_volatility_pos hs hK hσ.ne' hτ,
      blackScholes_put_vega_eq_call_vega hs hK hσ.ne' hτ⟩

variable {ι : Type*} [Fintype ι]

/-- Pointwise Jensen subadditivity of the European basket call payoff on the probability simplex:
for `0 ≤ w i` and `∑ i, w i = 1`, the basket payoff is dominated by the weighted sum of
single-asset call payoffs. -/
theorem basketCallPayoff_le_sum_singleCallPayoff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (K r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x z : EuclideanSpace ℝ ι) :
    ProbabilityTheory.basketCallPayoff w K r vol τ x z ≤
      ∑ i, w i * (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺ := by
  rw [ProbabilityTheory.basketCallPayoff_eq_max]
  have hsub : (∑ i, w i * ProbabilityTheory.basketTerminalSpot r vol τ x z i) - K =
      ∑ i, w i * (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K) := by
    calc (∑ i, w i * ProbabilityTheory.basketTerminalSpot r vol τ x z i) - K
        = (∑ i, w i * ProbabilityTheory.basketTerminalSpot r vol τ x z i) -
            (∑ i, w i) * K := by rw [hw1, one_mul]
      _ = (∑ i, w i * ProbabilityTheory.basketTerminalSpot r vol τ x z i) -
            ∑ i, w i * K := by rw [Finset.sum_mul]
      _ = ∑ i, (w i * ProbabilityTheory.basketTerminalSpot r vol τ x z i - w i * K) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ i, w i * (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsub]
  refine max_le ?_ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (posPart_nonneg _))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_posPart _) (hw i)

variable [DecidableEq ι]

/-- Weight-spot duality identity: scaling basket weights `w` at spot `x` equals evaluating a
unit-weight basket at the coordinatewise product `WithLp.toLp 2 (fun i ↦ w i * x i)`. -/
theorem basketCallPrice_weights_eq_unit_mul (w : ι → ℝ) (K r : ℝ) (vol : ι → ℝ)
    (Sigma : Matrix ι ι ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι) :
    ProbabilityTheory.basketCallPrice w K r vol Sigma τ x =
      ProbabilityTheory.basketCallPrice (fun _ ↦ 1) K r vol Sigma τ
        (WithLp.toLp 2 fun i ↦ w i * x i) := by
  simp only [ProbabilityTheory.basketCallPrice_def, ProbabilityTheory.basketCallPayoff_def,
    ProbabilityTheory.basketTerminalSpot_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hsum :
      (∑ i, w i * (x i * Real.exp ((r - vol i ^ 2 / 2) * τ + √τ * z i))) =
      ∑ i, (1 : ℝ) * (w i * x i * Real.exp ((r - vol i ^ 2 / 2) * τ + √τ * z i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsum]

private lemma single_coordinate_callValue_eq {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) (hvol : ∀ i, 0 < vol i)
    {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    Real.exp (-r * τ) *
        ∫ z, (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺
          ∂ProbabilityTheory.multivariateGaussian 0 Sigma =
      TauCeti.BlackScholes.callValue (x i) r (vol i) K τ := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (x i)
  have he_zero : ∀ j ≠ i, e j = 0 := fun j hj ↦ by
    simp [e, EuclideanSpace.single, hj]
  have he_self : e i = x i := by simp [e]
  have hsingle := ProbabilityTheory.basketCallPrice_eq_callValue_of_support_singleton
    hSigma (hdiag i) (hvol i) hK hτ (fun _ ↦ 1) r
    (by simpa [he_self] using hx i) he_zero
  rw [one_mul, he_self] at hsingle
  rw [← hsingle, ProbabilityTheory.basketCallPrice_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [ProbabilityTheory.basketCallPayoff_def]
  have hsum : ∑ j, (1 : ℝ) * ProbabilityTheory.basketTerminalSpot r vol τ e z j =
      ProbabilityTheory.basketTerminalSpot r vol τ x z i := by
    rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by
        rw [ProbabilityTheory.basketTerminalSpot_of_coord_zero (he_zero j hj), mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [one_mul, ProbabilityTheory.basketTerminalSpot_def, he_self]
  rw [hsum]

/-- Jensen upper bound bridging `ProbabilityTheory.basketCallPrice` with
`TauCeti.BlackScholes.callValue`: for simplex weights `0 ≤ w i`, `∑ i, w i = 1`, the multi-asset
basket call price is bounded above by the weighted sum of single-asset Black–Scholes call values. -/
theorem basketCallPrice_le_weighted_sum_singleCallValue {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) (hvol : ∀ i, 0 < vol i)
    {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) :
    ProbabilityTheory.basketCallPrice w K r vol Sigma τ x ≤
      ∑ i, w i * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ := by
  have hint_single : ∀ i : ι,
      Integrable (fun z ↦ (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺)
        (ProbabilityTheory.multivariateGaussian 0 Sigma) := fun i ↦ by
    have heq : (fun z ↦ (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺) =
        fun z ↦ ProbabilityTheory.basketCallPayoff (fun _ ↦ 1) K r vol τ
          (EuclideanSpace.single i (x i)) z := by
      ext z
      rw [ProbabilityTheory.basketCallPayoff_def]
      have hsum :
          ∑ j, (1 : ℝ) * ProbabilityTheory.basketTerminalSpot r vol τ
              (EuclideanSpace.single i (x i)) z j =
            ProbabilityTheory.basketTerminalSpot r vol τ x z i := by
        rw [Finset.sum_eq_single i
          (fun j _ hj ↦ by
            rw [ProbabilityTheory.basketTerminalSpot_of_coord_zero
              (by simp [EuclideanSpace.single, hj]), mul_zero])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp [ProbabilityTheory.basketTerminalSpot_def]
      rw [hsum]
    rw [heq]
    exact ProbabilityTheory.integrable_basketCallPayoff hSigma _ K r vol τ _
  have hint_sum : Integrable
      (fun z ↦ ∑ i, w i * (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺)
      (ProbabilityTheory.multivariateGaussian 0 Sigma) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_single i).const_mul (w i)
  have hint_le :
      ∫ z, ProbabilityTheory.basketCallPayoff w K r vol τ x z
          ∂ProbabilityTheory.multivariateGaussian 0 Sigma ≤
        ∫ z, (∑ i, w i * (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺)
          ∂ProbabilityTheory.multivariateGaussian 0 Sigma :=
    integral_mono (ProbabilityTheory.integrable_basketCallPayoff hSigma w K r vol τ x) hint_sum
      fun z ↦ basketCallPayoff_le_sum_singleCallPayoff hw hw1 K r vol τ x z
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint_single i).const_mul (w i)] at hint_le
  rw [ProbabilityTheory.basketCallPrice_def]
  calc Real.exp (-r * τ) *
          ∫ z, ProbabilityTheory.basketCallPayoff w K r vol τ x z
            ∂ProbabilityTheory.multivariateGaussian 0 Sigma
      ≤ Real.exp (-r * τ) *
          ∑ i, ∫ z, w i * (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺
            ∂ProbabilityTheory.multivariateGaussian 0 Sigma :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = ∑ i, w i * (Real.exp (-r * τ) *
          ∫ z, (ProbabilityTheory.basketTerminalSpot r vol τ x z i - K)⁺
            ∂ProbabilityTheory.multivariateGaussian 0 Sigma) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul]; ring
    _ = ∑ i, w i * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [single_coordinate_callValue_eq hSigma hdiag hvol hK hτ r hx i]

/-- Positive-maturity, positive-spot version of the Jensen basket upper bound expressed directly
in terms of closed-form `TauCeti.BlackScholes.callPrice`. -/
theorem basketCallPrice_le_weighted_sum_singleCallPrice {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) (hvol : ∀ i, 0 < vol i)
    {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    ProbabilityTheory.basketCallPrice w K r vol Sigma τ x ≤
      ∑ i, w i * TauCeti.BlackScholes.callPrice (x i) r (vol i) K τ := by
  have h := basketCallPrice_le_weighted_sum_singleCallValue hw hw1 hSigma hdiag hvol hK hτ.le r
    (fun i ↦ (hx i).le)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [TauCeti.BlackScholes.callValue_of_pos (hx i) hτ]

/-- Global convexity of the basket call price as a function of the portfolio weight vector
`w : EuclideanSpace ℝ ι`. -/
theorem convexOn_basketCallPrice_weights {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (K r : ℝ) (vol : ι → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ ι ↦
        ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x) := by
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w i * x i
      map_add' := fun u v ↦ by
        ext i; change (u i + v i) * x i = u i * x i + v i * x i; ring
      map_smul' := fun c u ↦ by
        ext i; change (c * u i) * x i = c * (u i * x i); ring }
  have hconv :=
    (ProbabilityTheory.convexOn_basketCallPrice hSigma (fun _ ↦ 1) K r vol τ).comp_linearMap L
  refine hconv.congr fun w _ ↦ ?_
  exact (basketCallPrice_weights_eq_unit_mul (fun i ↦ w i) K r vol Sigma τ x).symm

/-- Lipschitz estimate for `basketCallPrice` in the portfolio weight vector `w`. -/
theorem abs_basketCallPrice_weights_sub_le {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (K r : ℝ) (x w₁ w₂ : EuclideanSpace ℝ ι) :
    |ProbabilityTheory.basketCallPrice (fun i ↦ w₁ i) K r vol Sigma τ x -
        ProbabilityTheory.basketCallPrice (fun i ↦ w₂ i) K r vol Sigma τ x| ≤
      ∑ i, |x i| * |w₁ i - w₂ i| := by
  rw [basketCallPrice_weights_eq_unit_mul (fun i ↦ w₁ i),
    basketCallPrice_weights_eq_unit_mul (fun i ↦ w₂ i)]
  have h := ProbabilityTheory.abs_basketCallPrice_sub_le_abs hSigma hdiag hτ (fun _ ↦ 1) K r
    (WithLp.toLp 2 fun i ↦ w₁ i * x i) (WithLp.toLp 2 fun i ↦ w₂ i * x i)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  change |1| * |w₁ i * x i - w₂ i * x i| = |x i| * |w₁ i - w₂ i|
  rw [abs_one, one_mul, ← sub_mul, abs_mul, mul_comm]

/-- Continuity of `basketCallPrice` with respect to the portfolio weight vector `w`. -/
theorem continuous_basketCallPrice_weights {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (K r : ℝ) (x : EuclideanSpace ℝ ι) :
    Continuous (fun w : EuclideanSpace ℝ ι ↦
      ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x) := by
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  let C : ℝ := (∑ i, |x i|) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  refine ⟨ε / C, div_pos hε hC_pos, fun w hw ↦ ?_⟩
  rw [Real.dist_eq]
  have hlip := abs_basketCallPrice_weights_sub_le hSigma hdiag hτ K r x w w₀
  have hcoord : ∀ i, |w i - w₀ i| ≤ dist w w₀ := fun i ↦ by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - w₀) i
  have hsum : ∑ i, |x i| * |w i - w₀ i| ≤ (∑ i, |x i|) * dist w w₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
  have hC_ge : ∑ i, |x i| ≤ C := by dsimp only [C]; linarith
  calc |ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x -
          ProbabilityTheory.basketCallPrice (fun i ↦ w₀ i) K r vol Sigma τ x|
      ≤ (∑ i, |x i|) * dist w w₀ := hlip.trans hsum
    _ ≤ C * dist w w₀ := mul_le_mul_of_nonneg_right hC_ge dist_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hw hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Bochner integrability of the random-weight basket call price under any Dirichlet law. -/
theorem integrable_basketCallPrice_dirichletMeasure {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2)
    {τ : ℝ} (hτ : 0 ≤ τ) (K r : ℝ) (x : EuclideanSpace ℝ ι) (a : ι → ℝ) :
    Integrable
      (fun w : EuclideanSpace ℝ ι ↦
        ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x)
      (TauCeti.Probability.dirichletMeasure a) := by
  by_cases hvalid : Nonempty ι ∧ ∀ i, 0 < a i
  · have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure_iff.mpr hvalid
    let M : ℝ :=
      ProbabilityTheory.basketCallPrice (fun _ ↦ 0) K r vol Sigma τ x + ∑ i, |x i|
    refine (integrable_const M).mono'
      (continuous_basketCallPrice_weights hSigma hdiag hτ K r x).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_norm_le_one_dirichletMeasure (a := a)] with w hw
    rw [Real.norm_of_nonneg (ProbabilityTheory.basketCallPrice_nonneg _ K r vol Sigma τ x)]
    have hlip := abs_basketCallPrice_weights_sub_le hSigma hdiag hτ K r x w 0
    have hle : ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x -
        ProbabilityTheory.basketCallPrice (fun _ ↦ 0) K r vol Sigma τ x ≤
        ∑ i, |x i| * |w i| := by
      have h1 := (abs_le.mp hlip).2
      simpa [PiLp.zero_apply] using h1
    have hsum : ∑ i, |x i| * |w i| ≤ ∑ i, |x i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi : |w i| ≤ 1 := by
        calc |w i| = ‖w i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖w‖ := PiLp.norm_apply_le w i
          _ ≤ 1 := hw
      calc |x i| * |w i| ≤ |x i| * 1 := mul_le_mul_of_nonneg_left hwi (abs_nonneg _)
        _ = |x i| := mul_one _
    dsimp only [M]
    linarith
  · rw [TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid hvalid]
    exact integrable_zero_measure

/-- Two-sided expectation sandwich for a Dirichlet-distributed random portfolio:
the expected basket call price under `W ~ Dir(a)` is bounded below by the basket call price at
the mean portfolio `E[W] = (a i / ∑ j, a j)` (by Jensen's inequality in weights) and bounded above
by the mean-weighted sum of single-asset Black–Scholes call values (by simplex payoff
subadditivity). -/
theorem dirichlet_basketCallPrice_jensen_sandwich [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    {vol : ι → ℝ} (hdiag : ∀ i, Sigma i i = vol i ^ 2) (hvol : ∀ i, 0 < vol i)
    {K : ℝ} (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) :
    ProbabilityTheory.basketCallPrice (fun i ↦ a i / ∑ j, a j) K r vol Sigma τ x ≤
      ∫ w, ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x
        ∂TauCeti.Probability.dirichletMeasure a ∧
    ∫ w, ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x
        ∂TauCeti.Probability.dirichletMeasure a ≤
      ∑ i, (a i / ∑ j, a j) * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure_iff.mpr ⟨inferInstance, ha⟩
  have hint_φ := integrable_basketCallPrice_dirichletMeasure hSigma hdiag hτ K r x a
  constructor
  · have hjensen :=
      (convexOn_basketCallPrice_weights hSigma K r vol τ x).map_integral_le
        (continuous_basketCallPrice_weights hSigma hdiag hτ K r x).continuousOn
        isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
        TauCeti.Probability.integrable_id_dirichletMeasure
        hint_φ
    simp only [id_eq] at hjensen
    rw [TauCeti.Probability.integral_id_dirichletMeasure ha] at hjensen
    exact hjensen
  · have hae_le :
        (fun w : EuclideanSpace ℝ ι ↦
          ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x)
        ≤ᵐ[TauCeti.Probability.dirichletMeasure a]
        (fun w : EuclideanSpace ℝ ι ↦
          ∑ i, w i * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ) := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with w hwpos hwsum
      exact basketCallPrice_le_weighted_sum_singleCallValue (fun i ↦ (hwpos i).le) hwsum
        hSigma hdiag hvol hK hτ r hx
    have hint_rhs : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun w : EuclideanSpace ℝ ι ↦
          w i * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ)
          (TauCeti.Probability.dirichletMeasure a) := fun i _ ↦
      ((TauCeti.Probability.memLp_eval_dirichletMeasure i 1).integrable le_rfl).mul_const _
    calc ∫ w, ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x
            ∂TauCeti.Probability.dirichletMeasure a
        ≤ ∫ w, (∑ i, w i * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ)
            ∂TauCeti.Probability.dirichletMeasure a :=
          integral_mono_ae hint_φ (integrable_finsetSum Finset.univ hint_rhs) hae_le
      _ = ∑ i, ∫ w, w i * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ
            ∂TauCeti.Probability.dirichletMeasure a :=
          integral_finsetSum Finset.univ hint_rhs
      _ = ∑ i, (a i / ∑ j, a j) * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_mul_const, TauCeti.Probability.integral_eval_dirichletMeasure ha i]

end BlackScholesBridge

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete `Fin 2` uniform Dirichlet witness (`a = ![1, 1]`): explicit multivariate Beta
normalization `1`, mean `1 / 2`, variance `1 / 12`, and off-diagonal covariance `-1 / 12`. -/
theorem exists_dirichlet_fin2_uniform_witness :
    ∃ a : Fin 2 → ℝ,
      (∀ i, 0 < a i) ∧
      ProbabilityTheory.mvBeta a = 1 ∧
      dirichletNormConst a = 1 ∧
      (∫ x, x 0 ∂TauCeti.Probability.dirichletMeasure a = 1 / 2) ∧
      (Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0;
        TauCeti.Probability.dirichletMeasure a] = 1 / 12) ∧
      (cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0, fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1;
        TauCeti.Probability.dirichletMeasure a] = -(1 / 12)) := by
  let a : Fin 2 → ℝ := ![1, 1]
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hsum : ∑ k : Fin 2, a k = 2 := by simp [a, Fin.sum_univ_two]; norm_num
  have hmv : ProbabilityTheory.mvBeta a = 1 := by
    rw [ProbabilityTheory.mvBeta_def, hsum, Fin.prod_univ_two]
    simp [a, Real.Gamma_one]
  have hnorm : dirichletNormConst a = 1 := by
    rw [dirichletNormConst_def, hmv, inv_one]
  have hmom := dirichlet_mean_covariance_formula ha
  refine ⟨a, ha, hmv, hnorm, ?_, ?_, ?_⟩
  · rw [hmom.1 0, hsum]; norm_num [a]
  · rw [hmom.2.1 0, hsum]; norm_num [a]
  · rw [hmom.2.2 0 1 (by decide), hsum]; norm_num [a]

/-- Concrete at-the-money Black–Scholes witness (`s = 1, r = 0, σ = 1, K = 1, τ = 1`) inhabiting
`blackScholes_putCallParity_greeksBridge` with exact `d_+ = 1/2`, `d_- = -1/2`, and
call–put symmetry `callPrice = putPrice`. -/
theorem exists_blackScholes_putCallParity_greeks_witness :
    ∃ s r σ K τ : ℝ,
      0 < s ∧ 0 < K ∧ 0 < σ ∧ 0 < τ ∧
      TauCeti.BlackScholes.dPlus s r σ K τ = 1 / 2 ∧
      TauCeti.BlackScholes.dMinus s r σ K τ = -(1 / 2) ∧
      TauCeti.BlackScholes.callPrice s r σ K τ = TauCeti.BlackScholes.putPrice s r σ K τ ∧
      deriv (fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s ∈ Set.Ioo 0 1 ∧
      0 < deriv (deriv fun x ↦ TauCeti.BlackScholes.callPrice x r σ K τ) s ∧
      0 < deriv (fun v ↦ TauCeti.BlackScholes.callPrice s r v K τ) σ := by
  refine ⟨1, 0, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.BlackScholes.dPlus_def]; norm_num
  · rw [TauCeti.BlackScholes.dMinus_def, TauCeti.BlackScholes.dPlus_def]; norm_num
  · have h := (blackScholes_putCallParity_greeksBridge (s := 1) (r := 0) (σ := 1) (K := 1) (τ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    norm_num at h
    linarith
  · exact (blackScholes_putCallParity_greeksBridge (s := 1) (r := 0) (σ := 1) (K := 1) (τ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1
  · exact (blackScholes_putCallParity_greeksBridge (s := 1) (r := 0) (σ := 1) (K := 1) (τ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1.1
  · exact (blackScholes_putCallParity_greeksBridge (s := 1) (r := 0) (σ := 1) (K := 1) (τ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1

/-- Concrete two-asset witness inhabiting all hypotheses of the Dirichlet-random-portfolio
Black–Scholes basket convexity sandwich. -/
theorem exists_dirichlet_basket_sandwich_witness :
    ∃ (a vol : Fin 2 → ℝ) (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (K r τ : ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < vol i) ∧ 0 < K ∧ 0 < τ ∧
      Sigma.PosSemidef ∧ (∀ i, Sigma i i = vol i ^ 2) ∧ (∀ i, 0 < x i) ∧
      ProbabilityTheory.basketCallPrice (fun i ↦ a i / ∑ j, a j) K r vol Sigma τ x ≤
        ∫ w, ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x
          ∂TauCeti.Probability.dirichletMeasure a ∧
      ∫ w, ProbabilityTheory.basketCallPrice (fun i ↦ w i) K r vol Sigma τ x
          ∂TauCeti.Probability.dirichletMeasure a ≤
        ∑ i, (a i / ∑ j, a j) * TauCeti.BlackScholes.callValue (x i) r (vol i) K τ := by
  let a : Fin 2 → ℝ := ![1, 1]
  let vol : Fin 2 → ℝ := ![1, 1]
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := ProbabilityTheory.basketCorrCovMatrix2 1 1 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hvol : ∀ i : Fin 2, 0 < vol i := fun i ↦ by fin_cases i <;> norm_num [vol]
  have hSigma : Sigma.PosSemidef :=
    ProbabilityTheory.posSemidef_basketCorrCovMatrix2 1 1 (by norm_num)
  have hdiag : ∀ i : Fin 2, Sigma i i = vol i ^ 2 := fun i ↦ by
    fin_cases i
    · simp [Sigma, vol, ProbabilityTheory.basketCorrCovMatrix2_apply_zero_zero]
    · simp [Sigma, vol, ProbabilityTheory.basketCorrCovMatrix2_apply_one_one]
  have hx : ∀ i : Fin 2, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hsand := dirichlet_basketCallPrice_jensen_sandwich ha hSigma hdiag hvol
    (K := 1) (by norm_num) (τ := 1) (by norm_num) 0 (fun i ↦ (hx i).le)
  exact ⟨a, vol, Sigma, 1, 0, 1, x, ha, hvol, by norm_num, by norm_num, hSigma, hdiag, hx,
    hsand.1, hsand.2⟩

end NonVacuityWitnesses

end Probability.DirichletCholeskyInterop
