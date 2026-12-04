module

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Statistics.Depth.StatisticalDepth.Basic
public import PaperLib.Statistics.InferentialModel.FalseConfidence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.StochasticOrder

import PaperLib.Statistics.InferentialModel.Efficiency
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Quantile

/-!
# Univariate Depth Random Variable Laws, Moments, and Stochastic Dominance

Distributional laws, probability density functions, raw moments, means, variances, and
stochastic dominance hierarchy for univariate Tukey halfspace depth
(`PaperLib.ProbabilityTheory.univariateHalfspaceDepth`) and univariate Liu simplicial depth
(`PaperLib.ProbabilityTheory.univariateSimplicialDepth`) under an atomless Borel probability measure
$P$ on $\mathbb{R}$:

1. **Univariate Halfspace Depth Law, Density, and Moments**:
   For an atomless probability measure $P$ on $\mathbb{R}$, the probability integral transform
   $F_P(X) \sim \mathrm{Unif}(0, 1)$ folded via $u \mapsto \min(u, 1 - u)$ pushes $P$ forward to
   `TauCeti.Probability.uniformMeasure 0 (1 / 2)`
   (`map_univariateHalfspaceDepth_eq_uniformMeasure`), yielding the closed-form cumulative
   distribution function `cdf_map_univariateHalfspaceDepth`, Lebesgue density existence
   (`hasPDF_univariateHalfspaceDepth`), raw moments
   $\mathbb{E}_P[D_{H,1}(X; P)^m] = 2^{-m} / (m + 1)$ (`integral_pow_univariateHalfspaceDepth`),
   mean $1 / 4$ (`integral_univariateHalfspaceDepth`), and variance $1 / 48$
   (`variance_univariateHalfspaceDepth`).
2. **Univariate Simplicial Depth Beta Relation, Density, and Moments**:
   Via $D_{S,1}(x; P) = 2 D_{H,1}(x; P)(1 - D_{H,1}(x; P))$, the doubled simplicial depth
   $2 D_{S,1}(X; P)$ has law `ProbabilityTheory.betaMeasure 1 (1 / 2)`
   (`map_two_mul_univariateSimplicialDepth_eq_betaMeasure`), yielding the closed-form cumulative
   distribution function `cdf_map_univariateSimplicialDepth`, explicit Lebesgue density
   `simplicialDepthPDFReal` (`map_univariateSimplicialDepth_eq_withDensity`,
   `hasPDF_univariateSimplicialDepth`, `pdf_univariateSimplicialDepth`), raw moments
   $\mathbb{E}_P[D_{S,1}(X; P)^m] = 2^m \Gamma(m + 1)^2 / \Gamma(2m + 2)$
   (`integral_pow_univariateSimplicialDepth`), mean $1 / 3$
   (`integral_univariateSimplicialDepth`), and variance $1 / 45$
   (`variance_univariateSimplicialDepth`).
3. **First-, Second-, and Higher-Order Stochastic Dominance**:
   Pointwise cumulative distribution function domination
   `cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth` with strict separation on
   $(0, 1 / 2)$ (`cdf_map_univariateSimplicialDepth_lt_cdf_map_univariateHalfspaceDepth`),
   first-order and strict first-order stochastic dominance
   (`stochasticallyLe_univariateHalfspaceDepth_univariateSimplicialDepth`,
   `strictStochasticallyLt_univariateHalfspaceDepth_univariateSimplicialDepth`), increasing convex
   stochastic order (`isIncreasingConvexOrder_univariateHalfspaceDepth_univariateSimplicialDepth`),
   and higher-order iterated lower cumulative distribution function dominance via `iteratedLowerCdf`
   (`iteratedLowerCdf_map_univariateSimplicialDepth_le` and
   `iteratedLowerCdf_map_univariateSimplicialDepth_lt`).

## Main declarations

All declarations below live in namespace `PaperLib.ProbabilityTheory`:

* `PaperLib.ProbabilityTheory.map_univariateHalfspaceDepth_eq_uniformMeasure`,
  `PaperLib.ProbabilityTheory.cdf_map_univariateHalfspaceDepth`,
  `PaperLib.ProbabilityTheory.hasPDF_univariateHalfspaceDepth`,
  `PaperLib.ProbabilityTheory.integral_pow_univariateHalfspaceDepth`,
  `PaperLib.ProbabilityTheory.integral_univariateHalfspaceDepth`,
  `PaperLib.ProbabilityTheory.variance_univariateHalfspaceDepth`: exact $\mathrm{Unif}(0, 1 / 2)$
  law, CDF, density existence, moments, mean, and variance of univariate halfspace depth.
* `PaperLib.ProbabilityTheory.simplicialDepthPDFReal`,
  `PaperLib.ProbabilityTheory.map_two_mul_univariateSimplicialDepth_eq_betaMeasure`,
  `PaperLib.ProbabilityTheory.cdf_map_univariateSimplicialDepth`,
  `PaperLib.ProbabilityTheory.map_univariateSimplicialDepth_eq_withDensity`,
  `PaperLib.ProbabilityTheory.hasPDF_univariateSimplicialDepth`,
  `PaperLib.ProbabilityTheory.pdf_univariateSimplicialDepth`,
  `PaperLib.ProbabilityTheory.integral_pow_univariateSimplicialDepth`,
  `PaperLib.ProbabilityTheory.integral_univariateSimplicialDepth`,
  `PaperLib.ProbabilityTheory.variance_univariateSimplicialDepth`: exact $\mathrm{Beta}(1, 1 / 2)$
  scaling, CDF, explicit density, moments, mean, and variance of univariate simplicial depth.
* `cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth`,
  `cdf_map_univariateSimplicialDepth_lt_cdf_map_univariateHalfspaceDepth`,
  `PaperLib.ProbabilityTheory.stochasticallyLe_univariateHalfspaceDepth_univariateSimplicialDepth`,
  `strictStochasticallyLt_univariateHalfspaceDepth_univariateSimplicialDepth`,
  `isIncreasingConvexOrder_univariateHalfspaceDepth_univariateSimplicialDepth`,
  `PaperLib.ProbabilityTheory.iteratedLowerCdf`,
  `PaperLib.ProbabilityTheory.iteratedLowerCdf_map_univariateSimplicialDepth_le`,
  `PaperLib.ProbabilityTheory.iteratedLowerCdf_map_univariateSimplicialDepth_lt`: first-order,
  strict first-order, increasing convex, and higher-order stochastic dominance of univariate
  simplicial depth over univariate halfspace depth.

## References

* R. Y. Liu, *On a notion of data depth based on random simplices*, Ann. Statist. 18 (1990),
  no. 1, 405–414, doi:10.1214/aos/1176347507.
* Y. Zuo and R. J. Serfling, *General notions of statistical depth function*, Ann. Statist.
  (2000), doi:10.1214/aos/1016218226.
* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, 2004,
  doi:10.1007/978-0-387-21736-9.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  doi:10.1002/9780470316962.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Univariate Halfspace Depth Distribution, Moments, Mean & Variance -/

section UnivariateHalfspaceDepthLaw

private lemma map_min_one_sub_volume_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u : ℝ => min u (1 - u)) =
      TauCeti.Probability.uniformMeasure 0 (1 / 2) := by
  let g : ℝ → ℝ := fun u => min u (1 - u)
  have hg : Measurable g := by fun_prop
  have hprob0 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hprob0
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (1 / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  refine Measure.ext_of_Iic _ _ fun z => ?_
  rw [Measure.map_apply hg measurableSet_Iic, Measure.restrict_apply (hg measurableSet_Iic),
    TauCeti.Probability.uniformMeasure_apply]
  have hinv : (ENNReal.ofReal ((1 / 2 : ℝ) - 0))⁻¹ = ENNReal.ofReal 2 := by
    rw [sub_zero, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hinv]
  rcases lt_or_ge z 0 with hz0 | hz0
  · have hpre1 : g ⁻¹' Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun u hu => by
        have hmin : min u (1 - u) ≤ z := hu.1
        rcases le_total u (1 - u) with h | h
        · rw [min_eq_left h] at hmin
          linarith [hu.2.1]
        · rw [min_eq_right h] at hmin
          linarith [hu.2.2]
    have hpre2 : Set.Iic z ∩ Set.Ioc (0 : ℝ) (1 / 2) = ∅ :=
      eq_empty_of_forall_notMem fun u hu => by
        simp only [mem_inter_iff, mem_Iic, mem_Ioc] at hu
        linarith [hu.1, hu.2.1]
    rw [hpre1, hpre2, measure_empty, mul_zero]
  · rcases lt_or_ge z (1 / 2) with hz1 | hz1
    · have hpre1 : g ⁻¹' Set.Iic z ∩ Set.Icc (0 : ℝ) 1 =
          Set.Icc (0 : ℝ) z ∪ Set.Icc (1 - z) 1 := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_union, g, min_le_iff]
        constructor
        · rintro ⟨hmin | hmin, hu0, hu1⟩
          · exact Or.inl ⟨hu0, hmin⟩
          · exact Or.inr ⟨by linarith, hu1⟩
        · rintro (⟨hu0, huz⟩ | ⟨hzu, hu1⟩)
          · exact ⟨Or.inl huz, hu0, by linarith⟩
          · exact ⟨Or.inr (by linarith), by linarith, hu1⟩
      have hdisj : Disjoint (Set.Icc (0 : ℝ) z) (Set.Icc (1 - z) 1) :=
        Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [hu1.2, hu2.1]
      have hpre2 : Set.Iic z ∩ Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc (0 : ℝ) z := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨huz, hu0, _⟩ => ⟨hu0, huz⟩, fun ⟨hu0, huz⟩ => ⟨huz, hu0, huz.trans hz1.le⟩⟩
      rw [hpre1, measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        sub_zero, sub_sub_cancel, ← ENNReal.ofReal_add hz0 hz0, hpre2, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    · have hpre1 : g ⁻¹' Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, g, min_le_iff,
          and_iff_right_iff_imp]
        rintro _
        rcases le_total u (1 / 2) with hu | hu
        · exact Or.inl (hu.trans hz1)
        · exact Or.inr (by linarith)
      have hpre2 : Set.Iic z ∩ Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc (0 : ℝ) (1 / 2) := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
        rintro ⟨_, hu1⟩
        exact hu1.trans hz1
      rw [hpre1, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hpre2, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

/-- For an atomless Borel probability measure `P` on `ℝ`, the pushforward of `P` under
`univariateHalfspaceDepth P` is the uniform distribution on `(0, 1 / 2]`. -/
theorem map_univariateHalfspaceDepth_eq_uniformMeasure (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    P.map (univariateHalfspaceDepth P) = TauCeti.Probability.uniformMeasure 0 (1 / 2) := by
  have hcomp : univariateHalfspaceDepth P = (fun u : ℝ => min u (1 - u)) ∘ cdf P := by
    ext x
    rw [Function.comp_apply, univariateHalfspaceDepth_apply]
  have hcdf : Measurable (cdf P) := (monotone_cdf P).measurable
  have hmin : Measurable (fun u : ℝ => min u (1 - u)) := by fun_prop
  rw [hcomp, ← Measure.map_map hmin hcdf, Measure.cdf_map_eq_volume_restrict P]
  exact map_min_one_sub_volume_Icc

/-- For an atomless Borel probability measure `P` on `ℝ`, the cumulative distribution function of
`P.map (univariateHalfspaceDepth P)` is `0` on `(-∞, 0]`, `2 * z` on `(0, 1 / 2)`, and `1` on
`[1 / 2, ∞)`. -/
theorem cdf_map_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (z : ℝ) :
    cdf (P.map (univariateHalfspaceDepth P)) z =
      if z ≤ 0 then 0 else if 1 / 2 ≤ z then 1 else 2 * z := by
  rw [map_univariateHalfspaceDepth_eq_uniformMeasure P,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1 / 2)]
  split_ifs with h0 h1
  · rfl
  · rfl
  · ring

/-- For an atomless Borel probability measure `P` on `ℝ`, `univariateHalfspaceDepth P` admits a
Lebesgue probability density function. -/
theorem hasPDF_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    HasPDF (univariateHalfspaceDepth P) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure
    ⟨(measurable_univariateHalfspaceDepth P).aemeasurable,
      map_univariateHalfspaceDepth_eq_uniformMeasure P⟩

/-- For an atomless Borel probability measure `P` on `ℝ` and any `m : ℕ`, the `m`-th raw moment
of `univariateHalfspaceDepth P` equals `(2 : ℝ)⁻¹ ^ m / (m + 1 : ℝ)`. -/
theorem integral_pow_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (m : ℕ) :
    ∫ x, (univariateHalfspaceDepth P x) ^ m ∂P = (2 : ℝ)⁻¹ ^ m / (m + 1 : ℝ) := by
  have hint : ∫ y : ℝ, y ^ m ∂(P.map (univariateHalfspaceDepth P)) =
      ∫ x, (univariateHalfspaceDepth P x) ^ m ∂P :=
    integral_map (measurable_univariateHalfspaceDepth P).aemeasurable (by fun_prop)
  rw [← hint, map_univariateHalfspaceDepth_eq_uniformMeasure P,
    TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [integral_pow, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, smul_eq_mul]
  have hhalf : (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ)⁻¹ ^ (m + 1) := by norm_num
  rw [hhalf, pow_succ]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- For an atomless Borel probability measure `P` on `ℝ`, the expectation of
`univariateHalfspaceDepth P` is `1 / 4`. -/
theorem integral_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    ∫ x, univariateHalfspaceDepth P x ∂P = 1 / 4 := by
  have h1 := integral_pow_univariateHalfspaceDepth P 1
  norm_num at h1
  exact h1

/-- For an atomless Borel probability measure `P` on `ℝ`, the variance of
`univariateHalfspaceDepth P` is `1 / 48`. -/
theorem variance_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    variance (univariateHalfspaceDepth P) P = 1 / 48 := by
  rw [← variance_id_map (measurable_univariateHalfspaceDepth P).aemeasurable,
    map_univariateHalfspaceDepth_eq_uniformMeasure P,
    TauCeti.Probability.variance_id_uniformMeasure (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

end UnivariateHalfspaceDepthLaw

/-! ### Univariate Simplicial Depth Distribution, Beta Relation, PDF, Mean & Variance -/

section UnivariateSimplicialDepthLaw

/-- Real-valued Lebesgue probability density function of univariate simplicial depth under an
atomless law: `1 / Real.sqrt (1 - 2 * z)` on `(0, 1 / 2)` and `0` elsewhere. -/
noncomputable def simplicialDepthPDFReal (z : ℝ) : ℝ :=
  if z ∈ Set.Ioo (0 : ℝ) (1 / 2) then 1 / Real.sqrt (1 - 2 * z) else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.simplicialDepthPDFReal`. -/
theorem simplicialDepthPDFReal_def :
    simplicialDepthPDFReal = fun z : ℝ =>
      if z ∈ Set.Ioo (0 : ℝ) (1 / 2) then 1 / Real.sqrt (1 - 2 * z) else 0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.simplicialDepthPDFReal`. -/
@[grind =]
theorem simplicialDepthPDFReal_apply (z : ℝ) :
    simplicialDepthPDFReal z =
      if z ∈ Set.Ioo (0 : ℝ) (1 / 2) then 1 / Real.sqrt (1 - 2 * z) else 0 := by
  rfl

/-- `simplicialDepthPDFReal z` is always nonnegative. -/
theorem simplicialDepthPDFReal_nonneg (z : ℝ) : 0 ≤ simplicialDepthPDFReal z := by
  rw [simplicialDepthPDFReal_apply]
  split_ifs
  · exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
  · exact le_rfl

/-- `simplicialDepthPDFReal` is Borel measurable. -/
@[fun_prop]
theorem measurable_simplicialDepthPDFReal : Measurable simplicialDepthPDFReal := by
  rw [simplicialDepthPDFReal_def]
  exact Measurable.ite measurableSet_Ioo
    (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id)).sqrt)
    measurable_const

private lemma cdf_betaMeasure_one_half (z : ℝ) :
    cdf (ProbabilityTheory.betaMeasure 1 (1 / 2)) z =
      if z ≤ 0 then 0 else if 1 ≤ z then 1 else 1 - Real.sqrt (1 - z) := by
  rw [TauCeti.Probability.cdf_betaMeasure_eq one_pos (by norm_num : (0 : ℝ) < 1 / 2) z]
  split_ifs with h0 h1
  · exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero (1 / 2) h0
  · exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 2) h1
  · have hz0 : 0 ≤ z := (not_le.mp h0).le
    have hz1 : z ≤ 1 := (not_le.mp h1).le
    rw [TauCeti.regularizedIncompleteBeta_one_left (by norm_num : (0 : ℝ) < 1 / 2) hz0 hz1,
      ← Real.sqrt_eq_rpow]

/-- For an atomless Borel probability measure `P` on `ℝ`, the pushforward of `P` under
`x ↦ 2 * univariateSimplicialDepth P x` equals `ProbabilityTheory.betaMeasure 1 (1 / 2)`. -/
theorem map_two_mul_univariateSimplicialDepth_eq_betaMeasure (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    P.map (fun x => 2 * univariateSimplicialDepth P x) =
      ProbabilityTheory.betaMeasure 1 (1 / 2) := by
  let h : ℝ → ℝ := fun y => 2 * (2 * y * (1 - y))
  have hh : Measurable h := by fun_prop
  have hcomp : (fun x => 2 * univariateSimplicialDepth P x) = h ∘ univariateHalfspaceDepth P := by
    ext x
    rw [Function.comp_apply, univariateSimplicialDepth_eq_two_mul_halfspaceDepth]
  rw [hcomp, ← Measure.map_map hh (measurable_univariateHalfspaceDepth P),
    map_univariateHalfspaceDepth_eq_uniformMeasure P]
  have hprob0 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (1 / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob1 : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 (1 / 2)).map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr hprob0
  have hprob2 : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine Measure.eq_of_cdf _ _ ?_
  ext z
  rw [cdf_betaMeasure_one_half z, Measure.cdf_map _ h hh.aemeasurable z, measureReal_def,
    TauCeti.Probability.uniformMeasure_apply]
  have hinv : (ENNReal.ofReal ((1 / 2 : ℝ) - 0))⁻¹ = ENNReal.ofReal 2 := by
    rw [sub_zero, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hinv]
  have hsq : ∀ y : ℝ, h y = 1 - (1 - 2 * y) ^ 2 := fun y => by
    dsimp only [h]
    ring
  split_ifs with hz0 hz1
  · have hempty : h ⁻¹' Set.Iic z ∩ Set.Ioc (0 : ℝ) (1 / 2) = ∅ :=
      eq_empty_of_forall_notMem fun y hy => by
        have hyz : h y ≤ z := hy.1
        rw [hsq y] at hyz
        have hu0 : 0 ≤ 1 - 2 * y := by linarith [hy.2.2]
        have hu1 : 1 - 2 * y < 1 := by linarith [hy.2.1]
        have hsq_lt : (1 - 2 * y) ^ 2 < 1 := by nlinarith
        linarith
    rw [hempty, measure_empty, mul_zero, ENNReal.toReal_zero]
  · have huniv : h ⁻¹' Set.Iic z ∩ Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc (0 : ℝ) (1 / 2) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
      intro _
      rw [hsq y]
      linarith [sq_nonneg (1 - 2 * y)]
    rw [huniv, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · let w : ℝ := (1 - Real.sqrt (1 - z)) / 2
    have hsqrt_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_lt : Real.sqrt (1 - z) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by linarith : 0 ≤ 1 - z) (by linarith : 1 - z < 1)
    have hw1 : w < 1 / 2 := by
      dsimp only [w]
      linarith
    have hpre : h ⁻¹' Set.Iic z ∩ Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc (0 : ℝ) w := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, hsq y]
      constructor
      · rintro ⟨hyz, hy0, hy1⟩
        refine ⟨hy0, ?_⟩
        have h1z : 1 - z ≤ (1 - 2 * y) ^ 2 := by linarith
        have hsqrt : Real.sqrt (1 - z) ≤ 1 - 2 * y := by
          have hs := Real.sqrt_le_sqrt h1z
          rwa [Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * y)] at hs
        dsimp only [w]
        linarith
      · rintro ⟨hy0, hyw⟩
        have hy1 : y ≤ 1 / 2 := (hyw.trans hw1.le)
        have hsqrt : Real.sqrt (1 - z) ≤ 1 - 2 * y := by
          dsimp only [w] at hyw
          linarith
        have hsq_le : 1 - z ≤ (1 - 2 * y) ^ 2 := by
          have hs := mul_self_le_mul_self hsqrt_pos.le hsqrt
          rw [Real.mul_self_sqrt (by linarith : 0 ≤ 1 - z), ← sq] at hs
          exact hs
        exact ⟨by linarith, hy0, hy1⟩
    rw [hpre, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    dsimp only [w]
    ring

private lemma map_univariateSimplicialDepth_eq_affine_betaMeasure (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    P.map (univariateSimplicialDepth P) =
      (ProbabilityTheory.betaMeasure 1 (1 / 2)).map (fun y : ℝ => 0 + (1 / 2) * y) := by
  rw [← map_two_mul_univariateSimplicialDepth_eq_betaMeasure P,
    Measure.map_map (by fun_prop) ((measurable_univariateSimplicialDepth P).const_mul 2)]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

/-- For an atomless Borel probability measure `P` on `ℝ`, the cumulative distribution function of
`P.map (univariateSimplicialDepth P)` is `0` on `(-∞, 0]`, `1 - Real.sqrt (1 - 2 * z)` on
`(0, 1 / 2)`, and `1` on `[1 / 2, ∞)`. -/
theorem cdf_map_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (z : ℝ) :
    cdf (P.map (univariateSimplicialDepth P)) z =
      if z ≤ 0 then 0 else if 1 / 2 ≤ z then 1 else 1 - Real.sqrt (1 - 2 * z) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [map_univariateSimplicialDepth_eq_affine_betaMeasure P,
    TauCeti.Probability.cdf_map_affine_of_pos (by norm_num : (0 : ℝ) < 1 / 2) z]
  have harg : (z - 0) / (1 / 2 : ℝ) = 2 * z := by ring
  rw [harg, cdf_betaMeasure_one_half (2 * z)]
  have h0 : (2 * z ≤ 0) ↔ (z ≤ 0) := ⟨fun h => by linarith, fun h => by linarith⟩
  have h1 : (1 ≤ 2 * z) ↔ (1 / 2 ≤ z) := ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [h0, h1]

/-- For an atomless Borel probability measure `P` on `ℝ`, the pushforward law of
`univariateSimplicialDepth P` equals Lebesgue measure weighted by `simplicialDepthPDFReal`. -/
theorem map_univariateSimplicialDepth_eq_withDensity (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    P.map (univariateSimplicialDepth P) =
      volume.withDensity (fun z => ENNReal.ofReal (simplicialDepthPDFReal z)) := by
  rw [map_univariateSimplicialDepth_eq_affine_betaMeasure P,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  congr 1
  ext z
  rw [TauCeti.Probability.affineDensity_apply]
  have habs : |(1 / 2 : ℝ)|⁻¹ = 2 := by norm_num
  have harg : (z - 0) / (1 / 2 : ℝ) = 2 * z := by ring
  rw [habs, harg, simplicialDepthPDFReal_apply]
  by_cases hz : z ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · rw [ite_eq_left hz]
    change ENNReal.ofReal 2 * ProbabilityTheory.betaPDF 1 (1 / 2) (2 * z) =
      ENNReal.ofReal (1 / Real.sqrt (1 - 2 * z))
    rw [ProbabilityTheory.betaPDF_of_pos_lt_one (by linarith [hz.1]) (by linarith [hz.2]),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hbeta : ProbabilityTheory.beta 1 (1 / 2) = 2 := by
      rw [ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    have h12z : 0 < 1 - 2 * z := by linarith [hz.2]
    have hrpow : (1 - 2 * z) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - 2 * z))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h12z.le,
        Real.sqrt_eq_rpow]
    rw [hbeta, sub_self, Real.rpow_zero, hrpow]
    ring
  · rw [ite_eq_right hz]
    change ENNReal.ofReal 2 * ProbabilityTheory.betaPDF 1 (1 / 2) (2 * z) = ENNReal.ofReal 0
    have hcases : 2 * z ≤ 0 ∨ 1 ≤ 2 * z := by
      by_contra hnot
      push Not at hnot
      exact hz ⟨by linarith, by linarith⟩
    rcases hcases with hle | hge
    · rw [ProbabilityTheory.betaPDF_eq_zero_of_nonpos hle, mul_zero, ENNReal.ofReal_zero]
    · rw [ProbabilityTheory.betaPDF_eq_zero_of_one_le hge, mul_zero, ENNReal.ofReal_zero]

/-- For an atomless Borel probability measure `P` on `ℝ`, `univariateSimplicialDepth P` admits a
Lebesgue probability density function. -/
theorem hasPDF_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    HasPDF (univariateSimplicialDepth P) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    measurable_simplicialDepthPDFReal.ennreal_ofReal.aemeasurable
    ⟨(measurable_univariateSimplicialDepth P).aemeasurable,
      map_univariateSimplicialDepth_eq_withDensity P⟩

/-- For an atomless Borel probability measure `P` on `ℝ`, the Lebesgue probability density function
of `univariateSimplicialDepth P` agrees Lebesgue-almost everywhere with
`fun z => ENNReal.ofReal (simplicialDepthPDFReal z)`. -/
theorem pdf_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    pdf (univariateSimplicialDepth P) P =ᵐ[volume]
      fun z => ENNReal.ofReal (simplicialDepthPDFReal z) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    measurable_simplicialDepthPDFReal.ennreal_ofReal.aemeasurable
    ⟨(measurable_univariateSimplicialDepth P).aemeasurable,
      map_univariateSimplicialDepth_eq_withDensity P⟩

/-- For an atomless Borel probability measure `P` on `ℝ` and any `m : ℕ`, the `m`-th raw moment
of `univariateSimplicialDepth P` equals
`2 ^ m * (Real.Gamma (m + 1) * Real.Gamma (m + 1) / Real.Gamma (2 * m + 2))`. -/
theorem integral_pow_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (m : ℕ) :
    ∫ x, (univariateSimplicialDepth P x) ^ m ∂P =
      2 ^ m * (Real.Gamma (m + 1) * Real.Gamma (m + 1) / Real.Gamma (2 * m + 2)) := by
  have hcongr : (fun x => (univariateSimplicialDepth P x) ^ m) =
      fun x => (2 : ℝ)⁻¹ ^ m * (2 * univariateSimplicialDepth P x) ^ m := by
    ext x
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  have hint : ∫ y : ℝ, (2 : ℝ)⁻¹ ^ m * y ^ m ∂
      (P.map (fun x => 2 * univariateSimplicialDepth P x)) =
      ∫ x, (2 : ℝ)⁻¹ ^ m * (2 * univariateSimplicialDepth P x) ^ m ∂P :=
    integral_map ((measurable_univariateSimplicialDepth P).const_mul 2).aemeasurable
      (by fun_prop)
  rw [hcongr, ← hint, map_two_mul_univariateSimplicialDepth_eq_betaMeasure P, integral_const_mul,
    TauCeti.Probability.integral_pow_betaMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hG32 : Real.Gamma (1 + 1 / 2 : ℝ) = 1 / 2 * √Real.pi := by
    rw [show (1 + 1 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hGshift : (1 + 1 / 2 + (m : ℝ)) = ((m + 1 : ℝ) + 1 / 2) := by ring
  have hGm1 : (1 + (m : ℝ)) = (m : ℝ) + 1 := add_comm 1 (m : ℝ)
  have hdup := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + 1)
  have hpow_neg : (2 : ℝ) ^ (1 - 2 * ((m : ℝ) + 1)) = ((2 : ℝ) ^ (2 * m + 1))⁻¹ := by
    rw [show 1 - 2 * ((m : ℝ) + 1) = -((2 * m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hG2m : 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 := by ring
  rw [hpow_neg, hG2m] at hdup
  have hm32_pos : 0 < Real.Gamma ((m : ℝ) + 1 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [hG1, hG32, hGshift, hGm1]
  rw [← mul_left_inj' hm32_pos.ne']
  have hlhs : (2 : ℝ)⁻¹ ^ m * (Real.Gamma ((m : ℝ) + 1) * (1 / 2 * √Real.pi) /
      (1 * Real.Gamma ((m : ℝ) + 1 + 1 / 2))) * Real.Gamma ((m : ℝ) + 1 + 1 / 2) =
      (2 : ℝ)⁻¹ ^ (m + 1) * Real.Gamma ((m : ℝ) + 1) * √Real.pi := by
    rw [pow_succ]
    field_simp
  have hrhs : (2 : ℝ) ^ m * (Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) /
      Real.Gamma (2 * (m : ℝ) + 2)) * Real.Gamma ((m : ℝ) + 1 + 1 / 2) =
      (2 : ℝ)⁻¹ ^ (m + 1) * Real.Gamma ((m : ℝ) + 1) * √Real.pi := by
    calc (2 : ℝ) ^ m * (Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) /
          Real.Gamma (2 * (m : ℝ) + 2)) * Real.Gamma ((m : ℝ) + 1 + 1 / 2)
      _ = (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + 1) *
            (Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1 + 1 / 2)) /
            Real.Gamma (2 * (m : ℝ) + 2) := by ring
      _ = (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + 1) *
            (((2 : ℝ) ^ (2 * m + 1))⁻¹ * √Real.pi * Real.Gamma (2 * (m : ℝ) + 2)) /
            Real.Gamma (2 * (m : ℝ) + 2) := by rw [hdup]; ring
      _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m + 1))⁻¹ * Real.Gamma ((m : ℝ) + 1) * √Real.pi := by
            field_simp
      _ = (2 : ℝ)⁻¹ ^ (m + 1) * Real.Gamma ((m : ℝ) + 1) * √Real.pi := by
            rw [inv_pow, show 2 * m + 1 = m + (m + 1) by ring, pow_add]
            field_simp
  exact hlhs.trans hrhs.symm

/-- For an atomless Borel probability measure `P` on `ℝ`, the expectation of
`univariateSimplicialDepth P` is `1 / 3`. -/
theorem integral_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    ∫ x, univariateSimplicialDepth P x ∂P = 1 / 3 := by
  have h1 := integral_pow_univariateSimplicialDepth P 1
  simp only [pow_one, Nat.cast_one] at h1
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG4 : Real.Gamma (2 * (1 : ℝ) + 2) = 6 := by
    rw [show 2 * (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG2, hG4] at h1
  linarith

/-- For an atomless Borel probability measure `P` on `ℝ`, the variance of
`univariateSimplicialDepth P` is `1 / 45`. -/
theorem variance_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    variance (univariateSimplicialDepth P) P = 1 / 45 := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← variance_id_map (measurable_univariateSimplicialDepth P).aemeasurable,
    map_univariateSimplicialDepth_eq_affine_betaMeasure P,
    TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_betaMeasure one_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

end UnivariateSimplicialDepthLaw

/-! ### First-Order, Second-Order, and Higher-Order Stochastic Dominance -/

section UnivariateDepthStochasticDominance

/-- For any Borel probability measure `P` on `ℝ`, the cumulative distribution function of
univariate simplicial depth is pointwise bounded above by that of univariate halfspace depth. -/
theorem cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] (z : ℝ) :
    cdf (P.map (univariateSimplicialDepth P)) z ≤
      cdf (P.map (univariateHalfspaceDepth P)) z := by
  have hH : HasLaw (univariateHalfspaceDepth P) (P.map (univariateHalfspaceDepth P)) P :=
    ⟨(measurable_univariateHalfspaceDepth P).aemeasurable, rfl⟩
  have hS : HasLaw (univariateSimplicialDepth P) (P.map (univariateSimplicialDepth P)) P :=
    ⟨(measurable_univariateSimplicialDepth P).aemeasurable, rfl⟩
  exact hH.cdf_le_of_ae_le hS
    (ae_of_all P (univariateHalfspaceDepth_le_univariateSimplicialDepth P)) z

/-- For an atomless Borel probability measure `P` on `ℝ` and any interior threshold
`z ∈ (0, 1 / 2)`, the cumulative distribution function of univariate simplicial depth is strictly
smaller than that of univariate halfspace depth. -/
theorem cdf_map_univariateSimplicialDepth_lt_cdf_map_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    cdf (P.map (univariateSimplicialDepth P)) z <
      cdf (P.map (univariateHalfspaceDepth P)) z := by
  simp only [cdf_map_univariateSimplicialDepth P z, cdf_map_univariateHalfspaceDepth P z,
    ite_eq_right (not_le.mpr hz0), ite_eq_right (not_le.mpr hz1)]
  have hu0 : 0 < 1 - 2 * z := by linarith
  have hsq : (1 - 2 * z) ^ 2 < 1 - 2 * z := by nlinarith
  have hlt : 1 - 2 * z < Real.sqrt (1 - 2 * z) := by
    have hs := Real.sqrt_lt_sqrt (sq_nonneg (1 - 2 * z)) hsq
    rwa [Real.sqrt_sq hu0.le] at hs
  linarith

/-- For any Borel probability measure `P` on `ℝ`, `univariateSimplicialDepth P` first-order
stochastically dominates `univariateHalfspaceDepth P`. -/
theorem stochasticallyLe_univariateHalfspaceDepth_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    StochasticallyLe (P.map (univariateHalfspaceDepth P))
      (P.map (univariateSimplicialDepth P)) := by
  have hprobH : IsProbabilityMeasure (P.map (univariateHalfspaceDepth P)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_univariateHalfspaceDepth P).aemeasurable).mpr inferInstance
  have hprobS : IsProbabilityMeasure (P.map (univariateSimplicialDepth P)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_univariateSimplicialDepth P).aemeasurable).mpr inferInstance
  rw [stochasticallyLe_iff_cdf_le]
  exact cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth P

/-- For an atomless Borel probability measure `P` on `ℝ`, `univariateSimplicialDepth P` strictly
first-order stochastically dominates `univariateHalfspaceDepth P`. -/
theorem strictStochasticallyLt_univariateHalfspaceDepth_univariateSimplicialDepth
    (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] :
    StrictStochasticallyLt (P.map (univariateHalfspaceDepth P))
      (P.map (univariateSimplicialDepth P)) := by
  have hprobH : IsProbabilityMeasure (P.map (univariateHalfspaceDepth P)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_univariateHalfspaceDepth P).aemeasurable).mpr inferInstance
  have hprobS : IsProbabilityMeasure (P.map (univariateSimplicialDepth P)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_univariateSimplicialDepth P).aemeasurable).mpr inferInstance
  rw [strictStochasticallyLt_iff_stochasticallyLe_and_exists_cdf_lt]
  exact ⟨stochasticallyLe_univariateHalfspaceDepth_univariateSimplicialDepth P,
    1 / 4, cdf_map_univariateSimplicialDepth_lt_cdf_map_univariateHalfspaceDepth P
      (by norm_num) (by norm_num)⟩

/-- For any Borel probability measure `P` on `ℝ`, `univariateSimplicialDepth P` dominates
`univariateHalfspaceDepth P` in the increasing convex (second-order) stochastic order. -/
theorem isIncreasingConvexOrder_univariateHalfspaceDepth_univariateSimplicialDepth
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsIncreasingConvexOrder (P.map (univariateHalfspaceDepth P))
      (P.map (univariateSimplicialDepth P)) := by
  let μH := P.map (univariateHalfspaceDepth P)
  let μS := P.map (univariateSimplicialDepth P)
  have hprobH : IsProbabilityMeasure μH :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_univariateHalfspaceDepth P).aemeasurable).mpr inferInstance
  have hprobS : IsProbabilityMeasure μS :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_univariateSimplicialDepth P).aemeasurable).mpr inferInstance
  have hintH_P : Integrable (univariateHalfspaceDepth P) P :=
    Integrable.of_bound (measurable_univariateHalfspaceDepth P).aestronglyMeasurable (1 / 2)
      (ae_of_all P fun x => by
        rw [Real.norm_of_nonneg (univariateHalfspaceDepth_nonneg P x)]
        exact univariateHalfspaceDepth_le_half P x)
  have hintS_P : Integrable (univariateSimplicialDepth P) P :=
    Integrable.of_bound (measurable_univariateSimplicialDepth P).aestronglyMeasurable (1 / 2)
      (ae_of_all P fun x => by
        rw [Real.norm_of_nonneg (univariateSimplicialDepth_nonneg P x)]
        exact univariateSimplicialDepth_le_half P x)
  have hμH : Integrable id μH :=
    (integrable_map_measure aestronglyMeasurable_id
      (measurable_univariateHalfspaceDepth P).aemeasurable).mpr hintH_P
  have hμS : Integrable id μS :=
    (integrable_map_measure aestronglyMeasurable_id
      (measurable_univariateSimplicialDepth P).aemeasurable).mpr hintS_P
  refine ((tfae_isIncreasingConvexOrder_real hμH hμS).out 4 1).mp fun x => ?_
  refine setIntegral_mono_on
    (integrableOn_survivalFun_Ioi hμH x) (integrableOn_survivalFun_Ioi hμS x)
    measurableSet_Ioi fun t _ => ?_
  rw [survivalFun_def, survivalFun_def]
  exact sub_le_sub_left
    (cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth P t) 1

/-- Iterated lower cumulative distribution integral operator: `iteratedLowerCdf 0 F = F` and
`iteratedLowerCdf (k + 1) F t = ∫ z in (0 : ℝ)..t, iteratedLowerCdf k F z`. -/
noncomputable def iteratedLowerCdf : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, F => F
  | k + 1, F => fun t => ∫ z in (0 : ℝ)..t, iteratedLowerCdf k F z

/-- Unfolding equation for `PaperLib.ProbabilityTheory.iteratedLowerCdf`. -/
theorem iteratedLowerCdf_def (k : ℕ) (F : ℝ → ℝ) :
    iteratedLowerCdf k F = match k with
      | 0 => F
      | k + 1 => fun t => ∫ z in (0 : ℝ)..t, iteratedLowerCdf k F z := by
  cases k <;> rfl

/-- Base-case evaluation of `PaperLib.ProbabilityTheory.iteratedLowerCdf` at order `0`. -/
@[simp, grind =]
theorem iteratedLowerCdf_zero (F : ℝ → ℝ) :
    iteratedLowerCdf 0 F = F := by
  rfl

/-- Inductive-step evaluation of `PaperLib.ProbabilityTheory.iteratedLowerCdf` at order `k + 1`. -/
@[simp, grind =]
theorem iteratedLowerCdf_succ (k : ℕ) (F : ℝ → ℝ) (t : ℝ) :
    iteratedLowerCdf (k + 1) F t = ∫ z in (0 : ℝ)..t, iteratedLowerCdf k F z := by
  rfl

/-- Every iterated lower integral `iteratedLowerCdf k F` of a monotone function `F : ℝ → ℝ` is
interval integrable on `[0, b]` for `0 ≤ b`. -/
theorem intervalIntegrable_iteratedLowerCdf {F : ℝ → ℝ} (hF : Monotone F) (k : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (iteratedLowerCdf k F) volume 0 b := by
  induction k generalizing b with
  | zero =>
    rw [iteratedLowerCdf_zero]
    exact (hF.monotoneOn (Set.uIcc 0 b)).intervalIntegrable
  | succ k ih =>
    have hcont : ContinuousOn (iteratedLowerCdf (k + 1) F) (Set.Icc 0 b) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' (ih hb)
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := b))
      rwa [Set.uIcc_of_le hb] at hprim
    exact hcont.intervalIntegrable_of_Icc hb

/-- Higher-order iterated lower integral dominance for monotone functions: if `F₁` and `F₂` are
monotone on `ℝ` and `F₁ z ≤ F₂ z` for all `z ≥ 0`, then
`iteratedLowerCdf k F₁ t ≤ iteratedLowerCdf k F₂ t` for every `k : ℕ` and `t ≥ 0`. -/
theorem iteratedLowerCdf_mono_of_le {F₁ F₂ : ℝ → ℝ} (hF₁ : Monotone F₁) (hF₂ : Monotone F₂)
    (hle : ∀ z : ℝ, 0 ≤ z → F₁ z ≤ F₂ z) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedLowerCdf k F₁ t ≤ iteratedLowerCdf k F₂ t := by
  induction k generalizing t with
  | zero =>
    rw [iteratedLowerCdf_zero, iteratedLowerCdf_zero]
    exact hle t ht
  | succ k ih =>
    rw [iteratedLowerCdf_succ, iteratedLowerCdf_succ]
    refine intervalIntegral.integral_mono_on ht
      (intervalIntegrable_iteratedLowerCdf hF₁ k ht)
      (intervalIntegrable_iteratedLowerCdf hF₂ k ht)
      fun z hz => ih hz.1

/-- Higher-order stochastic dominance of univariate simplicial depth over univariate halfspace
depth: for any Borel probability measure `P` on `ℝ`, every order `k : ℕ`, and every `t ≥ 0`,
the `k`-th iterated lower CDF of `P.map (univariateSimplicialDepth P)` is bounded above by that of
`P.map (univariateHalfspaceDepth P)`. -/
theorem iteratedLowerCdf_map_univariateSimplicialDepth_le (P : Measure ℝ)
    [IsProbabilityMeasure P] (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedLowerCdf k (cdf (P.map (univariateSimplicialDepth P))) t ≤
      iteratedLowerCdf k (cdf (P.map (univariateHalfspaceDepth P))) t :=
  iteratedLowerCdf_mono_of_le
    (monotone_cdf (P.map (univariateSimplicialDepth P)))
    (monotone_cdf (P.map (univariateHalfspaceDepth P)))
    (fun z _ => cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth P z)
    k ht

private lemma continuous_cdf_map_univariateHalfspaceDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    Continuous (cdf (P.map (univariateHalfspaceDepth P))) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (1 / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hnoAtoms : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 (1 / 2)) :=
    ⟨fun x => by
      rw [TauCeti.Probability.uniformMeasure_apply,
        measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]⟩
  rw [map_univariateHalfspaceDepth_eq_uniformMeasure P]
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_map_univariateSimplicialDepth (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    Continuous (cdf (P.map (univariateSimplicialDepth P))) := by
  rw [show cdf (P.map (univariateSimplicialDepth P)) =
      fun z => cdf (ProbabilityTheory.betaMeasure 1 (1 / 2)) (2 * z) by
    ext z
    rw [cdf_map_univariateSimplicialDepth P z, cdf_betaMeasure_one_half (2 * z)]
    have h0 : (2 * z ≤ 0) ↔ (z ≤ 0) := ⟨fun h => by linarith, fun h => by linarith⟩
    have h1 : (1 ≤ 2 * z) ↔ (1 / 2 ≤ z) := ⟨fun h => by linarith, fun h => by linarith⟩
    simp only [h0, h1]]
  exact (TauCeti.Probability.continuous_cdf_betaMeasure one_pos
    (by norm_num : (0 : ℝ) < 1 / 2)).comp (continuous_const.mul continuous_id)

/-- Strict higher-order stochastic dominance of univariate simplicial depth over univariate
halfspace depth: for every positive order `k ≥ 1` and every `t > 0`, the `k`-th iterated lower
CDF of `P.map (univariateSimplicialDepth P)` is strictly smaller than that of
`P.map (univariateHalfspaceDepth P)`. -/
theorem iteratedLowerCdf_map_univariateSimplicialDepth_lt (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    iteratedLowerCdf k (cdf (P.map (univariateSimplicialDepth P))) t <
      iteratedLowerCdf k (cdf (P.map (univariateHalfspaceDepth P))) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing t with
  | zero =>
    rw [iteratedLowerCdf_succ, iteratedLowerCdf_succ, iteratedLowerCdf_zero, iteratedLowerCdf_zero]
    let z₀ : ℝ := min (t / 2) (1 / 4)
    have hz₀_pos : 0 < z₀ := lt_min (by linarith) (by norm_num)
    have hz₀_le_t : z₀ ≤ t := (min_le_left _ _).trans (by linarith)
    have hz₀_lt_half : z₀ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (continuous_cdf_map_univariateSimplicialDepth P).continuousOn
      (continuous_cdf_map_univariateHalfspaceDepth P).continuousOn
      (fun z _ => cdf_map_univariateSimplicialDepth_le_cdf_map_univariateHalfspaceDepth P z)
      ⟨z₀, ⟨hz₀_pos.le, hz₀_le_t⟩,
        cdf_map_univariateSimplicialDepth_lt_cdf_map_univariateHalfspaceDepth P
          hz₀_pos hz₀_lt_half⟩
  | succ m ih =>
    rw [iteratedLowerCdf_succ, iteratedLowerCdf_succ]
    have hcontS : ContinuousOn
        (iteratedLowerCdf (m + 1) (cdf (P.map (univariateSimplicialDepth P))))
        (Set.Icc 0 t) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_iteratedLowerCdf
          (monotone_cdf (P.map (univariateSimplicialDepth P))) m ht.le)
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := t))
      rwa [Set.uIcc_of_le ht.le] at hprim
    have hcontH : ContinuousOn
        (iteratedLowerCdf (m + 1) (cdf (P.map (univariateHalfspaceDepth P))))
        (Set.Icc 0 t) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_iteratedLowerCdf
          (monotone_cdf (P.map (univariateHalfspaceDepth P))) m ht.le)
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := t))
      rwa [Set.uIcc_of_le ht.le] at hprim
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      hcontS hcontH
      (fun z hz => iteratedLowerCdf_map_univariateSimplicialDepth_le P (m + 1) hz.1.le)
      ⟨t / 2, ⟨by linarith, by linarith⟩, ih (by linarith)⟩

end UnivariateDepthStochasticDominance

/-! ### Canonical Benchmarks and Atomless Sharpness Witnesses -/

section UnivariateBenchmarks

/-- Standard normal benchmark for univariate halfspace and simplicial depth laws, moments,
variances, and stochastic dominance. -/
theorem gaussianReal_univariateDepth_laws :
    (gaussianReal 0 1).map (univariateHalfspaceDepth (gaussianReal 0 1)) =
      TauCeti.Probability.uniformMeasure 0 (1 / 2) ∧
    (gaussianReal 0 1).map (fun x => 2 * univariateSimplicialDepth (gaussianReal 0 1) x) =
      ProbabilityTheory.betaMeasure 1 (1 / 2) ∧
    (∫ x, univariateHalfspaceDepth (gaussianReal 0 1) x ∂gaussianReal 0 1 = 1 / 4) ∧
    variance (univariateHalfspaceDepth (gaussianReal 0 1)) (gaussianReal 0 1) = 1 / 48 ∧
    (∫ x, univariateSimplicialDepth (gaussianReal 0 1) x ∂gaussianReal 0 1 = 1 / 3) ∧
    variance (univariateSimplicialDepth (gaussianReal 0 1)) (gaussianReal 0 1) = 1 / 45 ∧
    StrictStochasticallyLt
      ((gaussianReal 0 1).map (univariateHalfspaceDepth (gaussianReal 0 1)))
      ((gaussianReal 0 1).map (univariateSimplicialDepth (gaussianReal 0 1))) ∧
    IsIncreasingConvexOrder
      ((gaussianReal 0 1).map (univariateHalfspaceDepth (gaussianReal 0 1)))
      ((gaussianReal 0 1).map (univariateSimplicialDepth (gaussianReal 0 1))) := by
  have hnoAtoms : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  exact ⟨map_univariateHalfspaceDepth_eq_uniformMeasure (gaussianReal 0 1),
    map_two_mul_univariateSimplicialDepth_eq_betaMeasure (gaussianReal 0 1),
    integral_univariateHalfspaceDepth (gaussianReal 0 1),
    variance_univariateHalfspaceDepth (gaussianReal 0 1),
    integral_univariateSimplicialDepth (gaussianReal 0 1),
    variance_univariateSimplicialDepth (gaussianReal 0 1),
    strictStochasticallyLt_univariateHalfspaceDepth_univariateSimplicialDepth (gaussianReal 0 1),
    isIncreasingConvexOrder_univariateHalfspaceDepth_univariateSimplicialDepth (gaussianReal 0 1)⟩

/-- Sharpness of the atomless assumption: for the Dirac point mass `Measure.dirac 0`,
`univariateHalfspaceDepth (Measure.dirac 0)` vanishes identically and pushes forward to
`Measure.dirac 0` rather than `TauCeti.Probability.uniformMeasure 0 (1 / 2)`. -/
theorem map_univariateHalfspaceDepth_dirac_ne_uniformMeasure :
    (Measure.dirac (0 : ℝ)).map (univariateHalfspaceDepth (Measure.dirac (0 : ℝ))) ≠
      TauCeti.Probability.uniformMeasure 0 (1 / 2) := by
  have hdirac : ∀ x : ℝ, cdf (Measure.dirac (0 : ℝ)) x = if 0 ≤ x then 1 else 0 := fun x => by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hx : (0 : ℝ) ≤ x
    · simp [hx]
    · simp [hx]
  have hzero : univariateHalfspaceDepth (Measure.dirac (0 : ℝ)) = fun _ => 0 := by
    ext x
    rw [univariateHalfspaceDepth_apply, hdirac]
    split_ifs <;> norm_num
  rw [hzero, Measure.map_const, measure_univ, one_smul]
  intro heq
  have h0 : (Measure.dirac (0 : ℝ)) {0} =
      (TauCeti.Probability.uniformMeasure 0 (1 / 2)) {0} := by
    rw [heq]
  rw [Measure.dirac_apply_of_mem (mem_singleton 0),
    TauCeti.Probability.uniformMeasure_apply] at h0
  have hinter : ({0} : Set ℝ) ∩ Set.Ioc (0 : ℝ) (1 / 2) = ∅ := by
    ext x
    simp
  rw [hinter, measure_empty, mul_zero] at h0
  exact one_ne_zero h0

end UnivariateBenchmarks

end PaperLib.ProbabilityTheory
