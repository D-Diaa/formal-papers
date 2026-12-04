module

public import PaperLib.Probability.Distributions.InfiniteGammaSeries

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Kolmogorov–Gamma Distribution, Exponential Tilting, and Local Minorization

This module defines the Kolmogorov–Gamma family `KG(b, c)` (`b > 0`, `c ∈ ℝ`) on `ℝ` via
exponential tilting of the infinite weighted Gamma series `KG(b, 0)` with weights
`w k = 1 / (2 * π ^ 2 * (k + 1) ^ 2)`, together with its Markov kernel, density-ratio identity,
local minorization inequality, and data-augmentation integral identity. Throughout,
`dslope Real.sinh 0 x` expresses `Real.sinh x / x` continuously extended by `1` at `x = 0`.

## Main declarations

* `ProbabilityTheory.kolmogorovGammaWeights`,
  `ProbabilityTheory.kolmogorovGammaWeights_def`,
  `ProbabilityTheory.kolmogorovGammaWeights_apply`,
  `ProbabilityTheory.kolmogorovGammaWeights_pos`,
  `ProbabilityTheory.kolmogorovGammaWeights_nonneg`,
  `ProbabilityTheory.kolmogorovGammaWeights_zero_pos`,
  `ProbabilityTheory.summable_kolmogorovGammaWeights`: the Kolmogorov–Gamma series weights
  `1 / (2 * π ^ 2 * (k + 1) ^ 2)`.
* `ProbabilityTheory.kolmogorovGammaBaseMeasure`,
  `ProbabilityTheory.kolmogorovGammaBaseMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_kolmogorovGammaBaseMeasure`,
  `ProbabilityTheory.ae_pos_kolmogorovGammaBaseMeasure`,
  `ProbabilityTheory.kolmogorovGammaBaseMeasure_Iio_zero`,
  `ProbabilityTheory.kolmogorovGammaBaseMeasure_absolutelyContinuous_volume`,
  `ProbabilityTheory.integrable_exp_neg_mul_kolmogorovGammaBaseMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_kolmogorovGammaBaseMeasure`: the base distribution
  `KG(b, 0)` with Laplace transform `(dslope Real.sinh 0 √(t / 2)) ^ (-b)`.
* `ProbabilityTheory.kolmogorovGammaTilt`, `ProbabilityTheory.kolmogorovGammaTilt_def`,
  `ProbabilityTheory.kolmogorovGammaTilt_apply`, `ProbabilityTheory.kolmogorovGammaTilt_pos`,
  `ProbabilityTheory.kolmogorovGammaTilt_nonneg`, `ProbabilityTheory.kolmogorovGammaTilt_zero`,
  `ProbabilityTheory.kolmogorovGammaTilt_neg`, `ProbabilityTheory.kolmogorovGammaTilt_abs`,
  `ProbabilityTheory.measurable_uncurry_kolmogorovGammaTilt`,
  `ProbabilityTheory.measurable_kolmogorovGammaTilt`,
  `ProbabilityTheory.integrable_kolmogorovGammaTilt`,
  `ProbabilityTheory.integral_kolmogorovGammaTilt`,
  `ProbabilityTheory.lintegral_ofReal_kolmogorovGammaTilt`: the normalized exponential-tilt
  density `dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)`.
* `ProbabilityTheory.kolmogorovGammaMeasure`,
  `ProbabilityTheory.kolmogorovGammaMeasure_def`,
  `ProbabilityTheory.kolmogorovGammaMeasure_zero`,
  `ProbabilityTheory.kolmogorovGammaMeasure_neg`,
  `ProbabilityTheory.kolmogorovGammaMeasure_abs`,
  `ProbabilityTheory.kolmogorovGammaMeasure_Iio_zero`,
  `ProbabilityTheory.isProbabilityMeasure_kolmogorovGammaMeasure`,
  `ProbabilityTheory.ae_pos_kolmogorovGammaMeasure`,
  `ProbabilityTheory.kolmogorovGammaMeasure_absolutelyContinuous_base`,
  `ProbabilityTheory.kolmogorovGammaMeasure_absolutelyContinuous_volume`,
  `ProbabilityTheory.measurable_kolmogorovGammaMeasure`: the tilted Kolmogorov–Gamma law
  `KG(b, c)`, normalization, strict positivity, absolute continuity, and parameter measurability.
* `ProbabilityTheory.kolmogorovGammaKernel`,
  `ProbabilityTheory.kolmogorovGammaKernel_apply`,
  `ProbabilityTheory.isMarkovKernel_kolmogorovGammaKernel`: the Kolmogorov–Gamma Markov kernel
  `c ↦ KG(b, c)`.
* `ProbabilityTheory.kolmogorovGammaMeasure_eq_withDensity_kolmogorovGammaMeasure`,
  `ProbabilityTheory.kolmogorovGammaMeasure_apply_ge_of_abs_le`,
  `ProbabilityTheory.integrable_exp_neg_mul_kolmogorovGammaMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_kolmogorovGammaMeasure`,
  `ProbabilityTheory.integrable_exp_dataAug_kolmogorovGammaMeasure`,
  `ProbabilityTheory.kolmogorovGamma_dataAug_integral_eq`,
  `ProbabilityTheory.kolmogorovGammaMeasure_eq_iff`: density-ratio identity, local minorization
  bound, tilted Laplace transform, data-augmentation integral identity, and identifiability.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma dslope_sinh_zero_zero : dslope Real.sinh 0 0 = 1 := by
  simp [Real.deriv_sinh]

private lemma dslope_sinh_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    dslope Real.sinh 0 x = Real.sinh x / x := by
  rw [dslope_of_ne _ hx, slope_def_field, sub_zero, Real.sinh_zero, sub_zero]

private lemma dslope_sinh_zero_neg (x : ℝ) :
    dslope Real.sinh 0 (-x) = dslope Real.sinh 0 x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [dslope_sinh_zero_of_ne_zero hx, dslope_sinh_zero_of_ne_zero (neg_ne_zero.mpr hx)]

private lemma dslope_sinh_zero_abs (x : ℝ) :
    dslope Real.sinh 0 |x| = dslope Real.sinh 0 x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, dslope_sinh_zero_neg]

private lemma one_le_dslope_sinh_zero (x : ℝ) : 1 ≤ dslope Real.sinh 0 x := by
  rw [← dslope_sinh_zero_abs]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, dslope_sinh_zero_zero]
  · rw [dslope_sinh_zero_of_ne_zero hpos.ne', one_le_div hpos]
    exact Real.self_le_sinh_iff.mpr hpos.le

private lemma dslope_sinh_zero_pos (x : ℝ) : 0 < dslope Real.sinh 0 x :=
  zero_lt_one.trans_le (one_le_dslope_sinh_zero x)

private lemma continuous_dslope_sinh_zero : Continuous (dslope Real.sinh 0) :=
  continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr
      ⟨Real.continuous_sinh.continuousOn, Real.differentiable_sinh 0⟩)

private lemma measurable_dslope_sinh_zero : Measurable (dslope Real.sinh 0) :=
  continuous_dslope_sinh_zero.measurable

/-! ### Series weights and the base Kolmogorov–Gamma distribution `KG(b, 0)` -/

/-- Series weights `w_k = 1 / (2 * π ^ 2 * (k + 1) ^ 2)` defining the base Kolmogorov–Gamma
distribution `KG(b, 0)` as an infinite weighted Gamma series. -/
@[expose] public def kolmogorovGammaWeights (k : ℕ) : ℝ :=
  1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `kolmogorovGammaWeights`. -/
public theorem kolmogorovGammaWeights_def :
    kolmogorovGammaWeights = fun k : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := rfl

/-- Evaluation lemma for `kolmogorovGammaWeights`. -/
public theorem kolmogorovGammaWeights_apply (k : ℕ) :
    kolmogorovGammaWeights k = 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := rfl

/-- Every weight `kolmogorovGammaWeights k` is strictly positive. -/
public theorem kolmogorovGammaWeights_pos (k : ℕ) : 0 < kolmogorovGammaWeights k := by
  rw [kolmogorovGammaWeights_apply]
  positivity

/-- Every weight `kolmogorovGammaWeights k` is nonnegative. -/
public theorem kolmogorovGammaWeights_nonneg (k : ℕ) : 0 ≤ kolmogorovGammaWeights k :=
  (kolmogorovGammaWeights_pos k).le

/-- Non-degeneracy of the leading weight `kolmogorovGammaWeights 0`. -/
public theorem kolmogorovGammaWeights_zero_pos : 0 < kolmogorovGammaWeights 0 :=
  kolmogorovGammaWeights_pos 0

/-- The Kolmogorov–Gamma weight sequence `kolmogorovGammaWeights` is summable. -/
public theorem summable_kolmogorovGammaWeights : Summable kolmogorovGammaWeights := by
  have hs : Summable (fun k : ℕ ↦ (1 / (2 * Real.pi ^ 2)) / ((k : ℝ) + 1) ^ 2) := by
    refine (summable_pow_div_add (1 / (2 * Real.pi ^ 2)) 2 1 Nat.one_lt_two).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    push_cast
    rfl
  refine hs.congr fun k ↦ ?_
  rw [kolmogorovGammaWeights_apply]
  field_simp [Real.pi_ne_zero]

/-- The base Kolmogorov–Gamma distribution `KG(b, 0)` on `ℝ`, realized as the infinite weighted
Gamma series with weights `kolmogorovGammaWeights`. -/
def kolmogorovGammaBaseMeasure (b : ℝ) : Measure ℝ :=
  infiniteGammaSeriesMeasure b kolmogorovGammaWeights

/-- Definitional unfolding of `kolmogorovGammaBaseMeasure`. -/
theorem kolmogorovGammaBaseMeasure_def (b : ℝ) :
    kolmogorovGammaBaseMeasure b = infiniteGammaSeriesMeasure b kolmogorovGammaWeights := rfl

/-- For `0 < b`, `kolmogorovGammaBaseMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_kolmogorovGammaBaseMeasure {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (kolmogorovGammaBaseMeasure b) := by
  rw [kolmogorovGammaBaseMeasure_def]
  exact isProbabilityMeasure_infiniteGammaSeriesMeasure hb kolmogorovGammaWeights

/-- For `0 < b`, `kolmogorovGammaBaseMeasure b` is almost surely strictly positive. -/
theorem ae_pos_kolmogorovGammaBaseMeasure {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂kolmogorovGammaBaseMeasure b, 0 < ω := by
  rw [kolmogorovGammaBaseMeasure_def]
  exact ae_pos_infiniteGammaSeriesMeasure hb kolmogorovGammaWeights_nonneg
    summable_kolmogorovGammaWeights ⟨0, kolmogorovGammaWeights_zero_pos⟩

/-- `kolmogorovGammaBaseMeasure b` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem kolmogorovGammaBaseMeasure_Iio_zero (b : ℝ) :
    kolmogorovGammaBaseMeasure b (Set.Iio 0) = 0 := by
  rw [kolmogorovGammaBaseMeasure_def]
  exact infiniteGammaSeriesMeasure_Iio_zero b kolmogorovGammaWeights

/-- For `0 < b`, `kolmogorovGammaBaseMeasure b` is absolutely continuous with respect to Lebesgue
measure `volume`. -/
theorem kolmogorovGammaBaseMeasure_absolutelyContinuous_volume {b : ℝ} (hb : 0 < b) :
    kolmogorovGammaBaseMeasure b ≪ volume := by
  rw [kolmogorovGammaBaseMeasure_def]
  exact infiniteGammaSeriesMeasure_absolutelyContinuous_volume hb kolmogorovGammaWeights_nonneg
    summable_kolmogorovGammaWeights kolmogorovGammaWeights_zero_pos

/-- For `0 < b` and `0 ≤ t`, the exponential damping `ω ↦ Real.exp (-(t * ω))` is integrable
against `kolmogorovGammaBaseMeasure b`. -/
theorem integrable_exp_neg_mul_kolmogorovGammaBaseMeasure {b : ℝ} (hb : 0 < b) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-(t * ω))) (kolmogorovGammaBaseMeasure b) := by
  have hprob : IsProbabilityMeasure (kolmogorovGammaBaseMeasure b) :=
    isProbabilityMeasure_kolmogorovGammaBaseMeasure hb
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_pos_kolmogorovGammaBaseMeasure hb] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ht hω.le

/-- **Laplace transform of `KG(b, 0)`**: for `0 < b` and `0 ≤ t`,
`∫ ω, Real.exp (-(t * ω)) ∂kolmogorovGammaBaseMeasure b = (dslope Real.sinh 0 √(t / 2)) ^ (-b)`.
-/
theorem integral_exp_neg_mul_kolmogorovGammaBaseMeasure {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-(t * ω)) ∂kolmogorovGammaBaseMeasure b =
      (dslope Real.sinh 0 √(t / 2)) ^ (-b) := by
  rw [kolmogorovGammaBaseMeasure_def, kolmogorovGammaWeights_def]
  exact integral_exp_neg_mul_levyAreaWeights hb ht

/-! ### Exponential tilt density and the tilted Kolmogorov–Gamma law `KG(b, c)` -/

/-- Normalized exponential-tilt Radon–Nikodym density of `KG(b, c)` with respect to `KG(b, 0)`. -/
def kolmogorovGammaTilt (b c ω : ℝ) : ℝ :=
  dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)

/-- Definitional unfolding of `kolmogorovGammaTilt`. -/
theorem kolmogorovGammaTilt_def (b : ℝ) :
    kolmogorovGammaTilt b = fun c ω ↦
      dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω) := rfl

/-- Evaluation lemma for `kolmogorovGammaTilt`. -/
theorem kolmogorovGammaTilt_apply (b c ω : ℝ) :
    kolmogorovGammaTilt b c ω = dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω) := rfl

/-- `kolmogorovGammaTilt b c ω` is strictly positive everywhere. -/
theorem kolmogorovGammaTilt_pos (b c ω : ℝ) : 0 < kolmogorovGammaTilt b c ω := by
  rw [kolmogorovGammaTilt_apply]
  exact mul_pos (Real.rpow_pos_of_pos (dslope_sinh_zero_pos _) b) (Real.exp_pos _)

/-- `kolmogorovGammaTilt b c ω` is nonnegative everywhere. -/
theorem kolmogorovGammaTilt_nonneg (b c ω : ℝ) : 0 ≤ kolmogorovGammaTilt b c ω :=
  (kolmogorovGammaTilt_pos b c ω).le

/-- At `c = 0`, the exponential tilt density is identically `1`. -/
@[simp, grind =]
theorem kolmogorovGammaTilt_zero (b ω : ℝ) : kolmogorovGammaTilt b 0 ω = 1 := by
  simp [kolmogorovGammaTilt_apply]

/-- Evenness of `kolmogorovGammaTilt b` in the tilt parameter `c`. -/
@[simp, grind =]
theorem kolmogorovGammaTilt_neg (b c ω : ℝ) :
    kolmogorovGammaTilt b (-c) ω = kolmogorovGammaTilt b c ω := by
  simp [kolmogorovGammaTilt_apply, neg_div, dslope_sinh_zero_neg]

/-- Reduction of `kolmogorovGammaTilt b` to `|c|`. -/
@[simp, grind =]
theorem kolmogorovGammaTilt_abs (b c ω : ℝ) :
    kolmogorovGammaTilt b |c| ω = kolmogorovGammaTilt b c ω := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
  · rw [abs_of_nonpos hc, kolmogorovGammaTilt_neg]

/-- Joint measurability of `(c, ω) ↦ kolmogorovGammaTilt b c ω`. -/
@[fun_prop]
theorem measurable_uncurry_kolmogorovGammaTilt (b : ℝ) :
    Measurable (Function.uncurry (kolmogorovGammaTilt b)) := by
  simp_rw [Function.uncurry_def, kolmogorovGammaTilt_apply]
  exact ((measurable_dslope_sinh_zero.comp (measurable_fst.div_const 2)).pow_const b).mul
    ((((measurable_fst.pow_const 2).div_const 2).neg.mul measurable_snd).exp)

/-- Measurability of `ω ↦ kolmogorovGammaTilt b c ω`. -/
@[fun_prop]
theorem measurable_kolmogorovGammaTilt (b c : ℝ) : Measurable (kolmogorovGammaTilt b c) :=
  (measurable_uncurry_kolmogorovGammaTilt b).comp measurable_prodMk_left

/-- For `0 < b`, `kolmogorovGammaTilt b c` is integrable against `kolmogorovGammaBaseMeasure b`. -/
theorem integrable_kolmogorovGammaTilt {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (kolmogorovGammaTilt b c) (kolmogorovGammaBaseMeasure b) := by
  rw [kolmogorovGammaTilt_def]
  simp_rw [neg_mul]
  exact (integrable_exp_neg_mul_kolmogorovGammaBaseMeasure hb (by positivity)).const_mul _

/-- For `0 < b`, the tilt density `kolmogorovGammaTilt b c` integrates to `1` under
`kolmogorovGammaBaseMeasure b`. -/
theorem integral_kolmogorovGammaTilt {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ ω, kolmogorovGammaTilt b c ω ∂kolmogorovGammaBaseMeasure b = 1 := by
  simp_rw [kolmogorovGammaTilt_apply, neg_mul]
  rw [integral_const_mul, integral_exp_neg_mul_kolmogorovGammaBaseMeasure hb (by positivity)]
  have hsqrt : √((c ^ 2 / 2) / 2) = |c / 2| := by
    rw [show (c ^ 2 / 2) / 2 = (c / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rw [hsqrt, dslope_sinh_zero_abs, ← Real.rpow_add (dslope_sinh_zero_pos (c / 2)),
    add_neg_cancel, Real.rpow_zero]

/-- For `0 < b`, the `ℝ≥0∞`-valued tilt density integrates to `1` under
`kolmogorovGammaBaseMeasure b`. -/
theorem lintegral_ofReal_kolmogorovGammaTilt {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (kolmogorovGammaTilt b c ω) ∂kolmogorovGammaBaseMeasure b = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kolmogorovGammaTilt hb c)
    (ae_of_all _ (kolmogorovGammaTilt_nonneg b c)), integral_kolmogorovGammaTilt hb c,
    ENNReal.ofReal_one]

/-- The Kolmogorov–Gamma distribution `KG(b, c)` on `ℝ`, obtained by exponentially tilting
`kolmogorovGammaBaseMeasure b` by `kolmogorovGammaTilt b c`. -/
def kolmogorovGammaMeasure (b c : ℝ) : Measure ℝ :=
  (kolmogorovGammaBaseMeasure b).withDensity fun ω ↦ ENNReal.ofReal (kolmogorovGammaTilt b c ω)

/-- Definitional unfolding of `kolmogorovGammaMeasure`. -/
theorem kolmogorovGammaMeasure_def (b c : ℝ) :
    kolmogorovGammaMeasure b c =
      (kolmogorovGammaBaseMeasure b).withDensity fun ω ↦
        ENNReal.ofReal (kolmogorovGammaTilt b c ω) := rfl

/-- At `c = 0`, `kolmogorovGammaMeasure b 0` reduces to the base law `KG(b, 0)`. -/
@[simp, grind =]
theorem kolmogorovGammaMeasure_zero (b : ℝ) :
    kolmogorovGammaMeasure b 0 = kolmogorovGammaBaseMeasure b := by
  simp [kolmogorovGammaMeasure_def]

/-- Evenness of `kolmogorovGammaMeasure b` in the tilt parameter `c`. -/
@[simp, grind =]
theorem kolmogorovGammaMeasure_neg (b c : ℝ) :
    kolmogorovGammaMeasure b (-c) = kolmogorovGammaMeasure b c := by
  simp [kolmogorovGammaMeasure_def]

/-- Reduction of `kolmogorovGammaMeasure b` to `|c|`. -/
@[simp, grind =]
theorem kolmogorovGammaMeasure_abs (b c : ℝ) :
    kolmogorovGammaMeasure b |c| = kolmogorovGammaMeasure b c := by
  simp [kolmogorovGammaMeasure_def]

/-- `kolmogorovGammaMeasure b c` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem kolmogorovGammaMeasure_Iio_zero (b c : ℝ) :
    kolmogorovGammaMeasure b c (Set.Iio 0) = 0 :=
  withDensity_absolutelyContinuous _ _ (kolmogorovGammaBaseMeasure_Iio_zero b)

/-- For `0 < b`, `kolmogorovGammaMeasure b c` is a probability measure for every `c : ℝ`. -/
theorem isProbabilityMeasure_kolmogorovGammaMeasure {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IsProbabilityMeasure (kolmogorovGammaMeasure b c) where
  measure_univ := by
    rw [kolmogorovGammaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_ofReal_kolmogorovGammaTilt hb c

/-- `kolmogorovGammaMeasure b c` is absolutely continuous with respect to
`kolmogorovGammaBaseMeasure b`. -/
theorem kolmogorovGammaMeasure_absolutelyContinuous_base (b c : ℝ) :
    kolmogorovGammaMeasure b c ≪ kolmogorovGammaBaseMeasure b := by
  rw [kolmogorovGammaMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- For `0 < b`, `kolmogorovGammaMeasure b c` is almost surely strictly positive. -/
theorem ae_pos_kolmogorovGammaMeasure {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᵐ ω ∂kolmogorovGammaMeasure b c, 0 < ω :=
  (kolmogorovGammaMeasure_absolutelyContinuous_base b c).ae_le
    (ae_pos_kolmogorovGammaBaseMeasure hb)

/-- For `0 < b`, `kolmogorovGammaMeasure b c` is absolutely continuous with respect to Lebesgue
measure `volume`. -/
theorem kolmogorovGammaMeasure_absolutelyContinuous_volume {b : ℝ} (hb : 0 < b) (c : ℝ) :
    kolmogorovGammaMeasure b c ≪ volume :=
  (kolmogorovGammaMeasure_absolutelyContinuous_base b c).trans
    (kolmogorovGammaBaseMeasure_absolutelyContinuous_volume hb)

/-! ### Parameter measurability and the Kolmogorov–Gamma Markov kernel -/

private lemma isFiniteMeasure_kolmogorovGammaBaseMeasure (b : ℝ) :
    IsFiniteMeasure (kolmogorovGammaBaseMeasure b) := by
  rw [kolmogorovGammaBaseMeasure_def, infiniteGammaSeriesMeasure_def, gammaSeqProductMeasure_def]
  by_cases h : ∀ _ : ℕ, IsProbabilityMeasure (gammaMeasure b 1)
  · have hpi : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gammaMeasure b 1) :=
      inferInstance
    have hmap : IsProbabilityMeasure
        ((Measure.infinitePi fun _ : ℕ ↦ gammaMeasure b 1).map
          (gammaSeriesSum kolmogorovGammaWeights)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_gammaSeriesSum _).aemeasurable).mpr hpi
    infer_instance
  · have hzero : Measure.infinitePi (fun _ : ℕ ↦ gammaMeasure b 1) = 0 := by
      rw [Measure.infinitePi, dite_eq_right h]
    rw [hzero, Measure.map_zero]
    infer_instance

/-- For any measurable set `A : Set ℝ`, the map `c ↦ kolmogorovGammaMeasure b c A` is measurable.
-/
theorem measurable_kolmogorovGammaMeasure (b : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun c ↦ kolmogorovGammaMeasure b c A := by
  have : IsFiniteMeasure (kolmogorovGammaBaseMeasure b) :=
    isFiniteMeasure_kolmogorovGammaBaseMeasure b
  have h_eq : (fun c ↦ kolmogorovGammaMeasure b c A) =
      fun c ↦ ∫⁻ ω in A, ENNReal.ofReal (kolmogorovGammaTilt b c ω)
        ∂Kernel.const ℝ (kolmogorovGammaBaseMeasure b) c := by
    ext c
    rw [kolmogorovGammaMeasure_def, withDensity_apply _ hA, Kernel.const_apply]
  rw [h_eq]
  exact Measurable.setLIntegral_kernel_prod_right
    ((measurable_uncurry_kolmogorovGammaTilt b).ennreal_ofReal) hA

/-- The Kolmogorov–Gamma transition kernel `c ↦ KG(b, c)` from `ℝ` to `ℝ`. -/
def kolmogorovGammaKernel (b : ℝ) : Kernel ℝ ℝ where
  toFun := kolmogorovGammaMeasure b
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hA ↦
    measurable_kolmogorovGammaMeasure b hA

/-- Evaluation lemma for `kolmogorovGammaKernel`. -/
@[simp, grind =]
theorem kolmogorovGammaKernel_apply (b c : ℝ) :
    kolmogorovGammaKernel b c = kolmogorovGammaMeasure b c := rfl

/-- For `0 < b`, `kolmogorovGammaKernel b` is a Markov kernel. -/
theorem isMarkovKernel_kolmogorovGammaKernel {b : ℝ} (hb : 0 < b) :
    IsMarkovKernel (kolmogorovGammaKernel b) :=
  ⟨fun c ↦ isProbabilityMeasure_kolmogorovGammaMeasure hb c⟩

/-! ### Density ratios, local minorization, and data-augmentation integrals -/

/-- **Density-ratio identity between Kolmogorov–Gamma laws**: for any `b t c : ℝ`,
`KG(b, t)` has explicit Radon–Nikodym density
`ω ↦ (dslope Real.sinh 0 (t / 2) / dslope Real.sinh 0 (c / 2)) ^ b *`
`exp (((c ^ 2 - t ^ 2) / 2) * ω)` with respect to `KG(b, c)`. -/
theorem kolmogorovGammaMeasure_eq_withDensity_kolmogorovGammaMeasure (b t c : ℝ) :
    kolmogorovGammaMeasure b t =
      (kolmogorovGammaMeasure b c).withDensity fun ω ↦
        ENNReal.ofReal ((dslope Real.sinh 0 (t / 2) / dslope Real.sinh 0 (c / 2)) ^ b *
          Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by
  rw [kolmogorovGammaMeasure_def, kolmogorovGammaMeasure_def, ← withDensity_mul]
  · refine (congrArg (kolmogorovGammaBaseMeasure b).withDensity (funext fun ω ↦ ?_)).symm
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (kolmogorovGammaTilt_nonneg b c ω)]
    congr 1
    rw [kolmogorovGammaTilt_apply, kolmogorovGammaTilt_apply,
      Real.div_rpow (dslope_sinh_zero_pos (t / 2)).le (dslope_sinh_zero_pos (c / 2)).le b]
    have hpow_ne : dslope Real.sinh 0 (c / 2) ^ b ≠ 0 :=
      (Real.rpow_pos_of_pos (dslope_sinh_zero_pos (c / 2)) b).ne'
    calc (dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)) *
          (dslope Real.sinh 0 (t / 2) ^ b / dslope Real.sinh 0 (c / 2) ^ b *
            Real.exp (((c ^ 2 - t ^ 2) / 2) * ω))
        = (dslope Real.sinh 0 (c / 2) ^ b *
              (dslope Real.sinh 0 (t / 2) ^ b / dslope Real.sinh 0 (c / 2) ^ b)) *
            (Real.exp (-(c ^ 2 / 2) * ω) * Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by ring
      _ = dslope Real.sinh 0 (t / 2) ^ b *
            Real.exp (-(c ^ 2 / 2) * ω + ((c ^ 2 - t ^ 2) / 2) * ω) := by
          rw [mul_div_cancel₀ _ hpow_ne, Real.exp_add]
      _ = dslope Real.sinh 0 (t / 2) ^ b * Real.exp (-(t ^ 2 / 2) * ω) := by
          congr 2
          ring
  · exact (measurable_kolmogorovGammaTilt b c).ennreal_ofReal
  · fun_prop

/-- **Local minorization inequality for Kolmogorov–Gamma laws**: for `0 < b`, `|t| ≤ c`, and any
measurable set `A : Set ℝ`,
`ENNReal.ofReal ((dslope Real.sinh 0 (c / 2)) ^ (-b)) * kolmogorovGammaMeasure b c A ≤
  kolmogorovGammaMeasure b t A`. -/
theorem kolmogorovGammaMeasure_apply_ge_of_abs_le {b t c : ℝ} (hb : 0 < b) (htc : |t| ≤ c)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal ((dslope Real.sinh 0 (c / 2)) ^ (-b)) * kolmogorovGammaMeasure b c A ≤
      kolmogorovGammaMeasure b t A := by
  rw [kolmogorovGammaMeasure_eq_withDensity_kolmogorovGammaMeasure b t c,
    withDensity_apply _ hA, ← setLIntegral_const (μ := kolmogorovGammaMeasure b c) A]
  refine setLIntegral_mono_ae' hA ?_
  filter_upwards [ae_pos_kolmogorovGammaMeasure hb c] with ω hω _
  refine ENNReal.ofReal_le_ofReal ?_
  have hs_t : 1 ≤ dslope Real.sinh 0 (t / 2) ^ b :=
    Real.one_le_rpow (one_le_dslope_sinh_zero (t / 2)) hb.le
  have hsq : t ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) htc 2
  have hexp : 1 ≤ Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (sub_nonneg.mpr hsq) two_pos.le) hω.le)
  have hdiv : (dslope Real.sinh 0 (t / 2) / dslope Real.sinh 0 (c / 2)) ^ b =
      dslope Real.sinh 0 (t / 2) ^ b * (dslope Real.sinh 0 (c / 2)) ^ (-b) := by
    rw [Real.div_rpow (dslope_sinh_zero_pos _).le (dslope_sinh_zero_pos _).le, div_eq_mul_inv,
      Real.rpow_neg (dslope_sinh_zero_pos _).le]
  rw [hdiv]
  have hc_nn : 0 ≤ dslope Real.sinh 0 (c / 2) ^ (-b) :=
    (Real.rpow_pos_of_pos (dslope_sinh_zero_pos _) _).le
  have ht_nn : 0 ≤ dslope Real.sinh 0 (t / 2) ^ b :=
    (Real.rpow_pos_of_pos (dslope_sinh_zero_pos _) _).le
  calc (dslope Real.sinh 0 (c / 2)) ^ (-b)
      = 1 * (dslope Real.sinh 0 (c / 2)) ^ (-b) * 1 := by ring
    _ ≤ dslope Real.sinh 0 (t / 2) ^ b * (dslope Real.sinh 0 (c / 2)) ^ (-b) *
          Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) := by
        gcongr

/-- For `0 < b` and `-(c ^ 2 / 2) ≤ t`, `ω ↦ Real.exp (-(t * ω))` is integrable against
`kolmogorovGammaMeasure b c`. -/
theorem integrable_exp_neg_mul_kolmogorovGammaMeasure {b : ℝ} (hb : 0 < b) {c t : ℝ}
    (ht : -(c ^ 2 / 2) ≤ t) :
    Integrable (fun ω ↦ Real.exp (-(t * ω))) (kolmogorovGammaMeasure b c) := by
  have ht' : 0 ≤ t + c ^ 2 / 2 := by linarith
  have hbase : Integrable (fun ω ↦ kolmogorovGammaTilt b c ω * Real.exp (-(t * ω)))
      (kolmogorovGammaBaseMeasure b) := by
    have hmul : (fun ω ↦ kolmogorovGammaTilt b c ω * Real.exp (-(t * ω))) =
        fun ω ↦ dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-((t + c ^ 2 / 2) * ω)) := by
      ext ω
      rw [kolmogorovGammaTilt_apply, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hmul]
    exact (integrable_exp_neg_mul_kolmogorovGammaBaseMeasure hb ht').const_mul _
  rw [kolmogorovGammaMeasure_def,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_kolmogorovGammaTilt b c).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hbase.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (kolmogorovGammaTilt_nonneg b c ω), smul_eq_mul]

/-- **Laplace transform of `KG(b, c)`**: for `0 < b` and `-(c ^ 2 / 2) ≤ t`,
`∫ ω, Real.exp (-(t * ω)) ∂kolmogorovGammaMeasure b c =
  (dslope Real.sinh 0 (c / 2) / dslope Real.sinh 0 √((t + c ^ 2 / 2) / 2)) ^ b`. -/
theorem integral_exp_neg_mul_kolmogorovGammaMeasure {b : ℝ} (hb : 0 < b) {c t : ℝ}
    (ht : -(c ^ 2 / 2) ≤ t) :
    ∫ ω, Real.exp (-(t * ω)) ∂kolmogorovGammaMeasure b c =
      (dslope Real.sinh 0 (c / 2) / dslope Real.sinh 0 √((t + c ^ 2 / 2) / 2)) ^ b := by
  have ht' : 0 ≤ t + c ^ 2 / 2 := by linarith
  rw [kolmogorovGammaMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_kolmogorovGammaTilt b c).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun : (fun ω ↦ (ENNReal.ofReal (kolmogorovGammaTilt b c ω)).toReal •
        Real.exp (-(t * ω))) =
      fun ω ↦ dslope Real.sinh 0 (c / 2) ^ b * Real.exp (-((t + c ^ 2 / 2) * ω)) := by
    ext ω
    rw [ENNReal.toReal_ofReal (kolmogorovGammaTilt_nonneg b c ω), smul_eq_mul,
      kolmogorovGammaTilt_apply, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_exp_neg_mul_kolmogorovGammaBaseMeasure hb ht',
    Real.div_rpow (dslope_sinh_zero_pos _).le (dslope_sinh_zero_pos _).le,
    Real.rpow_neg (dslope_sinh_zero_pos _).le, ← div_eq_mul_inv]

/-- For `0 < b` and `z ψ : ℝ`, the data-augmentation exponential integrand
`ω ↦ Real.exp (z * ψ - (ψ ^ 2 / 2) * ω)` is integrable against `kolmogorovGammaMeasure b 0`. -/
theorem integrable_exp_dataAug_kolmogorovGammaMeasure {b : ℝ} (hb : 0 < b) (z ψ : ℝ) :
    Integrable (fun ω ↦ Real.exp (z * ψ - (ψ ^ 2 / 2) * ω)) (kolmogorovGammaMeasure b 0) := by
  rw [kolmogorovGammaMeasure_zero]
  have hfun : (fun ω ↦ Real.exp (z * ψ - (ψ ^ 2 / 2) * ω)) =
      fun ω ↦ Real.exp (z * ψ) * Real.exp (-((ψ ^ 2 / 2) * ω)) := by
    ext ω
    rw [sub_eq_add_neg, Real.exp_add]
  rw [hfun]
  exact (integrable_exp_neg_mul_kolmogorovGammaBaseMeasure hb (by positivity)).const_mul _

/-- **Kolmogorov–Gamma data-augmentation identity**: for `0 < b` and `z ψ : ℝ`,
`(dslope Real.sinh 0 (ψ / 2)) ^ (-b) * Real.exp (z * ψ) =
  ∫ ω, Real.exp (z * ψ - (ψ ^ 2 / 2) * ω) ∂kolmogorovGammaMeasure b 0`. -/
theorem kolmogorovGamma_dataAug_integral_eq {b : ℝ} (hb : 0 < b) (z ψ : ℝ) :
    (dslope Real.sinh 0 (ψ / 2)) ^ (-b) * Real.exp (z * ψ) =
      ∫ ω, Real.exp (z * ψ - (ψ ^ 2 / 2) * ω) ∂kolmogorovGammaMeasure b 0 := by
  rw [kolmogorovGammaMeasure_zero]
  have hfun : (fun ω ↦ Real.exp (z * ψ - (ψ ^ 2 / 2) * ω)) =
      fun ω ↦ Real.exp (z * ψ) * Real.exp (-((ψ ^ 2 / 2) * ω)) := by
    ext ω
    rw [sub_eq_add_neg, Real.exp_add]
  rw [hfun, integral_const_mul, integral_exp_neg_mul_kolmogorovGammaBaseMeasure hb (by positivity)]
  have hsqrt : √((ψ ^ 2 / 2) / 2) = |ψ / 2| := by
    rw [show (ψ ^ 2 / 2) / 2 = (ψ / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rw [hsqrt, dslope_sinh_zero_abs, mul_comm]

/-- For `0 < b`, two Kolmogorov–Gamma laws `KG(b, t)` and `KG(b, c)` coincide if and only if
`|t| = |c|`. -/
theorem kolmogorovGammaMeasure_eq_iff {b : ℝ} (hb : 0 < b) (t c : ℝ) :
    kolmogorovGammaMeasure b t = kolmogorovGammaMeasure b c ↔ |t| = |c| := by
  constructor
  · intro heq
    have hprob : IsProbabilityMeasure (kolmogorovGammaMeasure b c) :=
      isProbabilityMeasure_kolmogorovGammaMeasure hb c
    have hd : (kolmogorovGammaMeasure b c).withDensity 1 =
        (kolmogorovGammaMeasure b c).withDensity fun ω ↦
          ENNReal.ofReal ((dslope Real.sinh 0 (t / 2) / dslope Real.sinh 0 (c / 2)) ^ b *
            Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by
      rw [withDensity_one]
      nth_rw 1 [← heq]
      exact kolmogorovGammaMeasure_eq_withDensity_kolmogorovGammaMeasure b t c
    have hae : (1 : ℝ → ℝ≥0∞) =ᵐ[kolmogorovGammaMeasure b c]
        fun ω ↦ ENNReal.ofReal
          ((dslope Real.sinh 0 (t / 2) / dslope Real.sinh 0 (c / 2)) ^ b *
            Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) :=
      (withDensity_eq_iff_of_sigmaFinite measurable_const.aemeasurable
        (by fun_prop)).mp hd
    by_contra hne
    have hsq_ne : (c ^ 2 - t ^ 2) / 2 ≠ 0 := by
      intro h0
      have hsq : t ^ 2 = c ^ 2 := by linarith
      exact hne (by rw [← sq_eq_sq_iff_abs_eq_abs]; exact hsq)
    let K : ℝ := (dslope Real.sinh 0 (t / 2) / dslope Real.sinh 0 (c / 2)) ^ b
    have hK_pos : 0 < K := Real.rpow_pos_of_pos
      (div_pos (dslope_sinh_zero_pos _) (dslope_sinh_zero_pos _)) b
    let ω₀ : ℝ := Real.log K⁻¹ / ((c ^ 2 - t ^ 2) / 2)
    have hae_eq : ∀ᵐ ω ∂kolmogorovGammaMeasure b c, ω = ω₀ := by
      filter_upwards [hae] with ω hω
      have h1 : (1 : ℝ) = K * Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) := by
        have hpos : 0 ≤ K * Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) :=
          mul_nonneg hK_pos.le (Real.exp_pos _).le
        have hof := hω
        rw [Pi.one_apply, ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff zero_le_one hpos]
          at hof
        exact hof
      have hexp : Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) = K⁻¹ := by
        apply mul_left_cancel₀ hK_pos.ne'
        rw [← h1, mul_inv_cancel₀ hK_pos.ne']
      have harg : ((c ^ 2 - t ^ 2) / 2) * ω = Real.log K⁻¹ := by
        rw [← hexp, Real.log_exp]
      rw [eq_div_iff hsq_ne, mul_comm, harg]
    have hcompl : kolmogorovGammaMeasure b c {ω₀}ᶜ = 0 := ae_iff.mp hae_eq
    have hsing : kolmogorovGammaMeasure b c {ω₀} = 0 :=
      kolmogorovGammaMeasure_absolutelyContinuous_volume hb c (Real.volume_singleton (a := ω₀))
    have huniv : kolmogorovGammaMeasure b c Set.univ = 0 := by
      rw [← Set.union_compl_self ({ω₀} : Set ℝ),
        measure_union disjoint_compl_right (measurableSet_singleton ω₀).compl, hsing, hcompl,
        zero_add]
    have h1 : kolmogorovGammaMeasure b c Set.univ = 1 := measure_univ
    rw [huniv] at h1
    exact zero_ne_one h1
  · intro habs
    rw [← kolmogorovGammaMeasure_abs b t, habs, kolmogorovGammaMeasure_abs b c]

/-! ### Concrete non-vacuity and minorization witnesses -/

/-- Concrete probability witness: `kolmogorovGammaMeasure 2 2` is a probability measure. -/
theorem isProbabilityMeasure_kolmogorovGammaMeasure_two_two :
    IsProbabilityMeasure (kolmogorovGammaMeasure 2 2) :=
  isProbabilityMeasure_kolmogorovGammaMeasure two_pos 2

/-- Concrete local minorization witness at `c = 2`, `t = 1`:
`ENNReal.ofReal ((dslope Real.sinh 0 1) ^ (-b)) * kolmogorovGammaMeasure b 2 A ≤
  kolmogorovGammaMeasure b 1 A` for `0 < b` and measurable `A`. -/
theorem kolmogorovGammaMeasure_apply_ge_two_one {b : ℝ} (hb : 0 < b) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ENNReal.ofReal ((dslope Real.sinh 0 1) ^ (-b)) * kolmogorovGammaMeasure b 2 A ≤
      kolmogorovGammaMeasure b 1 A := by
  have h := kolmogorovGammaMeasure_apply_ge_of_abs_le hb (t := 1) (c := 2) (by norm_num) hA
  simpa using h

/-- Concrete boundary minorization witness at `c = 0`, `t = 0`:
`kolmogorovGammaMeasure b 0 A ≤ kolmogorovGammaMeasure b 0 A` via the `c = 0, t = 0`
minorization constant `(dslope Real.sinh 0 (0 / 2)) ^ (-b) = 1`. -/
theorem kolmogorovGammaMeasure_apply_ge_zero_zero {b : ℝ} (hb : 0 < b) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ENNReal.ofReal ((dslope Real.sinh 0 (0 / 2)) ^ (-b)) * kolmogorovGammaMeasure b 0 A ≤
      kolmogorovGammaMeasure b 0 A :=
  kolmogorovGammaMeasure_apply_ge_of_abs_le hb (t := 0) (c := 0) (by norm_num) hA

/-- Concrete non-degeneracy witness: `kolmogorovGammaMeasure 2 2 ≠ kolmogorovGammaMeasure 2 0`. -/
theorem kolmogorovGammaMeasure_two_two_ne_two_zero :
    kolmogorovGammaMeasure 2 2 ≠ kolmogorovGammaMeasure 2 0 := by
  rw [ne_eq, kolmogorovGammaMeasure_eq_iff two_pos]
  norm_num

end ProbabilityTheory
