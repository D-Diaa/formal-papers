module

public import PaperLib.Probability.Distributions.InfiniteGammaSeries
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Parameter Pólya–Gamma Distributions `PG(b, c)`

This module defines and develops the two-parameter Pólya–Gamma family
`ProbabilityTheory.twoParamPolyaGammaMeasure b c` (`PG(b, c)`) on `ℝ` for shape parameter `b > 0`
and tilting parameter `c ∈ ℝ`, built on top of the infinite weighted Gamma series representation
`ProbabilityTheory.infiniteGammaSeriesMeasure` in
`PaperLib/Probability/Distributions/InfiniteGammaSeries.lean`:

1. **Weights and base measure `PG(b, 0)`**:
   We define `ProbabilityTheory.twoParamPolyaGammaWeights k = 1 / (2 * π ^ 2 * (k + 1 / 2) ^ 2)`
   and the untilted base measure `ProbabilityTheory.twoParamPolyaGammaBaseMeasure b` via
   `ProbabilityTheory.infiniteGammaSeriesMeasure b twoParamPolyaGammaWeights`, recording
   probability normalization, almost-sure positivity, Lebesgue absolute continuity, and the Laplace
   transform `∫ ω, exp (-(t * ω)) = (Real.cosh √(t / 2)) ^ (-b)` for `0 ≤ t`.
2. **Exponential tilting and `PG(b, c)`**:
   Using the tilt factor
   `twoParamPolyaGammaTilt b c ω = cosh (c / 2) ^ b * exp (-(c ^ 2 / 2) * ω)`,
   we define `ProbabilityTheory.twoParamPolyaGammaMeasure b c` as
   `(twoParamPolyaGammaBaseMeasure b).withDensity` of `ENNReal.ofReal ∘ twoParamPolyaGammaTilt b c`,
   prove `PG(b, 0) = PG(b)` (`twoParamPolyaGammaMeasure_zero`), even symmetry
   `PG(b, -c) = PG(b, c)` (`twoParamPolyaGammaMeasure_neg`), probability normalization
   (`isProbabilityMeasure_twoParamPolyaGammaMeasure`), almost-sure positivity
   (`ae_pos_twoParamPolyaGammaMeasure`), Lebesgue absolute continuity
   (`twoParamPolyaGammaMeasure_absolutelyContinuous_volume`), the full Laplace transform, and
   agreement with Mathlib's `Measure.tilted`.
3. **Markov kernel, parameter change, minorization, and logistic identity**:
   We establish Giry measurability `measurable_twoParamPolyaGammaMeasure` and package
   `c ↦ PG(b, c)` as a Markov kernel `ProbabilityTheory.twoParamPolyaGammaKernel b` for `0 < b`,
   prove the exact change-of-parameter density formula
   `twoParamPolyaGammaMeasure_eq_withDensity_twoParamPolyaGammaMeasure` between `PG(b, t)` and
   `PG(b, c)`, deduce the uniform local minorization bound
   `twoParamPolyaGammaMeasure_apply_ge_of_abs_le` (and its `b = 1` specialization
   `twoParamPolyaGammaMeasure_one_apply_ge_of_abs_le`) for `|t| ≤ c`, and prove the
   Polson–Scott–Windle logistic integral identity `twoParamPolyaGamma_logistic_integral_eq`
   (together with its general-shape version `twoParamPolyaGamma_logistic_rpow_integral_eq`).

## Main declarations

* `ProbabilityTheory.twoParamPolyaGammaWeights`, `ProbabilityTheory.twoParamPolyaGammaWeights_def`,
  `ProbabilityTheory.twoParamPolyaGammaWeights_apply`,
  `ProbabilityTheory.twoParamPolyaGammaWeights_pos`,
  `ProbabilityTheory.twoParamPolyaGammaWeights_nonneg`,
  `ProbabilityTheory.twoParamPolyaGammaWeights_zero_pos`,
  `ProbabilityTheory.summable_twoParamPolyaGammaWeights`: Pólya–Gamma series weights and
  summability.
* `ProbabilityTheory.twoParamPolyaGammaBaseMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaBaseMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_twoParamPolyaGammaBaseMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaBaseMeasure_Iio_zero`,
  `ProbabilityTheory.ae_pos_twoParamPolyaGammaBaseMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaBaseMeasure_Ioi_zero`,
  `ProbabilityTheory.twoParamPolyaGammaBaseMeasure_absolutelyContinuous_volume`,
  `ProbabilityTheory.integrable_exp_neg_mul_twoParamPolyaGammaBaseMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_twoParamPolyaGammaBaseMeasure`: untilted `PG(b, 0)`
  measure and Laplace transform.
* `ProbabilityTheory.twoParamPolyaGammaTilt`, `ProbabilityTheory.twoParamPolyaGammaTilt_def`,
  `ProbabilityTheory.twoParamPolyaGammaTilt_zero`, `ProbabilityTheory.twoParamPolyaGammaTilt_neg`,
  `ProbabilityTheory.twoParamPolyaGammaTilt_abs`, `ProbabilityTheory.twoParamPolyaGammaTilt_pos`,
  `ProbabilityTheory.twoParamPolyaGammaTilt_nonneg`,
  `ProbabilityTheory.measurable_twoParamPolyaGammaTilt`,
  `ProbabilityTheory.measurable_uncurry_twoParamPolyaGammaTilt`,
  `ProbabilityTheory.integrable_twoParamPolyaGammaTilt`,
  `ProbabilityTheory.integral_twoParamPolyaGammaTilt`,
  `ProbabilityTheory.lintegral_ofReal_twoParamPolyaGammaTilt`: exponential tilt factor and
  normalization.
* `ProbabilityTheory.twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_def`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_zero`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_neg`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_abs`,
  `ProbabilityTheory.isProbabilityMeasure_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_absolutelyContinuous_base`,
  `ProbabilityTheory.twoParamPolyaGammaBaseMeasure_absolutelyContinuous_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_Iio_zero`,
  `ProbabilityTheory.ae_pos_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_Ioi_zero`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_absolutelyContinuous_volume`,
  `ProbabilityTheory.integrable_exp_neg_mul_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_eq_tilted`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_ne_base`: general `PG(b, c)` law and core
  properties.
* `ProbabilityTheory.measurable_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.measurable_twoParamPolyaGammaMeasure_apply`,
  `ProbabilityTheory.twoParamPolyaGammaKernel`, `ProbabilityTheory.twoParamPolyaGammaKernel_def`,
  `ProbabilityTheory.twoParamPolyaGammaKernel_apply`,
  `ProbabilityTheory.twoParamPolyaGammaKernel_of_nonpos`,
  `ProbabilityTheory.isMarkovKernel_twoParamPolyaGammaKernel`: Giry measurability and Markov
  kernel.
* `ProbabilityTheory.twoParamPolyaGammaMeasure_eq_withDensity_twoParamPolyaGammaMeasure`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_apply_ge_of_abs_le`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_one_apply_ge_of_abs_le`: Radon–Nikodym density
  between tilts and uniform minorization on `|t| ≤ c`.
* `ProbabilityTheory.twoParamPolyaGamma_logistic_rpow_integral_eq`,
  `ProbabilityTheory.twoParamPolyaGamma_logistic_integral_eq`: Polson–Scott–Windle logistic
  regression integral identities.
* `ProbabilityTheory.isProbabilityMeasure_twoParamPolyaGammaMeasure_one_two`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_one_two_apply_ge_of_abs_le`,
  `ProbabilityTheory.twoParamPolyaGammaMeasure_one_two_minorization_nontrivial`,
  `ProbabilityTheory.twoParamPolyaGamma_logistic_integral_one_zero`: concrete non-vacuity and
  nontriviality witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measure_Ioi_zero_of_ae_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ ω ∂μ, 0 < ω) : μ (Set.Ioi 0) = 1 := by
  have hnull : μ (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hpos
  rw [← add_zero (μ (Set.Ioi 0)), ← hnull, measure_add_measure_compl measurableSet_Ioi,
    measure_univ]

/-! ### Part 1: Pólya–Gamma series weights and base measure `PG(b, 0)` -/

/-- Series weights `1 / (2 * π ^ 2 * (k + 1 / 2) ^ 2)` for the Pólya–Gamma `PG(b, 0)` infinite
weighted Gamma representation. -/
@[expose]
def twoParamPolyaGammaWeights (k : ℕ) : ℝ :=
  1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)

/-- Definitional unfolding of `twoParamPolyaGammaWeights`. -/
theorem twoParamPolyaGammaWeights_def :
    twoParamPolyaGammaWeights =
      fun k : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) := rfl

/-- Evaluation lemma for `twoParamPolyaGammaWeights`. -/
@[simp, grind =]
theorem twoParamPolyaGammaWeights_apply (k : ℕ) :
    twoParamPolyaGammaWeights k = 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) := rfl

/-- Every Pólya–Gamma series weight is strictly positive. -/
theorem twoParamPolyaGammaWeights_pos (k : ℕ) : 0 < twoParamPolyaGammaWeights k := by
  rw [twoParamPolyaGammaWeights_apply]
  positivity

/-- Every Pólya–Gamma series weight is nonnegative. -/
theorem twoParamPolyaGammaWeights_nonneg (k : ℕ) : 0 ≤ twoParamPolyaGammaWeights k :=
  (twoParamPolyaGammaWeights_pos k).le

/-- The leading Pólya–Gamma weight `twoParamPolyaGammaWeights 0` is strictly positive. -/
theorem twoParamPolyaGammaWeights_zero_pos : 0 < twoParamPolyaGammaWeights 0 :=
  twoParamPolyaGammaWeights_pos 0

/-- The Pólya–Gamma weight sequence `twoParamPolyaGammaWeights` is summable. -/
theorem summable_twoParamPolyaGammaWeights : Summable twoParamPolyaGammaWeights := by
  have hs : Summable (fun k : ℕ ↦ (2 / Real.pi ^ 2) / ((k : ℝ) + 1) ^ 2) := by
    refine (summable_pow_div_add (2 / Real.pi ^ 2) 2 1 Nat.one_lt_two).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    push_cast
    rfl
  refine hs.of_nonneg_of_le twoParamPolyaGammaWeights_nonneg fun k ↦ ?_
  rw [twoParamPolyaGammaWeights_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  have hlin : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  have hrhs :
      (2 / Real.pi ^ 2) * (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) =
        (2 * (k : ℝ) + 1) ^ 2 := by
    field_simp [Real.pi_ne_zero]
  exact (by simpa using hsq : 1 * ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2).trans_eq hrhs.symm

/-- The untilted Pólya–Gamma base distribution `PG(b, 0)` on `ℝ`, realized as the law of the
infinite weighted Gamma series with weights `twoParamPolyaGammaWeights`. -/
@[expose]
def twoParamPolyaGammaBaseMeasure (b : ℝ) : Measure ℝ :=
  infiniteGammaSeriesMeasure b twoParamPolyaGammaWeights

/-- Definitional unfolding of `twoParamPolyaGammaBaseMeasure`. -/
theorem twoParamPolyaGammaBaseMeasure_def (b : ℝ) :
    twoParamPolyaGammaBaseMeasure b = infiniteGammaSeriesMeasure b twoParamPolyaGammaWeights := rfl

/-- For `0 < b`, `twoParamPolyaGammaBaseMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_twoParamPolyaGammaBaseMeasure {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (twoParamPolyaGammaBaseMeasure b) := by
  rw [twoParamPolyaGammaBaseMeasure_def]
  exact isProbabilityMeasure_infiniteGammaSeriesMeasure hb twoParamPolyaGammaWeights

/-- `twoParamPolyaGammaBaseMeasure b` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem twoParamPolyaGammaBaseMeasure_Iio_zero (b : ℝ) :
    twoParamPolyaGammaBaseMeasure b (Set.Iio 0) = 0 := by
  rw [twoParamPolyaGammaBaseMeasure_def, infiniteGammaSeriesMeasure_Iio_zero]

/-- For `0 < b`, `twoParamPolyaGammaBaseMeasure b` is almost surely strictly positive. -/
theorem ae_pos_twoParamPolyaGammaBaseMeasure {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂twoParamPolyaGammaBaseMeasure b, 0 < ω := by
  rw [twoParamPolyaGammaBaseMeasure_def]
  exact ae_pos_infiniteGammaSeriesMeasure hb twoParamPolyaGammaWeights_nonneg
    summable_twoParamPolyaGammaWeights ⟨0, twoParamPolyaGammaWeights_zero_pos⟩

/-- For `0 < b`, `twoParamPolyaGammaBaseMeasure b` assigns full mass `1` to `(0, ∞)`. -/
theorem twoParamPolyaGammaBaseMeasure_Ioi_zero {b : ℝ} (hb : 0 < b) :
    twoParamPolyaGammaBaseMeasure b (Set.Ioi 0) = 1 := by
  have hprob := isProbabilityMeasure_twoParamPolyaGammaBaseMeasure hb
  exact measure_Ioi_zero_of_ae_pos (ae_pos_twoParamPolyaGammaBaseMeasure hb)

/-- For `0 < b`, `twoParamPolyaGammaBaseMeasure b` is absolutely continuous with respect to
Lebesgue measure `volume`. -/
theorem twoParamPolyaGammaBaseMeasure_absolutelyContinuous_volume {b : ℝ} (hb : 0 < b) :
    twoParamPolyaGammaBaseMeasure b ≪ volume := by
  rw [twoParamPolyaGammaBaseMeasure_def]
  exact infiniteGammaSeriesMeasure_absolutelyContinuous_volume hb
    twoParamPolyaGammaWeights_nonneg summable_twoParamPolyaGammaWeights
    twoParamPolyaGammaWeights_zero_pos

/-- For `0 < b` and `0 ≤ t`, the exponential function `ω ↦ Real.exp (-(t * ω))` is integrable
with respect to `twoParamPolyaGammaBaseMeasure b`. -/
theorem integrable_exp_neg_mul_twoParamPolyaGammaBaseMeasure {b : ℝ} (hb : 0 < b) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-(t * ω))) (twoParamPolyaGammaBaseMeasure b) := by
  have hprob := isProbabilityMeasure_twoParamPolyaGammaBaseMeasure hb
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_pos_twoParamPolyaGammaBaseMeasure hb] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ht hω.le

/-- **Laplace transform of `PG(b, 0)`**: for `0 < b` and `0 ≤ t`,
`∫ ω, Real.exp (-(t * ω)) ∂twoParamPolyaGammaBaseMeasure b = (Real.cosh √(t / 2)) ^ (-b)`. -/
theorem integral_exp_neg_mul_twoParamPolyaGammaBaseMeasure {b : ℝ} (hb : 0 < b) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-(t * ω)) ∂twoParamPolyaGammaBaseMeasure b =
      (Real.cosh √(t / 2)) ^ (-b) := by
  rw [twoParamPolyaGammaBaseMeasure_def, twoParamPolyaGammaWeights_def]
  exact integral_exp_neg_mul_polyaGammaZero hb ht

/-! ### Part 2: Exponential tilt density and general Pólya–Gamma law `PG(b, c)` -/

/-- Normalized exponential tilting factor `Real.cosh (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)`
relating `PG(b, c)` to `PG(b, 0)`. -/
@[expose]
def twoParamPolyaGammaTilt (b c ω : ℝ) : ℝ :=
  Real.cosh (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)

/-- Definitional unfolding of `twoParamPolyaGammaTilt`. -/
theorem twoParamPolyaGammaTilt_def (b c ω : ℝ) :
    twoParamPolyaGammaTilt b c ω = Real.cosh (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω) := rfl

/-- At `c = 0`, `twoParamPolyaGammaTilt b 0 ω = 1`. -/
@[simp, grind =]
theorem twoParamPolyaGammaTilt_zero (b ω : ℝ) : twoParamPolyaGammaTilt b 0 ω = 1 := by
  simp [twoParamPolyaGammaTilt_def]

/-- Even parity of `twoParamPolyaGammaTilt` in the tilting parameter `c`. -/
@[simp, grind =]
theorem twoParamPolyaGammaTilt_neg (b c ω : ℝ) :
    twoParamPolyaGammaTilt b (-c) ω = twoParamPolyaGammaTilt b c ω := by
  simp only [twoParamPolyaGammaTilt_def, neg_div, Real.cosh_neg, neg_sq]

/-- Reduction of `twoParamPolyaGammaTilt` to `|c|`. -/
theorem twoParamPolyaGammaTilt_abs (b c ω : ℝ) :
    twoParamPolyaGammaTilt b |c| ω = twoParamPolyaGammaTilt b c ω := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
  · rw [abs_of_nonpos hc, twoParamPolyaGammaTilt_neg]

/-- `twoParamPolyaGammaTilt b c ω` is strictly positive everywhere. -/
theorem twoParamPolyaGammaTilt_pos (b c ω : ℝ) : 0 < twoParamPolyaGammaTilt b c ω := by
  rw [twoParamPolyaGammaTilt_def]
  exact mul_pos (Real.rpow_pos_of_pos (Real.cosh_pos _) b) (Real.exp_pos _)

/-- `twoParamPolyaGammaTilt b c ω` is nonnegative everywhere. -/
theorem twoParamPolyaGammaTilt_nonneg (b c ω : ℝ) : 0 ≤ twoParamPolyaGammaTilt b c ω :=
  (twoParamPolyaGammaTilt_pos b c ω).le

/-- `twoParamPolyaGammaTilt b c` is measurable in `ω`. -/
@[fun_prop]
theorem measurable_twoParamPolyaGammaTilt (b c : ℝ) :
    Measurable (twoParamPolyaGammaTilt b c) := by
  change Measurable fun ω ↦ Real.cosh (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)
  fun_prop

/-- `twoParamPolyaGammaTilt b` is jointly measurable in `(c, ω)`. -/
@[fun_prop]
theorem measurable_uncurry_twoParamPolyaGammaTilt (b : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ twoParamPolyaGammaTilt b p.1 p.2 := by
  change Measurable fun p : ℝ × ℝ ↦
    Real.cosh (p.1 / 2) ^ b * Real.exp (-(p.1 ^ 2 / 2) * p.2)
  fun_prop

/-- For `0 < b` and `c : ℝ`, `twoParamPolyaGammaTilt b c` is integrable with respect to
`twoParamPolyaGammaBaseMeasure b`. -/
theorem integrable_twoParamPolyaGammaTilt {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (twoParamPolyaGammaTilt b c) (twoParamPolyaGammaBaseMeasure b) := by
  have hint :=
    integrable_exp_neg_mul_twoParamPolyaGammaBaseMeasure hb (t := c ^ 2 / 2) (by positivity)
  have hfun : twoParamPolyaGammaTilt b c =
      fun ω ↦ Real.cosh (c / 2) ^ b * Real.exp (-((c ^ 2 / 2) * ω)) := by
    ext ω
    rw [twoParamPolyaGammaTilt_def, neg_mul]
  rw [hfun]
  exact hint.const_mul (Real.cosh (c / 2) ^ b)

private lemma cosh_sqrt_sq_div_four (c : ℝ) : Real.cosh √((c ^ 2 / 2) / 2) = Real.cosh (c / 2) := by
  rw [show (c ^ 2 / 2) / 2 = (c / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, Real.cosh_abs]

/-- For `0 < b` and `c : ℝ`, the tilt density `twoParamPolyaGammaTilt b c` has integral `1` under
`twoParamPolyaGammaBaseMeasure b`. -/
theorem integral_twoParamPolyaGammaTilt {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ ω, twoParamPolyaGammaTilt b c ω ∂twoParamPolyaGammaBaseMeasure b = 1 := by
  simp only [twoParamPolyaGammaTilt_def, neg_mul, integral_const_mul]
  rw [integral_exp_neg_mul_twoParamPolyaGammaBaseMeasure hb (by positivity), cosh_sqrt_sq_div_four,
    ← Real.rpow_add (Real.cosh_pos _), add_neg_cancel, Real.rpow_zero]

/-- For `0 < b` and `c : ℝ`, the Lebesgue integral of
`ENNReal.ofReal (twoParamPolyaGammaTilt b c ω)` under `twoParamPolyaGammaBaseMeasure b` equals `1`.
-/
theorem lintegral_ofReal_twoParamPolyaGammaTilt {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (twoParamPolyaGammaTilt b c ω) ∂twoParamPolyaGammaBaseMeasure b = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_twoParamPolyaGammaTilt hb c)
    (ae_of_all _ (twoParamPolyaGammaTilt_nonneg b c)), integral_twoParamPolyaGammaTilt hb c,
    ENNReal.ofReal_one]

/-- The two-parameter Pólya–Gamma distribution `PG(b, c)` on `ℝ`, obtained by exponentially tilting
`twoParamPolyaGammaBaseMeasure b` by `twoParamPolyaGammaTilt b c`. -/
@[expose]
def twoParamPolyaGammaMeasure (b c : ℝ) : Measure ℝ :=
  (twoParamPolyaGammaBaseMeasure b).withDensity
    fun ω ↦ ENNReal.ofReal (twoParamPolyaGammaTilt b c ω)

/-- Definitional unfolding of `twoParamPolyaGammaMeasure`. -/
theorem twoParamPolyaGammaMeasure_def (b c : ℝ) :
    twoParamPolyaGammaMeasure b c =
      (twoParamPolyaGammaBaseMeasure b).withDensity
        fun ω ↦ ENNReal.ofReal (twoParamPolyaGammaTilt b c ω) := rfl

/-- At `c = 0`, `twoParamPolyaGammaMeasure b 0` reduces to `twoParamPolyaGammaBaseMeasure b`. -/
@[simp, grind =]
theorem twoParamPolyaGammaMeasure_zero (b : ℝ) :
    twoParamPolyaGammaMeasure b 0 = twoParamPolyaGammaBaseMeasure b := by
  simp [twoParamPolyaGammaMeasure_def]

/-- Even symmetry of `twoParamPolyaGammaMeasure` in the tilting parameter `c`. -/
@[simp, grind =]
theorem twoParamPolyaGammaMeasure_neg (b c : ℝ) :
    twoParamPolyaGammaMeasure b (-c) = twoParamPolyaGammaMeasure b c := by
  simp only [twoParamPolyaGammaMeasure_def, twoParamPolyaGammaTilt_neg]

/-- Reduction of `twoParamPolyaGammaMeasure` to `|c|`. -/
theorem twoParamPolyaGammaMeasure_abs (b c : ℝ) :
    twoParamPolyaGammaMeasure b |c| = twoParamPolyaGammaMeasure b c := by
  simp only [twoParamPolyaGammaMeasure_def, twoParamPolyaGammaTilt_abs]

/-- For `0 < b` and any `c : ℝ`, `twoParamPolyaGammaMeasure b c` is a probability measure. -/
theorem isProbabilityMeasure_twoParamPolyaGammaMeasure {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IsProbabilityMeasure (twoParamPolyaGammaMeasure b c) := by
  refine ⟨?_⟩
  rw [twoParamPolyaGammaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_ofReal_twoParamPolyaGammaTilt hb c

/-- `twoParamPolyaGammaMeasure b c` is absolutely continuous with respect to
`twoParamPolyaGammaBaseMeasure b`. -/
theorem twoParamPolyaGammaMeasure_absolutelyContinuous_base (b c : ℝ) :
    twoParamPolyaGammaMeasure b c ≪ twoParamPolyaGammaBaseMeasure b := by
  rw [twoParamPolyaGammaMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- `twoParamPolyaGammaBaseMeasure b` is absolutely continuous with respect to
`twoParamPolyaGammaMeasure b c`. -/
theorem twoParamPolyaGammaBaseMeasure_absolutelyContinuous_twoParamPolyaGammaMeasure (b c : ℝ) :
    twoParamPolyaGammaBaseMeasure b ≪ twoParamPolyaGammaMeasure b c := by
  rw [twoParamPolyaGammaMeasure_def]
  refine withDensity_absolutelyContinuous'
    (measurable_twoParamPolyaGammaTilt b c).ennreal_ofReal.aemeasurable (ae_of_all _ fun ω ↦ ?_)
  exact (ENNReal.ofReal_pos.mpr (twoParamPolyaGammaTilt_pos b c ω)).ne'

/-- `twoParamPolyaGammaMeasure b c` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem twoParamPolyaGammaMeasure_Iio_zero (b c : ℝ) :
    twoParamPolyaGammaMeasure b c (Set.Iio 0) = 0 :=
  twoParamPolyaGammaMeasure_absolutelyContinuous_base b c
    (twoParamPolyaGammaBaseMeasure_Iio_zero b)

/-- For `0 < b` and `c : ℝ`, `twoParamPolyaGammaMeasure b c` is almost surely strictly positive. -/
theorem ae_pos_twoParamPolyaGammaMeasure {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᵐ ω ∂twoParamPolyaGammaMeasure b c, 0 < ω :=
  twoParamPolyaGammaMeasure_absolutelyContinuous_base b c
    (ae_pos_twoParamPolyaGammaBaseMeasure hb)

/-- For `0 < b` and `c : ℝ`, `twoParamPolyaGammaMeasure b c` assigns full mass `1` to `(0, ∞)`. -/
theorem twoParamPolyaGammaMeasure_Ioi_zero {b : ℝ} (hb : 0 < b) (c : ℝ) :
    twoParamPolyaGammaMeasure b c (Set.Ioi 0) = 1 := by
  have hprob := isProbabilityMeasure_twoParamPolyaGammaMeasure hb c
  exact measure_Ioi_zero_of_ae_pos (ae_pos_twoParamPolyaGammaMeasure hb c)

/-- For `0 < b` and `c : ℝ`, `twoParamPolyaGammaMeasure b c` is absolutely continuous with respect
to Lebesgue measure `volume`. -/
theorem twoParamPolyaGammaMeasure_absolutelyContinuous_volume {b : ℝ} (hb : 0 < b) (c : ℝ) :
    twoParamPolyaGammaMeasure b c ≪ volume :=
  (twoParamPolyaGammaMeasure_absolutelyContinuous_base b c).trans
    (twoParamPolyaGammaBaseMeasure_absolutelyContinuous_volume hb)

private lemma toReal_ofReal_twoParamPolyaGammaTilt_mul_exp (b c t : ℝ) :
    (fun ω ↦ (ENNReal.ofReal (twoParamPolyaGammaTilt b c ω)).toReal • Real.exp (-(t * ω))) =
      fun ω ↦ Real.cosh (c / 2) ^ b * Real.exp (-((t + c ^ 2 / 2) * ω)) := by
  ext ω
  rw [smul_eq_mul, ENNReal.toReal_ofReal (twoParamPolyaGammaTilt_nonneg b c ω),
    twoParamPolyaGammaTilt_def, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For `0 < b`, `c : ℝ`, and `0 ≤ t + c ^ 2 / 2`, `ω ↦ Real.exp (-(t * ω))` is integrable
with respect to `twoParamPolyaGammaMeasure b c`. -/
theorem integrable_exp_neg_mul_twoParamPolyaGammaMeasure {b : ℝ} (hb : 0 < b) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t + c ^ 2 / 2) :
    Integrable (fun ω ↦ Real.exp (-(t * ω))) (twoParamPolyaGammaMeasure b c) := by
  rw [twoParamPolyaGammaMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_twoParamPolyaGammaTilt b c).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), toReal_ofReal_twoParamPolyaGammaTilt_mul_exp]
  exact (integrable_exp_neg_mul_twoParamPolyaGammaBaseMeasure hb ht).const_mul _

/-- **Laplace transform of `PG(b, c)`**: for `0 < b`, `c : ℝ`, and `0 ≤ t + c ^ 2 / 2`,
`∫ ω, Real.exp (-(t * ω)) ∂twoParamPolyaGammaMeasure b c =`
`Real.cosh (c / 2) ^ b * (Real.cosh √((t + c ^ 2 / 2) / 2)) ^ (-b)`. -/
theorem integral_exp_neg_mul_twoParamPolyaGammaMeasure {b : ℝ} (hb : 0 < b) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t + c ^ 2 / 2) :
    ∫ ω, Real.exp (-(t * ω)) ∂twoParamPolyaGammaMeasure b c =
      Real.cosh (c / 2) ^ b * (Real.cosh √((t + c ^ 2 / 2) / 2)) ^ (-b) := by
  rw [twoParamPolyaGammaMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_twoParamPolyaGammaTilt b c).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), toReal_ofReal_twoParamPolyaGammaTilt_mul_exp,
    integral_const_mul, integral_exp_neg_mul_twoParamPolyaGammaBaseMeasure hb ht]

/-- `twoParamPolyaGammaMeasure b c` is the exponential tilt
`(twoParamPolyaGammaBaseMeasure b).tilted` by the potential `ω ↦ -(c ^ 2 / 2) * ω`. -/
theorem twoParamPolyaGammaMeasure_eq_tilted {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (twoParamPolyaGammaBaseMeasure b).tilted (fun ω ↦ -(c ^ 2 / 2) * ω) =
      twoParamPolyaGammaMeasure b c := by
  have hZ : ∫ ω, Real.exp (-(c ^ 2 / 2) * ω) ∂twoParamPolyaGammaBaseMeasure b =
      (Real.cosh (c / 2)) ^ (-b) := by
    simp_rw [neg_mul]
    rw [integral_exp_neg_mul_twoParamPolyaGammaBaseMeasure hb (by positivity),
      cosh_sqrt_sq_div_four]
  rw [Measure.tilted, hZ, twoParamPolyaGammaMeasure_def]
  congr with ω
  rw [Real.rpow_neg (Real.cosh_pos _).le, div_inv_eq_mul, mul_comm, twoParamPolyaGammaTilt_def]

/-- For `0 < b` and `c ≠ 0`, `twoParamPolyaGammaMeasure b c` is strictly distinct from the
untilted base measure `twoParamPolyaGammaBaseMeasure b`. -/
theorem twoParamPolyaGammaMeasure_ne_base {b c : ℝ} (hb : 0 < b) (hc : c ≠ 0) :
    twoParamPolyaGammaMeasure b c ≠ twoParamPolyaGammaBaseMeasure b := by
  have hprob := isProbabilityMeasure_twoParamPolyaGammaBaseMeasure hb
  intro heq
  rw [twoParamPolyaGammaMeasure_def] at heq
  nth_rw 2 [← withDensity_one (μ := twoParamPolyaGammaBaseMeasure b)] at heq
  have hae : (fun ω ↦ ENNReal.ofReal (twoParamPolyaGammaTilt b c ω)) =ᵐ[
      twoParamPolyaGammaBaseMeasure b] 1 :=
    (withDensity_eq_iff_of_sigmaFinite
      (measurable_twoParamPolyaGammaTilt b c).ennreal_ofReal.aemeasurable
      measurable_const.aemeasurable).1 heq
  let ω₀ : ℝ := Real.log (Real.cosh (c / 2) ^ b) / (c ^ 2 / 2)
  have hc2 : 0 < c ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hc) two_pos
  have hae_eq : (fun ω ↦ ω) =ᵐ[twoParamPolyaGammaBaseMeasure b] fun _ ↦ ω₀ := by
    filter_upwards [hae] with ω hω
    have htilt : twoParamPolyaGammaTilt b c ω = 1 := by
      have h1 : ENNReal.ofReal (twoParamPolyaGammaTilt b c ω) = ENNReal.ofReal 1 := by
        simpa only [Pi.one_apply, ENNReal.ofReal_one] using hω
      exact (ENNReal.ofReal_eq_ofReal_iff (twoParamPolyaGammaTilt_nonneg b c ω) zero_le_one).mp h1
    rw [twoParamPolyaGammaTilt_def] at htilt
    have hexp : Real.exp (-(c ^ 2 / 2) * ω) = (Real.cosh (c / 2) ^ b)⁻¹ :=
      eq_inv_of_mul_eq_one_right htilt
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_inv] at hlog
    have hmul : (c ^ 2 / 2) * ω = Real.log (Real.cosh (c / 2) ^ b) := by linarith
    exact eq_div_of_mul_eq hc2.ne' (by rw [mul_comm]; exact hmul)
  have hnull : (twoParamPolyaGammaBaseMeasure b) {ω₀}ᶜ = 0 := by
    change (twoParamPolyaGammaBaseMeasure b) {ω | ¬ ω = ω₀} = 0
    exact ae_iff.mp hae_eq
  have hzero : (twoParamPolyaGammaBaseMeasure b) {ω₀} = 0 :=
    (twoParamPolyaGammaBaseMeasure_absolutelyContinuous_volume hb)
      (Real.volume_singleton (a := ω₀))
  have huniv : (twoParamPolyaGammaBaseMeasure b) Set.univ = 0 := by
    rw [← Set.union_compl_self {ω₀}, measure_union disjoint_compl_right
      (measurableSet_singleton ω₀).compl, hzero, hnull, add_zero]
  simp [measure_univ] at huniv

/-! ### Part 3: Giry measurability and Pólya–Gamma Markov kernel -/

/-- For `0 < b`, the map `c ↦ twoParamPolyaGammaMeasure b c` is measurable with respect to the Giry
σ-algebra on `Measure ℝ`. -/
@[fun_prop]
theorem measurable_twoParamPolyaGammaMeasure {b : ℝ} (hb : 0 < b) :
    Measurable (twoParamPolyaGammaMeasure b) := by
  have hprob := isProbabilityMeasure_twoParamPolyaGammaBaseMeasure hb
  change Measurable fun c ↦ (twoParamPolyaGammaBaseMeasure b).withDensity
    fun ω ↦ ENNReal.ofReal (twoParamPolyaGammaTilt b c ω)
  exact measurable_withDensity (μ := twoParamPolyaGammaBaseMeasure b)
    ((measurable_uncurry_twoParamPolyaGammaTilt b).ennreal_ofReal)

/-- For `0 < b` and any measurable set `A ⊆ ℝ`, `c ↦ twoParamPolyaGammaMeasure b c A` is
measurable. -/
@[fun_prop]
theorem measurable_twoParamPolyaGammaMeasure_apply {b : ℝ} (hb : 0 < b) {A : Set ℝ}
    (hA : MeasurableSet A) :
    Measurable fun c ↦ twoParamPolyaGammaMeasure b c A :=
  (Measure.measurable_coe hA).comp (measurable_twoParamPolyaGammaMeasure hb)

/-- The Pólya–Gamma transition kernel `c ↦ PG(b, c)` from `ℝ` to `ℝ` when `0 < b`, defaulting
to the zero kernel when `b ≤ 0`. -/
@[expose]
def twoParamPolyaGammaKernel (b : ℝ) : Kernel ℝ ℝ :=
  if hb : 0 < b then ⟨twoParamPolyaGammaMeasure b, measurable_twoParamPolyaGammaMeasure hb⟩ else 0

/-- Definitional unfolding of `twoParamPolyaGammaKernel`. -/
theorem twoParamPolyaGammaKernel_def (b : ℝ) :
    twoParamPolyaGammaKernel b =
      if hb : 0 < b then ⟨twoParamPolyaGammaMeasure b, measurable_twoParamPolyaGammaMeasure hb⟩
      else 0 := rfl

/-- Evaluation of `twoParamPolyaGammaKernel b` at parameter `c` when `0 < b`. -/
@[simp, grind =]
theorem twoParamPolyaGammaKernel_apply {b : ℝ} (hb : 0 < b) (c : ℝ) :
    twoParamPolyaGammaKernel b c = twoParamPolyaGammaMeasure b c := by
  rw [twoParamPolyaGammaKernel_def, dite_eq_left hb]
  rfl

/-- For `b ≤ 0`, `twoParamPolyaGammaKernel b` is the zero kernel. -/
theorem twoParamPolyaGammaKernel_of_nonpos {b : ℝ} (hb : b ≤ 0) :
    twoParamPolyaGammaKernel b = 0 := by
  rw [twoParamPolyaGammaKernel_def, dite_eq_right (not_lt.mpr hb)]

/-- For `0 < b`, `twoParamPolyaGammaKernel b` is a Markov kernel. -/
theorem isMarkovKernel_twoParamPolyaGammaKernel {b : ℝ} (hb : 0 < b) :
    IsMarkovKernel (twoParamPolyaGammaKernel b) :=
  ⟨fun c ↦ by
    rw [twoParamPolyaGammaKernel_apply hb c]
    exact isProbabilityMeasure_twoParamPolyaGammaMeasure hb c⟩

/-! ### Part 4: Parameter change-of-density and uniform local minorization -/

/-- **Radon–Nikodym density between Pólya–Gamma tilts**: for all `b c t : ℝ`, `PG(b, t)` is
obtained from `PG(b, c)` by weighting with
`ω ↦ (Real.cosh (t / 2) / Real.cosh (c / 2)) ^ b * Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)`. -/
theorem twoParamPolyaGammaMeasure_eq_withDensity_twoParamPolyaGammaMeasure (b c t : ℝ) :
    twoParamPolyaGammaMeasure b t = (twoParamPolyaGammaMeasure b c).withDensity fun ω ↦
      ENNReal.ofReal ((Real.cosh (t / 2) / Real.cosh (c / 2)) ^ b *
        Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by
  rw [twoParamPolyaGammaMeasure_def, twoParamPolyaGammaMeasure_def,
    ← withDensity_mul₀ (measurable_twoParamPolyaGammaTilt b c).ennreal_ofReal.aemeasurable
      (by fun_prop)]
  congr with ω
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (twoParamPolyaGammaTilt_nonneg b c ω)]
  congr 1
  rw [twoParamPolyaGammaTilt_def, twoParamPolyaGammaTilt_def, Real.div_rpow (Real.cosh_pos _).le
    (Real.cosh_pos _).le]
  have hc_pos : Real.cosh (c / 2) ^ b ≠ 0 := (Real.rpow_pos_of_pos (Real.cosh_pos _) b).ne'
  calc
    Real.cosh (t / 2) ^ b * Real.exp (-(t ^ 2 / 2) * ω)
      = (Real.cosh (c / 2) ^ b * (Real.cosh (t / 2) ^ b / Real.cosh (c / 2) ^ b)) *
          (Real.exp (-(c ^ 2 / 2) * ω) * Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by
        rw [mul_div_cancel₀ _ hc_pos, ← Real.exp_add]
        congr 2
        ring
    _ = (Real.cosh (c / 2) ^ b * Real.exp (-(c ^ 2 / 2) * ω)) *
          (Real.cosh (t / 2) ^ b / Real.cosh (c / 2) ^ b *
            Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by ring

/-- **Uniform Pólya–Gamma minorization on `|t| ≤ c`**: for `0 < b`, `|t| ≤ c`, and any measurable
set `A ⊆ ℝ`,
`ENNReal.ofReal ((Real.cosh (c / 2)) ^ (-b)) * twoParamPolyaGammaMeasure b c A ≤`
`twoParamPolyaGammaMeasure b t A`. -/
theorem twoParamPolyaGammaMeasure_apply_ge_of_abs_le {b c t : ℝ} (hb : 0 < b) (htc : |t| ≤ c)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal ((Real.cosh (c / 2)) ^ (-b)) * twoParamPolyaGammaMeasure b c A ≤
      twoParamPolyaGammaMeasure b t A := by
  rw [twoParamPolyaGammaMeasure_eq_withDensity_twoParamPolyaGammaMeasure b c t,
    withDensity_apply _ hA]
  have hc_nonneg : 0 ≤ c := (abs_nonneg t).trans htc
  have hsq : t ^ 2 ≤ c ^ 2 := by
    refine sq_le_sq.mpr ?_
    rwa [abs_of_nonneg hc_nonneg]
  have hcosh_le : (Real.cosh (c / 2))⁻¹ ≤ Real.cosh (t / 2) / Real.cosh (c / 2) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_cosh (t / 2)) (Real.cosh_pos _).le
  have hrpow_le : (Real.cosh (c / 2)) ^ (-b) ≤ (Real.cosh (t / 2) / Real.cosh (c / 2)) ^ b := by
    rw [Real.rpow_neg (Real.cosh_pos _).le, ← Real.inv_rpow (Real.cosh_pos _).le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr (Real.cosh_pos _).le) hcosh_le hb.le
  have hae : ∀ᵐ ω ∂(twoParamPolyaGammaMeasure b c).restrict A,
      ENNReal.ofReal ((Real.cosh (c / 2)) ^ (-b)) ≤
        ENNReal.ofReal ((Real.cosh (t / 2) / Real.cosh (c / 2)) ^ b *
          Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) := by
    filter_upwards [ae_restrict_of_ae (ae_pos_twoParamPolyaGammaMeasure hb c)] with ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : 1 ≤ Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hsq) two_pos.le) hω.le
    calc
      (Real.cosh (c / 2)) ^ (-b) = (Real.cosh (c / 2)) ^ (-b) * 1 := (mul_one _).symm
      _ ≤ (Real.cosh (t / 2) / Real.cosh (c / 2)) ^ b * Real.exp (((c ^ 2 - t ^ 2) / 2) * ω) :=
        mul_le_mul hrpow_le hexp zero_le_one
          (Real.rpow_nonneg (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) b)
  calc
    ENNReal.ofReal ((Real.cosh (c / 2)) ^ (-b)) * twoParamPolyaGammaMeasure b c A
      = ∫⁻ _ in A, ENNReal.ofReal ((Real.cosh (c / 2)) ^ (-b))
          ∂twoParamPolyaGammaMeasure b c := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal ((Real.cosh (t / 2) / Real.cosh (c / 2)) ^ b *
          Real.exp (((c ^ 2 - t ^ 2) / 2) * ω)) ∂twoParamPolyaGammaMeasure b c :=
        lintegral_mono_ae hae

/-- **Uniform Pólya–Gamma minorization at shape `b = 1`**: for `|t| ≤ c` and any measurable
set `A ⊆ ℝ`,
`ENNReal.ofReal ((Real.cosh (c / 2))⁻¹) * twoParamPolyaGammaMeasure 1 c A ≤`
`twoParamPolyaGammaMeasure 1 t A`. -/
theorem twoParamPolyaGammaMeasure_one_apply_ge_of_abs_le {c t : ℝ} (htc : |t| ≤ c)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal ((Real.cosh (c / 2))⁻¹) * twoParamPolyaGammaMeasure 1 c A ≤
      twoParamPolyaGammaMeasure 1 t A := by
  simpa only [Real.rpow_neg_one] using
    twoParamPolyaGammaMeasure_apply_ge_of_abs_le one_pos htc hA

/-! ### Part 5: Logistic integral identity -/

/-- **General Polson–Scott–Windle logistic integral identity**: for `0 < b` and all `a ψ : ℝ`,
`Real.exp (a * ψ) / (1 + Real.exp ψ) ^ b =`
`(1 / 2) ^ b * ∫ ω, Real.exp ((a - b / 2) * ψ - (ψ ^ 2 / 2) * ω)`
`∂twoParamPolyaGammaMeasure b 0`. -/
theorem twoParamPolyaGamma_logistic_rpow_integral_eq {b : ℝ} (hb : 0 < b) (a ψ : ℝ) :
    Real.exp (a * ψ) / (1 + Real.exp ψ) ^ b =
      (1 / 2) ^ b *
        ∫ ω, Real.exp ((a - b / 2) * ψ - (ψ ^ 2 / 2) * ω) ∂twoParamPolyaGammaMeasure b 0 := by
  have hint_eq : (fun ω ↦ Real.exp ((a - b / 2) * ψ - (ψ ^ 2 / 2) * ω)) =
      fun ω ↦ Real.exp ((a - b / 2) * ψ) * Real.exp (-((ψ ^ 2 / 2) * ω)) := by
    ext ω
    rw [← Real.exp_add, sub_eq_add_neg]
  rw [twoParamPolyaGammaMeasure_zero, hint_eq, integral_const_mul,
    integral_exp_neg_mul_twoParamPolyaGammaBaseMeasure hb (by positivity), cosh_sqrt_sq_div_four]
  have hdecomp : 1 + Real.exp ψ = Real.exp (ψ / 2) * (2 * Real.cosh (ψ / 2)) := by
    rw [Real.cosh_eq]
    have hmul1 : Real.exp (ψ / 2) * Real.exp (ψ / 2) = Real.exp ψ := by
      rw [← Real.exp_add, add_halves]
    have hmul2 : Real.exp (ψ / 2) * Real.exp (-(ψ / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show Real.exp (ψ / 2) * (2 * ((Real.exp (ψ / 2) + Real.exp (-(ψ / 2))) / 2)) =
        Real.exp (ψ / 2) * Real.exp (ψ / 2) + Real.exp (ψ / 2) * Real.exp (-(ψ / 2)) by ring]
  have hden : (1 + Real.exp ψ) ^ b =
      Real.exp (b / 2 * ψ) * 2 ^ b * Real.cosh (ψ / 2) ^ b := by
    rw [hdecomp, Real.mul_rpow (Real.exp_pos _).le (by positivity),
      Real.mul_rpow two_pos.le (Real.cosh_pos _).le, ← Real.exp_mul,
      show (ψ / 2) * b = b / 2 * ψ by ring, mul_assoc]
  have hnum : Real.exp (a * ψ) = Real.exp (b / 2 * ψ) * Real.exp ((a - b / 2) * ψ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hden, hnum, Real.rpow_neg (Real.cosh_pos _).le, one_div, Real.inv_rpow two_pos.le]
  have hne1 : Real.exp (b / 2 * ψ) ≠ 0 := (Real.exp_pos _).ne'
  have hne2 : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos two_pos b).ne'
  have hne3 : Real.cosh (ψ / 2) ^ b ≠ 0 := (Real.rpow_pos_of_pos (Real.cosh_pos _) b).ne'
  field_simp [hne1, hne2, hne3]

/-- **Logistic integral identity at shape `b = 1`**: for all `y ψ : ℝ`,
`Real.exp (y * ψ) / (1 + Real.exp ψ) =`
`(1 / 2) * ∫ ω, Real.exp ((y - 1 / 2) * ψ - (ψ ^ 2 / 2) * ω)`
`∂twoParamPolyaGammaMeasure 1 0`. -/
theorem twoParamPolyaGamma_logistic_integral_eq (y ψ : ℝ) :
    Real.exp (y * ψ) / (1 + Real.exp ψ) =
      (1 / 2) *
        ∫ ω, Real.exp ((y - 1 / 2) * ψ - (ψ ^ 2 / 2) * ω) ∂twoParamPolyaGammaMeasure 1 0 := by
  simpa only [Real.rpow_one] using twoParamPolyaGamma_logistic_rpow_integral_eq one_pos y ψ

/-! ### Part 6: Concrete non-vacuity and nontriviality witnesses -/

/-- Non-vacuity witness: `PG(1, 2)` is a probability measure. -/
theorem isProbabilityMeasure_twoParamPolyaGammaMeasure_one_two :
    IsProbabilityMeasure (twoParamPolyaGammaMeasure 1 2) :=
  isProbabilityMeasure_twoParamPolyaGammaMeasure one_pos 2

/-- Concrete minorization witness (`c = 2`, `t = 1`): for every measurable set `A ⊆ ℝ`,
`ENNReal.ofReal ((Real.cosh 1)⁻¹) * twoParamPolyaGammaMeasure 1 2 A ≤`
`twoParamPolyaGammaMeasure 1 1 A`. -/
theorem twoParamPolyaGammaMeasure_one_two_apply_ge_of_abs_le {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal ((Real.cosh 1)⁻¹) * twoParamPolyaGammaMeasure 1 2 A ≤
      twoParamPolyaGammaMeasure 1 1 A := by
  have h := twoParamPolyaGammaMeasure_one_apply_ge_of_abs_le (c := 2) (t := 1) (by norm_num) hA
  simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using h

/-- Concrete nontriviality witness for `PG(1, 2)`: the minorization constant `(Real.cosh 1)⁻¹`
lies strictly in `(0, 1)`, `PG(1, 2)` assigns full mass `1` to `(0, ∞)`, and
`twoParamPolyaGammaMeasure 1 2 ≠ twoParamPolyaGammaMeasure 1 0`. -/
theorem twoParamPolyaGammaMeasure_one_two_minorization_nontrivial :
    0 < (Real.cosh 1)⁻¹ ∧ (Real.cosh 1)⁻¹ < 1 ∧
      twoParamPolyaGammaMeasure 1 2 (Set.Ioi 0) = 1 ∧
      twoParamPolyaGammaMeasure 1 2 ≠ twoParamPolyaGammaMeasure 1 0 := by
  have hgt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  refine ⟨inv_pos.mpr (Real.cosh_pos 1), inv_lt_one_of_one_lt₀ hgt,
    twoParamPolyaGammaMeasure_Ioi_zero one_pos 2, ?_⟩
  rw [twoParamPolyaGammaMeasure_zero]
  exact twoParamPolyaGammaMeasure_ne_base one_pos two_ne_zero

/-- Concrete evaluation witness for `twoParamPolyaGamma_logistic_integral_eq` at `y = 1`, `ψ = 0`.
-/
theorem twoParamPolyaGamma_logistic_integral_one_zero :
    (1 / 2 : ℝ) *
        ∫ ω, Real.exp ((1 - 1 / 2) * 0 - (0 ^ 2 / 2) * ω) ∂twoParamPolyaGammaMeasure 1 0 =
      1 / 2 := by
  rw [← twoParamPolyaGamma_logistic_integral_eq 1 0]
  norm_num

end ProbabilityTheory
