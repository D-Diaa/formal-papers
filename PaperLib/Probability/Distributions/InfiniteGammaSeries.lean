module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Support
import TauCeti.Probability.Independence.InfinitePi

/-!
# Euler Hyperbolic Cosine Products and Infinite Weighted Gamma Series

This module develops two foundational components for the Pólya–Gamma, Kolmogorov–Gamma, and
related infinite-series distributions:

1. **Euler infinite product for `Real.cosh`**:
   Using Mathlib's difference-quotient slope `dslope Real.sinh 0` (which equals `Real.sinh x / x`
   for `x ≠ 0` and `1` at `x = 0`) together with `Complex.euler_sineTerm_tprod` and the doubling
   identity `dslope Real.sinh 0 (2 * x) = dslope Real.sinh 0 x * Real.cosh x`, we establish Euler's
   infinite product representations `Real.hasProd_cosh`, `Real.tprod_cosh`,
   `Real.hasProd_cosh_sqrt_div_two`, and `Real.tprod_cosh_sqrt_div_two`.
2. **Infinite weighted Gamma series `ProbabilityTheory.infiniteGammaSeriesMeasure`**:
   Using the countable i.i.d. `Gamma(b, 1)` product measure `gammaSeqProductMeasure b` on `ℕ → ℝ`
   and the nonnegative series map `gammaSeriesSum w`, we prove measurability, probability
   normalization, almost-sure positivity, the exact Laplace transform
   `∫ x, exp (-(t * x)) = ∏' k, (1 + t * w k) ^ (-b)` for `0 ≤ t`, convolution factorization
   with a rescaled `gammaMeasure` when `0 < w 0`, and absolute continuity with respect to Lebesgue
   measure (`≪ volume`).

## Main declarations

* `Real.hasProd_cosh`, `Real.tprod_cosh`, `Real.hasProd_cosh_sqrt_div_two`,
  `Real.tprod_cosh_sqrt_div_two`: Euler infinite products for `Real.cosh`.
* `ProbabilityTheory.gammaSeqProductMeasure`, `ProbabilityTheory.gammaSeqProductMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_gammaSeqProductMeasure`: countable i.i.d. `Gamma(b, 1)`
  product measure.
* `ProbabilityTheory.gammaSeriesSum`, `ProbabilityTheory.gammaSeriesSum_def`,
  `ProbabilityTheory.gammaSeriesSum_apply`, `ProbabilityTheory.measurable_gammaSeriesSum`,
  `ProbabilityTheory.gammaSeriesSum_nonneg`: measurable nonnegative weighted series functional.
* `ProbabilityTheory.infiniteGammaSeriesMeasure`,
  `ProbabilityTheory.infiniteGammaSeriesMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_infiniteGammaSeriesMeasure`,
  `ProbabilityTheory.infiniteGammaSeriesMeasure_Iio_zero`,
  `ProbabilityTheory.ae_pos_infiniteGammaSeriesMeasure`: pushforward law, normalization, and
  almost-sure positivity.
* `ProbabilityTheory.integral_exp_neg_mul_infiniteGammaSeriesMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_infiniteGammaSeriesMeasure_eq_rpow_neg`: exact Laplace
  transform and Euler-product bridge.
* `ProbabilityTheory.infiniteGammaSeriesMeasure_eq_gammaMeasure_conv`,
  `ProbabilityTheory.infiniteGammaSeriesMeasure_absolutelyContinuous_volume`: convolution splitting
  and absolute continuity with respect to Lebesgue measure.
* `ProbabilityTheory.integral_exp_neg_mul_polyaGammaZero`,
  `ProbabilityTheory.integral_exp_neg_mul_levyAreaWeights`,
  `ProbabilityTheory.infiniteGammaSeriesMeasure_const_one`,
  `ProbabilityTheory.not_absolutelyContinuous_infiniteGammaSeriesMeasure_const_one`: concrete
  non-vacuity and sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Difference-quotient `dslope Real.sinh 0` and Euler products -/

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

private lemma dslope_sinh_zero_two_mul (x : ℝ) :
    dslope Real.sinh 0 (2 * x) = dslope Real.sinh 0 x * Real.cosh x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h2 : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    rw [dslope_sinh_zero_of_ne_zero h2, dslope_sinh_zero_of_ne_zero hx, Real.sinh_two_mul]
    ring

private lemma one_le_dslope_sinh_zero (x : ℝ) : 1 ≤ dslope Real.sinh 0 x := by
  rw [← dslope_sinh_zero_abs]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, dslope_sinh_zero_zero]
  · rw [dslope_sinh_zero_of_ne_zero hpos.ne', one_le_div hpos]
    exact Real.self_le_sinh_iff.mpr hpos.le

private lemma dslope_sinh_zero_pos (x : ℝ) : 0 < dslope Real.sinh 0 x :=
  zero_lt_one.trans_le (one_le_dslope_sinh_zero x)

private lemma hasProd_dslope_sinh_zero (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2))
      (dslope Real.sinh 0 x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · let z : ℂ := (x : ℂ) * Complex.I / (Real.pi : ℂ)
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz : z ≠ 0 := by
      simp [z, hx]
    have hprodC : HasProd (fun k : ℕ ↦ 1 + sineTerm z k)
        (Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z)) := by
      rw [← euler_sineTerm_tprod hz]
      exact (multipliable_sineTerm z).hasProd
    have hterm (k : ℕ) :
        1 + sineTerm z k =
          ((1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
      simp only [sineTerm, z]
      push_cast
      have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      field_simp [hpiC, hk]
      rw [Complex.I_sq]
      ring
    have hlim :
        Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z) =
          ((dslope Real.sinh 0 x : ℝ) : ℂ) := by
      have hpiz : (Real.pi : ℂ) * z = (x : ℂ) * Complex.I := by
        simp only [z]
        rw [mul_div_cancel₀ _ hpiC]
      rw [hpiz, Complex.sin_mul_I, dslope_sinh_zero_of_ne_zero hx]
      push_cast
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      field_simp [hxC, Complex.I_ne_zero]
    have hprod_ofReal :
        HasProd (fun k : ℕ ↦ ((1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) : ℝ) : ℂ))
          ((dslope Real.sinh 0 x : ℝ) : ℂ) := by
      simpa only [hterm, hlim] using hprodC
    have hre := (Complex.continuous_re.tendsto ((dslope Real.sinh 0 x : ℝ) : ℂ)).comp hprod_ofReal
    simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using hre

private lemma hasProd_dslope_sinh_zero_sqrt_div_two {t : ℝ} (ht : 0 ≤ t) :
    HasProd (fun k : ℕ ↦ 1 + t / (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2))
      (dslope Real.sinh 0 √(t / 2)) := by
  have h := hasProd_dslope_sinh_zero √(t / 2)
  refine h.congr_fun fun k ↦ ?_
  rw [Real.sq_sqrt (by positivity), div_div]
  congr 2
  ring

namespace Real

/-- Euler infinite product for `Real.cosh`:
`HasProd (fun k : ℕ ↦ 1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) (Real.cosh x)`. -/
theorem hasProd_cosh (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) (cosh x) := by
  let f : ℕ → ℝ := fun n ↦ 1 + (2 * x) ^ 2 / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)
  let e : ℕ → ℝ := fun k ↦ 1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
  have he_eq (k : ℕ) : f (2 * k) = e k := by
    simp only [f, e]
    push_cast
    have hden1 : Real.pi ^ 2 * ((2 : ℝ) * k + 1) ^ 2 ≠ 0 := by positivity
    have hden2 : Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 ≠ 0 := by positivity
    congr 1
    field_simp
  have ho_eq (k : ℕ) : f (2 * k + 1) = 1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    simp only [f]
    push_cast
    have hden1 : Real.pi ^ 2 * ((2 : ℝ) * k + 1 + 1) ^ 2 ≠ 0 := by positivity
    have hden2 : Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    congr 1
    field_simp
    ring
  have hsum_e : Summable (fun k : ℕ ↦ x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) := by
    have hs : Summable (fun k : ℕ ↦ (4 * x ^ 2 / Real.pi ^ 2) / ((k : ℝ) + 1) ^ 2) := by
      refine (summable_pow_div_add (4 * x ^ 2 / Real.pi ^ 2) 2 1 Nat.one_lt_two).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      rfl
    refine hs.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlin : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : x ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ x ^ 2 * (2 * (k : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
    have hrhs :
        (4 * x ^ 2 / Real.pi ^ 2) * (Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) =
          x ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp [Real.pi_ne_zero]
      ring
    exact hmul.trans_eq hrhs.symm
  have hmult_e : Multipliable e := Real.multipliable_one_add_of_summable hsum_e
  have heven : HasProd (fun k ↦ f (2 * k)) (∏' k, e k) := by
    simpa only [he_eq] using hmult_e.hasProd
  have hodd : HasProd (fun k ↦ f (2 * k + 1)) (dslope Real.sinh 0 x) := by
    simpa only [ho_eq] using hasProd_dslope_sinh_zero x
  have hfull1 : HasProd f ((∏' k, e k) * dslope Real.sinh 0 x) := heven.even_mul_odd hodd
  have hfull2 : HasProd f (dslope Real.sinh 0 x * cosh x) := by
    simpa only [dslope_sinh_zero_two_mul] using hasProd_dslope_sinh_zero (2 * x)
  have heq : (∏' k, e k) * dslope Real.sinh 0 x = dslope Real.sinh 0 x * cosh x :=
    hfull1.unique hfull2
  have hcosh_eq : ∏' k, e k = cosh x :=
    mul_right_cancel₀ (dslope_sinh_zero_pos x).ne' (heq.trans (mul_comm _ _))
  simpa only [hcosh_eq] using hmult_e.hasProd

/-- Euler infinite product for `Real.cosh` in `∏'` form. -/
theorem tprod_cosh (x : ℝ) :
    ∏' k : ℕ, (1 + x ^ 2 / (Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) = cosh x :=
  (hasProd_cosh x).tprod_eq

/-- Half-argument (`x = √(t / 2)`) Euler infinite product for `Real.cosh √(t / 2)` when `0 ≤ t`.
-/
theorem hasProd_cosh_sqrt_div_two {t : ℝ} (ht : 0 ≤ t) :
    HasProd (fun k : ℕ ↦ 1 + t / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) (cosh √(t / 2)) := by
  have h := hasProd_cosh √(t / 2)
  refine h.congr_fun fun k ↦ ?_
  rw [sq_sqrt (by positivity), div_div]
  congr 2
  ring

/-- Half-argument (`x = √(t / 2)`) Euler infinite product for `Real.cosh √(t / 2)` in `∏'` form
when `0 ≤ t`. -/
theorem tprod_cosh_sqrt_div_two {t : ℝ} (ht : 0 ≤ t) :
    ∏' k : ℕ, (1 + t / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) = cosh √(t / 2) :=
  (hasProd_cosh_sqrt_div_two ht).tprod_eq

end Real

/-! ### Part 2: Infinite weighted Gamma series -/

namespace ProbabilityTheory

/-- Countable i.i.d. product measure of `Gamma(b, 1)` laws on `ℕ → ℝ`. -/
def gammaSeqProductMeasure (b : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gammaMeasure b 1)

/-- Definitional unfolding of `gammaSeqProductMeasure`. -/
theorem gammaSeqProductMeasure_def (b : ℝ) :
    gammaSeqProductMeasure b = Measure.infinitePi (fun _ : ℕ ↦ gammaMeasure b 1) := rfl

/-- For `0 < b`, `gammaSeqProductMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_gammaSeqProductMeasure {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (gammaSeqProductMeasure b) := by
  have hprob : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb one_pos
  rw [gammaSeqProductMeasure_def]
  infer_instance

/-- Weighted infinite sum functional `(∑' k, ENNReal.ofReal (w k * max (g k) 0)).toReal`,
returning `0` on divergence (`⊤.toReal = 0`). -/
def gammaSeriesSum (w : ℕ → ℝ) (g : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, ENNReal.ofReal (w k * max (g k) 0)).toReal

/-- Definitional unfolding of `gammaSeriesSum`. -/
theorem gammaSeriesSum_def (w : ℕ → ℝ) :
    gammaSeriesSum w = fun g ↦ (∑' k : ℕ, ENNReal.ofReal (w k * max (g k) 0)).toReal := rfl

/-- Evaluation lemma for `gammaSeriesSum`. -/
@[simp, grind =]
theorem gammaSeriesSum_apply (w g : ℕ → ℝ) :
    gammaSeriesSum w g = (∑' k : ℕ, ENNReal.ofReal (w k * max (g k) 0)).toReal := rfl

/-- `gammaSeriesSum w` is measurable on `ℕ → ℝ` for every weight sequence `w`. -/
@[fun_prop]
theorem measurable_gammaSeriesSum (w : ℕ → ℝ) : Measurable (gammaSeriesSum w) := by
  rw [gammaSeriesSum_def]
  exact ENNReal.measurable_toReal.comp
    (Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_pi_apply k).max measurable_const)))

/-- `gammaSeriesSum w g` is nonnegative everywhere. -/
theorem gammaSeriesSum_nonneg (w g : ℕ → ℝ) : 0 ≤ gammaSeriesSum w g :=
  ENNReal.toReal_nonneg

/-- Law of the weighted infinite Gamma series `gammaSeriesSum w` under `gammaSeqProductMeasure b`.
-/
def infiniteGammaSeriesMeasure (b : ℝ) (w : ℕ → ℝ) : Measure ℝ :=
  (gammaSeqProductMeasure b).map (gammaSeriesSum w)

/-- Definitional unfolding of `infiniteGammaSeriesMeasure`. -/
theorem infiniteGammaSeriesMeasure_def (b : ℝ) (w : ℕ → ℝ) :
    infiniteGammaSeriesMeasure b w = (gammaSeqProductMeasure b).map (gammaSeriesSum w) := rfl

/-- For `0 < b`, `infiniteGammaSeriesMeasure b w` is a probability measure for any weights `w`. -/
theorem isProbabilityMeasure_infiniteGammaSeriesMeasure {b : ℝ} (hb : 0 < b) (w : ℕ → ℝ) :
    IsProbabilityMeasure (infiniteGammaSeriesMeasure b w) := by
  have hprob := isProbabilityMeasure_gammaSeqProductMeasure hb
  rw [infiniteGammaSeriesMeasure_def]
  infer_instance

/-- `infiniteGammaSeriesMeasure b w` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem infiniteGammaSeriesMeasure_Iio_zero (b : ℝ) (w : ℕ → ℝ) :
    infiniteGammaSeriesMeasure b w (Set.Iio 0) = 0 := by
  rw [infiniteGammaSeriesMeasure_def, Measure.map_apply (measurable_gammaSeriesSum w)
    measurableSet_Iio]
  have hempty : gammaSeriesSum w ⁻¹' Set.Iio 0 = ∅ := by
    ext g
    simp
  rw [hempty, measure_empty]

private lemma ae_pos_gammaSeqProductMeasure {b : ℝ} (hb : 0 < b) :
    ∀ᵐ g ∂gammaSeqProductMeasure b, ∀ k : ℕ, 0 < g k := by
  have hprob : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb one_pos
  rw [gammaSeqProductMeasure_def, ae_all_iff]
  intro k
  have hk : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ gammaMeasure b 1).map (fun g ↦ g k),
      x ∈ Set.Ioi (0 : ℝ) := by
    rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ gammaMeasure b 1) k]
    exact TauCeti.Probability.ae_pos_gammaMeasure b 1
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ioi).mp hk

private lemma lintegral_ofReal_mul_max_gammaMeasure {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (c * max x 0) ∂gammaMeasure b 1 = ENNReal.ofReal (c * b) := by
  have hint : Integrable (fun x : ℝ ↦ c * x) (gammaMeasure b 1) := by
    simpa only [pow_one] using
      (TauCeti.Probability.integrable_pow_gammaMeasure hb one_pos 1).const_mul c
  have hmean : ∫ x, c * x ∂gammaMeasure b 1 = c * b := by
    rw [integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure hb one_pos, div_one]
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (c * max x 0)) =ᵐ[gammaMeasure b 1]
      fun x ↦ ENNReal.ofReal (c * x) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure b 1] with x hx
    rw [max_eq_left hx.le]
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((TauCeti.Probability.ae_pos_gammaMeasure b 1).mono fun _ hx ↦ mul_nonneg hc hx.le),
    hmean]

private lemma ae_summable_gammaSeqProductMeasure {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) :
    ∀ᵐ g ∂gammaSeqProductMeasure b,
      (∀ k, 0 < g k) ∧ Summable (fun k ↦ w k * g k) ∧
        gammaSeriesSum w g = ∑' k, w k * g k := by
  have hprob : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb one_pos
  have hmeas_sum : Measurable (fun g : ℕ → ℝ ↦ ∑' k, ENNReal.ofReal (w k * max (g k) 0)) :=
    Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_pi_apply k).max measurable_const))
  have hlint : ∫⁻ g, ∑' k : ℕ, ENNReal.ofReal (w k * max (g k) 0) ∂gammaSeqProductMeasure b =
      ENNReal.ofReal (∑' k, w k * b) := by
    rw [lintegral_tsum (f := fun k (g : ℕ → ℝ) ↦ ENNReal.ofReal (w k * max (g k) 0)) fun k ↦
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_pi_apply k).max measurable_const))).aemeasurable]
    have hterm (k : ℕ) :
        ∫⁻ g, ENNReal.ofReal (w k * max (g k) 0) ∂gammaSeqProductMeasure b =
          ENNReal.ofReal (w k * b) := by
      have hmap := lintegral_map (μ := gammaSeqProductMeasure b)
        (f := fun x : ℝ ↦ ENNReal.ofReal (w k * max x 0))
        (g := fun g : ℕ → ℝ ↦ g k) (by fun_prop) (measurable_pi_apply k)
      rw [gammaSeqProductMeasure_def,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ gammaMeasure b 1) k] at hmap
      rw [gammaSeqProductMeasure_def, ← hmap]
      exact lintegral_ofReal_mul_max_gammaMeasure hb (hw k)
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hw k) hb.le)
      (hsum.mul_right b)).symm
  have hae_fin :
      ∀ᵐ g ∂gammaSeqProductMeasure b,
        (∑' k : ℕ, ENNReal.ofReal (w k * max (g k) 0)) < ⊤ :=
    ae_lt_top hmeas_sum (hlint ▸ ENNReal.ofReal_ne_top)
  filter_upwards [ae_pos_gammaSeqProductMeasure hb, hae_fin] with g hg_pos hg_fin
  have hsumm_g : Summable (fun k ↦ w k * g k) := by
    refine (ENNReal.summable_toReal hg_fin.ne).congr fun k ↦ ?_
    rw [max_eq_left (hg_pos k).le, ENNReal.toReal_ofReal (mul_nonneg (hw k) (hg_pos k).le)]
  have hsum_eq : gammaSeriesSum w g = ∑' k, w k * g k := by
    rw [gammaSeriesSum_apply]
    have htsum_eq : ∑' k : ℕ, ENNReal.ofReal (w k * max (g k) 0) =
        ENNReal.ofReal (∑' k, w k * g k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hw k) (hg_pos k).le) hsumm_g]
      exact tsum_congr fun k ↦ by rw [max_eq_left (hg_pos k).le]
    rw [htsum_eq, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (hw k) (hg_pos k).le)]
  exact ⟨hg_pos, hsumm_g, hsum_eq⟩

/-- When `0 < b`, `∀ k, 0 ≤ w k`, `Summable w`, and at least one weight `w k` is strictly positive,
`infiniteGammaSeriesMeasure b w` is almost surely strictly positive. -/
theorem ae_pos_infiniteGammaSeriesMeasure {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) (hpos : ∃ k, 0 < w k) :
    ∀ᵐ x ∂infiniteGammaSeriesMeasure b w, 0 < x := by
  obtain ⟨k₀, hk₀⟩ := hpos
  rw [infiniteGammaSeriesMeasure_def, ae_map_iff (measurable_gammaSeriesSum w).aemeasurable
    measurableSet_Ioi]
  filter_upwards [ae_summable_gammaSeqProductMeasure hb hw hsum] with g ⟨hg_pos, hsumm_g, hsum_eq⟩
  change 0 < gammaSeriesSum w g
  rw [hsum_eq]
  exact hsumm_g.tsum_pos (fun k ↦ mul_nonneg (hw k) (hg_pos k).le) k₀ (mul_pos hk₀ (hg_pos k₀))

private lemma hasProd_one_add_mul_rpow_neg {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : Summable w) {t : ℝ} (ht : 0 ≤ t) :
    HasProd (fun k : ℕ ↦ (1 + t * w k) ^ (-b)) (Real.exp (∑' k, -b * Real.log (1 + t * w k))) := by
  have hpos_base (k : ℕ) : 0 < 1 + t * w k := by linarith [mul_nonneg ht (hw k)]
  have hsumm_log : Summable (fun k : ℕ ↦ -b * Real.log (1 + t * w k)) := by
    refine (hsum.mul_left (b * t)).of_norm_bounded fun k ↦ ?_
    have hlog_nn : 0 ≤ Real.log (1 + t * w k) :=
      Real.log_nonneg (by linarith [mul_nonneg ht (hw k)])
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hb, abs_of_nonneg hlog_nn]
    calc b * Real.log (1 + t * w k)
        ≤ b * (t * w k) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (hpos_base k)]) hb.le
      _ = b * t * w k := by ring
  refine Real.hasProd_of_hasSum_log (fun k ↦ Real.rpow_pos_of_pos (hpos_base k) (-b)) ?_
  refine hsumm_log.hasSum.congr_fun fun k ↦ ?_
  rw [Real.log_rpow (hpos_base k)]

/-- **Exact Laplace transform of `infiniteGammaSeriesMeasure b w`**: for `0 < b`, nonnegative
summable weights `w`, and `0 ≤ t`,
`∫ x, Real.exp (-(t * x)) ∂infiniteGammaSeriesMeasure b w = ∏' k, (1 + t * w k) ^ (-b)`. -/
theorem integral_exp_neg_mul_infiniteGammaSeriesMeasure {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x)) ∂infiniteGammaSeriesMeasure b w =
      ∏' k : ℕ, (1 + t * w k) ^ (-b) := by
  have hprob_gamma : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb one_pos
  have hprob_seq := isProbabilityMeasure_gammaSeqProductMeasure hb
  rw [infiniteGammaSeriesMeasure_def, integral_map (measurable_gammaSeriesSum w).aemeasurable
    (by fun_prop)]
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N g ↦ ∑ k ∈ Finset.range N, w k * max (g k) 0
  have hmeas_S (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).max measurable_const)
  have hS_bound (N : ℕ) (g : ℕ → ℝ) : ‖Real.exp (-(t * S N g))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg ht (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (le_max_right _ _))
  have hS_tendsto :
      ∀ᵐ g ∂gammaSeqProductMeasure b,
        Tendsto (fun N ↦ Real.exp (-(t * S N g))) atTop
          (𝓝 (Real.exp (-(t * gammaSeriesSum w g)))) := by
    filter_upwards [ae_summable_gammaSeqProductMeasure hb hw hsum] with g ⟨hg_pos, hsumm_g, hsum_eq⟩
    have hS_eq (N : ℕ) : S N g = ∑ k ∈ Finset.range N, w k * g k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [max_eq_left (hg_pos k).le]
    have hlim_S : Tendsto (fun N ↦ S N g) atTop (𝓝 (gammaSeriesSum w g)) := by
      simp_rw [hS_eq, hsum_eq]
      exact hsumm_g.hasSum.tendsto_sum_nat
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).tendsto _).comp
      hlim_S
  have hlhs_tendsto :
      Tendsto (fun N ↦ ∫ g, Real.exp (-(t * S N g)) ∂gammaSeqProductMeasure b) atTop
        (𝓝 (∫ g, Real.exp (-(t * gammaSeriesSum w g)) ∂gammaSeqProductMeasure b)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmeas_S N)).neg).aestronglyMeasurable)
      (integrable_const 1) (fun N ↦ ae_of_all _ (hS_bound N)) hS_tendsto
  have hind_coord : iIndepFun (fun k (g : ℕ → ℝ) ↦ g k) (gammaSeqProductMeasure b) := by
    rw [gammaSeqProductMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gammaMeasure b 1)
  have hN_eq (N : ℕ) :
      ∫ g, Real.exp (-(t * S N g)) ∂gammaSeqProductMeasure b =
        ∏ k ∈ Finset.range N, (1 + t * w k) ^ (-b) := by
    let f : ℕ → ℝ → ℝ := fun k x ↦ Real.exp (-(t * w k * max x 0))
    have hexp_prod (g : ℕ → ℝ) :
        Real.exp (-(t * S N g)) = ∏ k : Finset.range N, f k.1 (g k.1) := by
      simp only [S, f, Finset.mul_sum, ← mul_assoc]
      rw [← Finset.sum_neg_distrib, Real.exp_sum,
        ← Finset.prod_coe_sort (Finset.range N) (fun k ↦ Real.exp (-(t * w k * max (g k) 0)))]
    simp_rw [hexp_prod]
    have hind_sub : iIndepFun (fun k : Finset.range N ↦ fun g : ℕ → ℝ ↦ f k.1 (g k.1))
        (gammaSeqProductMeasure b) :=
      (hind_coord.precomp Subtype.coe_injective).comp (fun k ↦ f k.1) fun k ↦
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.max measurable_const)).neg
    have hprod_int := hind_sub.integral_fun_prod_eq_prod_integral fun k ↦
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_pi_apply k.1).max measurable_const)).neg
      ).aestronglyMeasurable
    rw [hprod_int,
      Finset.prod_coe_sort (Finset.range N)
        (fun k ↦ ∫ x : ℕ → ℝ, f k (x k) ∂gammaSeqProductMeasure b)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hmap_k : (gammaSeqProductMeasure b).map (fun g : ℕ → ℝ ↦ g k) = gammaMeasure b 1 := by
      rw [gammaSeqProductMeasure_def,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ gammaMeasure b 1) k]
    have h_int_k :
        ∫ g, f k (g k) ∂gammaSeqProductMeasure b =
          ∫ x, Real.exp (-(t * w k * max x 0)) ∂gammaMeasure b 1 := by
      rw [← hmap_k, integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
    rw [h_int_k]
    have hae_k :
        (fun x : ℝ ↦ Real.exp (-(t * w k * max x 0))) =ᵐ[gammaMeasure b 1]
          fun x ↦ Real.exp (-(t * w k * x)) := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure b 1] with x hx
      rw [max_eq_left hx.le]
    rw [integral_congr_ae hae_k]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hb one_pos
      (t := -(t * w k)) (by linarith [mul_nonneg ht (hw k)])
    rw [mgf] at hmgf
    simp only [id_eq, neg_mul, div_one, sub_neg_eq_add] at hmgf
    simpa only [neg_mul, mul_assoc] using hmgf
  have hrhs_tendsto :
      Tendsto (fun N ↦ ∏ k ∈ Finset.range N, (1 + t * w k) ^ (-b)) atTop
        (𝓝 (∏' k : ℕ, (1 + t * w k) ^ (-b))) :=
    (hasProd_one_add_mul_rpow_neg hb hw hsum ht).tprod_eq ▸
      (hasProd_one_add_mul_rpow_neg hb hw hsum ht).tendsto_prod_nat
  simp_rw [hN_eq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- Bridge from `integral_exp_neg_mul_infiniteGammaSeriesMeasure` to `L ^ (-b)` whenever
`HasProd (fun k ↦ 1 + t * w k) L` and `0 < L`. -/
theorem integral_exp_neg_mul_infiniteGammaSeriesMeasure_eq_rpow_neg {b : ℝ} (hb : 0 < b)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L)
    (hprod : HasProd (fun k : ℕ ↦ 1 + t * w k) L) :
    ∫ x, Real.exp (-(t * x)) ∂infiniteGammaSeriesMeasure b w = L ^ (-b) := by
  have hpow : HasProd (fun k : ℕ ↦ (1 + t * w k) ^ (-b)) (L ^ (-b)) := by
    rw [HasProd]
    have hfun : (fun s : Finset ℕ ↦ ∏ k ∈ s, (1 + t * w k) ^ (-b)) =
        fun s : Finset ℕ ↦ (∏ k ∈ s, (1 + t * w k)) ^ (-b) := funext fun s ↦
      Real.finsetProd_rpow s (fun k ↦ 1 + t * w k)
        (fun k _ ↦ by linarith [mul_nonneg ht (hw k)]) (-b)
    rw [hfun]
    exact (Real.continuousAt_rpow_const L (-b) (Or.inl hL.ne')).tendsto.comp hprod
  rw [integral_exp_neg_mul_infiniteGammaSeriesMeasure hb hw hsum ht, hpow.tprod_eq]

/-- **Convolution factorization of `infiniteGammaSeriesMeasure`**: splitting index `0` from
`Nat.succ` expresses `infiniteGammaSeriesMeasure b w` as the additive convolution of a rescaled
Gamma law `gammaMeasure b (w 0)⁻¹` and `infiniteGammaSeriesMeasure b (fun k ↦ w (k + 1))`. -/
theorem infiniteGammaSeriesMeasure_eq_gammaMeasure_conv {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) (hw0 : 0 < w 0) :
    infiniteGammaSeriesMeasure b w =
      gammaMeasure b (w 0)⁻¹ ∗ infiniteGammaSeriesMeasure b (fun k ↦ w (k + 1)) := by
  have hprob_gamma : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb one_pos
  have hprob_seq := isProbabilityMeasure_gammaSeqProductMeasure hb
  let P : Measure (ℕ → ℝ) := gammaSeqProductMeasure b
  let X₀ : (ℕ → ℝ) → ℝ := fun g ↦ w 0 * g 0
  let Y : (ℕ → ℝ) → ℝ := fun g ↦ gammaSeriesSum (fun k ↦ w (k + 1)) (fun k ↦ g (k + 1))
  have hX₀ : Measurable X₀ := measurable_const.mul (measurable_pi_apply 0)
  have hY : Measurable Y :=
    (measurable_gammaSeriesSum _).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  have hae_split : gammaSeriesSum w =ᵐ[P] fun g ↦ X₀ g + Y g := by
    filter_upwards [ae_summable_gammaSeqProductMeasure hb hw hsum] with g ⟨hg_pos, hsumm_g, hsum_eq⟩
    have hsumm_tail : Summable (fun k ↦ w (k + 1) * g (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsumm_g
    have hY_eq : Y g = ∑' k, w (k + 1) * g (k + 1) := by
      simp only [Y, gammaSeriesSum_apply]
      have htsum_eq :
          ∑' k : ℕ, ENNReal.ofReal (w (k + 1) * max (g (k + 1)) 0) =
            ENNReal.ofReal (∑' k, w (k + 1) * g (k + 1)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hw (k + 1)) (hg_pos (k + 1)).le)
          hsumm_tail]
        exact tsum_congr fun k ↦ by rw [max_eq_left (hg_pos (k + 1)).le]
      rw [htsum_eq, ENNReal.toReal_ofReal
        (tsum_nonneg fun k ↦ mul_nonneg (hw (k + 1)) (hg_pos (k + 1)).le)]
    rw [hsum_eq, hsumm_g.tsum_eq_zero_add, hY_eq]
  have hind : IndepFun X₀ Y P := by
    have hres :
        IndepFun (fun g : ℕ → ℝ ↦ ({0} : Set ℕ).domRestrict g)
          (fun g : ℕ → ℝ ↦ ({0} : Set ℕ)ᶜ.domRestrict g) P :=
      TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ gammaMeasure b 1)
        disjoint_compl_right
    have hφ :
        Measurable (fun y : ↥({0} : Set ℕ) → ℝ ↦ w 0 * y ⟨0, Set.mem_singleton 0⟩) :=
      measurable_const.mul
        (measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ↥({0} : Set ℕ)))
    have hψ :
        Measurable (fun y : ↥({0} : Set ℕ)ᶜ → ℝ ↦
          gammaSeriesSum (fun k ↦ w (k + 1))
            (fun k ↦ y ⟨k + 1, Set.mem_compl_singleton_iff.mpr (Nat.succ_ne_zero k)⟩)) :=
      (measurable_gammaSeriesSum _).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)
    exact hres.comp hφ hψ
  have hmap_add : P.map (fun g ↦ X₀ g + Y g) = P.map X₀ ∗ P.map Y :=
    hind.map_add_eq_map_conv_map hX₀ hY
  have hmap_X₀ : P.map X₀ = gammaMeasure b (w 0)⁻¹ := by
    have hcomp : X₀ = (fun x : ℝ ↦ w 0 * x) ∘ (fun g : ℕ → ℝ ↦ g 0) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul (w 0)) (measurable_pi_apply 0)]
    have heval : P.map (fun g : ℕ → ℝ ↦ g 0) = gammaMeasure b 1 := by
      dsimp only [P]
      rw [gammaSeqProductMeasure_def,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ gammaMeasure b 1) 0]
    rw [heval, TauCeti.Probability.gammaMeasure_map_const_mul hw0, one_div]
  have hmap_Y : P.map Y = infiniteGammaSeriesMeasure b (fun k ↦ w (k + 1)) := by
    have hcomp : Y = gammaSeriesSum (fun k ↦ w (k + 1)) ∘ (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_gammaSeriesSum _)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))]
    dsimp only [P]
    rw [gammaSeqProductMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
    rfl
  rw [infiniteGammaSeriesMeasure_def, Measure.map_congr hae_split, hmap_add, hmap_X₀, hmap_Y]

/-- **Absolute continuity of `infiniteGammaSeriesMeasure b w`**: when `0 < b`, `∀ k, 0 ≤ w k`,
`Summable w`, and `0 < w 0`, `infiniteGammaSeriesMeasure b w` is absolutely continuous with respect
to Lebesgue measure `volume`. -/
theorem infiniteGammaSeriesMeasure_absolutelyContinuous_volume {b : ℝ} (hb : 0 < b) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hsum : Summable w) (hw0 : 0 < w 0) :
    infiniteGammaSeriesMeasure b w ≪ volume := by
  have hprob1 := isProbabilityMeasure_gammaMeasure hb (inv_pos.mpr hw0)
  have hprob2 := isProbabilityMeasure_infiniteGammaSeriesMeasure hb (fun k ↦ w (k + 1))
  rw [infiniteGammaSeriesMeasure_eq_gammaMeasure_conv hb hw hsum hw0, Measure.conv_comm]
  have hgamma_ac : gammaMeasure b (w 0)⁻¹ ≪ volume := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous _ _
  exact Measure.conv_absolutelyContinuous hgamma_ac

/-! ### Part 3: Concrete non-vacuity and sharpness witnesses -/

/-- Pólya–Gamma `PG(b, 0)` specialization: for `0 < b` and `0 ≤ t`, the infinite weighted Gamma
series with weights `w k = 1 / (2 * π ^ 2 * (k + 1 / 2) ^ 2)` has Laplace transform
`(Real.cosh √(t / 2)) ^ (-b)`. -/
theorem integral_exp_neg_mul_polyaGammaZero {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x)) ∂infiniteGammaSeriesMeasure b
        (fun k : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) =
      (Real.cosh √(t / 2)) ^ (-b) := by
  let w : ℕ → ℝ := fun k ↦ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by positivity
  have hw_sum : Summable w := by
    have hs : Summable (fun k : ℕ ↦ (2 / Real.pi ^ 2) / ((k : ℝ) + 1) ^ 2) := by
      refine (summable_pow_div_add (2 / Real.pi ^ 2) 2 1 Nat.one_lt_two).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      rfl
    refine hs.of_nonneg_of_le hw_nn fun k ↦ ?_
    simp only [w]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlin : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    have hrhs :
        (2 / Real.pi ^ 2) * (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) =
          (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp [Real.pi_ne_zero]
    exact (by simpa using hsq : 1 * ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2).trans_eq hrhs.symm
  refine integral_exp_neg_mul_infiniteGammaSeriesMeasure_eq_rpow_neg hb hw_nn hw_sum ht
    (Real.cosh_pos _) ?_
  refine (Real.hasProd_cosh_sqrt_div_two ht).congr_fun fun k ↦ ?_
  simp only [w]
  ring

/-- Lévy-area / Bessel specialization: for `0 < b` and `0 ≤ t`, the infinite weighted Gamma series
with weights `w k = 1 / (2 * π ^ 2 * (k + 1) ^ 2)` has Laplace transform
`(dslope Real.sinh 0 √(t / 2)) ^ (-b)` (matching `(Real.sinh √(t / 2) / √(t / 2)) ^ (-b)` for
`t > 0` and `1` at `t = 0`). -/
theorem integral_exp_neg_mul_levyAreaWeights {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * x)) ∂infiniteGammaSeriesMeasure b
        (fun k : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)) =
      (dslope Real.sinh 0 √(t / 2)) ^ (-b) := by
  let w : ℕ → ℝ := fun k ↦ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by positivity
  have hw_sum : Summable w := by
    have hs : Summable (fun k : ℕ ↦ (1 / (2 * Real.pi ^ 2)) / ((k : ℝ) + 1) ^ 2) := by
      refine (summable_pow_div_add (1 / (2 * Real.pi ^ 2)) 2 1 Nat.one_lt_two).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      rfl
    refine hs.congr fun k ↦ ?_
    simp only [w]
    field_simp [Real.pi_ne_zero]
  refine integral_exp_neg_mul_infiniteGammaSeriesMeasure_eq_rpow_neg hb hw_nn hw_sum ht
    (dslope_sinh_zero_pos _) ?_
  refine (hasProd_dslope_sinh_zero_sqrt_div_two ht).congr_fun fun k ↦ ?_
  simp only [w]
  ring

/-- Sharpness witness for non-summable weights: for constant weights `w = 1` and any `0 < b`,
the series diverges almost surely, so `gammaSeriesSum (fun _ ↦ 1) = 0` almost surely and
`infiniteGammaSeriesMeasure b (fun _ ↦ 1) = Measure.dirac 0`. -/
theorem infiniteGammaSeriesMeasure_const_one {b : ℝ} (hb : 0 < b) :
    infiniteGammaSeriesMeasure b (fun _ ↦ 1) = Measure.dirac 0 := by
  have hprob_gamma : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb one_pos
  have hprob_seq := isProbabilityMeasure_gammaSeqProductMeasure hb
  have hp_lt : (gammaMeasure b 1) (Set.Iic 1) < 1 := by
    have hpos : 0 < (gammaMeasure b 1) (Set.Ioi 1) := by
      have h2_mem : (2 : ℝ) ∈ (gammaMeasure b 1).support := by
        rw [TauCeti.Probability.support_gammaMeasure hb one_pos]
        exact Set.mem_Ici.mpr (by norm_num)
      exact (Measure.mem_support_iff_forall 2).mp h2_mem _ (isOpen_Ioi.mem_nhds (by norm_num))
    have hsum1 : (gammaMeasure b 1) (Set.Iic 1) + (gammaMeasure b 1) (Set.Ioi 1) = 1 := by
      rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, measure_univ]
    have hle1 : (gammaMeasure b 1) (Set.Iic 1) ≤ 1 := prob_le_one
    by_contra hnot
    have heq1 : (gammaMeasure b 1) (Set.Iic 1) = 1 := le_antisymm hle1 (not_lt.mp hnot)
    rw [heq1] at hsum1
    have hzero : (gammaMeasure b 1) (Set.Ioi 1) = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum1.trans (add_zero 1).symm)
    exact hpos.ne' hzero
  have hae_not_summ :
      ∀ᵐ g ∂gammaSeqProductMeasure b, ¬ Summable (fun k : ℕ ↦ max (g k) 0) := by
    have hsub :
        {g : ℕ → ℝ | Summable (fun k : ℕ ↦ max (g k) 0)} ⊆
          ⋃ m : ℕ, ⋂ N : ℕ, {g : ℕ → ℝ | ∀ k ∈ Finset.Ico m (m + N), g k ≤ 1} := by
      intro g hg
      have htend : Tendsto (fun k : ℕ ↦ max (g k) 0) atTop (𝓝 0) := hg.tendsto_atTop_zero
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
      refine Set.mem_iUnion.mpr ⟨m, Set.mem_iInter.mpr fun N k hk ↦ ?_⟩
      have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1
      have hle : max (g k) 0 ≤ 1 := by
        have hlt : |max (g k) 0| < 1 := by simpa [Real.dist_eq] using hm k hk_ge
        exact (abs_lt.mp hlt).2.le
      exact (le_max_left _ _).trans hle
    have hnull_m (m : ℕ) :
        gammaSeqProductMeasure b
            (⋂ N : ℕ, {g : ℕ → ℝ | ∀ k ∈ Finset.Ico m (m + N), g k ≤ 1}) = 0 := by
      refine le_antisymm ?_ bot_le
      have hpow_lim : Tendsto (fun N : ℕ ↦ ((gammaMeasure b 1) (Set.Iic 1)) ^ N) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt
      refine ge_of_tendsto hpow_lim (Eventually.of_forall fun N ↦ ?_)
      have hN_le :
          gammaSeqProductMeasure b (⋂ M : ℕ, {g : ℕ → ℝ | ∀ k ∈ Finset.Ico m (m + M), g k ≤ 1}) ≤
            gammaSeqProductMeasure b {g : ℕ → ℝ | ∀ k ∈ Finset.Ico m (m + N), g k ≤ 1} :=
        measure_mono (Set.iInter_subset _ N)
      have hset_eq :
          {g : ℕ → ℝ | ∀ k ∈ Finset.Ico m (m + N), g k ≤ 1} =
            (Finset.Ico m (m + N) : Set ℕ).pi (fun _ ↦ Set.Iic 1) := by
        ext g
        simp [Set.mem_pi]
      have hcyl :
          gammaSeqProductMeasure b {g : ℕ → ℝ | ∀ k ∈ Finset.Ico m (m + N), g k ≤ 1} =
            ((gammaMeasure b 1) (Set.Iic 1)) ^ N := by
        rw [hset_eq, gammaSeqProductMeasure_def,
          Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Iic),
          Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
      exact hcyl ▸ hN_le
    simp only [ae_iff, not_not]
    exact measure_mono_null hsub (measure_iUnion_null hnull_m)
  have hae_zero : gammaSeriesSum (fun _ ↦ 1) =ᵐ[gammaSeqProductMeasure b] fun _ ↦ 0 := by
    filter_upwards [hae_not_summ] with g hg
    by_cases hfin : (∑' k : ℕ, ENNReal.ofReal (1 * max (g k) 0)) = ⊤
    · simp only [gammaSeriesSum_apply]
      rw [show (∑' k : ℕ, ENNReal.ofReal (1 * max (g k) 0)) = ⊤ from hfin, ENNReal.toReal_top]
    · exfalso
      apply hg
      refine (ENNReal.summable_toReal hfin).congr fun k ↦ ?_
      rw [one_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
  rw [infiniteGammaSeriesMeasure_def, Measure.map_congr hae_zero, Measure.map_const,
    measure_univ, one_smul]

/-- `infiniteGammaSeriesMeasure 1 (fun _ ↦ 1)` is not absolutely continuous with respect to
Lebesgue measure `volume`, demonstrating the necessity of `Summable w`. -/
theorem not_absolutelyContinuous_infiniteGammaSeriesMeasure_const_one :
    ¬ (infiniteGammaSeriesMeasure 1 (fun _ ↦ 1) ≪ volume) := by
  rw [infiniteGammaSeriesMeasure_const_one one_pos]
  intro hac
  have h : (Measure.dirac (0 : ℝ)) {0} = 0 := hac (Real.volume_singleton (a := (0 : ℝ)))
  simp at h

end ProbabilityTheory
