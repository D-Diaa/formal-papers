module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Power-Series Tail Integrals and Integral-Comparison Sum Bounds

This module develops the closed-form improper tail integral
`Real.logPowerIntegralTail a b s = (Real.log (a * b) * s + 1) / (s ^ 2 * b ^ s)` for the
logarithmic power-law integrand `x ↦ Real.log (a * x) / x ^ (s + 1)` on `(b, ∞)`, together with its
exact antiderivative, integrability and improper integral evaluation, sharp antitonicity thresholds,
finite-horizon and uniform discrete sum upper bounds, strict monotonicity in the exponent `s`, and
sharpness counterexamples.

## Main declarations

* `Real.logPowerIntegralTail`, `Real.logPowerIntegralTail_def`,
  `Real.logPowerIntegralTail_one_right`, `Real.logPowerIntegralTail_zero_right`,
  `Real.logPowerIntegralTail_eq_add`, `Real.logPowerIntegralTail_pos`,
  `Real.logPowerIntegralTail_nonneg`: explicit closed-form tail integral function
  `(Real.log (a * b) * s + 1) / (s ^ 2 * b ^ s)` and its algebraic and positivity API.
* `Real.hasDerivAt_neg_logPowerIntegralTail`, `Real.tendsto_logPowerIntegralTail_atTop`,
  `Real.intervalIntegral_log_mul_div_rpow`, `Real.integrableOn_log_mul_div_rpow_Ioi`,
  `Real.integral_Ioi_log_mul_div_rpow`: exact antiderivative, vanishing at `atTop`, finite-interval
  FTC evaluation, improper integrability on `(b, ∞)`, and exact improper integral evaluation for all
  `0 < a`, `0 < b`, and `0 < s`.
* `Real.hasDerivAt_log_mul_div_rpow`, `Real.antitoneOn_log_mul_div_rpow`,
  `Real.antitoneOn_log_mul_div_rpow_Ici_two`: derivative formula and sharp antitonicity of
  `x ↦ Real.log (a * x) / x ^ (s + 1)` on `[x₀, ∞)` under `1 ≤ (s + 1) * Real.log (a * x₀)`, with
  specialization to `[2, ∞)` for `1 ≤ a` and `1 ≤ s`.
* `Real.sum_Icc_succ_log_mul_div_rpow_le_sub`, `Real.sum_Icc_succ_log_mul_div_rpow_le`,
  `Real.log_add_sum_Icc_three_log_mul_div_rpow_le`, `Real.sum_Icc_one_log_mul_div_rpow_le`,
  `Real.sum_Icc_one_log_mul_div_rpow_le_of_one_le`,
  `Real.sum_Icc_one_log_mul_div_rpow_le_tail_one`, `Real.summable_log_mul_div_rpow`: integral
  comparison bounds for finite partial sums (including the exact bound on `{1} ∪ [3, T]`, the
  complete bound retaining the `t = 2` term, and the `[1, ∞)` bound when `1 ≤ (s + 1) * log a`) and
  summability of the shifted logarithmic power series.
* `Real.strictAntiOn_logPowerIntegralTail`, `Real.logPowerIntegralTail_lt_of_lt`,
  `Real.logPowerIntegralTail_le_of_le`: strict antitonicity of `s ↦ Real.logPowerIntegralTail a b s`
  on `(0, ∞)` whenever `1 ≤ a * b` and `1 ≤ b`.
* `Real.logPowerIntegralTail_two_two_three`, `Real.logPowerIntegralTail_two_two_three_pos`,
  `Real.log_add_logPowerIntegralTail_two_two_three_lt_sum_Icc`,
  `Real.not_sum_Icc_log_mul_div_rpow_le_log_add_tail_two`: concrete numerical evaluation and
  sharpness counterexample demonstrating that omitting the `t = 2` term breaks the `[2, ∞)` tail
  bound at `a = 2`, `s = 3`, `T = 2`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Real

/-! ### Closed-form tail integral function -/

section TailFunction

/-- Closed-form value of the improper tail integral
`∫ x in Set.Ioi b, Real.log (a * x) / x ^ (s + 1)`, given explicitly by
`(Real.log (a * b) * s + 1) / (s ^ 2 * b ^ s)`. -/
noncomputable def logPowerIntegralTail (a b s : ℝ) : ℝ :=
  (Real.log (a * b) * s + 1) / (s ^ 2 * b ^ s)

/-- Unfolding equation for `Real.logPowerIntegralTail`. -/
theorem logPowerIntegralTail_def (a b s : ℝ) :
    logPowerIntegralTail a b s = (Real.log (a * b) * s + 1) / (s ^ 2 * b ^ s) := by
  rfl

/-- Evaluation of `Real.logPowerIntegralTail` at lower endpoint `b = 1`. -/
@[simp, grind =]
theorem logPowerIntegralTail_one_right (a s : ℝ) :
    logPowerIntegralTail a 1 s = (Real.log a * s + 1) / s ^ 2 := by
  simp [logPowerIntegralTail]

/-- At exponent `s = 0`, the totalized value `Real.logPowerIntegralTail a b 0` equals `0`. -/
@[simp, grind =]
theorem logPowerIntegralTail_zero_right (a b : ℝ) :
    logPowerIntegralTail a b 0 = 0 := by
  simp [logPowerIntegralTail]

/-- Additive decomposition of `Real.logPowerIntegralTail a b s` into its logarithmic and
reciprocal-power parts. -/
theorem logPowerIntegralTail_eq_add (a b s : ℝ) :
    logPowerIntegralTail a b s =
      Real.log (a * b) / (s * b ^ s) + 1 / (s ^ 2 * b ^ s) := by
  rw [logPowerIntegralTail_def]
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hb : b ^ s = 0
  · simp [hb]
  field_simp

/-- Positivity of `Real.logPowerIntegralTail a b s` when `1 ≤ a * b`, `0 < b`, and `0 < s`. -/
theorem logPowerIntegralTail_pos {a b s : ℝ} (hab : 1 ≤ a * b) (hb : 0 < b) (hs : 0 < s) :
    0 < logPowerIntegralTail a b s := by
  rw [logPowerIntegralTail_def]
  have hlog : 0 ≤ Real.log (a * b) := Real.log_nonneg hab
  have hnum : 0 < Real.log (a * b) * s + 1 := by nlinarith
  have hden : 0 < s ^ 2 * b ^ s := mul_pos (sq_pos_of_pos hs) (Real.rpow_pos_of_pos hb s)
  exact div_pos hnum hden

/-- Nonnegativity of `Real.logPowerIntegralTail a b s` when `1 ≤ a * b`, `0 ≤ b`, and `0 ≤ s`. -/
theorem logPowerIntegralTail_nonneg {a b s : ℝ} (hab : 1 ≤ a * b) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    0 ≤ logPowerIntegralTail a b s := by
  rw [logPowerIntegralTail_def]
  have hlog : 0 ≤ Real.log (a * b) := Real.log_nonneg hab
  have hnum : 0 ≤ Real.log (a * b) * s + 1 := by nlinarith
  have hden : 0 ≤ s ^ 2 * b ^ s := mul_nonneg (sq_nonneg s) (Real.rpow_nonneg hb s)
  exact div_nonneg hnum hden

end TailFunction

/-! ### Exact antiderivative and improper integral evaluation -/

section IntegralEvaluation

private lemma hasDerivAt_log_mul_const {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.log (a * y)) x⁻¹ x := by
  have hax : a * x ≠ 0 := (mul_pos ha hx).ne'
  have hmul : HasDerivAt (fun y ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hcomp : HasDerivAt (fun y ↦ Real.log (a * y)) ((a * x)⁻¹ * a) x :=
    (Real.hasDerivAt_log hax).comp x hmul
  refine hcomp.congr_deriv ?_
  field_simp [ha.ne', hx.ne']

/-- Exact antiderivative of `x ↦ Real.log (a * x) / x ^ (s + 1)` on `(0, ∞)`: for `0 < a`,
`0 < x`, and `s ≠ 0`, `y ↦ -Real.logPowerIntegralTail a y s` has derivative
`Real.log (a * x) / x ^ (s + 1)` at `x`. -/
theorem hasDerivAt_neg_logPowerIntegralTail {a x s : ℝ} (ha : 0 < a) (hx : 0 < x) (hs : s ≠ 0) :
    HasDerivAt (fun y ↦ -logPowerIntegralTail a y s) (Real.log (a * x) / x ^ (s + 1)) x := by
  have hlog : HasDerivAt (fun y ↦ Real.log (a * y)) x⁻¹ x := hasDerivAt_log_mul_const ha hx
  have hnum : HasDerivAt (fun y ↦ Real.log (a * y) * s + 1) (x⁻¹ * s) x :=
    (hlog.mul_const s).add_const 1
  have hrpow : HasDerivAt (fun y ↦ y ^ s) (s * x ^ (s - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inl hx.ne')
  have hden : HasDerivAt (fun y ↦ s ^ 2 * y ^ s) (s ^ 2 * (s * x ^ (s - 1))) x :=
    hrpow.const_mul (s ^ 2)
  have hden_ne : s ^ 2 * x ^ s ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hs) (Real.rpow_pos_of_pos hx s).ne'
  have hquot :
      HasDerivAt (fun y ↦ -logPowerIntegralTail a y s)
        (-((x⁻¹ * s * (s ^ 2 * x ^ s) -
            (Real.log (a * x) * s + 1) * (s ^ 2 * (s * x ^ (s - 1)))) /
            (s ^ 2 * x ^ s) ^ 2)) x := by
    refine ((hnum.div hden hden_ne).neg).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [logPowerIntegralTail_def]
  refine hquot.congr_deriv ?_
  have hxs_pos : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have hpow_sub : x ^ (s - 1) = x ^ s / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hpow_add : x ^ (s + 1) = x ^ s * x := by
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [hpow_sub, hpow_add]
  field_simp [hs, hx.ne', hxs_pos.ne']
  ring

/-- For `0 < a` and `0 < s`, the tail integral function `x ↦ Real.logPowerIntegralTail a x s`
vanishes as `x → ∞`. -/
theorem tendsto_logPowerIntegralTail_atTop {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Tendsto (fun x ↦ logPowerIntegralTail a x s) atTop (𝓝 0) := by
  have hinv_rpow : Tendsto (fun x : ℝ ↦ (x ^ s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hs)
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ s) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log a / s) * (x ^ s)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv_rpow.const_mul (Real.log a / s)
  have h2 : Tendsto (fun x : ℝ ↦ s⁻¹ * (Real.log x / x ^ s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlog_div.const_mul s⁻¹
  have h3 : Tendsto (fun x : ℝ ↦ (s ^ 2)⁻¹ * (x ^ s)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv_rpow.const_mul (s ^ 2)⁻¹
  have hsum :
      Tendsto
        (fun x : ℝ ↦
          (Real.log a / s) * (x ^ s)⁻¹ + s⁻¹ * (Real.log x / x ^ s) + (s ^ 2)⁻¹ * (x ^ s)⁻¹)
        atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [logPowerIntegralTail_eq_add, Real.log_mul ha.ne' hx.ne']
  field_simp [hs.ne', (Real.rpow_pos_of_pos hx s).ne']

/-- Exact finite-interval evaluation of `∫ x in b..c, Real.log (a * x) / x ^ (s + 1)` via its
antiderivative `-Real.logPowerIntegralTail a · s` for `0 < a`, `0 < b`, `b ≤ c`, and `s ≠ 0`. -/
theorem intervalIntegral_log_mul_div_rpow {a b c s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) (hs : s ≠ 0) :
    ∫ x in b..c, Real.log (a * x) / x ^ (s + 1) =
      logPowerIntegralTail a b s - logPowerIntegralTail a c s := by
  have hderiv :
      ∀ x ∈ Set.uIcc b c,
        HasDerivAt (fun y ↦ -logPowerIntegralTail a y s) (Real.log (a * x) / x ^ (s + 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hbc] at hx
    exact hasDerivAt_neg_logPowerIntegralTail ha (hb.trans_le hx.1) hs
  have hcont : ContinuousOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.uIcc b c) := by
    rw [Set.uIcc_of_le hbc]
    intro x hx
    have hx_pos : 0 < x := hb.trans_le hx.1
    have hlog_c : ContinuousAt (fun y ↦ Real.log (a * y)) x :=
      (Real.continuousAt_log (mul_pos ha hx_pos).ne').comp
        (continuousAt_const.mul continuousAt_id)
    have hrpow_c : ContinuousAt (fun y ↦ y ^ (s + 1)) x :=
      Real.continuousAt_rpow_const x (s + 1) (Or.inl hx_pos.ne')
    exact (hlog_c.div hrpow_c (Real.rpow_pos_of_pos hx_pos (s + 1)).ne').continuousWithinAt
  have hint : IntervalIntegrable (fun x ↦ Real.log (a * x) / x ^ (s + 1)) volume b c :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Improper integrability of `x ↦ Real.log (a * x) / x ^ (s + 1)` on `Set.Ioi b` for all
`0 < a`, `0 < b`, and `0 < s`. -/
theorem integrableOn_log_mul_div_rpow_Ioi {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    IntegrableOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.Ioi b) := by
  let c : ℝ := max b a⁻¹
  have hbc : b ≤ c := le_max_left b a⁻¹
  have hc_pos : 0 < c := hb.trans_le hbc
  have hsplit : Set.Ioi b = Set.Ioc b c ∪ Set.Ioi c := (Set.Ioc_union_Ioi_eq_Ioi hbc).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.Icc b c) := by
      intro x hx
      have hx_pos : 0 < x := hb.trans_le hx.1
      have hlog_c : ContinuousAt (fun y ↦ Real.log (a * y)) x :=
        (Real.continuousAt_log (mul_pos ha hx_pos).ne').comp
          (continuousAt_const.mul continuousAt_id)
      have hrpow_c : ContinuousAt (fun y ↦ y ^ (s + 1)) x :=
        Real.continuousAt_rpow_const x (s + 1) (Or.inl hx_pos.ne')
      exact (hlog_c.div hrpow_c (Real.rpow_pos_of_pos hx_pos (s + 1)).ne').continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine integrableOn_Ioi_deriv_of_nonneg'
      (g := fun y ↦ -logPowerIntegralTail a y s) (l := 0) ?_ ?_ ?_
    · intro x hx
      exact hasDerivAt_neg_logPowerIntegralTail ha (hc_pos.trans_le hx) hs.ne'
    · intro x hx
      have hx_pos : 0 < x := hc_pos.trans hx
      have hax : 1 ≤ a * x := by
        have ha_inv : a⁻¹ ≤ x := (le_max_right b a⁻¹).trans hx.le
        calc
          (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
          _ ≤ a * x := mul_le_mul_of_nonneg_left ha_inv ha.le
      exact div_nonneg (Real.log_nonneg hax) (Real.rpow_pos_of_pos hx_pos (s + 1)).le
    · simpa only [neg_zero] using (tendsto_logPowerIntegralTail_atTop ha hs).neg

/-- Exact improper integral evaluation: for all `0 < a`, `0 < b`, and `0 < s`,
`∫ x in Set.Ioi b, Real.log (a * x) / x ^ (s + 1) = Real.logPowerIntegralTail a b s`. -/
theorem integral_Ioi_log_mul_div_rpow {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫ x in Set.Ioi b, Real.log (a * x) / x ^ (s + 1) = logPowerIntegralTail a b s := by
  have hval :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun y ↦ -logPowerIntegralTail a y s)
      (f' := fun x ↦ Real.log (a * x) / x ^ (s + 1))
      (a := b) (m := 0)
      (fun x hx ↦ hasDerivAt_neg_logPowerIntegralTail ha (hb.trans_le hx) hs.ne')
      (integrableOn_log_mul_div_rpow_Ioi ha hb hs)
      (by simpa only [neg_zero] using (tendsto_logPowerIntegralTail_atTop ha hs).neg)
  linarith

end IntegralEvaluation

/-! ### Antitonicity and discrete sum bounds -/

section AntitonicityAndSums

/-- Derivative of `x ↦ Real.log (a * x) / x ^ (s + 1)` at any `x > 0` for `a > 0`. -/
theorem hasDerivAt_log_mul_div_rpow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun y ↦ Real.log (a * y) / y ^ (s + 1))
      ((1 - (s + 1) * Real.log (a * x)) / x ^ (s + 2)) x := by
  have hlog : HasDerivAt (fun y ↦ Real.log (a * y)) x⁻¹ x := hasDerivAt_log_mul_const ha hx
  have hrpow : HasDerivAt (fun y ↦ y ^ (s + 1)) ((s + 1) * x ^ s) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := s + 1) (Or.inl hx.ne')
    simpa [add_sub_cancel_right] using h
  have hquot := hlog.div hrpow (Real.rpow_pos_of_pos hx (s + 1)).ne'
  refine hquot.congr_deriv ?_
  have hxs_pos : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have hpow1 : x ^ (s + 1) = x ^ s * x := by rw [Real.rpow_add hx, Real.rpow_one]
  have hpow2 : x ^ (s + 2) = x ^ s * x ^ 2 := by
    rw [Real.rpow_add hx, Real.rpow_two]
  rw [hpow1, hpow2]
  field_simp [hx.ne', hxs_pos.ne']

/-- Sharp antitonicity criterion: for `0 < a`, `0 < x₀`, and `-1 < s`, if
`1 ≤ (s + 1) * Real.log (a * x₀)`, then `x ↦ Real.log (a * x) / x ^ (s + 1)` is antitone on
`Set.Ici x₀`. -/
theorem antitoneOn_log_mul_div_rpow {a x₀ s : ℝ}
    (ha : 0 < a) (hx₀ : 0 < x₀) (hs : -1 < s) (hcond : 1 ≤ (s + 1) * Real.log (a * x₀)) :
    AntitoneOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.Ici x₀) := by
  have hderiv :
      ∀ x ∈ Set.Ici x₀,
        HasDerivAt (fun y ↦ Real.log (a * y) / y ^ (s + 1))
          ((1 - (s + 1) * Real.log (a * x)) / x ^ (s + 2)) x :=
    fun x hx ↦ hasDerivAt_log_mul_div_rpow ha (hx₀.trans_le hx) s
  have hcont : ContinuousOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.Ici x₀) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff :
      DifferentiableOn ℝ (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (interior (Set.Ici x₀)) :=
    fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) hcont hdiff fun x hx ↦ ?_
  have hx_mem : x ∈ Set.Ici x₀ := interior_subset hx
  have hx_pos : 0 < x := hx₀.trans_le hx_mem
  rw [(hderiv x hx_mem).deriv]
  have hlog_le : Real.log (a * x₀) ≤ Real.log (a * x) :=
    Real.log_le_log (mul_pos ha hx₀) (mul_le_mul_of_nonneg_left hx_mem ha.le)
  have hnum : 1 - (s + 1) * Real.log (a * x) ≤ 0 := by
    have hmul : (s + 1) * Real.log (a * x₀) ≤ (s + 1) * Real.log (a * x) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum (Real.rpow_pos_of_pos hx_pos (s + 2)).le

private lemma one_le_add_one_mul_log_two_mul {a s : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    1 ≤ (s + 1) * Real.log (2 * a) := by
  have hlog2 : Real.log 2 ≤ Real.log (2 * a) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  nlinarith

/-- For `1 ≤ a` and `1 ≤ s`, the function `x ↦ Real.log (a * x) / x ^ (s + 1)` is antitone on
`Set.Ici 2`. -/
theorem antitoneOn_log_mul_div_rpow_Ici_two {a s : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    AntitoneOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.Ici 2) := by
  refine antitoneOn_log_mul_div_rpow (by linarith) (by norm_num) (by linarith) ?_
  rw [mul_comm a 2]
  exact one_le_add_one_mul_log_two_mul ha hs

private lemma one_le_mul_of_one_le_add_one_mul_log {a x s : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hs : -1 < s) (hcond : 1 ≤ (s + 1) * Real.log (a * x)) :
    1 ≤ a * x := by
  have hlog_pos : 0 < Real.log (a * x) := by nlinarith
  by_contra hlt
  push Not at hlt
  have hlog_nonpos : Real.log (a * x) ≤ 0 := Real.log_nonpos (mul_pos ha hx).le hlt.le
  linarith

/-- Finite-horizon integral comparison bound: for `0 < a`, `0 < s`, `0 < m`, `m ≤ T`, and
`1 ≤ (s + 1) * Real.log (a * m)`,
`∑ t ∈ Finset.Icc (m + 1) T, Real.log (a * t) / t ^ (s + 1) ≤`
`Real.logPowerIntegralTail a m s - Real.logPowerIntegralTail a T s`. -/
theorem sum_Icc_succ_log_mul_div_rpow_le_sub {a s : ℝ} {m T : ℕ}
    (ha : 0 < a) (hs : 0 < s) (hm : 0 < m) (hmT : m ≤ T)
    (hcond : 1 ≤ (s + 1) * Real.log (a * (m : ℝ))) :
    ∑ t ∈ Finset.Icc (m + 1) T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
      logPowerIntegralTail a m s - logPowerIntegralTail a T s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmT_real : (m : ℝ) ≤ T := Nat.cast_le.mpr hmT
  have hanti : AntitoneOn (fun x ↦ Real.log (a * x) / x ^ (s + 1)) (Set.Icc (m : ℝ) T) :=
    (antitoneOn_log_mul_div_rpow ha hm_pos (by linarith) hcond).mono Set.Icc_subset_Ici_self
  have hsum_eq :
      ∑ t ∈ Finset.Icc (m + 1) T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) =
        ∑ i ∈ Finset.Ico m T, Real.log (a * ((i + 1 : ℕ) : ℝ)) / ((i + 1 : ℕ) : ℝ) ^ (s + 1) := by
    symm
    refine Finset.sum_nbij (fun i ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ _ i₂ _ h
      dsimp only at h
      omega
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_Icc] at ht
      refine ⟨t - 1, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro i _
      rfl
  rw [hsum_eq]
  calc
    ∑ i ∈ Finset.Ico m T, Real.log (a * ((i + 1 : ℕ) : ℝ)) / ((i + 1 : ℕ) : ℝ) ^ (s + 1)
      ≤ ∫ x in (m : ℝ)..(T : ℝ), Real.log (a * x) / x ^ (s + 1) :=
        hanti.sum_le_integral_Ico hmT
    _ = logPowerIntegralTail a m s - logPowerIntegralTail a T s :=
        intervalIntegral_log_mul_div_rpow ha hm_pos hmT_real hs.ne'

/-- Uniform-in-`T` integral comparison bound on tail sums `t ∈ Finset.Icc (m + 1) T`: for `0 < a`,
`0 < s`, `0 < m`, and `1 ≤ (s + 1) * Real.log (a * m)`,
`∑ t ∈ Finset.Icc (m + 1) T, Real.log (a * t) / t ^ (s + 1) ≤ Real.logPowerIntegralTail a m s`. -/
theorem sum_Icc_succ_log_mul_div_rpow_le {a s : ℝ} {m : ℕ}
    (ha : 0 < a) (hs : 0 < s) (hm : 0 < m)
    (hcond : 1 ≤ (s + 1) * Real.log (a * (m : ℝ))) (T : ℕ) :
    ∑ t ∈ Finset.Icc (m + 1) T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
      logPowerIntegralTail a m s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ham : 1 ≤ a * (m : ℝ) := one_le_mul_of_one_le_add_one_mul_log ha hm_pos (by linarith) hcond
  by_cases hmT : m ≤ T
  · have hT_pos : (0 : ℝ) < T := hm_pos.trans_le (Nat.cast_le.mpr hmT)
    have haT : 1 ≤ a * (T : ℝ) :=
      ham.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmT) ha.le)
    have htail_pos : 0 < logPowerIntegralTail a T s := logPowerIntegralTail_pos haT hT_pos hs
    have hsub := sum_Icc_succ_log_mul_div_rpow_le_sub ha hs hm hmT hcond
    linarith
  · have hempty : Finset.Icc (m + 1) T = ∅ := by
      ext t
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    exact (logPowerIntegralTail_pos ham hm_pos hs).le

/-- Exact bound on `{1} ∪ [3, T]` (without the `t = 2` term): for `1 ≤ a`, `0 < s`, and
`1 ≤ (s + 1) * Real.log (2 * a)`,
`Real.log a + ∑ t ∈ Finset.Icc 3 T, Real.log (a * t) / t ^ (s + 1) ≤`
`Real.log a + Real.logPowerIntegralTail a 2 s`. -/
theorem log_add_sum_Icc_three_log_mul_div_rpow_le {a s : ℝ}
    (ha : 1 ≤ a) (hs : 0 < s) (hcond : 1 ≤ (s + 1) * Real.log (2 * a)) (T : ℕ) :
    Real.log a + ∑ t ∈ Finset.Icc 3 T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
      Real.log a + logPowerIntegralTail a 2 s := by
  have hcond' : 1 ≤ (s + 1) * Real.log (a * ((2 : ℕ) : ℝ)) := by
    simpa [mul_comm] using hcond
  have htail := sum_Icc_succ_log_mul_div_rpow_le (m := 2) (by linarith) hs (by norm_num) hcond' T
  simpa using add_le_add_left htail (Real.log a)

/-- Complete bound on `∑ t ∈ Finset.Icc 1 T, Real.log (a * t) / t ^ (s + 1)` retaining the `t = 2`
term: for `1 ≤ a`, `0 < s`, `1 ≤ (s + 1) * Real.log (2 * a)`, and any `T : ℕ`,
`∑ t ∈ Finset.Icc 1 T, Real.log (a * t) / t ^ (s + 1) ≤`
`Real.log a + Real.log (2 * a) / 2 ^ (s + 1) + Real.logPowerIntegralTail a 2 s`. -/
theorem sum_Icc_one_log_mul_div_rpow_le {a s : ℝ}
    (ha : 1 ≤ a) (hs : 0 < s) (hcond : 1 ≤ (s + 1) * Real.log (2 * a)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
      Real.log a + Real.log (2 * a) / (2 : ℝ) ^ (s + 1) + logPowerIntegralTail a 2 s := by
  have hlog_a : 0 ≤ Real.log a := Real.log_nonneg ha
  have hterm2 : 0 ≤ Real.log (2 * a) / (2 : ℝ) ^ (s + 1) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_pos_of_pos (by norm_num) (s + 1)).le
  have htail_pos : 0 ≤ logPowerIntegralTail a 2 s :=
    (logPowerIntegralTail_pos (by linarith) (by norm_num) hs).le
  match T with
  | 0 =>
    rw [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
    linarith
  | 1 =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one, Real.one_rpow, div_one]
    linarith
  | n + 2 =>
    have hsplit : Finset.Icc 1 (n + 2) = insert 1 (insert 2 (Finset.Icc 3 (n + 2))) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h1 : Real.log (a * ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) ^ (s + 1) = Real.log a := by
      simp
    have h2 :
        Real.log (a * ((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) ^ (s + 1) =
          Real.log (2 * a) / (2 : ℝ) ^ (s + 1) := by
      simp [mul_comm]
    rw [h1, h2]
    have hcond' : 1 ≤ (s + 1) * Real.log (a * ((2 : ℕ) : ℝ)) := by
      simpa [mul_comm] using hcond
    have htail :=
      sum_Icc_succ_log_mul_div_rpow_le (m := 2) (by linarith) hs (by norm_num) hcond' (n + 2)
    have htail' :
        ∑ t ∈ Finset.Icc 3 (n + 2), Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
          logPowerIntegralTail a 2 s := by
      simpa using htail
    linarith

/-- Convenient specialization of `Real.sum_Icc_one_log_mul_div_rpow_le` for `1 ≤ a` and `1 ≤ s`,
where the antitonicity threshold `1 ≤ (s + 1) * Real.log (2 * a)` holds automatically. -/
theorem sum_Icc_one_log_mul_div_rpow_le_of_one_le {a s : ℝ}
    (ha : 1 ≤ a) (hs : 1 ≤ s) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
      Real.log a + Real.log (2 * a) / (2 : ℝ) ^ (s + 1) + logPowerIntegralTail a 2 s :=
  sum_Icc_one_log_mul_div_rpow_le ha (by linarith) (one_le_add_one_mul_log_two_mul ha hs) T

/-- Complete `[1, ∞)` integral comparison bound: when `1 ≤ a`, `0 < s`, and
`1 ≤ (s + 1) * Real.log a`,
`∑ t ∈ Finset.Icc 1 T, Real.log (a * t) / t ^ (s + 1) ≤`
`Real.log a + Real.logPowerIntegralTail a 1 s` for every `T : ℕ`. -/
theorem sum_Icc_one_log_mul_div_rpow_le_tail_one {a s : ℝ}
    (ha : 1 ≤ a) (hs : 0 < s) (hcond : 1 ≤ (s + 1) * Real.log a) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
      Real.log a + logPowerIntegralTail a 1 s := by
  have hlog_a : 0 ≤ Real.log a := Real.log_nonneg ha
  have htail_pos : 0 ≤ logPowerIntegralTail a 1 s :=
    (logPowerIntegralTail_pos (by linarith) zero_lt_one hs).le
  match T with
  | 0 =>
    rw [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
    linarith
  | n + 1 =>
    have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : Real.log (a * ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) ^ (s + 1) = Real.log a := by
      simp
    rw [h1]
    have hcond' : 1 ≤ (s + 1) * Real.log (a * ((1 : ℕ) : ℝ)) := by simpa using hcond
    have htail :=
      sum_Icc_succ_log_mul_div_rpow_le (m := 1) (by linarith) hs zero_lt_one hcond' (n + 1)
    have htail' :
        ∑ t ∈ Finset.Icc 2 (n + 1), Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) ≤
          logPowerIntegralTail a 1 s := by
      simpa using htail
    linarith

/-- For all `0 < a` and `0 < s`, the shifted logarithmic power series
`∑' n : ℕ, Real.log (a * (n + 1)) / (n + 1) ^ (s + 1)` is summable. -/
theorem summable_log_mul_div_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Summable (fun n : ℕ ↦ Real.log (a * (n + 1 : ℝ)) / (n + 1 : ℝ) ^ (s + 1)) := by
  let m : ℕ := max 1 ⌈Real.exp (1 / (s + 1)) / a⌉₊
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_le : Real.exp (1 / (s + 1)) ≤ a * (m : ℝ) := by
    have hceil : Real.exp (1 / (s + 1)) / a ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hceil
  have hcond : 1 ≤ (s + 1) * Real.log (a * (m : ℝ)) := by
    have hlog : 1 / (s + 1) ≤ Real.log (a * (m : ℝ)) := by
      rw [← Real.log_exp (1 / (s + 1))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hpos : 0 < s + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_one_div_cancel hpos.ne'] at hmul
    exact hmul
  have ham : 1 ≤ a * (m : ℝ) := one_le_mul_of_one_le_add_one_mul_log ha hm_pos (by linarith) hcond
  have htail :
      Summable (fun k : ℕ ↦
        Real.log (a * ((k + m : ℕ) + 1 : ℝ)) / ((k + m : ℕ) + 1 : ℝ) ^ (s + 1)) := by
    refine summable_of_sum_range_le (c := logPowerIntegralTail a m s) ?_ ?_
    · intro k
      have hk_ge : (m : ℝ) ≤ ((k + m : ℕ) + 1 : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog_nn : 0 ≤ Real.log (a * ((k + m : ℕ) + 1 : ℝ)) :=
        Real.log_nonneg (ham.trans (mul_le_mul_of_nonneg_left hk_ge ha.le))
      exact div_nonneg hlog_nn (Real.rpow_pos_of_pos (by positivity) (s + 1)).le
    · intro N
      have hsum_eq :
          ∑ k ∈ Finset.range N,
              Real.log (a * ((k + m : ℕ) + 1 : ℝ)) / ((k + m : ℕ) + 1 : ℝ) ^ (s + 1) =
            ∑ t ∈ Finset.Icc (m + 1) (m + N), Real.log (a * (t : ℝ)) / (t : ℝ) ^ (s + 1) := by
        refine Finset.sum_nbij (fun k ↦ k + m + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
          omega
        · intro k₁ _ k₂ _ h
          dsimp only at h
          omega
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_Icc] at ht
          refine ⟨t - (m + 1), ?_, by dsimp only; omega⟩
          rw [Finset.mem_coe, Finset.mem_range]
          omega
        · intro k _
          push_cast
          rfl
      rw [hsum_eq]
      exact sum_Icc_succ_log_mul_div_rpow_le ha hs hm hcond (m + N)
  exact (_root_.summable_nat_add_iff m).mp htail

end AntitonicityAndSums

/-! ### Monotonicity of the tail integral in the exponent -/

section TailMonotonicity

/-- For `1 ≤ a * b` and `1 ≤ b`, the closed-form tail integral
`s ↦ Real.logPowerIntegralTail a b s` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_logPowerIntegralTail {a b : ℝ} (hab : 1 ≤ a * b) (hb : 1 ≤ b) :
    StrictAntiOn (fun s ↦ logPowerIntegralTail a b s) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁_pos : 0 < s₁ := hs₁
  have hs₂_pos : 0 < s₂ := hs₂
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hlog : 0 ≤ Real.log (a * b) := Real.log_nonneg hab
  have hrpow_le : b ^ s₁ ≤ b ^ s₂ := Real.rpow_le_rpow_of_exponent_le hb hlt.le
  have hrpow₁_pos : 0 < b ^ s₁ := Real.rpow_pos_of_pos hb_pos s₁
  have hden1_lt : s₁ * b ^ s₁ < s₂ * b ^ s₂ := by
    calc
      s₁ * b ^ s₁ < s₂ * b ^ s₁ := mul_lt_mul_of_pos_right hlt hrpow₁_pos
      _ ≤ s₂ * b ^ s₂ := mul_le_mul_of_nonneg_left hrpow_le hs₂_pos.le
  have hsq_lt : s₁ ^ 2 < s₂ ^ 2 := by nlinarith
  have hden2_lt : s₁ ^ 2 * b ^ s₁ < s₂ ^ 2 * b ^ s₂ := by
    calc
      s₁ ^ 2 * b ^ s₁ < s₂ ^ 2 * b ^ s₁ := mul_lt_mul_of_pos_right hsq_lt hrpow₁_pos
      _ ≤ s₂ ^ 2 * b ^ s₂ := mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg s₂)
  have hterm1 :
      Real.log (a * b) / (s₂ * b ^ s₂) ≤ Real.log (a * b) / (s₁ * b ^ s₁) :=
    div_le_div_of_nonneg_left hlog (mul_pos hs₁_pos hrpow₁_pos) hden1_lt.le
  have hterm2 :
      1 / (s₂ ^ 2 * b ^ s₂) < 1 / (s₁ ^ 2 * b ^ s₁) :=
    one_div_lt_one_div_of_lt (mul_pos (sq_pos_of_pos hs₁_pos) hrpow₁_pos) hden2_lt
  dsimp only
  rw [logPowerIntegralTail_eq_add, logPowerIntegralTail_eq_add]
  linarith

/-- Strict decrease of `Real.logPowerIntegralTail a b s` in `s` for `1 ≤ a * b`, `1 ≤ b`, and
`0 < s₁ < s₂`. -/
theorem logPowerIntegralTail_lt_of_lt {a b s₁ s₂ : ℝ}
    (hab : 1 ≤ a * b) (hb : 1 ≤ b) (hs₁ : 0 < s₁) (hlt : s₁ < s₂) :
    logPowerIntegralTail a b s₂ < logPowerIntegralTail a b s₁ :=
  strictAntiOn_logPowerIntegralTail hab hb hs₁ (hs₁.trans hlt) hlt

/-- Weak decrease of `Real.logPowerIntegralTail a b s` in `s` for `1 ≤ a * b`, `1 ≤ b`, and
`0 < s₁ ≤ s₂`. -/
theorem logPowerIntegralTail_le_of_le {a b s₁ s₂ : ℝ}
    (hab : 1 ≤ a * b) (hb : 1 ≤ b) (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    logPowerIntegralTail a b s₂ ≤ logPowerIntegralTail a b s₁ :=
  (strictAntiOn_logPowerIntegralTail hab hb).antitoneOn hs₁ (hs₁.trans_le hle) hle

end TailMonotonicity

/-! ### Concrete evaluation and sharpness examples -/

section Examples

/-- Explicit evaluation at `a = 2`, `b = 2`, `s = 3`:
`Real.logPowerIntegralTail 2 2 3 = (3 * Real.log 4 + 1) / 72`. -/
theorem logPowerIntegralTail_two_two_three :
    logPowerIntegralTail 2 2 3 = (3 * Real.log 4 + 1) / 72 := by
  rw [logPowerIntegralTail_def]
  have hpow : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hpow]
  norm_num
  ring

/-- Positivity at the concrete parameters `a = 2`, `b = 2`, `s = 3`. -/
theorem logPowerIntegralTail_two_two_three_pos :
    0 < logPowerIntegralTail 2 2 3 :=
  logPowerIntegralTail_pos (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness example: at `a = 2`, `s = 3`, `T = 2`, the full partial sum
`∑ t ∈ Finset.Icc 1 2, Real.log (2 * t) / t ^ (3 + 1)` strictly exceeds
`Real.log 2 + Real.logPowerIntegralTail 2 2 3`, demonstrating that retaining the `t = 2` term in
`Real.sum_Icc_one_log_mul_div_rpow_le` is strictly necessary. -/
theorem log_add_logPowerIntegralTail_two_two_three_lt_sum_Icc :
    Real.log 2 + logPowerIntegralTail 2 2 3 <
      ∑ t ∈ Finset.Icc (1 : ℕ) 2, Real.log (2 * (t : ℝ)) / (t : ℝ) ^ ((3 : ℝ) + 1) := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by norm_num), logPowerIntegralTail_two_two_three]
  have hpow2 : (2 : ℝ) ^ ((3 : ℝ) + 1) = 16 := by
    rw [show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  simp only [Nat.cast_one, mul_one, Real.one_rpow, div_one, Nat.cast_ofNat, hpow2]
  rw [show (2 : ℝ) * 2 = 4 by norm_num, hlog4]
  linarith [Real.log_two_gt_d9]

/-- Counterexample refuting the omitted-`t = 2` bound
`∑ t ∈ Finset.Icc 1 T, Real.log (a * t) / t ^ (s + 1) ≤`
`Real.log a + Real.logPowerIntegralTail a 2 s` at `a = 2`, `s = 3`, `T = 2`. -/
theorem not_sum_Icc_log_mul_div_rpow_le_log_add_tail_two :
    ¬ (∑ t ∈ Finset.Icc (1 : ℕ) 2, Real.log (2 * (t : ℝ)) / (t : ℝ) ^ ((3 : ℝ) + 1) ≤
        Real.log 2 + logPowerIntegralTail 2 2 3) :=
  not_le_of_gt log_add_logPowerIntegralTail_two_two_three_lt_sum_Icc

end Examples

end Real
