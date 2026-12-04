module

public import PaperLib.Probability.GaussianTail.CraigIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Craig's Exponential Lower Bound and Minimum Gaussian Order Statistics

Building on Craig's trigonometric integral representation
`ProbabilityTheory.gaussianQ_eq_craigIntegral` for the standard Gaussian upper tail function
`ProbabilityTheory.gaussianQ`, this module establishes Craig's single-parameter exponential lower
bound on $[0, \infty)$ and proves a quantitative Gaussian stochastic dominance upper bound for the
cumulative distribution function of the minimum of independent standard normal random variables.

## Main declarations

- `ProbabilityTheory.craigConstOne`, `ProbabilityTheory.craigConstTwo`,
  `ProbabilityTheory.craigLowerBound`, `ProbabilityTheory.intervalIntegral_inv_sin_sq`,
  `ProbabilityTheory.craigLowerBound_le_gaussianQ`:
  Craig's exponential lower bound $(1/2 - \omega/\pi)\exp(-(\cot\omega/(\pi - 2\omega))x^2)
  \le Q(x)$ for $\omega \in (0, \pi / 2)$ and $x \ge 0$.
- `ProbabilityTheory.craigOrderStatMean`, `ProbabilityTheory.craigOrderStatVar`,
  `ProbabilityTheory.craigOrderStatThreshold`,
  `ProbabilityTheory.gaussianQ_pow_le_gaussianQ_craigOrderStat`,
  `ProbabilityTheory.cdf_gaussianReal_le_one_sub_gaussianQ_pow`,
  `ProbabilityTheory.cdf_map_orderStatistic_zero_gaussianReal_eq`,
  `ProbabilityTheory.cdf_map_orderStatistic_zero_gaussianReal_ge`,
  `ProbabilityTheory.measureReal_orderStatistic_zero_gaussianReal_ge_cdf`: explicit Gaussian
  parameters $(\mu_n, v_n)$ and threshold for which
  $\Phi((t - \mu_n) / \sqrt{v_n}) \le \mathbb{P}(\min_{1 \le i \le n} Z_i \le t)$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Craig's exponential lower bound -/

private lemma hasDerivAt_cot_of_sin_ne_zero {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    HasDerivAt Real.cot (-(1 / Real.sin θ ^ 2)) θ := by
  have hdiv := (Real.hasDerivAt_cos θ).fun_div (Real.hasDerivAt_sin θ) hθ
  have hfun : (fun t ↦ Real.cos t / Real.sin t) = Real.cot :=
    funext fun t ↦ (Real.cot_eq_cos_div_sin t).symm
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have hid : -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ =
      -(Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [hid, Real.sin_sq_add_cos_sq]
  ring

private lemma intervalIntegrable_exp_neg_div_sin_sq (x a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) volume a b := by
  have hm : Measurable (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) :=
    Real.measurable_exp.comp
      (measurable_const.div ((Real.measurable_sin.pow_const 2).const_mul 2))
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))

/-- First constant $c_1(\omega) = 1 / 2 - \omega / \pi$ in Craig's Gaussian tail lower bound. -/
def craigConstOne (ω : ℝ) : ℝ := 1 / 2 - ω / Real.pi

/-- Definitional formula for `ProbabilityTheory.craigConstOne`. -/
theorem craigConstOne_def (ω : ℝ) : craigConstOne ω = 1 / 2 - ω / Real.pi := by rfl

/-- Evaluation of `ProbabilityTheory.craigConstOne` at $\omega = 0$. -/
@[simp, grind =]
theorem craigConstOne_zero : craigConstOne 0 = 1 / 2 := by
  simp [craigConstOne_def]

/-- Evaluation of `ProbabilityTheory.craigConstOne` at $\omega = \pi / 2$. -/
@[simp, grind =]
theorem craigConstOne_pi_div_two : craigConstOne (Real.pi / 2) = 0 := by
  rw [craigConstOne_def, div_div, mul_comm, ← div_div, div_self Real.pi_ne_zero, sub_self]

/-- Positivity of `ProbabilityTheory.craigConstOne ω` for $\omega \in (0, \pi / 2)$. -/
theorem craigConstOne_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < craigConstOne ω := by
  rw [craigConstOne_def, sub_pos, div_lt_div_iff₀ Real.pi_pos two_pos]
  linarith [hω.2]

/-- Strict upper bound `craigConstOne ω < 1 / 2` for $\omega \in (0, \pi / 2)$. -/
theorem craigConstOne_lt_half {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) :
    craigConstOne ω < 1 / 2 := by
  rw [craigConstOne_def]
  linarith [div_pos hω.1 Real.pi_pos]

/-- Second constant $c_2(\omega) = \cot \omega / (\pi - 2\omega)$ in Craig's Gaussian tail lower
bound. -/
def craigConstTwo (ω : ℝ) : ℝ := Real.cot ω / (Real.pi - 2 * ω)

/-- Definitional formula for `ProbabilityTheory.craigConstTwo`. -/
theorem craigConstTwo_def (ω : ℝ) : craigConstTwo ω = Real.cot ω / (Real.pi - 2 * ω) := by rfl

/-- Evaluation of `ProbabilityTheory.craigConstTwo` at $\omega = \pi / 2$
(by Lean's division-by-zero convention; the limit as $\omega \to (\pi / 2)^-$ is $1 / 2$). -/
theorem craigConstTwo_pi_div_two : craigConstTwo (Real.pi / 2) = 0 := by
  rw [craigConstTwo_def, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, zero_div]

/-- Positivity of `ProbabilityTheory.craigConstTwo ω` for $\omega \in (0, \pi / 2)$. -/
theorem craigConstTwo_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < craigConstTwo ω := by
  have hsin : 0 < Real.sin ω :=
    Real.sin_pos_of_pos_of_lt_pi hω.1 (hω.2.trans (half_lt_self Real.pi_pos))
  have hcos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [hω.1, Real.pi_pos], hω.2⟩
  have hcot : 0 < Real.cot ω := by rw [Real.cot_eq_cos_div_sin]; exact div_pos hcos hsin
  rw [craigConstTwo_def]
  exact div_pos hcot (by linarith [hω.2])

/-- Craig's single-parameter exponential lower bound
$c_1(\omega) \exp(-c_2(\omega) x^2)$ for the standard Gaussian upper tail. -/
def craigLowerBound (ω x : ℝ) : ℝ :=
  craigConstOne ω * Real.exp (-craigConstTwo ω * x ^ 2)

/-- Definitional formula for `ProbabilityTheory.craigLowerBound`. -/
theorem craigLowerBound_def (ω x : ℝ) :
    craigLowerBound ω x = craigConstOne ω * Real.exp (-craigConstTwo ω * x ^ 2) := by rfl

/-- At $x = 0$, `ProbabilityTheory.craigLowerBound ω 0` equals `craigConstOne ω`. -/
@[simp, grind =]
theorem craigLowerBound_zero_right (ω : ℝ) : craigLowerBound ω 0 = craigConstOne ω := by
  simp [craigLowerBound_def]

/-- Positivity of `ProbabilityTheory.craigLowerBound ω x` for $\omega \in (0, \pi / 2)$. -/
theorem craigLowerBound_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) (x : ℝ) :
    0 < craigLowerBound ω x :=
  mul_pos (craigConstOne_pos hω) (Real.exp_pos _)

/-- Exact trigonometric integral
$\int_\omega^{\pi / 2} (\sin \theta)^{-2}\,\mathrm{d}\theta = \cot \omega$ for
$\omega \in (0, \pi / 2)$. -/
theorem intervalIntegral_inv_sin_sq {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) :
    (∫ θ in ω..(Real.pi / 2), (Real.sin θ)⁻¹ ^ 2) = Real.cot ω := by
  have hderiv : ∀ θ ∈ Set.uIcc ω (Real.pi / 2),
      HasDerivAt (fun t ↦ -Real.cot t) ((Real.sin θ)⁻¹ ^ 2) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hω.2.le] at hθ
    have hsin_ne : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (hω.1.trans_le hθ.1)
        (hθ.2.trans_lt (half_lt_self Real.pi_pos))).ne'
    exact (hasDerivAt_cot_of_sin_ne_zero hsin_ne).neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun θ ↦ (Real.sin θ)⁻¹ ^ 2) volume ω (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hω.2.le]
    refine ContinuousOn.pow (ContinuousOn.inv₀ Real.continuous_sin.continuousOn fun θ hθ ↦ ?_) 2
    exact (Real.sin_pos_of_pos_of_lt_pi (hω.1.trans_le hθ.1)
      (hθ.2.trans_lt (half_lt_self Real.pi_pos))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cot_eq_cos_div_sin]

/-- **Craig's exponential lower bound**: for every $\omega \in (0, \pi / 2)$ and $x \ge 0$,
$(1 / 2 - \omega / \pi)\,\exp(-(\cot \omega / (\pi - 2\omega)) x^2) \le Q(x)$. -/
theorem craigLowerBound_le_gaussianQ {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2))
    {x : ℝ} (hx : 0 ≤ x) :
    craigLowerBound ω x ≤ gaussianQ x := by
  let u : ℝ → ℝ := fun θ ↦ -x ^ 2 / (2 * Real.sin θ ^ 2)
  have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (u θ)) =
      (∫ θ in (0 : ℝ)..ω, Real.exp (u θ)) +
        ∫ θ in ω..(Real.pi / 2), Real.exp (u θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_neg_div_sin_sq x 0 ω)
      (intervalIntegrable_exp_neg_div_sin_sq x ω (Real.pi / 2))).symm
  have hnonneg0 : 0 ≤ ∫ θ in (0 : ℝ)..ω, Real.exp (u θ) :=
    intervalIntegral.integral_nonneg hω.1.le fun θ _ ↦ (Real.exp_pos _).le
  have htail_ge : (Real.pi)⁻¹ * ∫ θ in ω..(Real.pi / 2), Real.exp (u θ) ≤ gaussianQ x := by
    rw [gaussianQ_eq_craigIntegral hx]
    change (Real.pi)⁻¹ * ∫ θ in ω..(Real.pi / 2), Real.exp (u θ) ≤
      (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (u θ)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnonneg0) (by positivity)
  set L : ℝ := Real.pi / 2 - ω
  set u₀ : ℝ := -craigConstTwo ω * x ^ 2
  have hu_cont : ContinuousOn u (Set.uIcc ω (Real.pi / 2)) := by
    rw [Set.uIcc_of_le hω.2.le]
    refine continuousOn_const.div
      (continuousOn_const.mul (Real.continuous_sin.continuousOn.pow 2)) fun θ hθ ↦ ?_
    have hsin_ne : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (hω.1.trans_le hθ.1)
        (hθ.2.trans_lt (half_lt_self Real.pi_pos))).ne'
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin_ne)
  have hu_int : IntervalIntegrable u volume ω (Real.pi / 2) := hu_cont.intervalIntegrable
  have hu_avg : (∫ θ in ω..(Real.pi / 2), u θ) = L * u₀ := by
    have hfun : u = fun θ ↦ (-x ^ 2 / 2) * ((Real.sin θ)⁻¹ ^ 2) := by
      ext θ; dsimp only [u]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_inv_sin_sq hω]
    dsimp only [u₀, L]
    rw [craigConstTwo_def]
    have hne : Real.pi - 2 * ω ≠ 0 := (sub_pos.mpr (by linarith [hω.2])).ne'
    field_simp [hne]
  have htang_le : ∀ θ, Real.exp u₀ * (1 + u θ - u₀) ≤ Real.exp (u θ) := fun θ ↦ by
    have h1 := Real.add_one_le_exp (u θ - u₀)
    have h2 : Real.exp u₀ * (u θ - u₀ + 1) ≤ Real.exp u₀ * Real.exp (u θ - u₀) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    linarith
  have hjensen : Real.exp u₀ * L ≤ ∫ θ in ω..(Real.pi / 2), Real.exp (u θ) := by
    have hlin_int : IntervalIntegrable (fun θ ↦ Real.exp u₀ * (1 + u θ - u₀))
        volume ω (Real.pi / 2) :=
      ((intervalIntegrable_const.add hu_int).sub intervalIntegrable_const).const_mul _
    have hexp_int : IntervalIntegrable (fun θ ↦ Real.exp (u θ)) volume ω (Real.pi / 2) :=
      intervalIntegrable_exp_neg_div_sin_sq x ω (Real.pi / 2)
    have hmono := intervalIntegral.integral_mono hω.2.le hlin_int hexp_int htang_le
    have hlhs : (∫ θ in ω..(Real.pi / 2), Real.exp u₀ * (1 + u θ - u₀)) = Real.exp u₀ * L := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_const.add hu_int)
          intervalIntegrable_const,
        intervalIntegral.integral_add intervalIntegrable_const hu_int,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
        smul_eq_mul, mul_one, hu_avg]
      dsimp only [L]
      ring
    rwa [hlhs] at hmono
  have hc1_eq : (Real.pi)⁻¹ * L = craigConstOne ω := by
    dsimp only [L]; rw [craigConstOne_def]; field_simp [Real.pi_ne_zero]
  calc
    craigLowerBound ω x = (Real.pi)⁻¹ * (Real.exp u₀ * L) := by
      rw [craigLowerBound_def, ← hc1_eq]; dsimp only [u₀]; ring
    _ ≤ (Real.pi)⁻¹ * ∫ θ in ω..(Real.pi / 2), Real.exp (u θ) :=
      mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ ≤ gaussianQ x := htail_ge

/-! ### Gaussian minimum order-statistic stochastic dominance -/

/-- Mean parameter $\mu_n(\omega) = -\sqrt{\log(n\,c_1(\omega)) / c_2(\omega)}$ of the Gaussian
dominating distribution for the minimum of $n$ independent standard Gaussian random variables. -/
def craigOrderStatMean (ω : ℝ) (n : ℕ) : ℝ :=
  -Real.sqrt (Real.log ((n : ℝ) * craigConstOne ω) / craigConstTwo ω)

/-- Definitional formula for `ProbabilityTheory.craigOrderStatMean`. -/
theorem craigOrderStatMean_def (ω : ℝ) (n : ℕ) :
    craigOrderStatMean ω n =
      -Real.sqrt (Real.log ((n : ℝ) * craigConstOne ω) / craigConstTwo ω) := by rfl

/-- At $n = 0$, `ProbabilityTheory.craigOrderStatMean ω 0` vanishes
(by the convention `Real.log 0 = 0`). -/
theorem craigOrderStatMean_zero (ω : ℝ) : craigOrderStatMean ω 0 = 0 := by
  simp [craigOrderStatMean_def]

/-- Variance parameter
$v_n(\omega) = -\log(\log 2) / (2 c_2(\omega)(\log(n\,c_1(\omega)) - \log(\log 2)))$ of the
Gaussian dominating distribution for the minimum of $n$ independent standard Gaussian random
variables. -/
def craigOrderStatVar (ω : ℝ) (n : ℕ) : ℝ :=
  -Real.log (Real.log 2) /
    (2 * craigConstTwo ω * (Real.log ((n : ℝ) * craigConstOne ω) - Real.log (Real.log 2)))

/-- Definitional formula for `ProbabilityTheory.craigOrderStatVar`. -/
theorem craigOrderStatVar_def (ω : ℝ) (n : ℕ) :
    craigOrderStatVar ω n =
      -Real.log (Real.log 2) /
        (2 * craigConstTwo ω *
          (Real.log ((n : ℝ) * craigConstOne ω) - Real.log (Real.log 2))) := by rfl

/-- Explicit sample-size threshold ensuring
`ProbabilityTheory.gaussianQ_pow_le_gaussianQ_craigOrderStat` across all real thresholds. -/
def craigOrderStatThreshold (ω : ℝ) : ℕ :=
  Nat.ceil (max (Real.exp 22 / craigConstOne ω) (max ((120 * craigConstTwo ω) ^ 2) 2000))

/-- Definitional formula for `ProbabilityTheory.craigOrderStatThreshold`. -/
theorem craigOrderStatThreshold_def (ω : ℝ) :
    craigOrderStatThreshold ω =
      Nat.ceil
        (max (Real.exp 22 / craigConstOne ω) (max ((120 * craigConstTwo ω) ^ 2) 2000)) := by rfl

/-- `ProbabilityTheory.craigOrderStatThreshold ω` is always at least $2000$. -/
theorem craigOrderStatThreshold_ge (ω : ℝ) : 2000 ≤ craigOrderStatThreshold ω := by
  rw [craigOrderStatThreshold_def, ← Nat.cast_le (α := ℝ)]
  push_cast
  exact (le_max_of_le_right (le_max_of_le_right le_rfl)).trans (Nat.le_ceil _)

/-- `ProbabilityTheory.craigOrderStatThreshold ω` is always positive. -/
theorem craigOrderStatThreshold_pos (ω : ℝ) : 0 < craigOrderStatThreshold ω :=
  lt_of_lt_of_le (by norm_num) (craigOrderStatThreshold_ge ω)

private lemma neg_log_log_two_bounds :
    (0.365 : ℝ) < -Real.log (Real.log 2) ∧ -Real.log (Real.log 2) < 0.368 := by
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp_lb : Real.expNegTaylorPoly 4 (0.365 : ℝ) ≤ Real.exp (-0.365) :=
    Real.expNegTaylorPoly_even_le_exp_neg 2 (by norm_num)
  have hpoly4 : (0.6935 : ℝ) < Real.expNegTaylorPoly 4 (0.365 : ℝ) := by
    simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hlb : (0.365 : ℝ) < -Real.log (Real.log 2) := by
    have h := (Real.log_lt_iff_lt_exp hlog2_pos).mpr (by linarith [Real.log_two_lt_d9])
    linarith
  have hexp_ub : Real.exp (-0.368) ≤ Real.expNegTaylorPoly 5 (0.368 : ℝ) :=
    Real.exp_neg_le_expNegTaylorPoly_odd 2 (by norm_num)
  have hpoly5 : Real.expNegTaylorPoly 5 (0.368 : ℝ) < (0.6922 : ℝ) := by
    simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hub : -Real.log (Real.log 2) < (0.368 : ℝ) := by
    have h := (Real.lt_log_iff_exp_lt hlog2_pos).mpr (by linarith [Real.log_two_gt_d9])
    linarith
  exact ⟨hlb, hub⟩

private lemma threshold_implications {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) {n : ℕ}
    (hn : craigOrderStatThreshold ω ≤ n) :
    2000 ≤ n ∧ (22 : ℝ) ≤ Real.log ((n : ℝ) * craigConstOne ω) ∧
      (120 * craigConstTwo ω) ^ 2 ≤ (n : ℝ) := by
  have hn2000 : 2000 ≤ n := (craigOrderStatThreshold_ge ω).trans hn
  have hceil : max (Real.exp 22 / craigConstOne ω) (max ((120 * craigConstTwo ω) ^ 2) 2000) ≤
      (n : ℝ) :=
    Nat.le_of_ceil_le (craigOrderStatThreshold_def ω ▸ hn)
  have hc1_pos : 0 < craigConstOne ω := craigConstOne_pos hω
  have hexp22 : Real.exp 22 ≤ (n : ℝ) * craigConstOne ω :=
    (div_le_iff₀ hc1_pos).mp ((le_max_left _ _).trans hceil)
  have hL22 : (22 : ℝ) ≤ Real.log ((n : ℝ) * craigConstOne ω) :=
    (Real.log_exp 22).symm.trans_le (Real.log_le_log (Real.exp_pos 22) hexp22)
  exact ⟨hn2000, hL22, ((le_max_left _ _).trans (le_max_right _ _)).trans hceil⟩

/-- Negativity of `ProbabilityTheory.craigOrderStatMean ω n` above the sample-size threshold. -/
theorem craigOrderStatMean_neg {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) {n : ℕ}
    (hn : craigOrderStatThreshold ω ≤ n) : craigOrderStatMean ω n < 0 := by
  obtain ⟨_, hL22, _⟩ := threshold_implications hω hn
  rw [craigOrderStatMean_def, neg_lt_zero, Real.sqrt_pos]
  exact div_pos (by linarith) (craigConstTwo_pos hω)

/-- Positivity of `ProbabilityTheory.craigOrderStatVar ω n` above the sample-size threshold. -/
theorem craigOrderStatVar_pos {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) {n : ℕ}
    (hn : craigOrderStatThreshold ω ≤ n) : 0 < craigOrderStatVar ω n := by
  obtain ⟨_, hL22, _⟩ := threshold_implications hω hn
  have hc2_pos : 0 < craigConstTwo ω := craigConstTwo_pos hω
  have hB_pos : 0 < -Real.log (Real.log 2) := by linarith [neg_log_log_two_bounds.1]
  rw [craigOrderStatVar_def]
  exact div_pos hB_pos (mul_pos (mul_pos two_pos hc2_pos) (by linarith))

/-- Nonvanishing of `ProbabilityTheory.craigOrderStatVar ω n` above the sample-size threshold. -/
theorem craigOrderStatVar_ne_zero {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) {n : ℕ}
    (hn : craigOrderStatThreshold ω ≤ n) : craigOrderStatVar ω n ≠ 0 :=
  (craigOrderStatVar_pos hω hn).ne'

private lemma one_sub_exp_neg_ge_secant {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.log 2) :
    y / (2 * Real.log 2) ≤ 1 - Real.exp (-y) := by
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set t : ℝ := y / Real.log 2
  have ht0 : 0 ≤ t := div_nonneg hy0 hlog2.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hlog2).mpr hy1)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    ht1 ht0 (by ring)
  have harg : (1 - t) • (0 : ℝ) + t • (-Real.log 2) = -y := by
    dsimp only [t]; rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add]; field_simp [hlog2.ne']
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero] at hconv
  simp_rw [Real.exp_neg] at hconv
  rw [Real.exp_log two_pos] at hconv
  have hlin : (1 - t) * 1 + t * (2 : ℝ)⁻¹ = 1 - y / (2 * Real.log 2) := by
    dsimp only [t]; field_simp [hlog2.ne']; ring
  rw [Real.exp_neg]
  linarith

private lemma exp_075_gt_quad_add_log_birnbaum {k : ℝ} (hk : 0 ≤ k) :
    k ^ 2 / 2 + Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)) <
      Real.exp (0.75 * k) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (0.75 * u) -
    (u ^ 2 / 2 + Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (u ^ 2 + 4) + u)))
  have hrad_pos : ∀ u : ℝ, 0 < Real.sqrt (u ^ 2 + 4) + u := fun u ↦ by
    have hsq : (-u) ^ 2 < u ^ 2 + 4 := by rw [neg_sq]; linarith
    have hlt : -u < Real.sqrt (u ^ 2 + 4) := Real.lt_sqrt_of_sq_lt hsq
    linarith
  have hg_zero : 0 < g 0 := by
    dsimp only [g]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h0 : Real.sqrt (Real.pi / 2) * (Real.sqrt 4 + 0) = Real.sqrt (2 * Real.pi) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [h4, add_zero, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      field_simp [hs2]; rw [Real.sq_sqrt zero_le_two]
    simp only [mul_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, zero_div]
    rw [h0]
    have h2pi : 2 * Real.pi < Real.exp 2 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq := pow_lt_pow_left₀ he1 (by norm_num) two_ne_zero
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq
      linarith [Real.pi_lt_d2]
    have hlog_sqrt : Real.log (Real.sqrt (2 * Real.pi)) < 1 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
      have hlog : Real.log (2 * Real.pi) < 2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr h2pi
      linarith
    linarith
  have hg_deriv : ∀ u : ℝ, HasDerivAt g
      (0.75 * Real.exp (0.75 * u) - (u + 1 / Real.sqrt (u ^ 2 + 4))) u := by
    intro u
    have hs_pos : 0 < Real.sqrt (u ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hru_pos : 0 < Real.sqrt (u ^ 2 + 4) + u := hrad_pos u
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (0.75 * t))
        (0.75 * Real.exp (0.75 * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (0.75 : ℝ)).exp
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 4) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 4
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 4))
        (u / Real.sqrt (u ^ 2 + 4)) u :=
      (hinner.sqrt (by positivity)).congr_deriv (by field_simp [hs_pos.ne'])
    have harg : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.pi / 2) * (Real.sqrt (t ^ 2 + 4) + t))
        (Real.sqrt (Real.pi / 2) * (u / Real.sqrt (u ^ 2 + 4) + 1)) u :=
      (hsqrt.add (hasDerivAt_id u)).const_mul _
    have hlog : HasDerivAt
        (fun t : ℝ ↦ Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (t ^ 2 + 4) + t)))
        (1 / Real.sqrt (u ^ 2 + 4)) u := by
      have harg_ne : Real.sqrt (Real.pi / 2) * (Real.sqrt (u ^ 2 + 4) + u) ≠ 0 := by positivity
      have hsp_ne : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      refine (harg.log harg_ne).congr_deriv ?_
      field_simp [hsp_ne, hs_pos.ne', hru_pos.ne']; ring
    exact (hexp.sub (hsq.add hlog)).congr_deriv (by ring)
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (Differentiable.continuous (fun u ↦ (hg_deriv u).differentiableAt)).continuousOn
      (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hpoly : ∑ i ∈ Finset.range 3, (0.75 * u) ^ i / (i.factorial : ℝ) ≤
        Real.exp (0.75 * u) := Real.sum_le_exp_of_nonneg (by positivity) 3
    have hpoly_eval : (∑ i ∈ Finset.range 3, (0.75 * u) ^ i / (i.factorial : ℝ)) =
        1 + 0.75 * u + (0.75 * u) ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hrad_ge : 2 ≤ Real.sqrt (u ^ 2 + 4) := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
    have hinv_le : 1 / Real.sqrt (u ^ 2 + 4) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two hrad_ge
    have hquad : u + 1 / 2 < 0.75 * (1 + 0.75 * u + (0.75 * u) ^ 2 / 2) := by
      nlinarith [sq_nonneg (27 * u - 28)]
    linarith [hpoly_eval ▸ hpoly]
  have hgk : 0 < g k := by
    rcases eq_or_lt_of_le hk with rfl | hk_pos
    · exact hg_zero
    · exact hg_zero.trans (hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk_pos)
  dsimp only [g] at hgk
  linarith

private lemma quad_add_log_birnbaum_le_of_ge_11 {k : ℝ} (hk : 11 ≤ k) :
    k ^ 2 / 2 + Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)) ≤
      Real.exp (0.42 * k) := by
  have hk0 : 0 ≤ k := by linarith
  have hrad_le : Real.sqrt (k ^ 2 + 4) ≤ k + 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
  have hsp_le : Real.sqrt (Real.pi / 2) < 2 := by
    rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
  have harg_le : Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) ≤ k ^ 2 := by
    have h1 : Real.sqrt (k ^ 2 + 4) + k ≤ 3 * k := by linarith
    have h2 : Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) ≤ 2 * (3 * k) :=
      mul_le_mul hsp_le.le h1 (by positivity) zero_le_two
    nlinarith
  have harg_pos : 0 < Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hlog_le : Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)) ≤ 2 * k := by
    have hlog1 := Real.log_le_log harg_pos harg_le
    have hlog2 : Real.log (k ^ 2) = 2 * Real.log k := by rw [Real.log_pow]; ring
    have hlog3 : Real.log k ≤ k := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < k)]
    linarith
  have hexp_ge : ∑ i ∈ Finset.range 7, (0.42 * k) ^ i / (i.factorial : ℝ) ≤
      Real.exp (0.42 * k) := Real.sum_le_exp_of_nonneg (by positivity) 7
  set m : ℝ := k - 11
  have hm : 0 ≤ m := by dsimp only [m]; linarith
  have hk_eq : k = m + 11 := by dsimp only [m]; ring
  have hpoly_ge : k ^ 2 / 2 + 2 * k ≤
      ∑ i ∈ Finset.range 7, (0.42 * k) ^ i / (i.factorial : ℝ) := by
    rw [hk_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    have hdiff : (1 + (42 / 100 * (m + 11)) + (42 / 100 * (m + 11)) ^ 2 / 2 +
        (42 / 100 * (m + 11)) ^ 3 / 6 + (42 / 100 * (m + 11)) ^ 4 / 24 +
        (42 / 100 * (m + 11)) ^ 5 / 120 + (42 / 100 * (m + 11)) ^ 6 / 720) -
        ((m + 11) ^ 2 / 2 + 2 * (m + 11)) =
        319702133909 / 1250000000000 + m * (10053122762807 / 625000000000) +
        m ^ 2 * (1015206164587 / 250000000000) + m ^ 3 * (25257361689 / 62500000000) +
        m ^ 4 * (5280872247 / 250000000000) + m ^ 5 * (382544127 / 625000000000) +
        m ^ 6 * (9529569 / 1250000000000) := by ring
    linarith [show (0 : ℝ) ≤ 319702133909 / 1250000000000 +
        m * (10053122762807 / 625000000000) + m ^ 2 * (1015206164587 / 250000000000) +
        m ^ 3 * (25257361689 / 62500000000) + m ^ 4 * (5280872247 / 250000000000) +
        m ^ 5 * (382544127 / 625000000000) + m ^ 6 * (9529569 / 1250000000000) by positivity]
  linarith

private lemma quad_add_log_birnbaum_le_sq_add_three {k : ℝ} (hk : 0 ≤ k) :
    k ^ 2 / 2 + Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)) ≤
      k ^ 2 + 3 := by
  have hrad_le : Real.sqrt (k ^ 2 + 4) ≤ k + 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
  have hsp_le : Real.sqrt (Real.pi / 2) < 2 := by
    rw [Real.sqrt_lt' two_pos]; linarith [Real.pi_lt_four]
  have harg_le : Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) ≤ 4 * Real.exp k := by
    have h1 : Real.sqrt (k ^ 2 + 4) + k ≤ 2 * (k + 1) := by linarith
    have h2 : Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) ≤ 4 * (k + 1) := by
      calc
        Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) ≤ 2 * (2 * (k + 1)) :=
          mul_le_mul hsp_le.le h1 (by positivity) zero_le_two
        _ = 4 * (k + 1) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp k) (by norm_num))
  have harg_pos : 0 < Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hlog_le : Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)) ≤ 2 + k := by
    have hlog1 := Real.log_le_log harg_pos harg_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos k).ne', Real.log_exp, Real.log_four_eq] at hlog1
    linarith [Real.log_two_lt_d9]
  nlinarith [sq_nonneg (k - 1)]

private lemma birnbaum_exp_tail_lb {k : ℝ} :
    Real.exp (-(k ^ 2 / 2 + Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)))) <
      gaussianQ k := by
  have hrad_pos : 0 < Real.sqrt (k ^ 2 + 4) + k := by
    have hsq : (-k) ^ 2 < k ^ 2 + 4 := by rw [neg_sq]; linarith
    have hlt : -k < Real.sqrt (k ^ 2 + 4) := Real.lt_sqrt_of_sq_lt hsq
    linarith
  have harg_pos : 0 < Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hrad_pos
  have hexp_eq : Real.exp (-(k ^ 2 / 2 +
      Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)))) =
      2 * gaussianPDFReal 0 1 k / (Real.sqrt (k ^ 2 + 4) + k) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log harg_pos,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsp_eq : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_div (by positivity)]
      field_simp [hs2]; rw [Real.sq_sqrt zero_le_two]
    have hpi2_ne : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsp_eq, show -(k ^ 2 / 2) = -k ^ 2 / 2 by ring]
    field_simp [hpi2_ne, hrad_pos.ne']
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp_eq]
  exact two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ k

private lemma log_nat_le_linear_quarter_root {n : ℕ} (hn : 2000 ≤ n) :
    (6.6 : ℝ) < Real.sqrt (Real.sqrt n) ∧ (n : ℝ) = Real.sqrt (Real.sqrt n) ^ 4 ∧
      Real.log n < (2 / 3 : ℝ) * Real.sqrt (Real.sqrt n) + 3.17 := by
  set u : ℝ := Real.sqrt (Real.sqrt n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2000 : (2000 : ℝ) ≤ n := by exact_mod_cast hn
  have hu4 : u ^ 4 = (n : ℝ) := by
    have h1 : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [h1]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hu66 : (6.6 : ℝ) < u := by
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    have hpow : (6.6 : ℝ) ^ 4 < u ^ 4 := by rw [hu4]; norm_num; linarith
    have hsq1 : (6.6 : ℝ) ^ 2 < u ^ 2 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6.6) 2, sq_nonneg u]
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hlog6 : Real.log 6 < (1.792 : ℝ) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero three_ne_zero]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlog_u : Real.log u ≤ u / 6 + Real.log 6 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 6)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
    linarith
  have hlog_n : Real.log n = 4 * Real.log u := by rw [← hu4, Real.log_pow]; ring
  exact ⟨hu66, hu4.symm, by linarith⟩

private lemma craigOrderStat_regime1 {ω c1 c2 B L σ t : ℝ} {n : ℕ}
    (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) (hn_pos : 0 < n) (hc1 : c1 = craigConstOne ω)
    (hc2 : c2 = craigConstTwo ω) (hB_eq : B = -Real.log (Real.log 2))
    (hL_eq : L = Real.log ((n : ℝ) * c1)) (hL22 : 22 ≤ L)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = B / (2 * c2 * (L + B)))
    (ht : t ≤ -Real.sqrt ((L + B) / c2)) :
    gaussianQ t ^ n ≤ gaussianQ ((t - -Real.sqrt (L / c2)) / σ) := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hc1_pos : 0 < c1 := hc1 ▸ craigConstOne_pos hω
  have hc2_pos : 0 < c2 := hc2 ▸ craigConstTwo_pos hω
  have hB_pos : 0 < B := by linarith [hB_eq, neg_log_log_two_bounds.1]
  have hLB_pos : 0 < L + B := by linarith
  have hexp_B : Real.exp (-B) = Real.log 2 := by
    rw [hB_eq, neg_neg, Real.exp_log (by linarith [Real.log_two_gt_d9])]
  have hexp_L : Real.exp L = (n : ℝ) * c1 := by rw [hL_eq]; exact Real.exp_log (by positivity)
  set sStar : ℝ := Real.sqrt ((L + B) / c2)
  have hsStar_pos : 0 < sStar := Real.sqrt_pos.mpr (div_pos hLB_pos hc2_pos)
  have hsStar_sq : sStar ^ 2 = (L + B) / c2 := Real.sq_sqrt (div_pos hLB_pos hc2_pos).le
  set s : ℝ := -t
  have hs_ge : sStar ≤ s := by dsimp only [s, sStar]; linarith
  have hs_pos : 0 < s := hsStar_pos.trans_le hs_ge
  have hμ_lt_s : Real.sqrt (L / c2) < s :=
    (Real.sqrt_lt_sqrt (div_pos (by linarith) hc2_pos).le
      (div_lt_div_of_pos_right (by linarith) hc2_pos)).trans_le hs_ge
  set z : ℝ := Real.sqrt c2 * (s - Real.sqrt (L / c2))
  have harg_eq : (t - -Real.sqrt (L / c2)) / σ = -((s - Real.sqrt (L / c2)) / σ) := by
    dsimp only [s]; ring
  have hqt : gaussianQ t = 1 - gaussianQ s := by
    rw [show t = -s by dsimp only [s]; ring, gaussianQ_neg]
  rw [harg_eq, gaussianQ_neg, hqt]
  suffices h : gaussianQ ((s - Real.sqrt (L / c2)) / σ) ≤ 1 - (1 - gaussianQ s) ^ n by linarith
  have hq_lb : c1 * Real.exp (-c2 * s ^ 2) ≤ gaussianQ s := by
    rw [hc1, hc2]; exact craigLowerBound_le_gaussianQ hω hs_pos.le
  set y : ℝ := Real.exp (L - c2 * s ^ 2)
  have hy_pos : 0 < y := Real.exp_pos _
  have hy_le_log2 : y ≤ Real.log 2 := by
    rw [← hexp_B]
    refine Real.exp_le_exp.mpr ?_
    have hcs : L + B ≤ c2 * s ^ 2 := by
      have h1 : sStar ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsStar_pos.le hs_ge 2
      rw [hsStar_sq] at h1
      exact ((div_le_iff₀ hc2_pos).mp h1).trans_eq (mul_comm _ _)
    linarith
  have hq_lb_y : y / (n : ℝ) ≤ gaussianQ s := by
    have hy_eq : y / (n : ℝ) = c1 * Real.exp (-c2 * s ^ 2) := by
      dsimp only [y]; rw [sub_eq_add_neg, Real.exp_add, hexp_L]; field_simp [hn_real_pos.ne']
    rwa [hy_eq]
  have h1q_nn : 0 ≤ 1 - gaussianQ s := sub_nonneg.mpr (gaussianQ_lt_one s).le
  have h1q_le : 1 - gaussianQ s ≤ Real.exp (-y / (n : ℝ)) := by
    have h1 := Real.one_sub_le_exp_neg (y / (n : ℝ))
    rw [show -(y / (n : ℝ)) = -y / (n : ℝ) by ring] at h1
    linarith
  have hpow_le : (1 - gaussianQ s) ^ n ≤ Real.exp (-y) := by
    calc
      (1 - gaussianQ s) ^ n ≤ Real.exp (-y / (n : ℝ)) ^ n := pow_le_pow_left₀ h1q_nn h1q_le n
      _ = Real.exp ((n : ℝ) * (-y / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-y) := by congr 1; field_simp [hn_real_pos.ne']
  have hrhs_ge : (1 / 2 : ℝ) * Real.exp (B + L - c2 * s ^ 2) ≤ 1 - (1 - gaussianQ s) ^ n := by
    have hsec := one_sub_exp_neg_ge_secant hy_pos.le hy_le_log2
    have hinv_log2 : (Real.log 2)⁻¹ = Real.exp B := by rw [← hexp_B, Real.exp_neg, inv_inv]
    have heq_sec : y / (2 * Real.log 2) = (1 / 2 : ℝ) * Real.exp (B + L - c2 * s ^ 2) := by
      calc
        y / (2 * Real.log 2) = (1 / 2 : ℝ) * (Real.exp B * Real.exp (L - c2 * s ^ 2)) := by
          rw [← hinv_log2]; dsimp only [y]; ring
        _ = (1 / 2 : ℝ) * Real.exp (B + L - c2 * s ^ 2) := by rw [← Real.exp_add, add_sub_assoc]
    linarith
  have hlhs_le : gaussianQ ((s - Real.sqrt (L / c2)) / σ) ≤
      (1 / 2 : ℝ) * Real.exp (-(L + B) * z ^ 2 / B) := by
    have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg (sub_pos.mpr hμ_lt_s).le hσ_pos.le)
    have hexp_arg : -((s - Real.sqrt (L / c2)) / σ) ^ 2 / 2 = -(L + B) * z ^ 2 / B := by
      have hz2 : z ^ 2 = c2 * (s - Real.sqrt (L / c2)) ^ 2 := by
        dsimp only [z]; rw [mul_pow, Real.sq_sqrt hc2_pos.le]
      rw [div_pow, hσ_sq, hz2]
      field_simp [hc2_pos.ne', hB_pos.ne', hLB_pos.ne']
    rwa [hexp_arg] at hch
  have hexp_diff : -(L + B) * z ^ 2 / B ≤ B + L - c2 * s ^ 2 := by
    have hc2s : Real.sqrt c2 * s = z + Real.sqrt L := by
      have hsqrt_div : Real.sqrt c2 * Real.sqrt (L / c2) = Real.sqrt L := by
        rw [← Real.sqrt_mul hc2_pos.le, mul_div_cancel₀ _ hc2_pos.ne']
      dsimp only [z]; linarith
    have hc2s_sq : c2 * s ^ 2 = z ^ 2 + 2 * z * Real.sqrt L + L := by
      calc
        c2 * s ^ 2 = (Real.sqrt c2 * s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc2_pos.le]
        _ = (z + Real.sqrt L) ^ 2 := by rw [hc2s]
        _ = z ^ 2 + 2 * z * Real.sqrt L + Real.sqrt L ^ 2 := by ring
        _ = z ^ 2 + 2 * z * Real.sqrt L + L := by rw [Real.sq_sqrt (by linarith)]
    have hsq_id : B + L - c2 * s ^ 2 - -(L + B) * z ^ 2 / B =
        (Real.sqrt (L / B) * z - Real.sqrt B) ^ 2 := by
      rw [hc2s_sq, sub_sq]
      have h1 : (Real.sqrt (L / B) * z) ^ 2 = (L / B) * z ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hB_pos.le)]
      have h2 : Real.sqrt (L / B) * Real.sqrt B = Real.sqrt L := by
        rw [← Real.sqrt_mul (div_nonneg (by linarith) hB_pos.le), div_mul_cancel₀ _ hB_pos.ne']
      have h4 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
      rw [h1, show 2 * (Real.sqrt (L / B) * z) * Real.sqrt B =
        2 * (Real.sqrt (L / B) * Real.sqrt B) * z by ring, h2, h4]
      field_simp [hB_pos.ne']
      ring
    linarith [sq_nonneg (Real.sqrt (L / B) * z - Real.sqrt B)]
  exact hlhs_le.trans
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_diff) (by norm_num)).trans hrhs_ge)

private lemma craigOrderStat_regime2 {ω c1 c2 B L σ t : ℝ} {n : ℕ}
    (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) (hn_pos : 0 < n) (hc1 : c1 = craigConstOne ω)
    (hc2 : c2 = craigConstTwo ω) (hB_eq : B = -Real.log (Real.log 2))
    (hL_eq : L = Real.log ((n : ℝ) * c1)) (hL22 : 22 ≤ L) (hσ_pos : 0 < σ)
    (ht1 : -Real.sqrt ((L + B) / c2) < t) (ht2 : t ≤ -Real.sqrt (L / c2)) :
    gaussianQ t ^ n ≤ gaussianQ ((t - -Real.sqrt (L / c2)) / σ) := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hc1_pos : 0 < c1 := hc1 ▸ craigConstOne_pos hω
  have hc2_pos : 0 < c2 := hc2 ▸ craigConstTwo_pos hω
  have hB_pos : 0 < B := by linarith [hB_eq, neg_log_log_two_bounds.1]
  have hLB_pos : 0 < L + B := by linarith
  have hexp_B : Real.exp (-B) = Real.log 2 := by
    rw [hB_eq, neg_neg, Real.exp_log (by linarith [Real.log_two_gt_d9])]
  have hexp_L : Real.exp L = (n : ℝ) * c1 := by rw [hL_eq]; exact Real.exp_log (by positivity)
  set sStar : ℝ := Real.sqrt ((L + B) / c2)
  have hsStar_pos : 0 < sStar := Real.sqrt_pos.mpr (div_pos hLB_pos hc2_pos)
  have hsStar_sq : sStar ^ 2 = (L + B) / c2 := Real.sq_sqrt (div_pos hLB_pos hc2_pos).le
  have hrhs : (1 / 2 : ℝ) ≤ gaussianQ ((t - -Real.sqrt (L / c2)) / σ) := by
    rw [← gaussianQ_zero]
    exact antitone_gaussianQ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht2) hσ_pos.le)
  have hq_sStar : Real.log 2 / (n : ℝ) ≤ gaussianQ sStar := by
    have h1 := craigLowerBound_le_gaussianQ hω hsStar_pos.le
    have heq : craigLowerBound ω sStar = Real.log 2 / (n : ℝ) := by
      rw [craigLowerBound_def, ← hc1, ← hc2, hsStar_sq,
        show -c2 * ((L + B) / c2) = -(L + B) by field_simp [hc2_pos.ne'],
        neg_add, Real.exp_add, Real.exp_neg, hexp_L, hexp_B]
      field_simp [hn_real_pos.ne', hc1_pos.ne']
    rwa [heq] at h1
  have hq_t : gaussianQ t ≤ 1 - Real.log 2 / (n : ℝ) := by
    have h1 : gaussianQ t ≤ gaussianQ (-sStar) := antitone_gaussianQ ht1.le
    rw [gaussianQ_neg] at h1
    linarith
  have hle_exp : gaussianQ t ≤ Real.exp (-Real.log 2 / (n : ℝ)) := by
    have h1 := Real.one_sub_le_exp_neg (Real.log 2 / (n : ℝ))
    rw [show -(Real.log 2 / (n : ℝ)) = -Real.log 2 / (n : ℝ) by ring] at h1
    linarith
  have hpow : gaussianQ t ^ n ≤ 1 / 2 := by
    calc
      gaussianQ t ^ n ≤ Real.exp (-Real.log 2 / (n : ℝ)) ^ n :=
        pow_le_pow_left₀ (gaussianQ_nonneg t) hle_exp n
      _ = Real.exp ((n : ℝ) * (-Real.log 2 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-Real.log 2) := by congr 1; field_simp [hn_real_pos.ne']
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  exact hpow.trans hrhs

private lemma craigOrderStat_regime3 {ω c1 c2 B L σ t : ℝ} {n : ℕ}
    (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) (hn_pos : 0 < n) (hc1 : c1 = craigConstOne ω)
    (hc2 : c2 = craigConstTwo ω) (hB_eq : B = -Real.log (Real.log 2))
    (hL_eq : L = Real.log ((n : ℝ) * c1)) (hL22 : 22 ≤ L)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = B / (2 * c2 * (L + B)))
    (ht2 : -Real.sqrt (L / c2) < t) (ht3 : t ≤ 0) :
    gaussianQ t ^ n ≤ gaussianQ ((t - -Real.sqrt (L / c2)) / σ) := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hc1_pos : 0 < c1 := hc1 ▸ craigConstOne_pos hω
  have hc2_pos : 0 < c2 := hc2 ▸ craigConstTwo_pos hω
  have hB_bounds := neg_log_log_two_bounds
  have hB_lb : (0.365 : ℝ) < B := hB_eq ▸ hB_bounds.1
  have hB_ub : B < (0.368 : ℝ) := hB_eq ▸ hB_bounds.2
  have hB_pos : 0 < B := by linarith
  have hLB_pos : 0 < L + B := by linarith
  have hexp_L : Real.exp L = (n : ℝ) * c1 := by rw [hL_eq]; exact Real.exp_log (by positivity)
  set k : ℝ := (t - -Real.sqrt (L / c2)) / σ
  have hk_pos : 0 < k := div_pos (sub_pos.mpr ht2) hσ_pos
  have ht_eq : t = -Real.sqrt (L / c2) + k * σ := by
    dsimp only [k]; rw [div_mul_cancel₀ _ hσ_pos.ne']; ring
  set α : ℝ := Real.sqrt (2 * B * L / (L + B))
  set β : ℝ := B / (2 * (L + B))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (by positivity) hLB_pos)
  have hβ_pos : 0 < β := div_pos hB_pos (by positivity)
  have hβ_eq : c2 * σ ^ 2 = β := by
    rw [hσ_sq]; dsimp only [β]; field_simp [hc2_pos.ne', hLB_pos.ne']
  have hsqrt_Lc2 : Real.sqrt (L / c2) * c2 = Real.sqrt (L * c2) := by
    have h2 : Real.sqrt (L / c2) * Real.sqrt c2 = Real.sqrt L := by
      rw [← Real.sqrt_mul (div_nonneg (by linarith) hc2_pos.le), div_mul_cancel₀ _ hc2_pos.ne']
    calc
      Real.sqrt (L / c2) * c2 = Real.sqrt (L / c2) * (Real.sqrt c2 * Real.sqrt c2) := by
        rw [Real.mul_self_sqrt hc2_pos.le]
      _ = Real.sqrt L * Real.sqrt c2 := by rw [← mul_assoc, h2]
      _ = Real.sqrt (L * c2) := (Real.sqrt_mul (by linarith) c2).symm
  have hα_eq : 2 * Real.sqrt (L * c2) * σ = α := by
    have hsq : (2 * Real.sqrt (L * c2) * σ) ^ 2 = α ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hσ_sq]
      dsimp only [α]
      rw [Real.sq_sqrt (div_pos (by positivity) hLB_pos).le]
      field_simp [hc2_pos.ne', hLB_pos.ne']
    exact (sq_eq_sq₀ (by positivity) hα_pos.le).mp hsq
  have hk_le : k ≤ Real.sqrt (L / c2) / σ := (le_div_iff₀ hσ_pos).mpr (by linarith)
  have hqt_le : gaussianQ t ^ n ≤ Real.exp (-Real.exp (α * k - β * k ^ 2)) := by
    have hlb := craigLowerBound_le_gaussianQ hω (neg_nonneg.mpr ht3)
    rw [craigLowerBound_def, neg_sq, ← hc1, ← hc2] at hlb
    have hexp_ident : L - c2 * t ^ 2 = α * k - β * k ^ 2 := by
      have hsq1 : Real.sqrt (L / c2) ^ 2 = L / c2 :=
        Real.sq_sqrt (div_nonneg (by linarith) hc2_pos.le)
      have h1 : c2 * t ^ 2 = L - (2 * Real.sqrt (L * c2) * σ) * k + (c2 * σ ^ 2) * k ^ 2 := by
        calc
          c2 * t ^ 2 = c2 * (-Real.sqrt (L / c2) + k * σ) ^ 2 := by rw [ht_eq]
          _ = c2 * Real.sqrt (L / c2) ^ 2 - 2 * (Real.sqrt (L / c2) * c2) * σ * k +
                (c2 * σ ^ 2) * k ^ 2 := by ring
          _ = c2 * (L / c2) - 2 * Real.sqrt (L * c2) * σ * k + (c2 * σ ^ 2) * k ^ 2 := by
            rw [hsq1, hsqrt_Lc2]
          _ = L - (2 * Real.sqrt (L * c2) * σ) * k + (c2 * σ ^ 2) * k ^ 2 := by
            rw [mul_div_cancel₀ _ hc2_pos.ne']
      rw [h1, hα_eq, hβ_eq]; ring
    have hqt_neg : gaussianQ t = 1 - gaussianQ (-t) := by simpa using gaussianQ_neg (-t)
    have hq_exp_lb : Real.exp (α * k - β * k ^ 2) / (n : ℝ) ≤ gaussianQ (-t) := by
      have heq : Real.exp (α * k - β * k ^ 2) / (n : ℝ) = c1 * Real.exp (-c2 * t ^ 2) := by
        rw [← hexp_ident, sub_eq_add_neg, Real.exp_add, hexp_L]; field_simp [hn_real_pos.ne']
      rwa [heq]
    have h1q_le : gaussianQ t ≤ Real.exp (-Real.exp (α * k - β * k ^ 2) / (n : ℝ)) := by
      have h1 := Real.one_sub_le_exp_neg (Real.exp (α * k - β * k ^ 2) / (n : ℝ))
      rw [show -(Real.exp (α * k - β * k ^ 2) / (n : ℝ)) =
        -Real.exp (α * k - β * k ^ 2) / (n : ℝ) by ring] at h1
      linarith
    calc
      gaussianQ t ^ n ≤ Real.exp (-Real.exp (α * k - β * k ^ 2) / (n : ℝ)) ^ n :=
        pow_le_pow_left₀ (gaussianQ_nonneg t) h1q_le n
      _ = Real.exp ((n : ℝ) * (-Real.exp (α * k - β * k ^ 2) / (n : ℝ))) :=
        (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-Real.exp (α * k - β * k ^ 2)) := by
        congr 1; field_simp [hn_real_pos.ne']
  have hα_lb : (0.847 : ℝ) < α := by
    have hsq_lt : (0.847 : ℝ) ^ 2 < 2 * B * L / (L + B) := by rw [lt_div_iff₀ hLB_pos]; nlinarith
    exact (Real.lt_sqrt (by norm_num)).mpr hsq_lt
  have hβ_ub : β < (0.368 : ℝ) / 44 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hquad_le_exp :
      k ^ 2 / 2 + Real.log (Real.sqrt (Real.pi / 2) * (Real.sqrt (k ^ 2 + 4) + k)) ≤
        Real.exp (α * k - β * k ^ 2) := by
    by_cases hk11 : k ≤ 11
    · have hslope : (0.75 : ℝ) ≤ α - β * k := by
        have h11 : β * k ≤ 11 * (0.368 / 44) := by nlinarith
        linarith
      have hexp_mono : Real.exp (0.75 * k) ≤ Real.exp (α * k - β * k ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show α * k - β * k ^ 2 = (α - β * k) * k by ring]
        exact mul_le_mul_of_nonneg_right hslope hk_pos.le
      exact (exp_075_gt_quad_add_log_birnbaum hk_pos.le).le.trans hexp_mono
    · have hk11' : (11 : ℝ) ≤ k := (lt_of_not_ge hk11).le
      have hhalf_id : β * (Real.sqrt (L / c2) / σ) = α / 2 := by
        calc
          β * (Real.sqrt (L / c2) / σ) = (c2 * σ ^ 2) * (Real.sqrt (L / c2) / σ) := by rw [hβ_eq]
          _ = (Real.sqrt (L / c2) * c2) * σ := by field_simp [hσ_pos.ne']
          _ = Real.sqrt (L * c2) * σ := by rw [hsqrt_Lc2]
          _ = α / 2 := by linarith [hα_eq]
      have hslope : (0.42 : ℝ) ≤ α - β * k := by
        have h1 : β * k ≤ β * (Real.sqrt (L / c2) / σ) :=
          mul_le_mul_of_nonneg_left hk_le hβ_pos.le
        linarith
      have hexp_mono : Real.exp (0.42 * k) ≤ Real.exp (α * k - β * k ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show α * k - β * k ^ 2 = (α - β * k) * k by ring]
        exact mul_le_mul_of_nonneg_right hslope hk_pos.le
      exact (quad_add_log_birnbaum_le_of_ge_11 hk11').trans hexp_mono
  exact hqt_le.trans
    ((Real.exp_le_exp.mpr (neg_le_neg hquad_le_exp)).trans birnbaum_exp_tail_lb.le)

private lemma craigOrderStat_regime4 {ω c1 c2 B L σ t : ℝ} {n : ℕ}
    (hω : ω ∈ Set.Ioo 0 (Real.pi / 2)) (hn2000 : 2000 ≤ n) (hc1 : c1 = craigConstOne ω)
    (hc2 : c2 = craigConstTwo ω) (hc2_sq_le : (120 * c2) ^ 2 ≤ (n : ℝ))
    (hB_eq : B = -Real.log (Real.log 2)) (hL_eq : L = Real.log ((n : ℝ) * c1)) (hL22 : 22 ≤ L)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = B / (2 * c2 * (L + B))) (ht_pos : 0 < t) :
    gaussianQ t ^ n ≤ gaussianQ ((t - -Real.sqrt (L / c2)) / σ) := by
  have hn_real_pos : (0 : ℝ) < n := by positivity
  have hc1_pos : 0 < c1 := hc1 ▸ craigConstOne_pos hω
  have hc1_lt_half : c1 < 1 / 2 := hc1 ▸ craigConstOne_lt_half hω
  have hc2_pos : 0 < c2 := hc2 ▸ craigConstTwo_pos hω
  have hB_bounds := neg_log_log_two_bounds
  have hB_lb : (0.365 : ℝ) < B := hB_eq ▸ hB_bounds.1
  have hB_ub : B < (0.368 : ℝ) := hB_eq ▸ hB_bounds.2
  have hB_pos : 0 < B := by linarith
  have hLB_pos : 0 < L + B := by linarith
  have hq_pow : gaussianQ t ^ n ≤ Real.exp (-((n : ℝ) * (Real.log 2 + t ^ 2 / 2))) := by
    have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two ht_pos.le
    have hch' : gaussianQ t ≤ Real.exp (-(Real.log 2 + t ^ 2 / 2)) := by
      have heq : (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) = Real.exp (-(Real.log 2 + t ^ 2 / 2)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log two_pos]; ring_nf
      rwa [heq] at hch
    calc
      gaussianQ t ^ n ≤ Real.exp (-(Real.log 2 + t ^ 2 / 2)) ^ n :=
        pow_le_pow_left₀ (gaussianQ_nonneg t) hch' n
      _ = Real.exp ((n : ℝ) * (-(Real.log 2 + t ^ 2 / 2))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-((n : ℝ) * (Real.log 2 + t ^ 2 / 2))) := by congr 1; ring
  set k : ℝ := (t - -Real.sqrt (L / c2)) / σ
  have hk_pos : 0 < k := div_pos (by linarith [Real.sqrt_nonneg (L / c2)]) hσ_pos
  have hbirn : Real.exp (-(k ^ 2 + 3)) < gaussianQ k := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg (quad_add_log_birnbaum_le_sq_add_three hk_pos.le))
    exact h1.trans_lt birnbaum_exp_tail_lb
  have hk_sq_le : k ^ 2 + 3 ≤ (4 * c2 * (L + B) / B) * t ^ 2 + 4 * L * (L + B) / B + 3 := by
    have hk_pos_eq : k = (t + Real.sqrt (L / c2)) / σ := by dsimp only [k]; ring
    have hsq_L : Real.sqrt (L / c2) ^ 2 = L / c2 :=
      Real.sq_sqrt (div_nonneg (by linarith) hc2_pos.le)
    have hsum_sq : (t + Real.sqrt (L / c2)) ^ 2 ≤ 2 * t ^ 2 + 2 * (L / c2) := by
      nlinarith [sq_nonneg (t - Real.sqrt (L / c2)), hsq_L]
    have hinv_σ2 : (σ ^ 2)⁻¹ = 2 * c2 * (L + B) / B := by rw [hσ_sq, inv_div]
    calc
      k ^ 2 + 3 = (t + Real.sqrt (L / c2)) ^ 2 * (σ ^ 2)⁻¹ + 3 := by
        rw [hk_pos_eq, div_pow, div_eq_mul_inv]
      _ ≤ (2 * t ^ 2 + 2 * (L / c2)) * (2 * c2 * (L + B) / B) + 3 := by
        rw [← hinv_σ2]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hsum_sq (inv_nonneg.mpr (sq_nonneg σ))) 3
      _ = (4 * c2 * (L + B) / B) * t ^ 2 + 4 * L * (L + B) / B + 3 := by
        field_simp [hc2_pos.ne', hB_pos.ne']; ring
  obtain ⟨hu66, hu4, hlog_n_lt⟩ := log_nat_le_linear_quarter_root hn2000
  set u : ℝ := Real.sqrt (Real.sqrt n)
  have hu66' : (6.6 : ℝ) < u := hu66
  have hu4' : (n : ℝ) = u ^ 4 := hu4
  have hlog_n_lt' : Real.log n < (2 / 3 : ℝ) * u + 3.17 := hlog_n_lt
  have hL_lt : L < (2 / 3 : ℝ) * u + 3.17 := by
    have hc1_log : Real.log c1 < 0 := Real.log_neg hc1_pos (by linarith)
    have hL_lt_log_n : L < Real.log n := by
      rw [hL_eq, Real.log_mul hn_real_pos.ne' hc1_pos.ne']; linarith
    exact hL_lt_log_n.trans hlog_n_lt'
  have hc2_le_u2 : 120 * c2 ≤ u ^ 2 := by
    have h1 : (120 * c2) ^ 2 ≤ (u ^ 2) ^ 2 := by
      calc
        (120 * c2) ^ 2 ≤ (n : ℝ) := hc2_sq_le
        _ = u ^ 4 := hu4'
        _ = (u ^ 2) ^ 2 := by ring
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 120) hc2_pos.le, sq_nonneg u]
  set m : ℝ := u - 6.6
  have hm : 0 ≤ m := by dsimp only [m]; linarith [hu66']
  have hu_eq : u = m + 6.6 := by dsimp only [m]; ring
  have hcoeff_t : 4 * c2 * (L + B) / B ≤ (n : ℝ) / 2 := by
    rw [div_le_iff₀ hB_pos]
    have h1 : 4 * c2 * (L + B) ≤ 4 * (u ^ 2 / 120) * ((2 / 3 : ℝ) * u + 3.538) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) zero_le_four)
        (by linarith [hL_lt, hB_ub]) (by positivity) (by positivity)
    have hpoly : 4 * (u ^ 2 / 120) * ((2 / 3 : ℝ) * u + 3.538) ≤ (u ^ 4 / 2) * 0.365 := by
      rw [hu_eq]
      have hid : ((m + 6.6) ^ 4 / 2) * (365 / 1000 : ℝ) -
          4 * ((m + 6.6) ^ 2 / 120) * ((2 / 3 : ℝ) * (m + 6.6) + 3538 / 1000) =
          83690739 / 250000 + m * (1283821 / 6250) + m ^ 2 * (88388 / 1875) +
          m ^ 3 * (21581 / 4500) + m ^ 4 * (73 / 400) := by ring
      linarith [show (0 : ℝ) ≤ 83690739 / 250000 + m * (1283821 / 6250) +
          m ^ 2 * (88388 / 1875) + m ^ 3 * (21581 / 4500) + m ^ 4 * (73 / 400) by positivity]
    have h3 : (u ^ 4 / 2) * 0.365 ≤ ((n : ℝ) / 2) * B := by
      rw [← hu4']; exact mul_le_mul_of_nonneg_left hB_lb.le (by positivity)
    linarith
  have hconst_term : 4 * L * (L + B) / B + 3 ≤ (n : ℝ) * Real.log 2 := by
    have hnum : 4 * L * (L + B) ≤ 4 * ((2 / 3 : ℝ) * u + 3.17) * ((2 / 3 : ℝ) * u + 3.538) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL_lt.le zero_le_four)
        (by linarith [hL_lt, hB_ub]) hLB_pos.le (by positivity)
    have hdiv : 4 * L * (L + B) / B ≤
        4 * ((2 / 3 : ℝ) * u + 3.17) * ((2 / 3 : ℝ) * u + 3.538) / 0.365 :=
      div_le_div₀ (by positivity) hnum (by norm_num) hB_lb.le
    have h1 : 4 * L * (L + B) / B + 3 ≤
        4 * ((2 / 3 : ℝ) * u + 3.17) * ((2 / 3 : ℝ) * u + 3.538) / 0.365 + 3 := by linarith
    have h2 : 4 * ((2 / 3 : ℝ) * u + 3.17) * ((2 / 3 : ℝ) * u + 3.538) / 0.365 + 3 ≤
        u ^ 4 * 0.693 := by
      rw [hu_eq]
      have hid : (m + 6.6) ^ 4 * (0.693 : ℝ) -
          (4 * ((2 / 3 : ℝ) * (m + 6.6) + 3.17) *
            ((2 / 3 : ℝ) * (m + 6.6) + 3.538) / (0.365 : ℝ) + 3) =
          29812352469 / 45625000 + m * (4678650679 / 6843750) +
          m ^ 2 * (1447468367 / 8212500) + m ^ 3 * (22869 / 1250) +
          m ^ 4 * (693 / 1000) := by norm_num; ring
      linarith [show (0 : ℝ) ≤ 29812352469 / 45625000 + m * (4678650679 / 6843750) +
          m ^ 2 * (1447468367 / 8212500) + m ^ 3 * (22869 / 1250) +
          m ^ 4 * (693 / 1000) by positivity]
    have h3 : u ^ 4 * 0.693 ≤ (n : ℝ) * Real.log 2 := by
      rw [← hu4']
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) hn_real_pos.le
    exact h1.trans (h2.trans h3)
  have hcomp : k ^ 2 + 3 ≤ (n : ℝ) * (Real.log 2 + t ^ 2 / 2) := by
    calc
      k ^ 2 + 3 ≤ (4 * c2 * (L + B) / B) * t ^ 2 + (4 * L * (L + B) / B + 3) := by linarith
      _ ≤ ((n : ℝ) / 2) * t ^ 2 + (n : ℝ) * Real.log 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff_t (sq_nonneg t)) hconst_term
      _ = (n : ℝ) * (Real.log 2 + t ^ 2 / 2) := by ring
  exact hq_pow.trans ((Real.exp_le_exp.mpr (neg_le_neg hcomp)).trans hbirn.le)

/-- **Gaussian upper-tail power dominance**: above `craigOrderStatThreshold ω`, the $n$-th power
of the standard Gaussian upper tail is bounded globally on $\mathbb{R}$ by the shifted and
rescaled upper tail $Q((t - \mu_n(\omega)) / \sqrt{v_n(\omega)})$. -/
theorem gaussianQ_pow_le_gaussianQ_craigOrderStat {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2))
    {n : ℕ} (hn : craigOrderStatThreshold ω ≤ n) (t : ℝ) :
    gaussianQ t ^ n ≤
      gaussianQ ((t - craigOrderStatMean ω n) / Real.sqrt (craigOrderStatVar ω n)) := by
  obtain ⟨hn2000, hL22, hc2_sq_le⟩ := threshold_implications hω hn
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn2000
  set c1 : ℝ := craigConstOne ω
  set c2 : ℝ := craigConstTwo ω
  set B : ℝ := -Real.log (Real.log 2)
  set L : ℝ := Real.log ((n : ℝ) * c1)
  set σ : ℝ := Real.sqrt (craigOrderStatVar ω n)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (craigOrderStatVar_pos hω hn)
  have hσ_sq : σ ^ 2 = B / (2 * c2 * (L + B)) := by
    rw [Real.sq_sqrt (craigOrderStatVar_pos hω hn).le, craigOrderStatVar_def]
    dsimp only [B, L, c1, c2]; ring
  rw [craigOrderStatMean_def]
  by_cases ht1 : t ≤ -Real.sqrt ((L + B) / c2)
  · exact craigOrderStat_regime1 hω hn_pos rfl rfl rfl rfl hL22 hσ_pos hσ_sq ht1
  · have ht1' : -Real.sqrt ((L + B) / c2) < t := lt_of_not_ge ht1
    by_cases ht2 : t ≤ -Real.sqrt (L / c2)
    · exact craigOrderStat_regime2 hω hn_pos rfl rfl rfl rfl hL22 hσ_pos ht1' ht2
    · have ht2' : -Real.sqrt (L / c2) < t := lt_of_not_ge ht2
      by_cases ht3 : t ≤ 0
      · exact craigOrderStat_regime3 hω hn_pos rfl rfl rfl rfl hL22 hσ_pos hσ_sq ht2' ht3
      · exact craigOrderStat_regime4 hω hn2000 rfl rfl hc2_sq_le rfl rfl hL22 hσ_pos hσ_sq
          (lt_of_not_ge ht3)

/-- Cumulative distribution function inequality corresponding to
`ProbabilityTheory.gaussianQ_pow_le_gaussianQ_craigOrderStat`:
$\Phi((t - \mu_n(\omega)) / \sqrt{v_n(\omega)}) \le 1 - Q(t)^n$. -/
theorem cdf_gaussianReal_le_one_sub_gaussianQ_pow {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2))
    {n : ℕ} (hn : craigOrderStatThreshold ω ≤ n) (t : ℝ) :
    cdf (gaussianReal (craigOrderStatMean ω n) (craigOrderStatVar ω n).toNNReal) t ≤
      1 - gaussianQ t ^ n := by
  have hv_pos : 0 < craigOrderStatVar ω n := craigOrderStatVar_pos hω hn
  have hv_ne : (craigOrderStatVar ω n).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv_ne,
    Real.coe_toNNReal _ hv_pos.le]
  have hq : 1 - gaussianQ ((t - craigOrderStatMean ω n) / Real.sqrt (craigOrderStatVar ω n)) =
      cdf (gaussianReal 0 1)
        ((t - craigOrderStatMean ω n) / Real.sqrt (craigOrderStatVar ω n)) := by
    rw [gaussianQ_eq_one_sub_cdf]; ring
  rw [← hq]
  linarith [gaussianQ_pow_le_gaussianQ_craigOrderStat hω hn t]

/-- Exact closed-form cumulative distribution function of the minimum of $n \ge 1$ independent
standard Gaussian random variables:
$\mathbb{P}(\min_{1 \le i \le n} Z_i \le t) = 1 - Q(t)^n$. -/
theorem cdf_map_orderStatistic_zero_gaussianReal_eq (n : ℕ) [NeZero n] (t : ℝ) :
    cdf ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (TauCeti.orderStatistic (0 : Fin n))) t =
      1 - gaussianQ t ^ n := by
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
  set p : ℝ := cdf (gaussianReal 0 1) t
  have h1p : 1 - p = gaussianQ t := (gaussianQ_eq_one_sub_cdf t).symm
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hbinom : (1 : ℝ) = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    have hp := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hp
    conv_lhs => rw [hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, Finset.sum_insert h0_not, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
    one_mul, Nat.sub_zero] at hbinom
  rw [← h1p]
  linarith

/-- Stochastic dominance for the minimum of $n$ independent standard Gaussian random variables on
the canonical product space: for every $t \in \mathbb{R}$,
$\Phi((t - \mu_n(\omega)) / \sqrt{v_n(\omega)}) \le \mathbb{P}(\min_{1 \le i \le n} Z_i \le t)$. -/
theorem cdf_map_orderStatistic_zero_gaussianReal_ge {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2))
    {n : ℕ} [NeZero n] (hn : craigOrderStatThreshold ω ≤ n) (t : ℝ) :
    cdf (gaussianReal (craigOrderStatMean ω n) (craigOrderStatVar ω n).toNNReal) t ≤
      cdf ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (TauCeti.orderStatistic (0 : Fin n))) t := by
  rw [cdf_map_orderStatistic_zero_gaussianReal_eq n t]
  exact cdf_gaussianReal_le_one_sub_gaussianQ_pow hω hn t

/-- Random-variable form of `ProbabilityTheory.cdf_map_orderStatistic_zero_gaussianReal_ge`:
for any universe-polymorphic measurable space $(\Omega, P)$ and independent standard Gaussian
random variables $Z_1, \dots, Z_n$,
$\Phi((t - \mu_n(\omega)) / \sqrt{v_n(\omega)}) \le P(\min_{1 \le i \le n} Z_i \le t)$. -/
theorem measureReal_orderStatistic_zero_gaussianReal_ge_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.pi / 2))
    {n : ℕ} [NeZero n] (hn : craigOrderStatThreshold ω ≤ n) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (t : ℝ) :
    cdf (gaussianReal (craigOrderStatMean ω n) (craigOrderStatVar ω n).toNNReal) t ≤
      P.real {y | TauCeti.orderStatistic (0 : Fin n) (fun i ↦ Z i y) ≤ t} := by
  have hpi := hindep.hasLaw_pi hZ
  have hlaw_min : HasLaw (fun y ↦ TauCeti.orderStatistic (0 : Fin n) (fun i ↦ Z i y))
      ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (TauCeti.orderStatistic (0 : Fin n)))
      P :=
    (hasLaw_map (TauCeti.measurable_orderStatistic 0).aemeasurable).comp hpi
  have heq_prob :
      P.real {y | TauCeti.orderStatistic (0 : Fin n) (fun i ↦ Z i y) ≤ t} =
        cdf ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
          (TauCeti.orderStatistic (0 : Fin n))) t := by
    rw [cdf_eq_real]
    exact hlaw_min.measureReal_eq (p := fun x : ℝ ↦ x ≤ t) measurableSet_Iic
  rw [heq_prob]
  exact cdf_map_orderStatistic_zero_gaussianReal_ge hω hn t

end ProbabilityTheory

end
