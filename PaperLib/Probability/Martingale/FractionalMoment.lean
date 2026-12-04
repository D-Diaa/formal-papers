module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.MeanInequalities

/-!
# Fractional-Moment Martingale Variations and Exponential Supermartingales

This module develops the fractional-moment ($1 < \beta \le 2$) variation processes, pointwise
exponential majorants, standard and sharpened $(\beta - 1)^{\beta - 1}$ exponential
supermartingales, and concentration inequalities of Fan–Grama–Liu (2015, 2017) for discrete-time
martingale-difference sequences with finite $\beta$-th moments:

1. **Analytic fractional-moment inequalities and dual rate** (`MeasureTheory.fractionalMomentRate`,
   `MeasureTheory.fractionalMomentOptLambda`, `MeasureTheory.sq_div_one_add_le_sharpened_rpow`,
   `MeasureTheory.exp_mul_sub_sharpened_rpow_le`, `MeasureTheory.exp_mul_sub_rpow_le`): weighted
   AM–GM bound $s^2 / (1 + s) \le (\beta - 1)^{\beta - 1} s^\beta$, sharpened and standard
   pointwise exponential inequalities, and Legendre–Fenchel maximization of
   $\lambda x - \lambda^\beta$ on $[0, \infty)$.
2. **Fractional-moment variation processes** (`MeasureTheory.posFractionalVar`,
   `MeasureTheory.negCondFractionalVar`, `MeasureTheory.fractionalMomentVar`): the sign-split
   $\beta$-variation
   $W_n(\beta) = \sum_{k=0}^{n-1} \bigl((\xi_k^+)^\beta +
   \mathbb{E}[(\xi_k^-)^\beta \mid \mathcal{F}_k]\bigr)$.
3. **Standard and sharpened exponential supermartingales**
   (`MeasureTheory.fractionalMomentExpProcess`, `MeasureTheory.sharpenedFractionalExpProcess`):
   supermartingale and unit-expectation bounds under either `Integrable (|ξ k| ^ β)` or
   `MemLp (ξ k) (ENNReal.ofReal β) μ`.
4. **Tail inequalities and fair-coin witness**: fixed-variation bounds under $W_n(\beta) \le v$
   and $W_n(\beta) \le v^\beta$ (standard and sharpened), self-normalized lower-slice bounds, and
   a non-vacuity witness at $\beta = 3 / 2$ on `Bool`.

## Main declarations

* `MeasureTheory.fractionalMomentRate`, `MeasureTheory.fractionalMomentOptLambda`,
  `MeasureTheory.fractionalMomentOptLambda_mul_sub_rpow`,
  `MeasureTheory.mul_sub_rpow_le_fractionalMomentRate`,
  `MeasureTheory.isMaxOn_mul_sub_rpow_Ici`, `MeasureTheory.sq_div_one_add_le_sharpened_rpow`,
  `MeasureTheory.exp_mul_sub_sharpened_rpow_le`, `MeasureTheory.exp_mul_sub_rpow_le`: fractional
  dual rate and pointwise exponential majorants.
* `MeasureTheory.posFractionalVar`, `MeasureTheory.negCondFractionalVar`,
  `MeasureTheory.fractionalMomentVar`, `MeasureTheory.ae_nonneg_fractionalMomentVar`,
  `MeasureTheory.stronglyAdapted_fractionalMomentVar`: sign-split fractional variation.
* `MeasureTheory.fractionalMomentExpProcess`, `MeasureTheory.sharpenedFractionalExpProcess`,
  `MeasureTheory.IsMartingaleDifference.supermartingale_sharpenedFractionalExpProcess`,
  `MeasureTheory.IsMartingaleDifference.integral_sharpenedFractionalExpProcess_le_one`,
  `MeasureTheory.IsMartingaleDifference.integral_sharpenedFractionalExpProcess_le_one_of_memLp`,
  `MeasureTheory.IsMartingaleDifference.supermartingale_fractionalMomentExpProcess`,
  `MeasureTheory.IsMartingaleDifference.integral_fractionalMomentExpProcess_le_one`,
  `MeasureTheory.IsMartingaleDifference.integral_fractionalMomentExpProcess_le_one_of_memLp`:
  standard and sharpened fractional-moment exponential supermartingales.
* `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_and_fractionalMomentVar_le`,
  `IsMartingaleDifference.measureReal_martingaleSum_ge_and_fractionalMomentVar_le_rpow`,
  `IsMartingaleDifference.measureReal_martingaleSum_ge_and_fractionalMomentVar_le_sharpened`,
  `MeasureTheory.IsMartingaleDifference.measureReal_div_fractionalMomentVar_ge_and_ge_le`,
  `MeasureTheory.exists_nontrivial_fractionalMoment_supermartingale_bool`: concentration bounds
  and fair-coin witness.
-/

public section

noncomputable section

open Filter Real Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Analytic fractional-moment inequalities and Legendre–Fenchel dual rate -/

section AnalyticInequalities

/-- Legendre–Fenchel dual rate of `l ↦ l ^ β` on `[0, ∞)` for `β > 1`:
`fractionalMomentRate β x = (x / β) ^ (β / (β - 1)) * (β - 1)`. -/
def fractionalMomentRate (β x : ℝ) : ℝ := (x / β) ^ (β / (β - 1)) * (β - 1)

theorem fractionalMomentRate_def (β x : ℝ) :
    fractionalMomentRate β x = (x / β) ^ (β / (β - 1)) * (β - 1) := by rfl

theorem fractionalMomentRate_zero_right {β : ℝ} (hβ₁ : 1 < β) :
    fractionalMomentRate β 0 = 0 := by
  rw [fractionalMomentRate_def, zero_div, zero_rpow (div_ne_zero (by linarith) (by linarith)),
    zero_mul]

theorem fractionalMomentRate_nonneg {β x : ℝ} (hβ₁ : 1 < β) (hx : 0 ≤ x) :
    0 ≤ fractionalMomentRate β x :=
  mul_nonneg (rpow_nonneg (div_nonneg hx (by linarith)) _) (by linarith)

/-- Optimal tilt `fractionalMomentOptLambda β x = (x / β) ^ (1 / (β - 1))` maximizing
`l ↦ l * x - l ^ β` on `[0, ∞)` for `1 < β` and `0 ≤ x`. -/
def fractionalMomentOptLambda (β x : ℝ) : ℝ := (x / β) ^ (1 / (β - 1))

theorem fractionalMomentOptLambda_def (β x : ℝ) :
    fractionalMomentOptLambda β x = (x / β) ^ (1 / (β - 1)) := by rfl

theorem fractionalMomentOptLambda_nonneg {β x : ℝ} (hβ₁ : 1 < β) (hx : 0 ≤ x) :
    0 ≤ fractionalMomentOptLambda β x :=
  rpow_nonneg (div_nonneg hx (by linarith)) _

/-- Exact attainment identity at `MeasureTheory.fractionalMomentOptLambda`. -/
theorem fractionalMomentOptLambda_mul_sub_rpow {β x : ℝ} (hβ₁ : 1 < β) (hx : 0 ≤ x) :
    fractionalMomentOptLambda β x * x - (fractionalMomentOptLambda β x) ^ β =
      fractionalMomentRate β x := by
  rw [fractionalMomentOptLambda_def, fractionalMomentRate_def]
  have hβ_pos : 0 < β := by linarith
  have hβ_sub : β - 1 ≠ 0 := by linarith
  have hxβ_nn : 0 ≤ x / β := div_nonneg hx hβ_pos.le
  have hrpow_β : ((x / β) ^ (1 / (β - 1))) ^ β = (x / β) ^ (β / (β - 1)) := by
    rw [← rpow_mul hxβ_nn, one_div_mul_eq_div]
  have hrpow_1 : (x / β) ^ (1 / (β - 1)) * (x / β) = (x / β) ^ (β / (β - 1)) := by
    rcases eq_or_lt_of_le hxβ_nn with h0 | hpos
    · rw [← h0, mul_zero, zero_rpow (div_ne_zero hβ_pos.ne' hβ_sub)]
    · conv_lhs => arg 2; rw [← rpow_one (x / β)]
      rw [← rpow_add hpos]; congr 1; field_simp [hβ_sub]; ring
  have hx_mul : (x / β) ^ (1 / (β - 1)) * x = ((x / β) ^ (1 / (β - 1)) * (x / β)) * β := by
    rw [mul_assoc, div_mul_cancel₀ x hβ_pos.ne']
  rw [hx_mul, hrpow_1, hrpow_β]; ring

/-- Legendre–Fenchel upper bound: for `1 < β`, `0 ≤ x`, and `0 ≤ l`,
`l * x - l ^ β ≤ fractionalMomentRate β x`. -/
theorem mul_sub_rpow_le_fractionalMomentRate {β x l : ℝ} (hβ₁ : 1 < β) (hx : 0 ≤ x) (hl : 0 ≤ l) :
    l * x - l ^ β ≤ fractionalMomentRate β x := by
  rw [fractionalMomentRate_def]
  have hβ_pos : 0 < β := by linarith
  have hb1_pos : 0 < β - 1 := by linarith
  have hxβ_nn : 0 ≤ x / β := div_nonneg hx hβ_pos.le
  have hw₁ : 0 ≤ 1 / β := div_nonneg zero_le_one hβ_pos.le
  have hw₂ : 0 ≤ (β - 1) / β := div_nonneg hb1_pos.le hβ_pos.le
  have hw_sum : 1 / β + (β - 1) / β = 1 := by field_simp [hβ_pos.ne']; ring
  let a : ℝ := β * l ^ β
  let b : ℝ := β * (x / β) ^ (β / (β - 1))
  have ha_nn : 0 ≤ a := mul_nonneg hβ_pos.le (rpow_nonneg hl β)
  have hb_nn : 0 ≤ b := mul_nonneg hβ_pos.le (rpow_nonneg hxβ_nn (β / (β - 1)))
  have ham := geom_mean_le_arith_mean2_weighted hw₁ hw₂ ha_nn hb_nn hw_sum
  have ha_pow : a ^ (1 / β) = β ^ (1 / β) * l := by
    dsimp only [a]; rw [mul_rpow hβ_pos.le (rpow_nonneg hl β), ← rpow_mul hl,
      mul_one_div_cancel hβ_pos.ne', rpow_one]
  have hb_pow : b ^ ((β - 1) / β) = β ^ ((β - 1) / β) * (x / β) := by
    dsimp only [b]
    rw [mul_rpow hβ_pos.le (rpow_nonneg hxβ_nn _), ← rpow_mul hxβ_nn,
      show β / (β - 1) * ((β - 1) / β) = 1 by field_simp [hβ_pos.ne', hb1_pos.ne'], rpow_one]
  have hlhs : a ^ (1 / β) * b ^ ((β - 1) / β) = l * x := by
    rw [ha_pow, hb_pow]
    calc (β ^ (1 / β) * l) * (β ^ ((β - 1) / β) * (x / β))
        = (β ^ (1 / β) * β ^ ((β - 1) / β)) * (x / β) * l := by ring
      _ = β * (x / β) * l := by rw [← rpow_add hβ_pos, hw_sum, rpow_one]
      _ = l * x := by rw [mul_div_cancel₀ x hβ_pos.ne', mul_comm]
  have hrhs : 1 / β * a + (β - 1) / β * b = l ^ β + (x / β) ^ (β / (β - 1)) * (β - 1) := by
    dsimp only [a, b]; field_simp [hβ_pos.ne']
  rw [hlhs, hrhs] at ham; linarith

/-- Global maximization characterization of `MeasureTheory.fractionalMomentOptLambda`. -/
theorem isMaxOn_mul_sub_rpow_Ici {β x : ℝ} (hβ₁ : 1 < β) (hx : 0 ≤ x) :
    IsMaxOn (fun l : ℝ ↦ l * x - l ^ β) (Set.Ici 0) (fractionalMomentOptLambda β x) := by
  rw [isMaxOn_iff]; intro l hl
  rw [fractionalMomentOptLambda_mul_sub_rpow hβ₁ hx]
  exact mul_sub_rpow_le_fractionalMomentRate hβ₁ hx (Set.mem_Ici.mp hl)

/-- Weighted AM–GM rational-to-fractional bound: for `0 ≤ s` and `1 < β ≤ 2`,
`s ^ 2 / (1 + s) ≤ (β - 1) ^ (β - 1) * s ^ β`. -/
theorem sq_div_one_add_le_sharpened_rpow {s β : ℝ} (hs : 0 ≤ s) (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) :
    s ^ 2 / (1 + s) ≤ (β - 1) ^ (β - 1) * s ^ β := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [zero_rpow (by linarith : β ≠ 0)]
  · have h1s : 0 < 1 + s := by linarith
    have hb1 : 0 < β - 1 := by linarith
    have ham := geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 2 - β) hb1.le hs_pos.le
      (inv_nonneg.mpr hb1.le) (by ring : (2 - β) + (β - 1) = 1)
    rw [inv_rpow hb1.le, mul_inv_cancel₀ hb1.ne'] at ham
    have hmul : s ^ (2 - β) ≤ (1 + s) * (β - 1) ^ (β - 1) :=
      (div_le_iff₀ (rpow_pos_of_pos hb1 _)).mp
        (by rw [div_eq_mul_inv]; exact ham.trans (by nlinarith))
    have hs_split : s ^ 2 = s ^ (2 - β) * s ^ β := by
      rw [← rpow_add hs_pos, show (2 - β) + β = (2 : ℕ) by norm_num, rpow_natCast]
    rw [div_le_iff₀ h1s, hs_split]
    calc s ^ (2 - β) * s ^ β
        ≤ ((1 + s) * (β - 1) ^ (β - 1)) * s ^ β :=
          mul_le_mul_of_nonneg_right hmul (rpow_nonneg hs_pos.le β)
      _ = (β - 1) ^ (β - 1) * s ^ β * (1 + s) := by ring

/-- **Sharpened pointwise fractional exponential inequality**: for `1 < β ≤ 2`, `0 ≤ l`, and
`u : ℝ`,
`exp (l * u - (β - 1) ^ (β - 1) * l ^ β * (max u 0) ^ β) ≤
1 + l * u + (β - 1) ^ (β - 1) * l ^ β * (max (-u) 0) ^ β`. -/
theorem exp_mul_sub_sharpened_rpow_le {β l : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) (hl : 0 ≤ l)
    (u : ℝ) :
    rexp (l * u - (β - 1) ^ (β - 1) * l ^ β * (max u 0) ^ β) ≤
      1 + l * u + (β - 1) ^ (β - 1) * l ^ β * (max (-u) 0) ^ β := by
  have hβ0 : β ≠ 0 := by linarith
  rw [mul_assoc ((β - 1) ^ (β - 1)), ← mul_rpow hl (le_max_right u 0),
    mul_max_of_nonneg u 0 hl, mul_zero,
    mul_assoc ((β - 1) ^ (β - 1)), ← mul_rpow hl (le_max_right (-u) 0),
    mul_max_of_nonneg (-u) 0 hl, mul_zero, mul_neg]
  set t := l * u
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), zero_rpow hβ0, mul_zero, add_zero]
    have h1t : 0 < 1 + t := by linarith
    have hsub : t - (β - 1) ^ (β - 1) * t ^ β ≤ t / (1 + t) := by
      have hid : t - t ^ 2 / (1 + t) = t / (1 + t) := by field_simp [h1t.ne']; ring
      linarith [sq_div_one_add_le_sharpened_rpow ht hβ₁ hβ₂]
    have hexp_inv : 1 / (1 + t) ≤ rexp (-(t / (1 + t))) := by
      have h1 := add_one_le_exp (-(t / (1 + t)))
      rwa [show -(t / (1 + t)) + 1 = 1 / (1 + t) by field_simp [h1t.ne']; ring] at h1
    have hexp_le : rexp (t / (1 + t)) ≤ 1 + t := by
      have hmul := mul_le_mul_of_nonneg_left hexp_inv (mul_nonneg (exp_pos (t / (1 + t))).le h1t.le)
      have hlhs : rexp (t / (1 + t)) * (1 + t) * (1 / (1 + t)) = rexp (t / (1 + t)) := by
        field_simp [h1t.ne']
      have hrhs : rexp (t / (1 + t)) * (1 + t) * rexp (-(t / (1 + t))) = 1 + t := by
        rw [show rexp (t / (1 + t)) * (1 + t) * rexp (-(t / (1 + t))) =
            (1 + t) * (rexp (t / (1 + t)) * rexp (-(t / (1 + t)))) by ring,
          ← exp_add, add_neg_cancel, exp_zero, mul_one]
      linarith
    exact (exp_le_exp.mpr hsub).trans hexp_le
  · push Not at ht
    set s := -t
    have hs_pos : 0 < s := neg_pos.mpr ht
    have h1s : 0 < 1 + s := by linarith
    rw [max_eq_right ht.le, zero_rpow hβ0, mul_zero, sub_zero, max_eq_left hs_pos.le]
    have hexp_neg : rexp (-s) ≤ 1 / (1 + s) := by
      rw [le_div_iff₀ h1s]
      have hmul := mul_le_mul_of_nonneg_left (add_one_le_exp s) (exp_pos (-s)).le
      have h2 : rexp (-s) * rexp s = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      linarith
    have hid : 1 / (1 + s) = 1 - s + s ^ 2 / (1 + s) := by field_simp [h1s.ne']; ring
    have hquad := sq_div_one_add_le_sharpened_rpow hs_pos.le hβ₁ hβ₂
    linarith [show rexp t = rexp (-s) by simp [s]]

/-- **Standard Fan–Grama–Liu pointwise fractional exponential inequality**: for `1 < β ≤ 2`,
`0 ≤ l`, and `u : ℝ`,
`exp (l * u - l ^ β * (max u 0) ^ β) ≤ 1 + l * u + l ^ β * (max (-u) 0) ^ β`. -/
theorem exp_mul_sub_rpow_le {β l : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) (hl : 0 ≤ l) (u : ℝ) :
    rexp (l * u - l ^ β * (max u 0) ^ β) ≤ 1 + l * u + l ^ β * (max (-u) 0) ^ β := by
  have hc_le : (β - 1) ^ (β - 1) ≤ 1 := rpow_le_one (by linarith) (by linarith) (by linarith)
  have h1 : l * u - l ^ β * (max u 0) ^ β ≤
      l * u - (β - 1) ^ (β - 1) * l ^ β * (max u 0) ^ β := by
    have := mul_nonneg (rpow_nonneg hl β) (rpow_nonneg (le_max_right u 0) β); nlinarith
  have h2 : (β - 1) ^ (β - 1) * l ^ β * (max (-u) 0) ^ β ≤ l ^ β * (max (-u) 0) ^ β := by
    have := mul_nonneg (rpow_nonneg hl β) (rpow_nonneg (le_max_right (-u) 0) β); nlinarith
  exact (exp_le_exp.mpr h1).trans ((exp_mul_sub_sharpened_rpow_le hβ₁ hβ₂ hl u).trans (by linarith))

private lemma mul_sub_sharpened_rpow_max_le {β l : ℝ} (hβ₁ : 1 < β) (hl : 0 ≤ l) (u : ℝ) :
    l * u - (β - 1) ^ (β - 1) * l ^ β * (max u 0) ^ β ≤ 1 / (β - 1) := by
  have hb1 : 0 < β - 1 := by linarith
  rw [mul_assoc ((β - 1) ^ (β - 1)), ← mul_rpow hl (le_max_right u 0),
    mul_max_of_nonneg u 0 hl, mul_zero]
  set t := l * u
  by_cases ht : t ≤ 1 / (β - 1)
  · have := mul_nonneg (rpow_nonneg hb1.le (β - 1)) (rpow_nonneg (le_max_right t 0) β); linarith
  · push Not at ht
    have ht_pos : 0 < t := (div_pos one_pos hb1).trans ht
    rw [max_eq_left ht_pos.le]
    have hge1 : 1 ≤ ((β - 1) * t) ^ (β - 1) :=
      one_le_rpow (by linarith [((div_lt_iff₀ hb1).mp ht).le]) hb1.le
    rw [mul_rpow hb1.le ht_pos.le] at hge1
    have htb : (β - 1) ^ (β - 1) * t ^ β = t * ((β - 1) ^ (β - 1) * t ^ (β - 1)) := by
      have hs : t ^ β = t * t ^ (β - 1) := by
        conv_rhs => arg 1; rw [← rpow_one t]
        rw [← rpow_add ht_pos]; congr 1; ring
      rw [hs]; ring
    have hprod := le_mul_of_one_le_right ht_pos.le hge1
    exact (by linarith : t - (β - 1) ^ (β - 1) * t ^ β ≤ 0).trans (div_nonneg zero_le_one hb1.le)

private lemma mul_sub_rpow_max_le {β l : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) (hl : 0 ≤ l) (u : ℝ) :
    l * u - l ^ β * (max u 0) ^ β ≤ 1 / (β - 1) := by
  have hc_le : (β - 1) ^ (β - 1) ≤ 1 := rpow_le_one (by linarith) (by linarith) (by linarith)
  have hnn : 0 ≤ l ^ β * (max u 0) ^ β :=
    mul_nonneg (rpow_nonneg hl β) (rpow_nonneg (le_max_right _ _) β)
  exact (by nlinarith : l * u - l ^ β * (max u 0) ^ β ≤
    l * u - (β - 1) ^ (β - 1) * l ^ β * (max u 0) ^ β).trans
      (mul_sub_sharpened_rpow_max_le hβ₁ hl u)

end AnalyticInequalities

/-! ### Sign-split fractional-moment variation processes -/

section FractionalVariation

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Positive-part fractional variation
`[S]_n^+(β)(ω) = ∑ k ∈ Finset.range n, (max (ξ k ω) 0) ^ β`. -/
def posFractionalVar (ξ : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (max (ξ k ω) 0) ^ β

theorem posFractionalVar_def (ξ : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    posFractionalVar ξ β n ω = ∑ k ∈ Finset.range n, (max (ξ k ω) 0) ^ β := by rfl

@[simp, grind =]
theorem posFractionalVar_zero (ξ : ℕ → Ω → ℝ) (β : ℝ) (ω : Ω) :
    posFractionalVar ξ β 0 ω = 0 := by simp [posFractionalVar_def]

@[simp, grind =]
theorem posFractionalVar_succ (ξ : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    posFractionalVar ξ β (n + 1) ω = posFractionalVar ξ β n ω + (max (ξ n ω) 0) ^ β := by
  rw [posFractionalVar_def, Finset.sum_range_succ, ← posFractionalVar_def]

theorem posFractionalVar_nonneg (ξ : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ posFractionalVar ξ β n ω :=
  Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (le_max_right _ _) β

/-- Predictable negative-part conditional fractional variation
`⟨S⟩_n^-(β)(ω) = ∑ k ∈ Finset.range n, μ[(max (-ξ k ·) 0) ^ β | ℱ k] ω`. -/
def negCondFractionalVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, μ[fun ω' ↦ (max (-ξ k ω') 0) ^ β | ℱ k] ω

theorem negCondFractionalVar_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) (ω : Ω) :
    negCondFractionalVar ξ ℱ μ β n ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ (max (-ξ k ω') 0) ^ β | ℱ k] ω := by rfl

@[simp, grind =]
theorem negCondFractionalVar_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (ω : Ω) : negCondFractionalVar ξ ℱ μ β 0 ω = 0 := by simp [negCondFractionalVar_def]

@[simp, grind =]
theorem negCondFractionalVar_succ (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) (ω : Ω) :
    negCondFractionalVar ξ ℱ μ β (n + 1) ω =
      negCondFractionalVar ξ ℱ μ β n ω + μ[fun ω' ↦ (max (-ξ n ω') 0) ^ β | ℱ n] ω := by
  rw [negCondFractionalVar_def, Finset.sum_range_succ, ← negCondFractionalVar_def]

theorem ae_nonneg_negCondFractionalVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ negCondFractionalVar ξ ℱ μ β n ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ),
      0 ≤ μ[fun ω' ↦ (max (-ξ k ω') 0) ^ β | ℱ k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ rpow_nonneg (le_max_right _ _) β)
  filter_upwards [hall] with ω hω using Finset.sum_nonneg fun k hk ↦ hω k hk

/-- Sign-split fractional-moment variation process
$W_n(\beta)(\omega) = [S]_n^+(\beta)(\omega) + \langle S \rangle_n^-(\beta)(\omega)$. -/
def fractionalMomentVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  posFractionalVar ξ β n ω + negCondFractionalVar ξ ℱ μ β n ω

theorem fractionalMomentVar_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) (ω : Ω) :
    fractionalMomentVar ξ ℱ μ β n ω =
      posFractionalVar ξ β n ω + negCondFractionalVar ξ ℱ μ β n ω := by rfl

@[simp, grind =]
theorem fractionalMomentVar_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (ω : Ω) : fractionalMomentVar ξ ℱ μ β 0 ω = 0 := by simp [fractionalMomentVar_def]

@[simp, grind =]
theorem fractionalMomentVar_succ (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) (ω : Ω) :
    fractionalMomentVar ξ ℱ μ β (n + 1) ω =
      fractionalMomentVar ξ ℱ μ β n ω +
        ((max (ξ n ω) 0) ^ β + μ[fun ω' ↦ (max (-ξ n ω') 0) ^ β | ℱ n] ω) := by
  simp only [fractionalMomentVar_def, posFractionalVar_succ, negCondFractionalVar_succ]; ring

theorem ae_nonneg_fractionalMomentVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (β : ℝ) (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ fractionalMomentVar ξ ℱ μ β n ω := by
  filter_upwards [ae_nonneg_negCondFractionalVar ξ ℱ μ β n] with ω hω
  exact add_nonneg (posFractionalVar_nonneg ξ β n ω) hω

/-- Strong adaptedness of `MeasureTheory.fractionalMomentVar`. -/
theorem stronglyAdapted_fractionalMomentVar {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} (μ : Measure Ω)
    (β : ℝ) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) :
    StronglyAdapted ℱ (fractionalMomentVar ξ ℱ μ β) := fun n ↦ by
  have hm_pos : Measurable (fun s : ℝ ↦ (max s 0) ^ β) :=
    (measurable_id.max measurable_const).pow_const β
  have h1 : StronglyMeasurable[ℱ n] (posFractionalVar ξ β n) := by
    rw [show posFractionalVar ξ β n = ∑ k ∈ Finset.range n, fun ω ↦ (max (ξ k ω) 0) ^ β by
      ext ω; simp only [posFractionalVar_def, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hm_pos.comp ((hξ k).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).measurable).stronglyMeasurable
  have h2 : StronglyMeasurable[ℱ n] (negCondFractionalVar ξ ℱ μ β n) := by
    rw [show negCondFractionalVar ξ ℱ μ β n =
        ∑ k ∈ Finset.range n, μ[fun ω' ↦ (max (-ξ k ω') 0) ^ β | ℱ k] by
      ext ω; simp only [negCondFractionalVar_def, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hk).le)
  exact h1.add h2

end FractionalVariation

/-! ### Standard and sharpened fractional-moment exponential supermartingales -/

section FractionalSupermartingales

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Standard Fan–Grama–Liu fractional exponential supermartingale process
`V_n(l, β)(ω) = exp (l * martingaleSum ξ n ω - l ^ β * fractionalMomentVar ξ ℱ μ β n ω)`. -/
def fractionalMomentExpProcess (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  rexp (l * martingaleSum ξ n ω - l ^ β * fractionalMomentVar ξ ℱ μ β n ω)

theorem fractionalMomentExpProcess_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) :
    fractionalMomentExpProcess ξ ℱ μ l β n ω =
      rexp (l * martingaleSum ξ n ω - l ^ β * fractionalMomentVar ξ ℱ μ β n ω) := by rfl

@[simp, grind =]
theorem fractionalMomentExpProcess_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (ω : Ω) : fractionalMomentExpProcess ξ ℱ μ l β 0 ω = 1 := by
  simp [fractionalMomentExpProcess_def]

theorem fractionalMomentExpProcess_pos (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) : 0 < fractionalMomentExpProcess ξ ℱ μ l β n ω := exp_pos _

theorem fractionalMomentExpProcess_nonneg (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ fractionalMomentExpProcess ξ ℱ μ l β n ω := (exp_pos _).le

/-- Sharpened fractional exponential supermartingale process with prefactor `(β - 1) ^ (β - 1)`:
`Ṽ_n(l, β)(ω) =
exp (l * martingaleSum ξ n ω - (β - 1) ^ (β - 1) * l ^ β * fractionalMomentVar ξ ℱ μ β n ω)`. -/
def sharpenedFractionalExpProcess (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  rexp (l * martingaleSum ξ n ω - (β - 1) ^ (β - 1) * l ^ β * fractionalMomentVar ξ ℱ μ β n ω)

theorem sharpenedFractionalExpProcess_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) :
    sharpenedFractionalExpProcess ξ ℱ μ l β n ω =
      rexp (l * martingaleSum ξ n ω -
        (β - 1) ^ (β - 1) * l ^ β * fractionalMomentVar ξ ℱ μ β n ω) := by rfl

@[simp, grind =]
theorem sharpenedFractionalExpProcess_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (ω : Ω) : sharpenedFractionalExpProcess ξ ℱ μ l β 0 ω = 1 := by
  simp [sharpenedFractionalExpProcess_def]

theorem sharpenedFractionalExpProcess_pos (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) : 0 < sharpenedFractionalExpProcess ξ ℱ μ l β n ω := exp_pos _

theorem sharpenedFractionalExpProcess_nonneg (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l β : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ sharpenedFractionalExpProcess ξ ℱ μ l β n ω := (exp_pos _).le

private lemma supermartingale_exp_fractional_aux {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    {β l c M : ℝ} (hβ₁ : 1 < β) (hc : 0 ≤ c)
    (hmom : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ β) μ)
    (hupper : ∀ s, l * s - c * (max s 0) ^ β ≤ M)
    (hpt : ∀ s, rexp (l * s - c * (max s 0) ^ β) ≤ 1 + l * s + c * (max (-s) 0) ^ β) :
    Supermartingale (fun n ω ↦ rexp (l * martingaleSum ξ n ω -
      c * fractionalMomentVar ξ ℱ μ β n ω)) ℱ μ := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ rexp (l * martingaleSum ξ n ω -
    c * fractionalMomentVar ξ ℱ μ β n ω)
  have hm_pos : Measurable (fun s : ℝ ↦ (max s 0) ^ β) :=
    (measurable_id.max measurable_const).pow_const β
  have hm_neg : Measurable (fun s : ℝ ↦ (max (-s) 0) ^ β) :=
    (measurable_id.neg.max measurable_const).pow_const β
  have hneg_int : ∀ k, Integrable (fun ω ↦ (max (-ξ k ω) 0) ^ β) μ := fun k ↦
    (hmom k).mono' (hm_neg.comp_aemeasurable (hξ.integrable k).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (rpow_nonneg (le_max_right _ _) β)]
        exact rpow_le_rpow (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _)) (by linarith))
  have hadp : StronglyAdapted ℱ Z := fun n ↦ by
    have hS : StronglyMeasurable[ℱ n] (martingaleSum ξ n) := by
      rw [show martingaleSum ξ n = ∑ k ∈ Finset.range n, ξ k by
        ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hξ.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    exact continuous_exp.comp_stronglyMeasurable
      ((hS.const_mul l).sub
        ((stronglyAdapted_fractionalMomentVar μ β hξ.stronglyMeasurable_succ n).const_mul c))
  have hintZ : ∀ n, Integrable (Z n) μ := fun n ↦ by
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (rexp (n * M)) ?_
    filter_upwards [ae_nonneg_negCondFractionalVar ξ ℱ μ β n] with ω hneg_nn
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    have hsplit : l * martingaleSum ξ n ω - c * fractionalMomentVar ξ ℱ μ β n ω =
        (∑ k ∈ Finset.range n, (l * ξ k ω - c * (max (ξ k ω) 0) ^ β)) -
          c * negCondFractionalVar ξ ℱ μ β n ω := by
      rw [martingaleSum_def, fractionalMomentVar_def, posFractionalVar_def, Finset.mul_sum,
        mul_add, Finset.mul_sum, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range n, (l * ξ k ω - c * (max (ξ k ω) 0) ^ β) ≤ n * M := by
      simpa using Finset.sum_le_card_nsmul (Finset.range n)
        (fun k ↦ l * ξ k ω - c * (max (ξ k ω) 0) ^ β) M fun k _ ↦ hupper (ξ k ω)
    linarith [mul_nonneg hc hneg_nn]
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let v : Ω → ℝ := μ[fun ω' ↦ (max (-ξ k ω') 0) ^ β | ℱ k]
  let W : Ω → ℝ := fun ω ↦ Z k ω * rexp (-c * v ω)
  let G : Ω → ℝ := fun ω ↦ rexp (l * ξ k ω - c * (max (ξ k ω) 0) ^ β)
  have hW_meas : StronglyMeasurable[ℱ k] W :=
    (hadp k).mul (continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_condExp.const_mul _))
  have hfact : Z (k + 1) = W * G := by
    ext ω; simp only [Z, W, G, v, Pi.mul_apply, martingaleSum_succ, fractionalMomentVar_succ]
    rw [mul_assoc, ← exp_add, ← exp_add]; congr 1; ring
  have hG_int : Integrable G μ :=
    Integrable.of_bound (continuous_exp.comp_stronglyMeasurable
      ((((hξ.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).const_mul l).sub
        ((hm_pos.comp ((hξ.stronglyMeasurable_succ k).mono
          (ℱ.le (k + 1))).measurable).stronglyMeasurable.const_mul c))).aestronglyMeasurable
      (rexp M) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]; exact hupper (ξ k ω))
  have hpull : μ[Z (k + 1) | ℱ k] =ᵐ[μ] W * μ[G | ℱ k] :=
    hfact ▸ condExp_mul_of_stronglyMeasurable_left hW_meas (hfact ▸ hintZ (k + 1)) hG_int
  have h12_int : Integrable (fun ω ↦ 1 + l * ξ k ω) μ :=
    (integrable_const 1).add ((hξ.integrable k).const_mul l)
  let Q : Ω → ℝ := fun ω ↦ 1 + l * ξ k ω + c * (max (-ξ k ω) 0) ^ β
  have hQ_int : Integrable Q μ := h12_int.add ((hneg_int k).const_mul c)
  have hcond_le : μ[G | ℱ k] ≤ᵐ[μ] μ[Q | ℱ k] :=
    condExp_mono (m := ℱ k) hG_int hQ_int (ae_of_all _ fun ω ↦ hpt (ξ k ω))
  have hcond_Q : μ[Q | ℱ k] =ᵐ[μ] fun ω ↦ 1 + l * μ[ξ k | ℱ k] ω + c * v ω := by
    have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
    have h12_eq : (fun ω' ↦ 1 + l * ξ k ω') = (fun _ : Ω ↦ (1 : ℝ)) + fun ω' ↦ l * ξ k ω' := rfl
    have hQ_eq : Q = (fun ω' ↦ 1 + l * ξ k ω') + fun ω' ↦ c * (max (-ξ k ω') 0) ^ β := rfl
    have hs1 : μ[fun ω' ↦ l * ξ k ω' | ℱ k] =ᵐ[μ] l • μ[ξ k | ℱ k] := condExp_smul l (ξ k) (ℱ k)
    have hs2 : μ[fun ω' ↦ c * (max (-ξ k ω') 0) ^ β | ℱ k] =ᵐ[μ] c • v :=
      condExp_smul c (fun ω' ↦ (max (-ξ k ω') 0) ^ β) (ℱ k)
    filter_upwards [condExp_add h12_int ((hneg_int k).const_mul c) (ℱ k),
      condExp_add (integrable_const (1 : ℝ)) ((hξ.integrable k).const_mul l) (ℱ k),
      hs1, hs2] with ω ha1 ha2 h1s h2s
    have h1 : μ[Q | ℱ k] ω =
        μ[fun ω' ↦ 1 + l * ξ k ω' | ℱ k] ω +
          μ[fun ω' ↦ c * (max (-ξ k ω') 0) ^ β | ℱ k] ω := by
      rw [hQ_eq]; exact ha1
    have h2 : μ[fun ω' ↦ 1 + l * ξ k ω' | ℱ k] ω =
        1 + μ[fun ω' ↦ l * ξ k ω' | ℱ k] ω := by
      rw [h12_eq, ha2, Pi.add_apply, hc1]
    simp only [Pi.smul_apply, smul_eq_mul] at h1s h2s
    rw [h1, h2, h1s, h2s]
  filter_upwards [hpull, hcond_le, hcond_Q, hξ.condExp_ae_eq_zero k] with ω hp hle hq hz
  rw [hp, Pi.mul_apply]; simp only [Pi.zero_apply] at hz
  have hG_bd : μ[G | ℱ k] ω ≤ rexp (c * v ω) := by
    have hlin : μ[G | ℱ k] ω ≤ c * v ω + 1 := by rw [hz, mul_zero, add_zero] at hq; linarith
    exact hlin.trans (add_one_le_exp _)
  calc W ω * μ[G | ℱ k] ω
      ≤ W ω * rexp (c * v ω) :=
        mul_le_mul_of_nonneg_left hG_bd (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ = Z k ω * (rexp (-c * v ω) * rexp (c * v ω)) := by simp only [W, mul_assoc]
    _ = Z k ω := by rw [← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]

private def truncDiff (ξ : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ := if k < n then ξ k ω else 0

private lemma isMartingaleDifference_truncDiff {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) :
    IsMartingaleDifference (truncDiff ξ n) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hk : k < n
    · rw [show truncDiff ξ n k = ξ k by ext ω; simp [truncDiff, hk]]
      exact hξ.stronglyMeasurable_succ k
    · rw [show truncDiff ξ n k = fun _ ↦ (0 : ℝ) by ext ω; simp [truncDiff, hk]]
      exact stronglyMeasurable_const
  · by_cases hk : k < n
    · rw [show truncDiff ξ n k = ξ k by ext ω; simp [truncDiff, hk]]
      exact hξ.integrable k
    · rw [show truncDiff ξ n k = fun _ ↦ (0 : ℝ) by ext ω; simp [truncDiff, hk]]
      exact integrable_const (0 : ℝ)
  · by_cases hk : k < n
    · rw [show truncDiff ξ n k = ξ k by ext ω; simp [truncDiff, hk]]
      exact hξ.condExp_ae_eq_zero k
    · rw [show truncDiff ξ n k = 0 by ext ω; simp [truncDiff, hk], condExp_zero]

private lemma integrable_abs_rpow_truncDiff {μ : Measure Ω} [IsFiniteMeasure μ]
    {ξ : ℕ → Ω → ℝ} {n : ℕ} {β : ℝ} (hβ₁ : 1 < β)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) (k : ℕ) :
    Integrable (fun ω ↦ |truncDiff ξ n k ω| ^ β) μ := by
  by_cases hk : k < n
  · simpa only [truncDiff, hk, ↓reduceIte] using hmom k hk
  · simpa only [truncDiff, hk, ↓reduceIte, abs_zero, zero_rpow (by linarith : β ≠ 0)] using
      integrable_const (0 : ℝ)

private lemma fractionalMomentVar_truncDiff_eq (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (β : ℝ) (n : ℕ) (ω : Ω) :
    fractionalMomentVar (truncDiff ξ n) ℱ μ β n ω = fractionalMomentVar ξ ℱ μ β n ω := by
  simp only [fractionalMomentVar_def, posFractionalVar_def, negCondFractionalVar_def]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [truncDiff, Finset.mem_range.mp hk]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show (fun ω' ↦ (max (-truncDiff ξ n k ω') 0) ^ β) =
        fun ω' ↦ (max (-ξ k ω') 0) ^ β by ext ω'; simp [truncDiff, Finset.mem_range.mp hk]]

private lemma martingaleSum_truncDiff_eq (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleSum (truncDiff ξ n) n ω = martingaleSum ξ n ω := by
  rw [martingaleSum_def, martingaleSum_def]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [truncDiff, Finset.mem_range.mp hk]

private lemma integrable_abs_rpow_of_memLp {μ : Measure Ω} {f : Ω → ℝ} {β : ℝ}
    (hβ : 0 < β) (hf : MemLp f (ENNReal.ofReal β) μ) : Integrable (fun ω ↦ |f ω| ^ β) μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hβ.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hβ).ne' ENNReal.ofReal_ne_top

/-- **Sharpened fractional-moment exponential supermartingale** for `1 < β ≤ 2` and `0 ≤ l`. -/
theorem IsMartingaleDifference.supermartingale_sharpenedFractionalExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) (hmom : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ β) μ)
    {l : ℝ} (hl : 0 ≤ l) :
    Supermartingale (sharpenedFractionalExpProcess ξ ℱ μ l β) ℱ μ :=
  supermartingale_exp_fractional_aux hξ hβ₁
    (mul_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg hl β)) hmom
    (mul_sub_sharpened_rpow_max_le hβ₁ hl) (exp_mul_sub_sharpened_rpow_le hβ₁ hβ₂ hl)

/-- Integrability of `MeasureTheory.sharpenedFractionalExpProcess ξ ℱ μ l β n`. -/
theorem IsMartingaleDifference.integrable_sharpenedFractionalExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (sharpenedFractionalExpProcess ξ ℱ μ l β n) μ := by
  have hsup := (isMartingaleDifference_truncDiff hξ n).supermartingale_sharpenedFractionalExpProcess
    hβ₁ hβ₂ (integrable_abs_rpow_truncDiff hβ₁ hmom) hl
  have hint := hsup.integrable n
  rwa [show sharpenedFractionalExpProcess (truncDiff ξ n) ℱ μ l β n =
      sharpenedFractionalExpProcess ξ ℱ μ l β n from funext fun ω ↦ by
    simp only [sharpenedFractionalExpProcess_def, martingaleSum_truncDiff_eq,
      fractionalMomentVar_truncDiff_eq]] at hint

/-- Unit expectation bound for `MeasureTheory.sharpenedFractionalExpProcess`. -/
theorem IsMartingaleDifference.integral_sharpenedFractionalExpProcess_le_one {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ ω, sharpenedFractionalExpProcess ξ ℱ μ l β n ω ∂μ ≤ 1 := by
  have hle := ((isMartingaleDifference_truncDiff hξ n).supermartingale_sharpenedFractionalExpProcess
    hβ₁ hβ₂ (integrable_abs_rpow_truncDiff hβ₁ hmom) hl).setIntegral_le (Nat.zero_le n)
    MeasurableSet.univ
  simp only [Measure.restrict_univ, sharpenedFractionalExpProcess_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at hle
  rwa [show sharpenedFractionalExpProcess (truncDiff ξ n) ℱ μ l β n =
      sharpenedFractionalExpProcess ξ ℱ μ l β n from funext fun ω ↦ by
    simp only [sharpenedFractionalExpProcess_def, martingaleSum_truncDiff_eq,
      fractionalMomentVar_truncDiff_eq]] at hle

/-- `MemLp` specialization of
`MeasureTheory.IsMartingaleDifference.integral_sharpenedFractionalExpProcess_le_one`. -/
theorem IsMartingaleDifference.integral_sharpenedFractionalExpProcess_le_one_of_memLp
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hlp : ∀ k < n, MemLp (ξ k) (ENNReal.ofReal β) μ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ ω, sharpenedFractionalExpProcess ξ ℱ μ l β n ω ∂μ ≤ 1 :=
  hξ.integral_sharpenedFractionalExpProcess_le_one n hβ₁ hβ₂
    (fun k hk ↦ integrable_abs_rpow_of_memLp (by linarith) (hlp k hk)) hl

/-- **Standard Fan–Grama–Liu fractional-moment exponential supermartingale** for `1 < β ≤ 2` and
`0 ≤ l`. -/
theorem IsMartingaleDifference.supermartingale_fractionalMomentExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) (hmom : ∀ k, Integrable (fun ω ↦ |ξ k ω| ^ β) μ)
    {l : ℝ} (hl : 0 ≤ l) :
    Supermartingale (fractionalMomentExpProcess ξ ℱ μ l β) ℱ μ :=
  supermartingale_exp_fractional_aux hξ hβ₁ (rpow_nonneg hl β) hmom
    (mul_sub_rpow_max_le hβ₁ hβ₂ hl) (exp_mul_sub_rpow_le hβ₁ hβ₂ hl)

/-- Integrability of `MeasureTheory.fractionalMomentExpProcess ξ ℱ μ l β n`. -/
theorem IsMartingaleDifference.integrable_fractionalMomentExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fractionalMomentExpProcess ξ ℱ μ l β n) μ := by
  have hint := ((isMartingaleDifference_truncDiff hξ n).supermartingale_fractionalMomentExpProcess
    hβ₁ hβ₂ (integrable_abs_rpow_truncDiff hβ₁ hmom) hl).integrable n
  rwa [show fractionalMomentExpProcess (truncDiff ξ n) ℱ μ l β n =
      fractionalMomentExpProcess ξ ℱ μ l β n from funext fun ω ↦ by
    simp only [fractionalMomentExpProcess_def, martingaleSum_truncDiff_eq,
      fractionalMomentVar_truncDiff_eq]] at hint

/-- Unit expectation bound for `MeasureTheory.fractionalMomentExpProcess`. -/
theorem IsMartingaleDifference.integral_fractionalMomentExpProcess_le_one {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ ω, fractionalMomentExpProcess ξ ℱ μ l β n ω ∂μ ≤ 1 := by
  have hle := ((isMartingaleDifference_truncDiff hξ n).supermartingale_fractionalMomentExpProcess
    hβ₁ hβ₂ (integrable_abs_rpow_truncDiff hβ₁ hmom) hl).setIntegral_le (Nat.zero_le n)
    MeasurableSet.univ
  simp only [Measure.restrict_univ, fractionalMomentExpProcess_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at hle
  rwa [show fractionalMomentExpProcess (truncDiff ξ n) ℱ μ l β n =
      fractionalMomentExpProcess ξ ℱ μ l β n from funext fun ω ↦ by
    simp only [fractionalMomentExpProcess_def, martingaleSum_truncDiff_eq,
      fractionalMomentVar_truncDiff_eq]] at hle

/-- `MemLp` specialization of
`MeasureTheory.IsMartingaleDifference.integral_fractionalMomentExpProcess_le_one`. -/
theorem IsMartingaleDifference.integral_fractionalMomentExpProcess_le_one_of_memLp
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hlp : ∀ k < n, MemLp (ξ k) (ENNReal.ofReal β) μ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ ω, fractionalMomentExpProcess ξ ℱ μ l β n ω ∂μ ≤ 1 :=
  hξ.integral_fractionalMomentExpProcess_le_one n hβ₁ hβ₂
    (fun k hk ↦ integrable_abs_rpow_of_memLp (by linarith) (hlp k hk)) hl

end FractionalSupermartingales

/-! ### Fractional-moment tail inequalities -/

section TailInequalities

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma measurable_martingaleSum_fm {ℱ : Filtration ℕ m0} {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) : Measurable (martingaleSum ξ n) := by
  have hsm : StronglyMeasurable[ℱ n] (martingaleSum ξ n) := by
    rw [show martingaleSum ξ n = ∑ k ∈ Finset.range n, ξ k by
      ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hξ.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  exact (hsm.mono (ℱ.le n)).measurable

private lemma measureReal_le_exp_neg_of_exp_mgf_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {E : Set Ω} {c : ℝ} (hE : MeasurableSet E)
    (hZ_int : Integrable (fun ω ↦ rexp (Z ω)) μ) (hZ_mgf : ∫ ω, rexp (Z ω) ∂μ ≤ 1)
    (hE_le : ∀ᵐ ω ∂μ, ω ∈ E → c ≤ Z ω) : μ.real E ≤ rexp (-c) := by
  have hle : rexp c * μ.real E ≤ 1 := calc
    rexp c * μ.real E = ∫ ω, E.indicator (fun _ ↦ rexp c) ω ∂μ := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, rexp (Z ω) ∂μ := by
      refine integral_mono_ae ((integrable_const _).indicator hE) hZ_int ?_
      filter_upwards [hE_le] with ω hω_imp
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, exp_le_exp]; exact hω_imp hω
      · rw [Set.indicator_of_notMem hω]; exact (exp_pos _).le
    _ ≤ 1 := hZ_mgf
  calc μ.real E = rexp (-c) * (rexp c * μ.real E) := by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    _ ≤ rexp (-c) * 1 := mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = rexp (-c) := mul_one _

/-- Fixed-variation fractional-moment tail inequality from the standard supermartingale: for
`1 < β ≤ 2`, `0 ≤ x`, and `0 < v`,
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fractionalMomentVar ξ ℱ μ β n ω ≤ v} ≤
rexp (-(v * fractionalMomentRate β (x / v)))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_fractionalMomentVar_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fractionalMomentVar ξ ℱ μ β n ω ≤ v} ≤
      rexp (-(v * fractionalMomentRate β (x / v))) := by
  have hW_meas : Measurable (fractionalMomentVar ξ ℱ μ β n) :=
    ((stronglyAdapted_fractionalMomentVar μ β hξ.stronglyMeasurable_succ n).mono
      (ℱ.le n)).measurable
  let l : ℝ := fractionalMomentOptLambda β (x / v)
  have hl : 0 ≤ l := fractionalMomentOptLambda_nonneg hβ₁ (div_nonneg hx hv.le)
  have hopt := fractionalMomentOptLambda_mul_sub_rpow hβ₁ (div_nonneg hx hv.le)
  refine measureReal_le_exp_neg_of_exp_mgf_le
    ((measurableSet_le measurable_const (measurable_martingaleSum_fm hξ n)).inter
      (measurableSet_le hW_meas measurable_const))
    (hξ.integrable_fractionalMomentExpProcess n hβ₁ hβ₂ hmom hl)
    (hξ.integral_fractionalMomentExpProcess_le_one n hβ₁ hβ₂ hmom hl)
    (ae_of_all _ fun ω ⟨h1, h2⟩ ↦ ?_)
  have h1' := mul_le_mul_of_nonneg_left h1 hl
  have h2' := mul_le_mul_of_nonneg_left h2 (rpow_nonneg hl β)
  have h3 : l * x - l ^ β * v = v * fractionalMomentRate β (x / v) := by
    dsimp only [l]; rw [← hopt]; field_simp [hv.ne']
  linarith

/-- Scale-normalized fractional-moment tail inequality under `W_n(β) ≤ v ^ β`: for `1 < β ≤ 2`,
`0 ≤ x`, and `0 < v`,
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fractionalMomentVar ξ ℱ μ β n ω ≤ v ^ β} ≤
rexp (-fractionalMomentRate β (x / v))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_fractionalMomentVar_le_rpow
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fractionalMomentVar ξ ℱ μ β n ω ≤ v ^ β} ≤
      rexp (-fractionalMomentRate β (x / v)) := by
  have hvβ : 0 < v ^ β := rpow_pos_of_pos hv β
  have hmain := hξ.measureReal_martingaleSum_ge_and_fractionalMomentVar_le n hβ₁ hβ₂ hmom hx hvβ
  have hid : v ^ β * fractionalMomentRate β (x / v ^ β) = fractionalMomentRate β (x / v) := by
    rw [fractionalMomentRate_def, fractionalMomentRate_def]
    have hβ_pos : 0 < β := by linarith
    have hb1_ne : β - 1 ≠ 0 := by linarith
    have hxv : x / v ^ β / β = (x / v / β) / v ^ (β - 1) := by
      have hv_split : v ^ β = v * v ^ (β - 1) := by
        conv_rhs => arg 1; rw [← rpow_one v]
        rw [← rpow_add hv]; congr 1; ring
      rw [hv_split]; field_simp [hv.ne', (rpow_pos_of_pos hv (β - 1)).ne', hβ_pos.ne']
    rw [hxv, div_rpow (div_nonneg (div_nonneg hx hv.le) hβ_pos.le) (rpow_nonneg hv.le _),
      ← rpow_mul hv.le, mul_div_cancel₀ β hb1_ne]
    field_simp [hvβ.ne']
  rwa [hid] at hmain

/-- **Sharpened fractional-moment tail inequality** from
`MeasureTheory.sharpenedFractionalExpProcess`: for `1 < β ≤ 2`, `0 ≤ x`, and `0 < v`,
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fractionalMomentVar ξ ℱ μ β n ω ≤ v ^ β} ≤
rexp (-((x / (β * v)) ^ (β / (β - 1))))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_fractionalMomentVar_le_sharpened
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fractionalMomentVar ξ ℱ μ β n ω ≤ v ^ β} ≤
      rexp (-((x / (β * v)) ^ (β / (β - 1)))) := by
  have hW_meas : Measurable (fractionalMomentVar ξ ℱ μ β n) :=
    ((stronglyAdapted_fractionalMomentVar μ β hξ.stronglyMeasurable_succ n).mono
      (ℱ.le n)).measurable
  have hβ_pos : 0 < β := by linarith
  have hb1 : 0 < β - 1 := by linarith
  let u : ℝ := x / (β * v)
  have hu : 0 ≤ u := div_nonneg hx (mul_nonneg hβ_pos.le hv.le)
  let l : ℝ := u ^ (1 / (β - 1)) / ((β - 1) * v)
  have hl : 0 ≤ l := div_nonneg (rpow_nonneg hu _) (mul_nonneg hb1.le hv.le)
  let c : ℝ := u ^ (β / (β - 1))
  have hexp_eq : l * x - (β - 1) ^ (β - 1) * l ^ β * v ^ β = c := by
    have h1 : l * x = (β / (β - 1)) * c := by
      have hu1 : u ^ (1 / (β - 1)) * u = c := by
        rcases eq_or_lt_of_le hu with hu0 | hu_pos
        · dsimp only [c]; rw [← hu0, mul_zero, zero_rpow (div_ne_zero hβ_pos.ne' hb1.ne')]
        · dsimp only [c]; conv_lhs => arg 2; rw [← rpow_one u]
          rw [← rpow_add hu_pos]; congr 1; field_simp [hb1.ne']; ring
      have hx_eq : x = u * (β * v) := by dsimp only [u]; field_simp [hβ_pos.ne', hv.ne']
      calc l * x
          = (u ^ (1 / (β - 1)) / ((β - 1) * v)) * (u * (β * v)) := by
              dsimp only [l]; rw [← hx_eq]
        _ = (u ^ (1 / (β - 1)) * u) * (β * v) / ((β - 1) * v) := by ring
        _ = (β / (β - 1)) * c := by rw [hu1]; field_simp [hb1.ne', hv.ne']
    have h2 : (β - 1) ^ (β - 1) * l ^ β * v ^ β = (1 / (β - 1)) * c := by
      have hlv : l * v = u ^ (1 / (β - 1)) / (β - 1) := by
        dsimp only [l]; field_simp [hb1.ne', hv.ne']
      rw [mul_assoc, ← mul_rpow hl hv.le, hlv, div_rpow (rpow_nonneg hu _) hb1.le, ← rpow_mul hu,
        one_div_mul_eq_div]
      have hb_pow : (β - 1) ^ β = (β - 1) ^ (β - 1) * (β - 1) := by
        conv_rhs => arg 2; rw [← rpow_one (β - 1)]
        rw [← rpow_add hb1]; congr 1; ring
      rw [hb_pow]; dsimp only [c]; field_simp [(rpow_pos_of_pos hb1 (β - 1)).ne', hb1.ne']
    rw [h1, h2]; field_simp [hb1.ne']
  refine measureReal_le_exp_neg_of_exp_mgf_le
    ((measurableSet_le measurable_const (measurable_martingaleSum_fm hξ n)).inter
      (measurableSet_le hW_meas measurable_const))
    (hξ.integrable_sharpenedFractionalExpProcess n hβ₁ hβ₂ hmom hl)
    (hξ.integral_sharpenedFractionalExpProcess_le_one n hβ₁ hβ₂ hmom hl)
    (ae_of_all _ fun ω ⟨h1, h2⟩ ↦ ?_)
  have h1' := mul_le_mul_of_nonneg_left h1 hl
  have h2' :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (rpow_nonneg hb1.le (β - 1)) (rpow_nonneg hl β))
  dsimp only [c, u] at hexp_eq
  linarith

/-- Self-normalized lower-slice tail bound for `MeasureTheory.fractionalMomentVar`: for `1 < β ≤ 2`,
`0 < x`, and `y : ℝ`,
`μ.real {ω | x ≤ martingaleSum ξ n ω / fractionalMomentVar ξ ℱ μ β n ω ∧
  y ≤ fractionalMomentVar ξ ℱ μ β n ω} ≤ rexp (-(fractionalMomentRate β x * y))`. -/
theorem IsMartingaleDifference.measureReal_div_fractionalMomentVar_ge_and_ge_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hmom : ∀ k < n, Integrable (fun ω ↦ |ξ k ω| ^ β) μ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    μ.real {ω | x ≤ martingaleSum ξ n ω / fractionalMomentVar ξ ℱ μ β n ω ∧
        y ≤ fractionalMomentVar ξ ℱ μ β n ω} ≤
      rexp (-(fractionalMomentRate β x * y)) := by
  have hS_meas := measurable_martingaleSum_fm hξ n
  have hW_meas : Measurable (fractionalMomentVar ξ ℱ μ β n) :=
    ((stronglyAdapted_fractionalMomentVar μ β hξ.stronglyMeasurable_succ n).mono
      (ℱ.le n)).measurable
  let l : ℝ := fractionalMomentOptLambda β x
  have hl : 0 ≤ l := fractionalMomentOptLambda_nonneg hβ₁ hx.le
  have hopt := fractionalMomentOptLambda_mul_sub_rpow hβ₁ hx.le
  refine measureReal_le_exp_neg_of_exp_mgf_le
    ((measurableSet_le measurable_const (hS_meas.div hW_meas)).inter
      (measurableSet_le measurable_const hW_meas))
    (hξ.integrable_fractionalMomentExpProcess n hβ₁ hβ₂ hmom hl)
    (hξ.integral_fractionalMomentExpProcess_le_one n hβ₁ hβ₂ hmom hl) ?_
  filter_upwards [ae_nonneg_fractionalMomentVar ξ ℱ μ β n] with ω hW_nn ⟨h1, h2⟩
  rcases eq_or_lt_of_le hW_nn with h0 | hpos
  · rw [← h0, div_zero] at h1; linarith
  · have h1' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mp h1) hl
    have h2' := mul_le_mul_of_nonneg_left h2 (fractionalMomentRate_nonneg hβ₁ hx.le)
    have h3 : l * (x * fractionalMomentVar ξ ℱ μ β n ω) -
        l ^ β * fractionalMomentVar ξ ℱ μ β n ω =
        fractionalMomentRate β x * fractionalMomentVar ξ ℱ μ β n ω := by rw [← hopt]; ring
    linarith

end TailInequalities

/-! ### Non-vacuity and strict-sharpening witness on the fair-coin probability space -/

section Witness

/-- Non-vacuity and strict-sharpening witness on the nontrivial fair-coin probability space over
`Bool` at `β = 3 / 2`: the one-step Rademacher martingale-difference sequence gives
`fractionalMomentVar d ℱ μ (3 / 2) 1 false = 1 / 2`,
`fractionalMomentVar d ℱ μ (3 / 2) 1 true = 3 / 2`, both standard and sharpened exponential
supermartingales with `(3 / 2 - 1) ^ (3 / 2 - 1) < 1`, and a strictly nontrivial tail bound
`< 1`. -/
theorem exists_nontrivial_fractionalMoment_supermartingale_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsMartingaleDifference d ℱ μ ∧
      fractionalMomentVar d ℱ μ (3 / 2) 1 false = 1 / 2 ∧
      fractionalMomentVar d ℱ μ (3 / 2) 1 true = 3 / 2 ∧
      ((3 / 2 : ℝ) - 1) ^ ((3 / 2 : ℝ) - 1) < 1 ∧
      Supermartingale (fractionalMomentExpProcess d ℱ μ 1 (3 / 2)) ℱ μ ∧
      Supermartingale (sharpenedFractionalExpProcess d ℱ μ 1 (3 / 2)) ℱ μ ∧
      μ.real {ω | 1 ≤ martingaleSum d 1 ω ∧
          fractionalMomentVar d ℱ μ (3 / 2) 1 ω ≤ 2 ^ (3 / 2 : ℝ)} ≤
        rexp (-((1 / ((3 / 2 : ℝ) * 2)) ^ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)))) ∧
      rexp (-((1 / ((3 / 2 : ℝ) * 2)) ^ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)))) < 1 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let d : ℕ → Bool → ℝ := fun k ω ↦ fairCoinWalk (k + 1) ω - fairCoinWalk k ω
  have hd : IsMartingaleDifference d fairCoinFiltration μ :=
    martingale_fairCoinWalk.isMartingaleDifference_sub
  have hd0_true : d 0 true = 1 := by simp [d]
  have hd0_false : d 0 false = -1 := by simp [d]
  have hcond_neg : ∀ b,
      μ[fun ω' ↦ (max (-d 0 ω') 0) ^ (3 / 2 : ℝ) | fairCoinFiltration 0] b = 1 / 2 := fun b ↦ by
    rw [fairCoinFiltration_zero, condExp_bot, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [hd0_true, hd0_false]
    rw [max_eq_right (by norm_num : -(1 : ℝ) ≤ 0), max_eq_left (by norm_num : (0 : ℝ) ≤ -(-1)),
      zero_rpow (by norm_num), neg_neg, one_rpow]
    norm_num
  have hW_false : fractionalMomentVar d fairCoinFiltration μ (3 / 2) 1 false = 1 / 2 := by
    rw [fractionalMomentVar_succ, fractionalMomentVar_zero, zero_add, hcond_neg false, hd0_false,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), zero_rpow (by norm_num), zero_add]
  have hW_true : fractionalMomentVar d fairCoinFiltration μ (3 / 2) 1 true = 3 / 2 := by
    rw [fractionalMomentVar_succ, fractionalMomentVar_zero, zero_add, hcond_neg true, hd0_true,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1), one_rpow]
    norm_num
  exact ⟨μ, fairCoinFiltration, d, inferInstance, hd, hW_false, hW_true,
    rpow_lt_one (by norm_num) (by norm_num) (by norm_num),
    hd.supermartingale_fractionalMomentExpProcess (by norm_num) (by norm_num)
      (fun _ ↦ Integrable.of_finite) zero_le_one,
    hd.supermartingale_sharpenedFractionalExpProcess (by norm_num) (by norm_num)
      (fun _ ↦ Integrable.of_finite) zero_le_one,
    hd.measureReal_martingaleSum_ge_and_fractionalMomentVar_le_sharpened 1 (by norm_num)
      (by norm_num) (fun _ _ ↦ Integrable.of_finite) zero_le_one zero_lt_two,
    by rw [exp_lt_one_iff, neg_lt_zero]; exact rpow_pos_of_pos (by norm_num) _⟩

end Witness

end MeasureTheory

end
