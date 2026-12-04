/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Statistics.MultipleTesting.StepUp
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Survival Functions for Maxima of Independent Chi-Squared Variables and Tail Orders

Reusable multiple testing and extreme-value theory for the upper tail of the maximum of
independent chi-squared random variables with two degrees of freedom, its Gumbel approximation,
threshold-based false discovery rate cutoffs, and uniform tail-order bounds:

1. **Exact chi-squared maximum survival function and quantile**:
   `Statistics.chiSqTwoMaxSurvival` defines `G_d(t) = 1 - (1 - exp (-max 0 t / 2)) ^ d` together
   with positivity, monotonicity, continuity, tail decay, and its exact inverse
   `Statistics.chiSqTwoMaxQuantile`.
2. **Gumbel approximation and elementary reciprocal bounds**: `Statistics.gumbelMaxSurvival`,
   the elementary inequality `Statistics.one_add_pow_le_inv_one_sub_mul`, the reciprocal survival
   bound `Statistics.inv_chiSqTwoMaxSurvival_le`, and the two-sided logarithmic scaling bounds
   `Statistics.mul_chiSqTwoMaxSurvival_two_log_bounds`.
3. **Exact distribution theorem**: `Statistics.measureReal_max_ge_eq_chiSqTwoMaxSurvival` identifies
   the upper-tail probability of the maximum of `d` independent `χ²₂`-distributed random variables
   with `Statistics.chiSqTwoMaxSurvival d t`, proved via `TauCeti.Probability.chiSquaredMeasure_two`
   and `TauCeti.Probability.measureReal_setOf_max_le_iid`.
4. **Threshold FDR cutoff and FDP factorization**: `Statistics.thresholdFdrCutoff`, its basic
   interval and optimality properties, and its factorization link with `Statistics.fdp` and
   `Statistics.fdr`.
5. **Uniform tail-order calculus**: `ProbabilityTheory.IsTailOrder` and closure under monotonicity,
   negation, addition, multiplication, and deterministic shifts, together with non-vacuity
   witnesses.

All results are proved under standard Lean axioms.

## Main definitions

* `Statistics.chiSqTwoMaxSurvival`: survival function of the maximum of `d` independent `χ²₂`
  random variables.
* `Statistics.chiSqTwoMaxQuantile`: upper `α`-quantile inverse to `Statistics.chiSqTwoMaxSurvival`.
* `Statistics.gumbelMaxSurvival`: Gumbel extreme-value survival approximation.
* `Statistics.thresholdFdrCutoff`: threshold-based multiple testing FDR cutoff.
* `ProbabilityTheory.IsTailOrder`: uniform tail-order predicate for sequences of random variables.

## Main results

* `Statistics.chiSqTwoMaxSurvival_antitone`, `Statistics.strictAntiOn_chiSqTwoMaxSurvival`,
  `Statistics.continuous_chiSqTwoMaxSurvival`, `Statistics.tendsto_chiSqTwoMaxSurvival_atTop`,
  `Statistics.chiSqTwoMaxSurvival_quantile`, `Statistics.chiSqTwoMaxSurvival_le_iff_quantile_le`.
* `Statistics.gumbelMaxSurvival_eq`, `Statistics.gumbelMaxSurvival_le_chiSqTwoMaxSurvival`.
* `Statistics.one_add_pow_le_inv_one_sub_mul`, `Statistics.chiSqTwoMaxSurvival_le_mul_exp`,
  `Statistics.inv_chiSqTwoMaxSurvival_le`, `Statistics.mul_chiSqTwoMaxSurvival_two_log_bounds`,
  `Statistics.half_le_mul_chiSqTwoMaxSurvival_two_log`.
* `Statistics.measureReal_max_ge_eq_chiSqTwoMaxSurvival_of_fintype`,
  `Statistics.measureReal_max_ge_eq_chiSqTwoMaxSurvival`.
* `Statistics.thresholdFdrCutoff_nonneg`, `Statistics.thresholdFdrCutoff_le_upper`,
  `Statistics.thresholdFdrCutoff_le_of_mem`, `Statistics.fdp_eq_ratio_mul_est`,
  `Statistics.fdp_le_mul_of_est_div_le`, `Statistics.fdr_le_of_ae_fdp_le`.
* `ProbabilityTheory.IsTailOrder.mono`, `ProbabilityTheory.IsTailOrder.neg`,
  `ProbabilityTheory.IsTailOrder.add`, `ProbabilityTheory.IsTailOrder.mul`,
  `ProbabilityTheory.IsTailOrder.add_const`.

## References

* E. J. Gumbel, *Statistics of Extremes*, Columbia University Press, 1958,
  DOI `10.7312/gumb92958`.
* M. R. Leadbetter, G. Lindgren, and H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer, 1983, DOI `10.1007/978-1-4612-5449-2`.
* L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer, 2006,
  DOI `10.1007/0-387-34471-3`.
* J. D. Storey, *A Direct Approach to False Discovery Rates*, Journal of the Royal Statistical
  Society: Series B (Statistical Methodology), 2002, DOI `10.1111/1467-9868.00346`.
* J. D. Storey, J. E. Taylor, and D. Siegmund, *Strong Control, Conservative Point Estimation and
  Simultaneous Conservative Consistency of False Discovery Rates: A Unified Approach*, Journal of
  the Royal Statistical Society: Series B (Statistical Methodology), 2004,
  DOI `10.1111/j.1467-9868.2004.00439.x`.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, Springer, 2005,
  DOI `10.1007/0-387-27605-x`.

## Tags

multiple testing, false discovery rate, chi-squared distribution, Gumbel distribution,
extreme value theory, tail order
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Exact survival function and quantile for maxima of independent `χ²₂` variables -/

/-- The upper-tail survival function of the maximum of `d` independent chi-squared random
variables with two degrees of freedom, evaluated at threshold `t`:
`1 - (1 - exp (-max 0 t / 2)) ^ d`. -/
@[expose]
noncomputable def chiSqTwoMaxSurvival (d : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - Real.exp (-max 0 t / 2)) ^ d

/-- Definitional equality for `chiSqTwoMaxSurvival`. -/
theorem chiSqTwoMaxSurvival_def (d : ℕ) (t : ℝ) :
    chiSqTwoMaxSurvival d t = 1 - (1 - Real.exp (-max 0 t / 2)) ^ d := by
  rfl

/-- On nonnegative thresholds `t ≥ 0`, `chiSqTwoMaxSurvival d t` simplifies to
`1 - (1 - exp (-t / 2)) ^ d`. -/
theorem chiSqTwoMaxSurvival_of_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    chiSqTwoMaxSurvival d t = 1 - (1 - Real.exp (-t / 2)) ^ d := by
  rw [chiSqTwoMaxSurvival_def, max_eq_right ht]

/-- On nonpositive thresholds `t ≤ 0` with `1 ≤ d`, `chiSqTwoMaxSurvival d t = 1`. -/
theorem chiSqTwoMaxSurvival_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0) (hd : 1 ≤ d) :
    chiSqTwoMaxSurvival d t = 1 := by
  rw [chiSqTwoMaxSurvival_def, max_eq_left ht]
  simp [zero_pow (Nat.one_le_iff_ne_zero.mp hd)]

/-- For `d = 0`, `chiSqTwoMaxSurvival 0 t = 0`. -/
@[simp]
theorem chiSqTwoMaxSurvival_zero (t : ℝ) : chiSqTwoMaxSurvival 0 t = 0 := by
  simp [chiSqTwoMaxSurvival_def]

/-- For `d = 1`, `chiSqTwoMaxSurvival 1 t = exp (-max 0 t / 2)`. -/
@[simp]
theorem chiSqTwoMaxSurvival_one (t : ℝ) :
    chiSqTwoMaxSurvival 1 t = Real.exp (-max 0 t / 2) := by
  simp [chiSqTwoMaxSurvival_def]

private lemma exp_neg_max_div_two_le_one (t : ℝ) : Real.exp (-max 0 t / 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [le_max_left 0 t]

private lemma one_sub_exp_neg_max_nonneg (t : ℝ) : 0 ≤ 1 - Real.exp (-max 0 t / 2) :=
  sub_nonneg.mpr (exp_neg_max_div_two_le_one t)

private lemma one_sub_exp_neg_max_lt_one (t : ℝ) : 1 - Real.exp (-max 0 t / 2) < 1 :=
  sub_lt_self 1 (Real.exp_pos _)

/-- `chiSqTwoMaxSurvival d t` is nonnegative for all `d` and `t`. -/
theorem chiSqTwoMaxSurvival_nonneg (d : ℕ) (t : ℝ) : 0 ≤ chiSqTwoMaxSurvival d t := by
  rw [chiSqTwoMaxSurvival_def, sub_nonneg]
  exact pow_le_one₀ (one_sub_exp_neg_max_nonneg t) (one_sub_exp_neg_max_lt_one t).le

/-- For `1 ≤ d`, `chiSqTwoMaxSurvival d t` is strictly positive for every `t`. -/
theorem chiSqTwoMaxSurvival_pos {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    0 < chiSqTwoMaxSurvival d t := by
  rw [chiSqTwoMaxSurvival_def, sub_pos]
  exact pow_lt_one₀ (one_sub_exp_neg_max_nonneg t) (one_sub_exp_neg_max_lt_one t)
    (Nat.one_le_iff_ne_zero.mp hd)

/-- `chiSqTwoMaxSurvival d t` is bounded above by `1`. -/
theorem chiSqTwoMaxSurvival_le_one (d : ℕ) (t : ℝ) : chiSqTwoMaxSurvival d t ≤ 1 := by
  rw [chiSqTwoMaxSurvival_def, sub_le_self_iff]
  exact pow_nonneg (one_sub_exp_neg_max_nonneg t) d

/-- `chiSqTwoMaxSurvival d` is antitone in the threshold `t`. -/
theorem chiSqTwoMaxSurvival_antitone (d : ℕ) : Antitone (chiSqTwoMaxSurvival d) := by
  intro s t hst
  rw [chiSqTwoMaxSurvival_def, chiSqTwoMaxSurvival_def]
  have hmax : max 0 s ≤ max 0 t := max_le_max_left 0 hst
  have hexp : Real.exp (-max 0 t / 2) ≤ Real.exp (-max 0 s / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : (1 - Real.exp (-max 0 s / 2)) ^ d ≤ (1 - Real.exp (-max 0 t / 2)) ^ d :=
    pow_le_pow_left₀ (one_sub_exp_neg_max_nonneg s) (by linarith) d
  linarith

/-- For `1 ≤ d`, `chiSqTwoMaxSurvival d` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_chiSqTwoMaxSurvival {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (chiSqTwoMaxSurvival d) (Set.Ici 0) := by
  intro s hs t ht hst
  rw [chiSqTwoMaxSurvival_of_nonneg hs, chiSqTwoMaxSurvival_of_nonneg ht]
  have hexp : Real.exp (-t / 2) < Real.exp (-s / 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hsub0 : 0 ≤ 1 - Real.exp (-s / 2) := by
    have : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hs])
    linarith
  have hpow : (1 - Real.exp (-s / 2)) ^ d < (1 - Real.exp (-t / 2)) ^ d :=
    pow_lt_pow_left₀ (by linarith) hsub0 (Nat.one_le_iff_ne_zero.mp hd)
  linarith

/-- `chiSqTwoMaxSurvival d` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_chiSqTwoMaxSurvival (d : ℕ) : Continuous (chiSqTwoMaxSurvival d) := by
  have hfun : chiSqTwoMaxSurvival d = fun t ↦ 1 - (1 - Real.exp (-max 0 t / 2)) ^ d :=
    funext (chiSqTwoMaxSurvival_def d)
  rw [hfun]
  fun_prop

/-- `chiSqTwoMaxSurvival d t → 0` as `t → +∞`. -/
theorem tendsto_chiSqTwoMaxSurvival_atTop (d : ℕ) :
    Tendsto (chiSqTwoMaxSurvival d) atTop (𝓝 0) := by
  have hfun : chiSqTwoMaxSurvival d = fun t ↦ 1 - (1 - Real.exp (-max 0 t / 2)) ^ d :=
    funext (chiSqTwoMaxSurvival_def d)
  rw [hfun]
  have hmax : Tendsto (fun t : ℝ ↦ max 0 t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_max_right 0 t) tendsto_id
  have hneg : Tendsto (fun t : ℝ ↦ -max 0 t / 2) atTop atBot := by
    have hdiv : Tendsto (fun t : ℝ ↦ max 0 t / 2) atTop atTop :=
      hmax.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hcomp : Tendsto (fun t : ℝ ↦ -(max 0 t / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    refine hcomp.congr fun t ↦ ?_
    ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-max 0 t / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsub : Tendsto (fun t : ℝ ↦ 1 - (1 - Real.exp (-max 0 t / 2)) ^ d) atTop
      (𝓝 (1 - (1 - 0) ^ d)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub hexp).pow d)
  simpa using hsub

/-- Upper `α`-quantile of the maximum of `d` independent `χ²₂` variables:
`-2 * log (1 - (1 - α) ^ (d⁻¹))`. -/
@[expose]
noncomputable def chiSqTwoMaxQuantile (d : ℕ) (α : ℝ) : ℝ :=
  -2 * Real.log (1 - (1 - α) ^ ((d : ℝ)⁻¹))

/-- Definitional equality for `chiSqTwoMaxQuantile`. -/
theorem chiSqTwoMaxQuantile_def (d : ℕ) (α : ℝ) :
    chiSqTwoMaxQuantile d α = -2 * Real.log (1 - (1 - α) ^ ((d : ℝ)⁻¹)) := by
  rfl

private lemma one_sub_rpow_inv_pos {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < 1 - (1 - α) ^ ((d : ℝ)⁻¹) := by
  have hd_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have hlt : (1 - α) ^ ((d : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) hd_pos
  linarith

private lemma one_sub_rpow_inv_le_one {d : ℕ} {α : ℝ} (hα1 : α ≤ 1) :
    1 - (1 - α) ^ ((d : ℝ)⁻¹) ≤ 1 := by
  have hnonneg : 0 ≤ (1 - α) ^ ((d : ℝ)⁻¹) := Real.rpow_nonneg (by linarith) _
  linarith

/-- For `1 ≤ d` and `0 < α ≤ 1`, `chiSqTwoMaxQuantile d α` is nonnegative. -/
theorem chiSqTwoMaxQuantile_nonneg {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ chiSqTwoMaxQuantile d α := by
  rw [chiSqTwoMaxQuantile_def]
  have hlog : Real.log (1 - (1 - α) ^ ((d : ℝ)⁻¹)) ≤ 0 :=
    Real.log_nonpos (one_sub_rpow_inv_pos hd hα0 hα1).le (one_sub_rpow_inv_le_one hα1)
  linarith

/-- Evaluating `chiSqTwoMaxSurvival d` at `chiSqTwoMaxQuantile d α` recovers `α` for
`1 ≤ d` and `0 < α < 1`. -/
theorem chiSqTwoMaxSurvival_quantile {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α < 1) :
    chiSqTwoMaxSurvival d (chiSqTwoMaxQuantile d α) = α := by
  have hq : 0 ≤ chiSqTwoMaxQuantile d α := chiSqTwoMaxQuantile_nonneg hd hα0 hα1.le
  rw [chiSqTwoMaxSurvival_of_nonneg hq, chiSqTwoMaxQuantile_def]
  have harg_pos : 0 < 1 - (1 - α) ^ ((d : ℝ)⁻¹) := one_sub_rpow_inv_pos hd hα0 hα1.le
  have hneg : -(-2 * Real.log (1 - (1 - α) ^ ((d : ℝ)⁻¹))) / 2 =
      Real.log (1 - (1 - α) ^ ((d : ℝ)⁻¹)) := by ring
  rw [hneg, Real.exp_log harg_pos, sub_sub_cancel]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 - α),
    inv_mul_cancel₀ hd_ne, Real.rpow_one]
  ring

/-- For `1 ≤ d`, `0 < α < 1`, and `0 ≤ t`, the survival level satisfies
`chiSqTwoMaxSurvival d t ≤ α` if and only if `chiSqTwoMaxQuantile d α ≤ t`. -/
theorem chiSqTwoMaxSurvival_le_iff_quantile_le {d : ℕ} {α t : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    chiSqTwoMaxSurvival d t ≤ α ↔ chiSqTwoMaxQuantile d α ≤ t := by
  have hq : 0 ≤ chiSqTwoMaxQuantile d α := chiSqTwoMaxQuantile_nonneg hd hα0 hα1.le
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hgt := strictAntiOn_chiSqTwoMaxSurvival hd ht hq hlt
    rw [chiSqTwoMaxSurvival_quantile hd hα0 hα1] at hgt
    linarith
  · intro h
    calc chiSqTwoMaxSurvival d t
        ≤ chiSqTwoMaxSurvival d (chiSqTwoMaxQuantile d α) := chiSqTwoMaxSurvival_antitone d h
      _ = α := chiSqTwoMaxSurvival_quantile hd hα0 hα1

/-! ### Gumbel extreme-value survival approximation -/

/-- The Gumbel approximation to the upper-tail survival function of the maximum of `d`
independent `χ²₂` random variables:
`1 - exp (-exp (-(t - 2 * log d) / 2))`. -/
@[expose]
noncomputable def gumbelMaxSurvival (d : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp (-(t - 2 * Real.log (d : ℝ)) / 2))

/-- Definitional equality for `gumbelMaxSurvival`. -/
theorem gumbelMaxSurvival_def (d : ℕ) (t : ℝ) :
    gumbelMaxSurvival d t = 1 - Real.exp (-Real.exp (-(t - 2 * Real.log (d : ℝ)) / 2)) := by
  rfl

/-- For `1 ≤ d`, `gumbelMaxSurvival d t` equals `1 - exp (-d * exp (-t / 2))`. -/
theorem gumbelMaxSurvival_eq {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    gumbelMaxSurvival d t = 1 - Real.exp (-(d : ℝ) * Real.exp (-t / 2)) := by
  rw [gumbelMaxSurvival_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hexp : Real.exp (-(t - 2 * Real.log (d : ℝ)) / 2) = (d : ℝ) * Real.exp (-t / 2) := by
    have harg : -(t - 2 * Real.log (d : ℝ)) / 2 = Real.log (d : ℝ) + (-t / 2) := by ring
    rw [harg, Real.exp_add, Real.exp_log hd_pos]
  rw [hexp, neg_mul]

/-- The Gumbel survival function is bounded above by the exact `χ²₂`-maximum survival function
for `1 ≤ d` and `0 ≤ t`. -/
theorem gumbelMaxSurvival_le_chiSqTwoMaxSurvival {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    gumbelMaxSurvival d t ≤ chiSqTwoMaxSurvival d t := by
  rw [gumbelMaxSurvival_eq hd t, chiSqTwoMaxSurvival_of_nonneg ht]
  have hbase : 1 - Real.exp (-t / 2) ≤ Real.exp (-Real.exp (-t / 2)) := by
    linarith [Real.add_one_le_exp (-Real.exp (-t / 2))]
  have hnonneg : 0 ≤ 1 - Real.exp (-t / 2) := by
    have : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hpow : (1 - Real.exp (-t / 2)) ^ d ≤ (Real.exp (-Real.exp (-t / 2))) ^ d :=
    pow_le_pow_left₀ hnonneg hbase d
  rw [← Real.exp_nat_mul] at hpow
  have harg : (d : ℝ) * -Real.exp (-t / 2) = -(d : ℝ) * Real.exp (-t / 2) := by ring
  rw [harg] at hpow
  linarith

/-! ### Elementary reciprocal and logarithmic scaling inequalities -/

/-- For `x ∈ [-1, 0]` and `d : ℕ`, `(1 + x) ^ d ≤ (1 - d * x)⁻¹`. -/
theorem one_add_pow_le_inv_one_sub_mul {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (d : ℕ) :
    (1 + x) ^ d ≤ (1 - (d : ℝ) * x)⁻¹ := by
  rcases hx with ⟨hx1, hx0⟩
  have hprod : (1 + x) ^ d * (1 - (d : ℝ) * x) ≤ 1 := by
    induction d with
    | zero => simp
    | succ k ih =>
      have h1x : 0 ≤ 1 + x := by linarith
      have hpow_nonneg : 0 ≤ (1 + x) ^ k := pow_nonneg h1x k
      have hsq : 0 ≤ ((k : ℝ) + 1) * x ^ 2 := by positivity
      calc (1 + x) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * x)
          = (1 + x) ^ k * (1 - (k : ℝ) * x - ((k : ℝ) + 1) * x ^ 2) := by
            push_cast
            ring
        _ ≤ (1 + x) ^ k * (1 - (k : ℝ) * x) :=
            mul_le_mul_of_nonneg_left (by linarith) hpow_nonneg
        _ ≤ 1 := ih
  have hden_pos : 0 < 1 - (d : ℝ) * x := by
    have hmul : (d : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hx0
    linarith
  rw [inv_eq_one_div, le_div_iff₀ hden_pos]
  exact hprod

/-- Upper bound on `chiSqTwoMaxSurvival d t` via Bernoulli's inequality:
`chiSqTwoMaxSurvival d t ≤ d * exp (-max 0 t / 2)`. -/
theorem chiSqTwoMaxSurvival_le_mul_exp (d : ℕ) (t : ℝ) :
    chiSqTwoMaxSurvival d t ≤ (d : ℝ) * Real.exp (-max 0 t / 2) := by
  rw [chiSqTwoMaxSurvival_def]
  have hbern : 1 + (d : ℝ) * (-Real.exp (-max 0 t / 2)) ≤
      (1 + (-Real.exp (-max 0 t / 2))) ^ d :=
    one_add_mul_le_pow (by linarith [exp_neg_max_div_two_le_one t]) d
  have hrew : 1 + (-Real.exp (-max 0 t / 2)) = 1 - Real.exp (-max 0 t / 2) := by ring
  rw [hrew] at hbern
  linarith

/-- Reciprocal survival bound: for `1 ≤ d` and `0 ≤ t`,
`(chiSqTwoMaxSurvival d t)⁻¹ ≤ exp (t / 2) / d + 1`. -/
theorem inv_chiSqTwoMaxSurvival_le {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (chiSqTwoMaxSurvival d t)⁻¹ ≤ Real.exp (t / 2) / (d : ℝ) + 1 := by
  set u : ℝ := Real.exp (-t / 2)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpow : (1 - u) ^ d ≤ (1 + (d : ℝ) * u)⁻¹ := by
    have h := one_add_pow_le_inv_one_sub_mul (x := -u) ⟨by linarith, by linarith⟩ d
    simpa [sub_eq_add_neg, mul_neg] using h
  have h1du_pos : 0 < 1 + (d : ℝ) * u := by positivity
  have hG_lb : (d : ℝ) * u / (1 + (d : ℝ) * u) ≤ chiSqTwoMaxSurvival d t := by
    rw [chiSqTwoMaxSurvival_of_nonneg ht]
    have h1 : (d : ℝ) * u / (1 + (d : ℝ) * u) = 1 - (1 + (d : ℝ) * u)⁻¹ := by
      field_simp [h1du_pos.ne']
      ring
    rw [h1]
    linarith
  have hfrac_pos : 0 < (d : ℝ) * u / (1 + (d : ℝ) * u) := by positivity
  have hinv : (chiSqTwoMaxSurvival d t)⁻¹ ≤ ((d : ℝ) * u / (1 + (d : ℝ) * u))⁻¹ :=
    inv_anti₀ hfrac_pos hG_lb
  have hsimp : ((d : ℝ) * u / (1 + (d : ℝ) * u))⁻¹ = Real.exp (t / 2) / (d : ℝ) + 1 := by
    have hu_inv : u⁻¹ = Real.exp (t / 2) := by
      simp [u, ← Real.exp_neg, neg_div]
    rw [inv_div, add_div, div_self (mul_pos hd_pos hu_pos).ne']
    rw [one_div, mul_inv, mul_comm, hu_inv, ← div_eq_mul_inv]
  rwa [hsimp] at hinv

/-- Two-sided logarithmic scaling bounds: for `1 ≤ d` and `1 ≤ q`,
`q / (q + 1) ≤ q * chiSqTwoMaxSurvival d (2 * log (q * d)) ≤ 1`. -/
theorem mul_chiSqTwoMaxSurvival_two_log_bounds {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    (q : ℝ) / ((q : ℝ) + 1) ≤
        (q : ℝ) * chiSqTwoMaxSurvival d (2 * Real.log ((q : ℝ) * (d : ℝ))) ∧
      (q : ℝ) * chiSqTwoMaxSurvival d (2 * Real.log ((q : ℝ) * (d : ℝ))) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hqd_ge_one : (1 : ℝ) ≤ (q : ℝ) * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  set t : ℝ := 2 * Real.log ((q : ℝ) * (d : ℝ))
  have ht : 0 ≤ t := by
    have : 0 ≤ Real.log ((q : ℝ) * (d : ℝ)) := Real.log_nonneg hqd_ge_one
    linarith
  have hexp_pos : Real.exp (t / 2) = (q : ℝ) * (d : ℝ) := by
    have : t / 2 = Real.log ((q : ℝ) * (d : ℝ)) := by simp [t]
    rw [this, Real.exp_log (by linarith)]
  have hexp_neg : Real.exp (-t / 2) = ((q : ℝ) * (d : ℝ))⁻¹ := by
    rw [neg_div, Real.exp_neg, hexp_pos]
  constructor
  · have hinv := inv_chiSqTwoMaxSurvival_le hd ht
    rw [hexp_pos, mul_div_cancel_right₀ _ hd_pos.ne'] at hinv
    have hG_pos : 0 < chiSqTwoMaxSurvival d t := chiSqTwoMaxSurvival_pos hd t
    have hG_ge : ((q : ℝ) + 1)⁻¹ ≤ chiSqTwoMaxSurvival d t := by
      have := inv_anti₀ (inv_pos.mpr hG_pos) hinv
      simpa using this
    calc (q : ℝ) / ((q : ℝ) + 1)
        = (q : ℝ) * ((q : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (q : ℝ) * chiSqTwoMaxSurvival d t :=
          mul_le_mul_of_nonneg_left hG_ge hq_pos.le
  · have hup := chiSqTwoMaxSurvival_le_mul_exp d t
    rw [max_eq_right ht, hexp_neg] at hup
    calc (q : ℝ) * chiSqTwoMaxSurvival d t
        ≤ (q : ℝ) * ((d : ℝ) * ((q : ℝ) * (d : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hup hq_pos.le
      _ = 1 := by field_simp [hq_pos.ne', hd_pos.ne']

/-- Corollary of `mul_chiSqTwoMaxSurvival_two_log_bounds`: for `1 ≤ d` and `1 ≤ q`,
`1 / 2 ≤ q * chiSqTwoMaxSurvival d (2 * log (q * d))`. -/
theorem half_le_mul_chiSqTwoMaxSurvival_two_log {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    (1 / 2 : ℝ) ≤ (q : ℝ) * chiSqTwoMaxSurvival d (2 * Real.log ((q : ℝ) * (d : ℝ))) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hhalf : (1 / 2 : ℝ) ≤ (q : ℝ) / ((q : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  exact hhalf.trans (mul_chiSqTwoMaxSurvival_two_log_bounds hd hq).1

/-! ### Exact distribution of the maximum of independent `χ²₂` random variables -/

private lemma cdf_chiSquaredMeasure_two (t : ℝ) :
    cdf (TauCeti.Probability.chiSquaredMeasure 2) t = 1 - Real.exp (-max 0 t / 2) := by
  rw [TauCeti.Probability.chiSquaredMeasure_two,
    cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2) t]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h ht).elim), max_eq_right ht]
    congr 2
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (ht h).elim), max_eq_left (le_of_not_ge ht)]
    simp

/-- Exact distribution theorem on any nonempty finite index type: the upper-tail probability of the
maximum of independent `χ²₂`-distributed random variables indexed by `ι` equals
`chiSqTwoMaxSurvival (Fintype.card ι) t`. -/
theorem measureReal_max_ge_eq_chiSqTwoMaxSurvival_of_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ l, HasLaw (Z l) (TauCeti.Probability.chiSquaredMeasure 2) P) (t : ℝ) :
    P.real {ω | t ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Z l ω)} =
      chiSqTwoMaxSurvival (Fintype.card ι) t := by
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Z l ω)
  have hM_meas : AEMeasurable M P := by
    have hfun : M = fun ω ↦ ⨆ l : ι, Z l ω := by
      ext ω
      exact Finset.sup'_univ_eq_ciSup (fun l ↦ Z l ω)
    rw [hfun]
    exact AEMeasurable.iSup fun l ↦ (hlaw l).aemeasurable
  have hnull_eq : P {ω | M ω = t} = 0 := by
    have hsub : {ω | M ω = t} ⊆ ⋃ l : ι, {ω | Z l ω = t} := by
      intro ω hω
      obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l ↦ Z l ω)
      exact Set.mem_iUnion.mpr ⟨l, hl.symm.trans hω⟩
    refine measure_mono_null hsub (measure_iUnion_null fun l ↦ ?_)
    have heq := (hlaw l).measure_eq (p := fun y : ℝ ↦ y = t) (measurableSet_singleton t)
    simpa [TauCeti.Probability.chiSquaredMeasure_singleton (by norm_num : (0 : ℝ) < 2) t] using heq
  have hunion : {ω | t ≤ M ω} = {ω | t < M ω} ∪ {ω | M ω = t} := by
    ext ω
    simp [le_iff_lt_or_eq, eq_comm]
  have hge_eq_gt : P.real {ω | t ≤ M ω} = P.real {ω | t < M ω} := by
    have hmeas : P ({ω | t < M ω} ∪ {ω | M ω = t}) = P {ω | t < M ω} :=
      le_antisymm (by simpa [hnull_eq] using measure_union_le (μ := P) {ω | t < M ω} {ω | M ω = t})
        (measure_mono Set.subset_union_left)
    rw [measureReal_def, hunion, hmeas, ← measureReal_def]
  have hcompl : {ω | t < M ω} = {ω | M ω ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  have hnull_le : NullMeasurableSet {ω | M ω ≤ t} P :=
    hM_meas.nullMeasurableSet_preimage measurableSet_Iic
  rw [show {ω | t ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Z l ω)} =
      {ω | t ≤ M ω} from rfl,
    hge_eq_gt, hcompl, measureReal_compl₀ hnull_le, probReal_univ]
  have hle := TauCeti.Probability.measureReal_setOf_max_le_iid hindep hlaw t
  rw [show {ω | M ω ≤ t} = {ω | (Finset.univ.sup' Finset.univ_nonempty fun l ↦ Z l ω) ≤ t}
      from rfl,
    hle, cdf_chiSquaredMeasure_two t, chiSqTwoMaxSurvival_def]

/-- Exact distribution theorem on `Fin d` (`[NeZero d]`): for independent `χ²₂`-distributed random
variables `Z : Fin d → Ω → ℝ`, the upper-tail probability `P {ω | t ≤ max_l Z l ω}` equals
`chiSqTwoMaxSurvival d t`. -/
theorem measureReal_max_ge_eq_chiSqTwoMaxSurvival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {Z : Fin d → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ l, HasLaw (Z l) (TauCeti.Probability.chiSquaredMeasure 2) P) (t : ℝ) :
    P.real {ω | t ≤ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Z l ω)} =
      chiSqTwoMaxSurvival d t := by
  simpa using measureReal_max_ge_eq_chiSqTwoMaxSurvival_of_fintype hindep hlaw t

/-! ### Threshold-based FDR cutoff and FDP factorization -/

/-- Threshold-based multiple testing cutoff associated with a nominal survival curve `G`,
hypothesis count scale `q`, target FDR level `α`, upper cap `upper`, and test statistics `T`:
the infimum of `t ∈ [0, upper]` satisfying `G t * q / max 1 #{i | t ≤ T i} ≤ α`, or `upper` if
no such threshold exists. -/
@[expose]
noncomputable def thresholdFdrCutoff {ι : Type*} [Fintype ι]
    (G : ℝ → ℝ) (q : ℕ) (α upper : ℝ) (T : ι → ℝ) : ℝ := by
  classical
  let S := {t : ℝ | 0 ≤ t ∧ t ≤ upper ∧
    G t * (q : ℝ) / max 1 ((Finset.univ.filter fun i ↦ t ≤ T i).card : ℝ) ≤ α}
  exact if S.Nonempty then sInf S else upper

/-- Definitional equality for `thresholdFdrCutoff`. -/
theorem thresholdFdrCutoff_def {ι : Type*} [Fintype ι]
    (G : ℝ → ℝ) (q : ℕ) (α upper : ℝ) (T : ι → ℝ) :
    thresholdFdrCutoff G q α upper T =
      let S := {t : ℝ | 0 ≤ t ∧ t ≤ upper ∧
        G t * (q : ℝ) / max 1 ((Finset.univ.filter fun i ↦ t ≤ T i).card : ℝ) ≤ α}
      @ite ℝ S.Nonempty (Classical.propDecidable _) (sInf S) upper := by
  classical
  unfold thresholdFdrCutoff
  dsimp only

/-- When `0 ≤ upper`, `thresholdFdrCutoff` is nonnegative. -/
theorem thresholdFdrCutoff_nonneg {ι : Type*} [Fintype ι]
    (G : ℝ → ℝ) (q : ℕ) (α upper : ℝ) (T : ι → ℝ) (hupper : 0 ≤ upper) :
    0 ≤ thresholdFdrCutoff G q α upper T := by
  classical
  rw [thresholdFdrCutoff_def]
  dsimp only
  split_ifs with hS
  · exact le_csInf hS fun t ht ↦ ht.1
  · exact hupper

/-- `thresholdFdrCutoff` never exceeds `upper`. -/
theorem thresholdFdrCutoff_le_upper {ι : Type*} [Fintype ι]
    (G : ℝ → ℝ) (q : ℕ) (α upper : ℝ) (T : ι → ℝ) :
    thresholdFdrCutoff G q α upper T ≤ upper := by
  classical
  rw [thresholdFdrCutoff_def]
  dsimp only
  split_ifs with hS
  · obtain ⟨t, ht⟩ := hS
    have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ t ≤ upper ∧
        G t * (q : ℝ) / max 1 ((Finset.univ.filter fun i ↦ t ≤ T i).card : ℝ) ≤ α} :=
      ⟨0, fun s hs ↦ hs.1⟩
    exact (csInf_le hbdd ht).trans ht.2.1
  · exact le_rfl

/-- Any feasible threshold `t ∈ [0, upper]` meeting the empirical FDR ratio bound is an upper
bound on `thresholdFdrCutoff`. -/
theorem thresholdFdrCutoff_le_of_mem {ι : Type*} [Fintype ι]
    {G : ℝ → ℝ} {q : ℕ} {α upper t : ℝ} {T : ι → ℝ}
    (ht0 : 0 ≤ t) (ht_up : t ≤ upper)
    (hfdp : G t * (q : ℝ) / max 1 ((Finset.univ.filter fun i ↦ t ≤ T i).card : ℝ) ≤ α) :
    thresholdFdrCutoff G q α upper T ≤ t := by
  classical
  rw [thresholdFdrCutoff_def]
  dsimp only
  have hmem : t ∈ {s : ℝ | 0 ≤ s ∧ s ≤ upper ∧
      G s * (q : ℝ) / max 1 ((Finset.univ.filter fun i ↦ s ≤ T i).card : ℝ) ≤ α} :=
    ⟨ht0, ht_up, hfdp⟩
  have hS : {s : ℝ | 0 ≤ s ∧ s ≤ upper ∧
      G s * (q : ℝ) / max 1 ((Finset.univ.filter fun i ↦ s ≤ T i).card : ℝ) ≤ α}.Nonempty :=
    ⟨t, hmem⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hS).elim)]
  exact csInf_le ⟨0, fun s hs ↦ hs.1⟩ hmem

/-- Exact factorization of `Statistics.fdp` through a nonzero nominal false-discovery estimate
`est`: `fdp H μ S = (falseDiscoveries H μ S / est) * (est / max 1 #S)`. -/
theorem fdp_eq_ratio_mul_est {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) {est : ℝ} (hest : est ≠ 0) :
    fdp H μ S = ((falseDiscoveries H μ S : ℝ) / est) * (est / max 1 (#S : ℝ)) := by
  rw [fdp_def, max_comm, div_mul_div_cancel₀ hest]

/-- Pointwise FDP upper bound for a threshold rejection set when the nominal ratio estimate is at
most `α`. -/
theorem fdp_le_mul_of_est_div_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) {est α : ℝ}
    (hest : 0 < est) (hratio : est / max 1 (#S : ℝ) ≤ α) :
    fdp H μ S ≤ ((falseDiscoveries H μ S : ℝ) / est) * α := by
  rw [fdp_eq_ratio_mul_est H μ S hest.ne']
  exact mul_le_mul_of_nonneg_left hratio (div_nonneg (Nat.cast_nonneg _) hest.le)

/-- Integrating a pointwise FDP upper bound yields the corresponding `Statistics.fdr` bound. -/
theorem fdr_le_of_ae_fdp_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {Shat : 𝒳 → Finset ι} (hShat : Measurable Shat) {α : ℝ}
    (hfdp : ∀ᵐ x ∂μ, fdp H μ (Shat x) ≤ α) :
    fdr H μ Shat ≤ α := by
  rw [fdr_def]
  calc ∫ x, fdp H μ (Shat x) ∂μ
      ≤ ∫ _x, α ∂μ :=
        integral_mono_ae (integrable_fdp_comp H μ hShat) (integrable_const α) hfdp
    _ = α := by simp

/-! ### Non-vacuity witnesses for survival, quantile, and threshold cutoff -/

/-- Explicit non-vacuity witness for `chiSqTwoMaxQuantile` and `chiSqTwoMaxSurvival` at
`d = 2`, `α = 3 / 4`: the quantile is `2 * log 2` and evaluating the survival function there
returns `3 / 4`. -/
theorem chiSqTwoMaxSurvival_two_log_two_witness :
    chiSqTwoMaxQuantile 2 (3 / 4) = 2 * Real.log 2 ∧
      chiSqTwoMaxSurvival 2 (2 * Real.log 2) = 3 / 4 := by
  have hq : chiSqTwoMaxQuantile 2 (3 / 4) = 2 * Real.log 2 := by
    rw [chiSqTwoMaxQuantile_def]
    have hpow : (1 - (3 / 4 : ℝ)) ^ ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by
      have h14 : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h14, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hpow]
    have hsub : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    rw [hsub, Real.log_inv]
    ring
  refine ⟨hq, ?_⟩
  rw [← hq]
  exact chiSqTwoMaxSurvival_quantile (by omega) (by norm_num) (by norm_num)

/-- Explicit non-vacuity witness for `thresholdFdrCutoff` on `Fin 2`. -/
theorem thresholdFdrCutoff_witness :
    let T : Fin 2 → ℝ := ![0, 2 * Real.log 2]
    thresholdFdrCutoff (chiSqTwoMaxSurvival 2) 1 (3 / 4) 10 T ≤ 2 * Real.log 2 ∧
      0 ≤ thresholdFdrCutoff (chiSqTwoMaxSurvival 2) 1 (3 / 4) 10 T := by
  intro T
  have hlog_pos : 0 < 2 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hlog_le : 2 * Real.log 2 ≤ 10 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hcard : 1 ≤ ((Finset.univ.filter fun i : Fin 2 ↦ 2 * Real.log 2 ≤ T i).card : ℝ) := by
    have hmem : (1 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ 2 * Real.log 2 ≤ T i := by
      simp [T]
    have hpos : 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦ 2 * Real.log 2 ≤ T i).card :=
      Finset.one_le_card.mpr ⟨1, hmem⟩
    exact_mod_cast hpos
  have hratio : chiSqTwoMaxSurvival 2 (2 * Real.log 2) * (1 : ℕ) /
      max 1 ((Finset.univ.filter fun i : Fin 2 ↦ 2 * Real.log 2 ≤ T i).card : ℝ) ≤ 3 / 4 := by
    rw [chiSqTwoMaxSurvival_two_log_two_witness.2, Nat.cast_one, mul_one, max_eq_right hcard]
    exact div_le_self (by norm_num) hcard
  exact ⟨thresholdFdrCutoff_le_of_mem hlog_pos.le hlog_le hratio,
    thresholdFdrCutoff_nonneg _ _ _ _ _ (by norm_num)⟩

end Statistics

namespace ProbabilityTheory

/-! ### Uniform tail-order bounds -/

/-- A sequence of real-valued random variables `Z : ℕ → Ω → ℝ` has uniform tail order `f` under
`P` if there exists `C > 0` such that `P.real {ω | x ≤ |Z n ω|} ≤ C * f n x` for every `n` and
every `x > 0`. -/
@[expose]
def IsTailOrder {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, 0 < x → P.real {ω | x ≤ |Z n ω|} ≤ C * f n x

/-- Definitional equality for `IsTailOrder`. -/
theorem isTailOrder_def {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℕ → ℝ → ℝ) :
    IsTailOrder Z P f =
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, 0 < x → P.real {ω | x ≤ |Z n ω|} ≤ C * f n x := by
  rfl

/-- Unfolding equivalence for `IsTailOrder`. -/
@[simp]
theorem isTailOrder_iff {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℕ → ℝ → ℝ) :
    IsTailOrder Z P f ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, 0 < x → P.real {ω | x ≤ |Z n ω|} ≤ C * f n x := by
  rfl

/-- Monotonicity of `IsTailOrder` in the bounding function `f`. -/
theorem IsTailOrder.mono {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} {f g : ℕ → ℝ → ℝ}
    (hZ : IsTailOrder Z P f) (hfg : ∀ n : ℕ, ∀ x : ℝ, 0 < x → f n x ≤ g n x) :
    IsTailOrder Z P g := by
  obtain ⟨C, hC, hbound⟩ := hZ
  refine ⟨C, hC, fun n x hx ↦ ?_⟩
  exact (hbound n x hx).trans (mul_le_mul_of_nonneg_left (hfg n x hx) hC.le)

/-- Closure of `IsTailOrder` under negation. -/
theorem IsTailOrder.neg {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} {f : ℕ → ℝ → ℝ}
    (hZ : IsTailOrder Z P f) :
    IsTailOrder (fun n ω ↦ -Z n ω) P f := by
  obtain ⟨C, hC, hbound⟩ := hZ
  refine ⟨C, hC, fun n x hx ↦ ?_⟩
  simpa [abs_neg] using hbound n x hx

private lemma isTailOrder_of_subset_union {Ω : Type*} [MeasurableSpace Ω]
    {Z A B : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {f g : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (hA : IsTailOrder A P f) (hB : IsTailOrder B P g)
    (hs : ∀ x : ℝ, 0 < x → 0 < s x)
    (hsub : ∀ n : ℕ, ∀ x : ℝ, 0 < x →
      {ω | x ≤ |Z n ω|} ⊆ {ω | s x ≤ |A n ω|} ∪ {ω | s x ≤ |B n ω|}) :
    IsTailOrder Z P (fun n x ↦ f n (s x) + g n (s x)) := by
  obtain ⟨C₁, hC₁, hboundA⟩ := hA
  obtain ⟨C₂, hC₂, hboundB⟩ := hB
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n x hx ↦ ?_⟩
  have hsx : 0 < s x := hs x hx
  have hf : 0 ≤ f n (s x) :=
    nonneg_of_mul_nonneg_right (le_trans measureReal_nonneg (hboundA n (s x) hsx)) hC₁
  have hg : 0 ≤ g n (s x) :=
    nonneg_of_mul_nonneg_right (le_trans measureReal_nonneg (hboundB n (s x) hsx)) hC₂
  calc P.real {ω | x ≤ |Z n ω|}
      ≤ P.real ({ω | s x ≤ |A n ω|} ∪ {ω | s x ≤ |B n ω|}) := measureReal_mono (hsub n x hx)
    _ ≤ P.real {ω | s x ≤ |A n ω|} + P.real {ω | s x ≤ |B n ω|} := measureReal_union_le _ _
    _ ≤ C₁ * f n (s x) + C₂ * g n (s x) :=
        add_le_add (hboundA n (s x) hsx) (hboundB n (s x) hsx)
    _ ≤ max C₁ C₂ * f n (s x) + max C₁ C₂ * g n (s x) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hg)
    _ = max C₁ C₂ * (f n (s x) + g n (s x)) := by ring

/-- Closure of `IsTailOrder` under pointwise addition on a finite measure space: `A + B` has tail
order `fun n x ↦ f n (x / 2) + g n (x / 2)`. -/
theorem IsTailOrder.add {Ω : Type*} [MeasurableSpace Ω]
    {A B : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → ℝ → ℝ}
    (hA : IsTailOrder A P f) (hB : IsTailOrder B P g) :
    IsTailOrder (fun n ω ↦ A n ω + B n ω) P (fun n x ↦ f n (x / 2) + g n (x / 2)) := by
  refine isTailOrder_of_subset_union hA hB (fun _ hx ↦ half_pos hx) fun n x _ ω hω ↦ ?_
  change x ≤ |A n ω + B n ω| at hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have htri : |A n ω + B n ω| ≤ |A n ω| + |B n ω| := abs_add_le _ _
  linarith

/-- Closure of `IsTailOrder` under pointwise multiplication on a finite measure space: `A * B`
has tail order `fun n x ↦ f n (√x) + g n (√x)`. -/
theorem IsTailOrder.mul {Ω : Type*} [MeasurableSpace Ω]
    {A B : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → ℝ → ℝ}
    (hA : IsTailOrder A P f) (hB : IsTailOrder B P g) :
    IsTailOrder (fun n ω ↦ A n ω * B n ω) P
      (fun n x ↦ f n (Real.sqrt x) + g n (Real.sqrt x)) := by
  refine isTailOrder_of_subset_union hA hB (fun _ hx ↦ Real.sqrt_pos.mpr hx)
    fun n x hx ω hω ↦ ?_
  change x ≤ |A n ω * B n ω| at hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have hprod : |A n ω| * |B n ω| < Real.sqrt x * Real.sqrt x :=
    mul_lt_mul'' hnot.1 hnot.2 (abs_nonneg _) (abs_nonneg _)
  rw [Real.mul_self_sqrt hx.le, ← abs_mul] at hprod
  exact not_lt_of_ge hω hprod

/-- Closure of `IsTailOrder` under deterministic shifts `Z n + c n` on a finite measure space:
for thresholds `|c n| < x`, the tail bound evaluates `f n (x - |c n|)`, and for `x ≤ |c n|` it
falls back to `1`. -/
theorem IsTailOrder.add_const {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → ℝ → ℝ}
    (hZ : IsTailOrder Z P f) (c : ℕ → ℝ) :
    IsTailOrder (fun n ω ↦ Z n ω + c n) P
      (fun n x ↦ if |c n| < x then f n (x - |c n|) else 1) := by
  obtain ⟨C, hC, hbound⟩ := hZ
  refine ⟨max C (P.real Set.univ), lt_of_lt_of_le hC (le_max_left _ _), fun n x _hx ↦ ?_⟩
  dsimp only
  by_cases hcx : |c n| < x
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcx).elim)]
    have hdiff : 0 < x - |c n| := sub_pos.mpr hcx
    have hsub : {ω | x ≤ |Z n ω + c n|} ⊆ {ω | x - |c n| ≤ |Z n ω|} := by
      intro ω hω
      change x ≤ |Z n ω + c n| at hω
      have htri : |Z n ω + c n| ≤ |Z n ω| + |c n| := abs_add_le _ _
      change x - |c n| ≤ |Z n ω|
      linarith
    have hf : 0 ≤ f n (x - |c n|) :=
      nonneg_of_mul_nonneg_right (le_trans measureReal_nonneg (hbound n (x - |c n|) hdiff)) hC
    calc P.real {ω | x ≤ |Z n ω + c n|}
        ≤ P.real {ω | x - |c n| ≤ |Z n ω|} := measureReal_mono hsub
      _ ≤ C * f n (x - |c n|) := hbound n (x - |c n|) hdiff
      _ ≤ max C (P.real Set.univ) * f n (x - |c n|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hf
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcx h).elim), mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (le_max_right _ _)

/-- Non-vacuity witness for `IsTailOrder`: a stationary `χ²₂`-distributed coordinate has exact
exponential tail order `fun _ x ↦ exp (-x / 2)`. -/
theorem isTailOrder_chiSquaredMeasure_two_witness :
    IsTailOrder (fun (_ : ℕ) (ω : ℝ) ↦ ω) (TauCeti.Probability.chiSquaredMeasure 2)
      (fun _ x ↦ Real.exp (-x / 2)) := by
  refine ⟨1, one_pos, fun _ x hx ↦ ?_⟩
  rw [one_mul, TauCeti.Probability.chiSquaredMeasure_two]
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure hr
  have hsub : {ω : ℝ | x ≤ |ω|} ⊆ (Set.Ioi (0 : ℝ))ᶜ ∪ Set.Ioi x ∪ {x} := by
    intro ω hω
    rcases le_or_gt ω 0 with hle | hpos
    · exact Or.inl (Or.inl (show ¬ (0 < ω) from not_lt_of_ge hle))
    · rw [Set.mem_ofPred_eq, abs_of_pos hpos] at hω
      rcases lt_or_eq_of_le hω with hlt | rfl
      · exact Or.inl (Or.inr hlt)
      · exact Or.inr rfl
  have hnull_neg : (expMeasure (1 / 2)) (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    have hpos : ∀ᵐ ω ∂expMeasure (1 / 2), 0 < ω := by
      simpa [TauCeti.Probability.chiSquaredMeasure_two] using
        TauCeti.Probability.ae_pos_chiSquaredMeasure (by norm_num : (0 : ℝ) < 2)
    have hset : (Set.Ioi (0 : ℝ))ᶜ = {ω : ℝ | ¬ (0 < ω)} := rfl
    rw [hset]
    exact ae_iff.mp hpos
  have hnull_sing : (expMeasure (1 / 2)) {x} = 0 := by
    rw [← TauCeti.Probability.chiSquaredMeasure_two]
    exact TauCeti.Probability.chiSquaredMeasure_singleton (by norm_num : (0 : ℝ) < 2) x
  have hmeas : (expMeasure (1 / 2)) ((Set.Ioi (0 : ℝ))ᶜ ∪ Set.Ioi x ∪ {x}) ≤
      (expMeasure (1 / 2)) (Set.Ioi x) := by
    calc (expMeasure (1 / 2)) ((Set.Ioi (0 : ℝ))ᶜ ∪ Set.Ioi x ∪ {x})
        ≤ (expMeasure (1 / 2)) ((Set.Ioi (0 : ℝ))ᶜ ∪ Set.Ioi x) + (expMeasure (1 / 2)) {x} :=
          measure_union_le _ _
      _ ≤ (expMeasure (1 / 2)) (Set.Ioi (0 : ℝ))ᶜ + (expMeasure (1 / 2)) (Set.Ioi x) +
            (expMeasure (1 / 2)) {x} :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = (expMeasure (1 / 2)) (Set.Ioi x) := by rw [hnull_neg, hnull_sing, zero_add, add_zero]
  calc (expMeasure (1 / 2)).real {ω : ℝ | x ≤ |ω|}
      ≤ (expMeasure (1 / 2)).real ((Set.Ioi (0 : ℝ))ᶜ ∪ Set.Ioi x ∪ {x}) := measureReal_mono hsub
    _ ≤ (expMeasure (1 / 2)).real (Set.Ioi x) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hmeas
    _ = Real.exp (-x / 2) := by
        rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr x,
          ite_eq_left_iff.mpr (fun h ↦ (h hx.le).elim)]
        congr 1
        ring

end ProbabilityTheory

end
