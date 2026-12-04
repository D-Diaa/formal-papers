/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Exchangeability.BinaryPolya
public import PaperLib.Probability.Distributions.BetaBinomialLimit
public import PaperLib.Probability.Distributions.BetaMarchalArbel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Concentration
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.BetaBinomial.Moments
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Beta Moments, Optimal Sub-Gaussian Concentration, Order Statistics, and Pólya–Binomial Limits

This module establishes four interconnected quantitative bridges linking Mathlib's Beta distribution
`ProbabilityTheory.betaMeasure`, Tau Ceti's arcsine, uniform, order-statistic, binomial-tail, and
beta-binomial APIs, and PaperLib's Marchal–Arbel sub-Gaussian concentration and Pólya-urn
asymptotics:

1. **Pochhammer raw moments, variance extremal bound, and arcsine central binomial moments**:
   - `ProbabilityTheory.BetaArcsineInterop.ascPochhammer_eval_eq_prod` and
     `ProbabilityTheory.BetaArcsineInterop.ascPochhammer_eval_pos`: finite rising-product formula
     and strict positivity of the ascending Pochhammer evaluation.
   - `ProbabilityTheory.BetaArcsineInterop.beta_rawMoment_pochhammer_ratio`: exact `n`-th raw moment
     `∫ x, x ^ n ∂betaMeasure α β =`
     `(ascPochhammer ℝ n).eval α / (ascPochhammer ℝ n).eval (α + β)`,
     alongside the recurrence `beta_rawMoment_succ_recurrence`, reflected moments
     `beta_one_sub_rawMoment_pochhammer_ratio`, and mixed moments
     `beta_mixed_rawMoment_pochhammer_ratio`.
   - `ProbabilityTheory.BetaArcsineInterop.beta_mean_variance_summary`,
     `ProbabilityTheory.BetaArcsineInterop.beta_variance_le_inv_four_add_one`, and
     `ProbabilityTheory.BetaArcsineInterop.beta_variance_eq_inv_four_add_one_iff`:
     exact mean/variance identities and proof that
     `Var[id; betaMeasure α β] ≤ 1 / (4 * (α + β + 1))` with equality iff `α = β`.
   - `ProbabilityTheory.BetaArcsineInterop.arcsine_rawMoment_pochhammer_ratio` and
     `ProbabilityTheory.BetaArcsineInterop.arcsine_rawMoment_centralBinom`: exact raw moments of
     `TauCeti.Probability.arcsineMeasure`, equal to `(2 * n).choose n / 4 ^ n`.

2. **Marchal–Arbel / Elder optimal sub-Gaussian proxy and large-parameter concentration**:
   - `ProbabilityTheory.BetaArcsineInterop.beta_elder_marchalArbel_subGaussian_bridge`: bundles the
     centered sub-Gaussian MGF property with variance proxy `betaSubgaussianProxy α β`, the explicit
     value `1 / (4 * (α + β + 1))`, the variance dominance bound, and the two-sided Chernoff tail
     `2 * Real.exp (-2 * (α + β + 1) * t ^ 2)`.
   - `ProbabilityTheory.BetaArcsineInterop.hasSubgaussianMGF_arcsineMeasure`,
     `ProbabilityTheory.BetaArcsineInterop.not_hasSubgaussianMGF_arcsineMeasure_of_lt`, and
     `ProbabilityTheory.BetaArcsineInterop.arcsineMeasure_abs_sub_half_tail_le`: sharp `1 / 8`
     sub-Gaussian variance proxy and Chernoff tail bound for `TauCeti.Probability.arcsineMeasure`.
   - `ProbabilityTheory.BetaArcsineInterop.betaMeasure_scaled_tail_le`,
     `ProbabilityTheory.BetaArcsineInterop.tendsto_betaMeasure_scaled_tail_zero`, and
     `ProbabilityTheory.BetaArcsineInterop.beta_concentration_atTop_atBot_bridge`: quantitative
     sub-Gaussian decay as concentration `c → ∞` and weak concentration limits at `atTop` and
     `atBot`.

3. **Integer-parameter incomplete Beta binomial sums and uniform order statistics**:
   - `ProbabilityTheory.BetaArcsineInterop.beta_orderStatistic_cdf_binomialSum`,
     `ProbabilityTheory.BetaArcsineInterop.beta_orderStatistic_cdf_eq_binomial_tail`, and
     `ProbabilityTheory.BetaArcsineInterop.regularizedIncompleteBeta_nat_eq_binomial_sum`: exact
     identity between integer-parameter Beta CDFs / `regularizedIncompleteBeta` and binomial upper
     tail sums.
   - `ProbabilityTheory.BetaArcsineInterop.uniform_orderStatistic_cdf_eq_beta_cdf`,
     `ProbabilityTheory.BetaArcsineInterop.uniform_orderStatistic_mean_eq`,
     `ProbabilityTheory.BetaArcsineInterop.uniform_orderStatistic_variance_eq`, and
     `ProbabilityTheory.BetaArcsineInterop.uniform_orderStatistic_hasSubgaussianMGF`: exact CDF,
     mean `(k + 1) / (n + 2)`, variance `(k + 1) * (n - k) / ((n + 2) ^ 2 * (n + 3))`, and
     Marchal–Arbel sub-Gaussian variance proxy `1 / (4 * (n + 2))` for the `k`-th order statistic
     of `n` i.i.d. `Uniform(0, 1)` variables.

4. **Pólya-urn and Beta–Binomial empirical frequency convergence to `Beta(a, b)`**:
   - `ProbabilityTheory.BetaArcsineInterop.betaBinomial_polyaUrn_limit_bridge`: weak convergence in
     `ProbabilityMeasure ℝ` of the scaled Beta–Binomial law
     `(betaBinomialMeasure n a b).map (· / n)` to `betaMeasure a b` as `n → ∞`, proved via the
     Pólya-urn representation and dominated convergence.
   - `ProbabilityTheory.BetaArcsineInterop.tendsto_cdf_scaled_betaBinomialMeasure`,
     `ProbabilityTheory.BetaArcsineInterop.tendsto_scaled_betaBinomialMeasure_half_half_to_arcsine`,
     `ProbabilityTheory.BetaArcsineInterop.tendsto_scaled_betaBinomialMeasure_one_one_to_uniform`:
     pointwise CDF convergence to `regularizedIncompleteBeta a b x` and specializations to the
     arcsine and uniform laws.
   - `ProbabilityTheory.BetaArcsineInterop.scaled_betaBinomial_mean_eq`,
     `ProbabilityTheory.BetaArcsineInterop.scaled_betaBinomial_variance_eq`,
     `ProbabilityTheory.BetaArcsineInterop.tendsto_scaled_betaBinomial_variance_to_beta`,
     `ProbabilityTheory.BetaArcsineInterop.polyaUrn_pair_correlation_bridge`, and concrete numerical
     non-vacuity/sharpness witnesses.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat unitInterval

namespace ProbabilityTheory.BetaArcsineInterop

/-! ### Section 1: Pochhammer Raw Moments, Variance Bound, and Arcsine Central Binomial Moments -/

section RawMoments

/-- Evaluation of the ascending Pochhammer polynomial `(X)_n` at `a : ℝ` as the rising finite
product `∏ i ∈ Finset.range n, (a + i)`. -/
theorem ascPochhammer_eval_eq_prod (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ i ∈ Finset.range n, (a + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Finset.prod_range_succ]

/-- For `a > 0` and every `n : ℕ`, `(ascPochhammer ℝ n).eval a` is strictly positive. -/
theorem ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  rw [ascPochhammer_eval_eq_prod]
  exact Finset.prod_pos fun i _ ↦ by positivity

/-- Closed-form Pochhammer ratio for the `n`-th raw moment of `betaMeasure α β` (`α, β > 0`):
`∫ x, x ^ n ∂betaMeasure α β = (ascPochhammer ℝ n).eval α / (ascPochhammer ℝ n).eval (α + β)`. -/
theorem beta_rawMoment_pochhammer_ratio {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, x ^ n ∂betaMeasure α β =
      (ascPochhammer ℝ n).eval α / (ascPochhammer ℝ n).eval (α + β) := by
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ n, Finset.prod_div_distrib,
    ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod]

/-- Successor recurrence for raw moments of `betaMeasure α β` (`α, β > 0`). -/
theorem beta_rawMoment_succ_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, x ^ (n + 1) ∂betaMeasure α β =
      (α + n) / (α + β + n) * ∫ x, x ^ n ∂betaMeasure α β := by
  rw [beta_rawMoment_pochhammer_ratio hα hβ (n + 1), beta_rawMoment_pochhammer_ratio hα hβ n,
    ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  have h1 : (ascPochhammer ℝ n).eval (α + β) ≠ 0 :=
    (ascPochhammer_eval_pos (add_pos hα hβ) n).ne'
  have h2 : α + β + n ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Closed-form Pochhammer ratio for the complementary raw moment
`∫ x, (1 - x) ^ n ∂betaMeasure α β` for `α, β > 0`. -/
theorem beta_one_sub_rawMoment_pochhammer_ratio {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, (1 - x) ^ n ∂betaMeasure α β =
      (ascPochhammer ℝ n).eval β / (ascPochhammer ℝ n).eval (α + β) := by
  have hmap : ∫ x, (1 - x) ^ n ∂betaMeasure α β = ∫ y, y ^ n ∂betaMeasure β α := by
    rw [← TauCeti.Probability.betaMeasure_map_one_sub α β,
      integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, beta_rawMoment_pochhammer_ratio hβ hα n, add_comm β α]

/-- Closed-form mixed polynomial moment `∫ x, x ^ m * (1 - x) ^ n ∂betaMeasure α β` (`α, β > 0`)
as a ratio of ascending Pochhammer evaluations. -/
theorem beta_mixed_rawMoment_pochhammer_ratio {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ) :
    ∫ x, x ^ m * (1 - x) ^ n ∂betaMeasure α β =
      (ascPochhammer ℝ m).eval α * (ascPochhammer ℝ n).eval β /
        (ascPochhammer ℝ (m + n)).eval (α + β) := by
  have hm : (0 : ℝ) < α + m := by positivity
  have hn : (0 : ℝ) < β + n := by positivity
  have hmix : ∫ x, x ^ m * (1 - x) ^ n ∂betaMeasure α β =
      beta (α + m) (β + n) / beta α β := by
    simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ hm hn
  have hα_ne : ∀ k : ℕ, α ≠ -(k : ℝ) := fun k h ↦ by
    linarith [hα, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hβ_ne : ∀ k : ℕ, β ≠ -(k : ℝ) := fun k h ↦ by
    linarith [hβ, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hαβ_ne : ∀ k : ℕ, α + β ≠ -(k : ℝ) := fun k h ↦ by
    linarith [add_pos hα hβ, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hGα : Real.Gamma (α + m) = (ascPochhammer ℝ m).eval α * Real.Gamma α := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq α hα_ne,
      div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hα).ne']
  have hGβ : Real.Gamma (β + n) = (ascPochhammer ℝ n).eval β * Real.Gamma β := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq β hβ_ne,
      div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hβ).ne']
  have hGαβ : Real.Gamma (α + β + ↑(m + n)) =
      (ascPochhammer ℝ (m + n)).eval (α + β) * Real.Gamma (α + β) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (α + β) hαβ_ne,
      div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne']
  rw [hmix, beta, beta,
    show α + (m : ℝ) + (β + (n : ℝ)) = α + β + ↑(m + n) by push_cast; ring,
    hGα, hGβ, hGαβ]
  have hga : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hgb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hgab : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hp : (ascPochhammer ℝ (m + n)).eval (α + β) ≠ 0 :=
    (ascPochhammer_eval_pos (add_pos hα hβ) (m + n)).ne'
  field_simp [hga, hgb, hgab, hp]

/-- Second raw moment of `betaMeasure α β` (`α, β > 0`). -/
theorem beta_second_moment_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ^ 2 ∂betaMeasure α β = α * (α + 1) / ((α + β) * (α + β + 1)) := by
  rw [beta_rawMoment_pochhammer_ratio hα hβ 2, ascPochhammer_eval_eq_prod,
    ascPochhammer_eval_eq_prod, Finset.prod_range_succ, Finset.prod_range_one,
    Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

/-- Summary of the mean, second raw moment, and variance of `betaMeasure α β` (`α, β > 0`). -/
theorem beta_mean_variance_summary {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂betaMeasure α β = α / (α + β) ∧
      ∫ x, x ^ 2 ∂betaMeasure α β = α * (α + 1) / ((α + β) * (α + β + 1)) ∧
      variance id (betaMeasure α β) = α * β / ((α + β) ^ 2 * (α + β + 1)) :=
  ⟨TauCeti.Probability.integral_id_betaMeasure hα hβ, beta_second_moment_eq hα hβ,
    TauCeti.Probability.variance_id_betaMeasure hα hβ⟩

/-- Universal variance upper bound `Var[id; betaMeasure α β] ≤ 1 / (4 * (α + β + 1))`
for all `α, β > 0`. -/
theorem beta_variance_le_inv_four_add_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) ≤ 1 / (4 * (α + β + 1)) := by
  rw [TauCeti.Probability.variance_id_betaMeasure hα hβ]
  have hden1 : 0 < (α + β) ^ 2 * (α + β + 1) := by positivity
  have hden2 : 0 < 4 * (α + β + 1) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [sq_nonneg (α - β), add_pos hα hβ]

/-- Characterization of equality in `beta_variance_le_inv_four_add_one`: equality holds if and only
if the distribution is symmetric (`α = β`). -/
theorem beta_variance_eq_inv_four_add_one_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) = 1 / (4 * (α + β + 1)) ↔ α = β := by
  rw [TauCeti.Probability.variance_id_betaMeasure hα hβ]
  have hden1 : (α + β) ^ 2 * (α + β + 1) ≠ 0 := by positivity
  have hden2 : 4 * (α + β + 1) ≠ 0 := by positivity
  have hadd1 : 0 < α + β + 1 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  constructor
  · intro heq
    have hsq : (α - β) ^ 2 * (α + β + 1) = 0 := by linarith
    have hzero : (α - β) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_right hadd1.ne'
    linarith [sq_eq_zero_iff.mp hzero]
  · rintro rfl
    ring

/-- Raw moments of `TauCeti.Probability.arcsineMeasure` expressed as `(1 / 2)_n / n!`. -/
theorem arcsine_rawMoment_pochhammer_ratio (n : ℕ) :
    ∫ x, x ^ n ∂TauCeti.Probability.arcsineMeasure =
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ) := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    beta_rawMoment_pochhammer_ratio (by norm_num) (by norm_num) n,
    show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ascPochhammer_eval_one]

/-- Closed-form central binomial formula `((2 * n).choose n : ℝ) / 4 ^ n` for the `n`-th raw
moment of `TauCeti.Probability.arcsineMeasure`. -/
theorem arcsine_rawMoment_centralBinom (n : ℕ) :
    ∫ x, x ^ n ∂TauCeti.Probability.arcsineMeasure = ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n := by
  rw [arcsine_rawMoment_pochhammer_ratio, ← Real.centralBinomHalf_eq_ascPochhammer_div_factorial,
    Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]

end RawMoments

/-! ### Section 2: Marchal–Arbel / Elder Sub-Gaussian Bridge and Beta Concentration -/

section SubGaussianBridge

/-- **Beta–Marchal–Arbel / Elder Sub-Gaussian Bridge**: for all `α, β > 0`, the centered variable
`x ↦ x - α / (α + β)` under `betaMeasure α β` is sub-Gaussian with variance proxy
`betaSubgaussianProxy α β = 1 / (4 * (α + β + 1))`, dominating the variance and yielding the
two-sided Chernoff tail bound `2 * Real.exp (-2 * (α + β + 1) * t ^ 2)`. -/
theorem beta_elder_marchalArbel_subGaussian_bridge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasSubgaussianMGF (fun x ↦ x - α / (α + β)) (betaSubgaussianProxy α β) (betaMeasure α β) ∧
      (betaSubgaussianProxy α β : ℝ) = 1 / (4 * (α + β + 1)) ∧
      variance id (betaMeasure α β) ≤ (betaSubgaussianProxy α β : ℝ) ∧
      ∀ t ≥ 0, (betaMeasure α β).real {x | t ≤ |x - α / (α + β)|} ≤
        2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by
  have hproxy : (betaSubgaussianProxy α β : ℝ) = 1 / (4 * (α + β + 1)) := by
    rw [coe_betaSubgaussianProxy (by linarith), one_div]
  refine ⟨hasSubgaussianMGF_betaMeasure hα hβ, hproxy, ?_,
    fun t ht ↦ measureReal_abs_sub_mean_ge_le_of_betaMeasure hα hβ ht⟩
  rw [hproxy]
  exact beta_variance_le_inv_four_add_one hα hβ

/-- Optimal sub-Gaussian MGF bound for `TauCeti.Probability.arcsineMeasure` around `1 / 2` with
variance proxy `1 / 8`. -/
theorem hasSubgaussianMGF_arcsineMeasure :
    HasSubgaussianMGF (fun x ↦ x - 1 / 2) ⟨1 / 8, by norm_num⟩
      TauCeti.Probability.arcsineMeasure := by
  have h := hasSubgaussianMGF_betaMeasure_symm (show (0 : ℝ) < 1 / 2 by norm_num)
  have hproxy : betaSubgaussianProxy (1 / 2) (1 / 2) = ⟨1 / 8, by norm_num⟩ := by
    ext
    rw [coe_betaSubgaussianProxy (by norm_num)]
    norm_num
    rfl
  rwa [TauCeti.Probability.arcsineMeasure_eq_betaMeasure, ← hproxy]

/-- Optimality of the `1 / 8` sub-Gaussian variance proxy for `TauCeti.Probability.arcsineMeasure`:
no strictly smaller `c < 1 / 8` is a valid sub-Gaussian variance proxy around `1 / 2`. -/
theorem not_hasSubgaussianMGF_arcsineMeasure_of_lt {c : ℝ≥0} (hc : (c : ℝ) < 1 / 8) :
    ¬ HasSubgaussianMGF (fun x ↦ x - 1 / 2) c TauCeti.Probability.arcsineMeasure := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  refine not_hasSubgaussianMGF_betaMeasure_symm_of_lt (show (0 : ℝ) < 1 / 2 by norm_num) ?_
  rw [← NNReal.coe_lt_coe, coe_betaSubgaussianProxy (by norm_num)]
  linarith

/-- Two-sided Chernoff concentration bound for `TauCeti.Probability.arcsineMeasure` around `1 / 2`:
`arcsineMeasure.real {x | t ≤ |x - 1 / 2|} ≤ 2 * Real.exp (-4 * t ^ 2)` for all `t ≥ 0`. -/
theorem arcsineMeasure_abs_sub_half_tail_le {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.Probability.arcsineMeasure.real {x | t ≤ |x - 1 / 2|} ≤
      2 * Real.exp (-4 * t ^ 2) := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  have h := measureReal_abs_sub_half_ge_le_of_betaMeasure_symm
    (show (0 : ℝ) < 1 / 2 by norm_num) ht
  refine h.trans_eq ?_
  congr 2
  ring

/-- Scaled-parameter Marchal–Arbel tail bound for `betaMeasure (c * p) (c * (1 - p))` (`c > 0`,
`p ∈ (0, 1)`): `(betaMeasure (c * p) (c * (1 - p))).real {x | t ≤ |x - p|} ≤
2 * Real.exp (-2 * (c + 1) * t ^ 2)`. -/
theorem betaMeasure_scaled_tail_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure (c * p) (c * (1 - p))).real {x | t ≤ |x - p|} ≤
      2 * Real.exp (-2 * (c + 1) * t ^ 2) := by
  have hcp : 0 < c * p := mul_pos hc hp.1
  have hcq : 0 < c * (1 - p) := mul_pos hc (sub_pos.mpr hp.2)
  have h := measureReal_abs_sub_mean_ge_le_of_betaMeasure hcp hcq ht
  have hmean : c * p / (c * p + c * (1 - p)) = p := by
    rw [show c * p + c * (1 - p) = c by ring, mul_div_cancel_left₀ _ hc.ne']
  have hsum : c * p + c * (1 - p) + 1 = c + 1 := by ring
  rwa [hmean, hsum] at h

/-- For fixed `p ∈ (0, 1)` and `t > 0`, the sub-Gaussian deviation probability of
`betaMeasure (c * p) (c * (1 - p))` at threshold `t` decays exponentially to `0` as `c → ∞`. -/
theorem tendsto_betaMeasure_scaled_tail_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun c : ℝ ↦ (betaMeasure (c * p) (c * (1 - p))).real {x | t ≤ |x - p|})
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun c : ℝ ↦ -2 * (c + 1) * t ^ 2) atTop atBot := by
    have ht2 : 0 < 2 * t ^ 2 := by positivity
    have h1 : Tendsto (fun c : ℝ ↦ (c + 1) * (2 * t ^ 2)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const ht2
    refine (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun c ↦ ?_
    dsimp only [Function.comp_def]
    ring
  have hbound : Tendsto (fun c : ℝ ↦ 2 * Real.exp (-2 * (c + 1) * t ^ 2)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun c : ℝ ↦ 2 * Real.exp (-2 * (c + 1) * t ^ 2)) atTop (𝓝 (2 * 0)) :=
      (Real.tendsto_exp_atBot.comp hlin).const_mul 2
    simpa only [mul_zero] using hexp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact betaMeasure_scaled_tail_le hp hc ht.le

/-- Combined concentration bridge for `betaMeasure (c * p) (c * (1 - p))` (`p ∈ (0, 1)`):
weak convergence to `Measure.dirac p` as `c → ∞`, weak convergence to
`bernoulliMeasure 1 0 ⟨p, hp.1.le, hp.2.le⟩` as `c → 0⁺`, and quantitative exponential tail
decay for every `t > 0`. -/
theorem beta_concentration_atTop_atBot_bridge {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun c : Ioi (0 : ℝ) ↦
      (⟨betaMeasure ((c : ℝ) * p) ((c : ℝ) * (1 - p)),
        isProbabilityMeasureBeta (mul_pos c.2 hp.1) (mul_pos c.2 (sub_pos.mpr hp.2))⟩ :
          ProbabilityMeasure ℝ)) atTop
      (𝓝 (⟨Measure.dirac p, inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
    Tendsto (β := ProbabilityMeasure ℝ) (fun c : Ioi (0 : ℝ) ↦
      (⟨betaMeasure ((c : ℝ) * p) ((c : ℝ) * (1 - p)),
        isProbabilityMeasureBeta (mul_pos c.2 hp.1) (mul_pos c.2 (sub_pos.mpr hp.2))⟩ :
          ProbabilityMeasure ℝ)) atBot
      (𝓝 (⟨bernoulliMeasure (1 : ℝ) 0 ⟨p, hp.1.le, hp.2.le⟩, inferInstance⟩ :
        ProbabilityMeasure ℝ)) ∧
    ∀ t > 0, Tendsto (fun c : ℝ ↦ (betaMeasure (c * p) (c * (1 - p))).real {x | t ≤ |x - p|})
      atTop (𝓝 0) :=
  ⟨TauCeti.Probability.tendsto_betaMeasure_concentration_atTop hp,
    TauCeti.Probability.tendsto_betaMeasure_concentration_atBot hp,
    fun _ ht ↦ tendsto_betaMeasure_scaled_tail_zero hp ht⟩

end SubGaussianBridge

/-! ### Section 3: Incomplete-Beta Binomial Tail Identities and Uniform Order Statistics -/

section OrderStatistics

/-- Exact bridge between the integer-parameter Beta CDF `cdf (betaMeasure (k + 1) (n - k)) t`
and the binomial upper tail sum `∑ j ∈ Finset.Icc (k + 1) n, n.choose j * t ^ j * (1 - t) ^ (n - j)`
for `k : Fin n` and `t ∈ [0, 1]`. -/
theorem beta_orderStatistic_cdf_binomialSum {n : ℕ} (k : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cdf (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) t =
      ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n, (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    rw [sub_pos]
    exact_mod_cast k.isLt
  let p : unitInterval := ⟨t, ht.1, ht.2⟩
  have hsum := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
    (m := (k : ℕ) + 1) (n := n) p
  rw [TauCeti.Probability.cdf_betaMeasure_eq ha hb]
  calc
    TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) t =
        TauCeti.regularizedIncompleteBeta (((k : ℕ) + 1 : ℕ) : ℝ)
          ((n : ℝ) - (((k : ℕ) + 1 : ℕ) : ℝ) + 1) (p : ℝ) := by
      congr 1
      · push_cast; ring
      · push_cast; ring
    _ = ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n, (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
      simpa [p] using hsum.symm

/-- Measure-level binomial tail identity: for `k : Fin n` and `p : unitInterval`, the Beta CDF
`cdf (betaMeasure (k + 1) (n - k)) p` equals `(binomial n p).real {j | k + 1 ≤ j}`. -/
theorem beta_orderStatistic_cdf_eq_binomial_tail {n : ℕ} (k : Fin n) (p : unitInterval) :
    cdf (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) (p : ℝ) =
      (binomial n p).real {j | (k : ℕ) + 1 ≤ j} := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    rw [sub_pos]
    exact_mod_cast k.isLt
  rw [TauCeti.Probability.cdf_betaMeasure_eq ha hb,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p]
  congr 1 <;> push_cast <;> ring

/-- General positive-integer incomplete Beta binomial sum formula: for `1 ≤ a`, `1 ≤ b`, and
`t ∈ [0, 1]`, `regularizedIncompleteBeta a b t` equals the binomial upper tail sum for
`n = a + b - 1` trials and cutoff `a`. -/
theorem regularizedIncompleteBeta_nat_eq_binomial_sum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.regularizedIncompleteBeta (a : ℝ) (b : ℝ) t =
      ∑ j ∈ Finset.Icc a (a + b - 1),
        ((a + b - 1).choose j : ℝ) * t ^ j * (1 - t) ^ (a + b - 1 - j) := by
  let p : unitInterval := ⟨t, ht.1, ht.2⟩
  have hsum := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
    (m := a) (n := a + b - 1) p
  have hab : a ≤ a + b - 1 := by omega
  have hsub : ((a + b - 1 : ℕ) : ℝ) - (a : ℝ) + 1 = (b : ℝ) := by
    have h1 : ((a + b - 1 : ℕ) : ℝ) + 1 = (a : ℝ) + (b : ℝ) := by
      exact_mod_cast (by omega : a + b - 1 + 1 = a + b)
    linarith
  rw [hsub] at hsum
  simpa [p] using hsum.symm

/-- The CDF of the `k`-th order statistic of `n` i.i.d. `uniformMeasure 0 1` random variables equals
the `betaMeasure (k + 1) (n - k)` CDF everywhere on `ℝ`. -/
theorem uniform_orderStatistic_cdf_eq_beta_cdf {n : ℕ} (k : Fin n) (t : ℝ) :
    cdf ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (TauCeti.orderStatistic k)) t =
      cdf (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) t := by
  rw [TauCeti.Probability.map_orderStatistic_pi_uniformMeasure k]

private lemma uniform_orderStatistic_beta_params {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : Fin n) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω))
        (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) P ∧
      (0 : ℝ) < (k : ℝ) + 1 ∧ (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    rw [sub_pos]
    exact_mod_cast k.isLt
  exact ⟨TauCeti.Probability.hasLaw_orderStatistic_iid_uniformMeasure hindep hlaw k, ha, hb⟩

/-- Mean of the `k`-th order statistic of an i.i.d. `Uniform(0, 1)` sample of size `n`:
`∫ ω, orderStatistic k (fun i ↦ X i ω) ∂P = (k + 1) / (n + 1)`. -/
theorem uniform_orderStatistic_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : Fin n) :
    ∫ ω, TauCeti.orderStatistic k (fun i ↦ X i ω) ∂P = ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
  obtain ⟨hord, ha, hb⟩ := uniform_orderStatistic_beta_params hindep hlaw k
  rw [hord.integral_eq, TauCeti.Probability.integral_id_betaMeasure ha hb]
  congr 1
  ring

/-- Variance of the `k`-th order statistic of an i.i.d. `Uniform(0, 1)` sample of size `n`:
`Var[orderStatistic k (fun i ↦ X i); P] = (k + 1) * (n - k) / ((n + 1) ^ 2 * (n + 2))`. -/
theorem uniform_orderStatistic_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : Fin n) :
    variance (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) P =
      ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
  obtain ⟨hord, ha, hb⟩ := uniform_orderStatistic_beta_params hindep hlaw k
  rw [hord.variance_eq, TauCeti.Probability.variance_id_betaMeasure ha hb]
  congr 1; ring

/-- **Marchal–Arbel sub-Gaussian concentration for Uniform order statistics**: the centered `k`-th
order statistic of `n` i.i.d. `Uniform(0, 1)` variables is sub-Gaussian around `(k + 1) / (n + 1)`
with variance proxy `betaSubgaussianProxy (k + 1) (n - k) = 1 / (4 * (n + 2))`. -/
theorem uniform_orderStatistic_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : Fin n) :
    HasSubgaussianMGF
        (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω) - ((k : ℝ) + 1) / ((n : ℝ) + 1))
        (betaSubgaussianProxy ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ))) P ∧
      (betaSubgaussianProxy ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) : ℝ) = 1 / (4 * ((n : ℝ) + 2)) := by
  obtain ⟨hord, ha, hb⟩ := uniform_orderStatistic_beta_params hindep hlaw k
  have hsub := hord.subgaussianMGF_betaMeasure ha hb
  have hmean : ((k : ℝ) + 1) / (((k : ℝ) + 1) + ((n : ℝ) - (k : ℝ))) =
      ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
    congr 1; ring
  rw [hmean] at hsub
  refine ⟨hsub, ?_⟩
  rw [coe_betaSubgaussianProxy (by linarith)]
  rw [one_div]
  congr 2
  ring

end OrderStatistics

/-! ### Section 4: Pólya Urn and Beta–Binomial Empirical Frequency Convergence to `Beta(a, b)` -/

section PolyaBetaBinomialLimit

/-- Pushforward of `betaBinomialMeasure n a b` (`a, b > 0`) under empirical frequency scaling
`k ↦ (k : ℝ) / n` is a probability measure. -/
theorem map_div_natCast_betaBinomialMeasure_isProbabilityMeasure (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure
      ((TauCeti.Probability.betaBinomialMeasure n a b).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.betaBinomialMeasure n a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure ha hb n
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete (α := ℕ)).aemeasurable).mpr
    inferInstance

private lemma measurable_trueCount_prefix (n : ℕ) :
    Measurable (fun x : ℕ → Bool ↦ trueCount (fun i : Fin n ↦ x i.val)) := by
  have hproj : Measurable (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val) :=
    Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val
  exact (Measurable.of_discrete (f := (trueCount : (Fin n → Bool) → ℕ))).comp hproj

private lemma map_scaledFreq_betaBinomialMeasure_eq_polyaUrn (n : ℕ) (a b : ℝ) :
    (TauCeti.Probability.betaBinomialMeasure n a b).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) =
      (polyaUrnMeasure a b).map
        (fun x : ℕ → Bool ↦ (trueCount (fun i : Fin n ↦ x i.val) : ℝ) / (n : ℝ)) := by
  have hf : Measurable (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) := Measurable.of_discrete
  rw [← map_trueCount_polyaUrnMeasure n a b, Measure.map_map hf (measurable_trueCount_prefix n)]
  rfl

private lemma empFreq_succ_eq_sum_boolIndicator (n : ℕ) (x : ℕ → Bool) :
    (trueCount (fun i : Fin (n + 1) ↦ x i.val) : ℝ) / ((n + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), boolIndicator i x := by
  rw [div_eq_inv_mul]
  congr 1
  rw [trueCount_def]
  have hsum : ∑ i ∈ Finset.range (n + 1), boolIndicator i x =
      ∑ i : Fin (n + 1), if x i.val = true then (1 : ℝ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if x j = true then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [boolIndicator_apply]
  rw [hsum, Finset.sum_ite]
  simp

/-- **Beta–Binomial / Pólya-Urn Weak Limit Theorem**: for `a, b > 0`, the scaled Beta–Binomial
laws `(betaBinomialMeasure n a b).map (fun k ↦ (k : ℝ) / n)` converge weakly in
`ProbabilityMeasure ℝ` as `n → ∞` to `betaMeasure a b`. -/
theorem betaBinomial_polyaUrn_limit_bridge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        (⟨(TauCeti.Probability.betaBinomialMeasure n a b).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)),
          map_div_natCast_betaBinomialMeasure_isProbabilityMeasure n ha hb⟩ :
            ProbabilityMeasure ℝ))
      atTop
      (𝓝 (⟨betaMeasure a b, isProbabilityMeasureBeta ha hb⟩ : ProbabilityMeasure ℝ)) := by
  let _ : IsProbabilityMeasure (polyaUrnMeasure a b) := isProbabilityMeasure_polyaUrnMeasure ha hb
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  obtain ⟨L, hL_meas, hL_law, hL_ae⟩ := exists_hasLaw_betaMeasure_tendsto_polyaUrnMeasure ha hb
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto (Ω := ℝ)).2 fun f ↦ ?_
  change Tendsto
    (fun n : ℕ ↦
      ∫ x, f x ∂((TauCeti.Probability.betaBinomialMeasure n a b).map
        (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))))
    atTop (𝓝 (∫ x, f x ∂betaMeasure a b))
  have hint_lhs (n : ℕ) :
      ∫ x, f x ∂((TauCeti.Probability.betaBinomialMeasure n a b).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) =
        ∫ x, f ((trueCount (fun i : Fin n ↦ x i.val) : ℝ) / (n : ℝ)) ∂polyaUrnMeasure a b := by
    rw [map_scaledFreq_betaBinomialMeasure_eq_polyaUrn n a b]
    have hmeas : Measurable
        (fun x : ℕ → Bool ↦ (trueCount (fun i : Fin n ↦ x i.val) : ℝ) / (n : ℝ)) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) / (n : ℝ))).comp
        (measurable_trueCount_prefix n)
    rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
  have hint_rhs : ∫ x, f x ∂betaMeasure a b = ∫ x, f (L x) ∂polyaUrnMeasure a b := by
    rw [← hL_law.map_eq, integral_map hL_meas.aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hint_lhs]
  rw [hint_rhs]
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  have hF_eq (n : ℕ) (x : ℕ → Bool) :
      f ((trueCount (fun i : Fin (n + 1) ↦ x i.val) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        f (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), boolIndicator i x) := by
    rw [empFreq_succ_eq_sum_boolIndicator n x]
  simp_rw [hF_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ (integrable_const _) ?_ ?_
  · intro n
    have hsum_meas : Measurable
        (fun x : ℕ → Bool ↦
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), boolIndicator i x) :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_boolIndicator i).const_mul _
    exact (f.continuous.measurable.comp hsum_meas).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun x ↦ f.norm_coe_le_norm _
  · filter_upwards [hL_ae] with x hx
    exact (f.continuous.tendsto (L x)).comp hx

/-- Pointwise CDF convergence of the scaled Beta–Binomial distribution
`(betaBinomialMeasure n a b).map (fun k ↦ (k : ℝ) / n)` to `TauCeti.regularizedIncompleteBeta a b x`
for every `x : ℝ`. -/
theorem tendsto_cdf_scaled_betaBinomialMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        cdf ((TauCeti.Probability.betaBinomialMeasure n a b).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) x)
      atTop (𝓝 (TauCeti.regularizedIncompleteBeta a b x)) := by
  have hweak := betaBinomial_polyaUrn_limit_bridge ha hb
  have hc : ContinuousAt
      (cdf ((⟨betaMeasure a b, isProbabilityMeasureBeta ha hb⟩ : ProbabilityMeasure ℝ) :
        Measure ℝ)) x :=
    (TauCeti.Probability.continuous_cdf_betaMeasure ha hb).continuousAt
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hc
  simpa only [ProbabilityMeasure.coe_mk, TauCeti.Probability.cdf_betaMeasure_eq ha hb] using hcdf

/-- Weak convergence of normalized symmetric `BetaBinomial(n, 1/2, 1/2)` counts to
`TauCeti.Probability.arcsineMeasure`. -/
theorem tendsto_scaled_betaBinomialMeasure_half_half_to_arcsine :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        (⟨(TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2)).map
            (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)),
          map_div_natCast_betaBinomialMeasure_isProbabilityMeasure n
            (by norm_num) (by norm_num)⟩ : ProbabilityMeasure ℝ))
      atTop
      (𝓝 (⟨TauCeti.Probability.arcsineMeasure,
        TauCeti.Probability.isProbabilityMeasure_arcsineMeasure⟩ : ProbabilityMeasure ℝ)) := by
  have hweak := betaBinomial_polyaUrn_limit_bridge (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num)
  have heq : (⟨betaMeasure (1 / 2) (1 / 2),
      isProbabilityMeasureBeta (by norm_num) (by norm_num)⟩ : ProbabilityMeasure ℝ) =
      ⟨TauCeti.Probability.arcsineMeasure,
        TauCeti.Probability.isProbabilityMeasure_arcsineMeasure⟩ :=
    Subtype.ext TauCeti.Probability.arcsineMeasure_eq_betaMeasure.symm
  rwa [heq] at hweak

/-- Weak convergence of normalized Laplace `BetaBinomial(n, 1, 1)` counts to
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem tendsto_scaled_betaBinomialMeasure_one_one_to_uniform :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        (⟨(TauCeti.Probability.betaBinomialMeasure n 1 1).map
            (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)),
          map_div_natCast_betaBinomialMeasure_isProbabilityMeasure n
            zero_lt_one zero_lt_one⟩ : ProbabilityMeasure ℝ))
      atTop
      (𝓝 (⟨TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩ :
          ProbabilityMeasure ℝ)) := by
  have hweak := betaBinomial_polyaUrn_limit_bridge (a := 1) (b := 1) zero_lt_one zero_lt_one
  have heq : (⟨betaMeasure 1 1, isProbabilityMeasureBeta zero_lt_one zero_lt_one⟩ :
      ProbabilityMeasure ℝ) =
      ⟨TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩ :=
    Subtype.ext TauCeti.Probability.betaMeasure_one_one
  rwa [heq] at hweak

/-- Mean of the normalized Beta–Binomial empirical frequency `K_n / n` (`n ≥ 1`, `a, b > 0`):
`∫ x, x ∂((betaBinomialMeasure n a b).map (fun k ↦ (k : ℝ) / n)) = a / (a + b)`. -/
theorem scaled_betaBinomial_mean_eq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ∂((TauCeti.Probability.betaBinomialMeasure n a b).map
        (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) = a / (a + b) := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmap_cast :
      (TauCeti.Probability.betaBinomialMeasure n a b).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) =
        ((TauCeti.Probability.betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)).map
          (fun y : ℝ ↦ y / (n : ℝ)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap_cast, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, TauCeti.Probability.integral_id_map_cast_betaBinomialMeasure ha hb n]
  field_simp [hn_pos]

/-- Variance of the normalized Beta–Binomial empirical frequency `K_n / n` (`n ≥ 1`, `a, b > 0`):
`Var[id; (betaBinomialMeasure n a b).map (fun k ↦ (k : ℝ) / n)] =
((a / (a + b)) * (1 - a / (a + b)) * (a + b + n)) / (n * (a + b + 1))`. -/
theorem scaled_betaBinomial_variance_eq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    variance id ((TauCeti.Probability.betaBinomialMeasure n a b).map
        (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) =
      ((a / (a + b)) * (1 - a / (a + b)) * (a + b + n)) / ((n : ℝ) * (a + b + 1)) := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmap_cast :
      (TauCeti.Probability.betaBinomialMeasure n a b).map (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) =
        ((TauCeti.Probability.betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)).map
          (fun y : ℝ ↦ (n : ℝ)⁻¹ * y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext k
    simp [div_eq_inv_mul]
  rw [hmap_cast, variance_id_map (by fun_prop)]
  have hvar : variance (fun y : ℝ ↦ (n : ℝ)⁻¹ * y)
      ((TauCeti.Probability.betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) =
      ((n : ℝ)⁻¹) ^ 2 *
        variance id ((TauCeti.Probability.betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) :=
    variance_const_mul (n : ℝ)⁻¹ id
      ((TauCeti.Probability.betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ))
  change variance (fun y : ℝ ↦ (n : ℝ)⁻¹ * y)
      ((TauCeti.Probability.betaBinomialMeasure n a b).map (Nat.cast : ℕ → ℝ)) = _
  rw [hvar, TauCeti.Probability.variance_id_map_cast_betaBinomialMeasure ha hb n]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hab1 : a + b + 1 ≠ 0 := by positivity
  field_simp [hn_pos, hab, hab1]

/-- Convergence of the variance of normalized Beta–Binomial counts `K_n / n` to the limiting
Beta variance `a * b / ((a + b) ^ 2 * (a + b + 1)) = Var[id; betaMeasure a b]`. -/
theorem tendsto_scaled_betaBinomial_variance_to_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto
      (fun n : ℕ ↦
        variance id ((TauCeti.Probability.betaBinomialMeasure n a b).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))))
      atTop (𝓝 (variance id (betaMeasure a b))) := by
  rw [TauCeti.Probability.variance_id_betaMeasure ha hb]
  have hcongr : (fun n : ℕ ↦
        variance id ((TauCeti.Probability.betaBinomialMeasure n a b).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)))) =ᶠ[atTop]
      fun n : ℕ ↦ (a * b / ((a + b) ^ 2 * (a + b + 1))) * (1 + (a + b) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [scaled_betaBinomial_variance_eq hn ha hb]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hab1 : a + b + 1 ≠ 0 := by positivity
    field_simp [hn_ne, hab, hab1]
    ring
  refine Tendsto.congr' hcongr.symm ?_
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (a + b) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (a + b) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  simpa only [mul_one] using hdiv.const_mul (a * b / ((a + b) ^ 2 * (a + b + 1)))

/-- **Pólya-Urn Pair Correlation & Sub-Gaussian Bridge**: connects the `polyaUrnPairMeasure`
intra-class Pearson correlation `1 / (a + b + 1)` with the `polyaUrnMeasure` coordinate
indicator covariance `a * b / ((a + b)^2 * (a + b + 1))` and the optimal Marchal–Arbel proxy
`betaSubgaussianProxy a b = 1 / (4 * (a + b + 1))`. -/
theorem polyaUrn_pair_correlation_bridge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b] =
        cov[boolIndicator 0, boolIndicator 1; polyaUrnMeasure a b] ∧
      cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b] /
          (Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.1 : ℝ); polyaUrnPairMeasure a b]) *
            Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.2 : ℝ); polyaUrnPairMeasure a b])) =
        4 * (betaSubgaussianProxy a b : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [covariance_polyaUrnPairMeasure ha hb, covariance_boolIndicator_polyaUrnMeasure ha hb]
  · rw [correlation_polyaUrnPairMeasure ha hb, coe_betaSubgaussianProxy (by linarith)]
    have h1 : a + b + 1 ≠ 0 := by positivity
    field_simp [h1]

end PolyaBetaBinomialLimit

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete arcsine second raw moment, variance, and sharp sub-Gaussian variance proxy
witness (`Beta(1 / 2, 1 / 2)`): `E[X ^ 2] = 3 / 8`, `Var(X) = 1 / 8`, `1 / 8` is a valid
sub-Gaussian variance proxy, and no `c < 1 / 8` is valid. -/
theorem arcsine_moment_subGaussian_sharpness_witness :
    ∫ x, x ^ 2 ∂TauCeti.Probability.arcsineMeasure = 3 / 8 ∧
      variance id TauCeti.Probability.arcsineMeasure = 1 / 8 ∧
      HasSubgaussianMGF (fun x ↦ x - 1 / 2) ⟨1 / 8, by norm_num⟩
        TauCeti.Probability.arcsineMeasure ∧
      ∀ c : ℝ≥0, (c : ℝ) < 1 / 8 →
        ¬ HasSubgaussianMGF (fun x ↦ x - 1 / 2) c TauCeti.Probability.arcsineMeasure :=
  ⟨by rw [arcsine_rawMoment_centralBinom 2]; norm_num [Nat.choose],
    TauCeti.Probability.variance_id_arcsineMeasure,
    hasSubgaussianMGF_arcsineMeasure,
    fun _ hc ↦ not_hasSubgaussianMGF_arcsineMeasure_of_lt hc⟩

/-- Concrete order-statistic witness for `n = 3, k = 1` (sample median of 3 i.i.d. `Uniform(0, 1)`
variables, distributed as `Beta(2, 2)`): the CDF at `t = 1 / 2` equals `1 / 2` via the binomial
upper tail sum `3 * (1 / 2)^2 * (1 / 2) + 1 * (1 / 2)^3 = 1 / 2`. -/
theorem uniform_orderStatistic_median_three_witness :
    cdf (betaMeasure 2 2) (1 / 2) = 1 / 2 ∧
      cdf ((Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (TauCeti.orderStatistic (1 : Fin 3))) (1 / 2) = 1 / 2 := by
  have h := beta_orderStatistic_cdf_binomialSum (n := 3) (1 : Fin 3) (t := 1 / 2)
    (by constructor <;> norm_num)
  have hcast1 : ((1 : Fin 3) : ℝ) + 1 = 2 := by norm_num
  have hcast2 : ((3 : ℕ) : ℝ) - ((1 : Fin 3) : ℝ) = 2 := by norm_num
  have hsum : (∑ j ∈ Finset.Icc 2 3,
      ((3 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (3 - j)) = 1 / 2 := by
    have hIcc : Finset.Icc 2 3 = {2, 3} := rfl
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [Nat.choose]
  have hcdf22 : cdf (betaMeasure 2 2) (1 / 2) = 1 / 2 := by
    rw [hcast1, hcast2] at h
    rw [h]
    simpa using hsum
  refine ⟨hcdf22, ?_⟩
  rw [uniform_orderStatistic_cdf_eq_beta_cdf (1 : Fin 3) (1 / 2), hcast1, hcast2]
  exact hcdf22

/-- Concrete Pólya-urn / Beta–Binomial empirical frequency witness at symmetric shapes `(1/2, 1/2)`:
mean `1 / 2`, variance `(n + 1) / (8 * n)` for `n ≥ 1`, weak convergence to `arcsineMeasure`, and
variance convergence to `1 / 8`. -/
theorem betaBinomial_half_half_arcsine_witness :
    (∀ n : ℕ, 1 ≤ n →
      ∫ x, x ∂((TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2)).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) = 1 / 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      variance id ((TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2)).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))) = ((n : ℝ) + 1) / (8 * (n : ℝ))) ∧
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        (⟨(TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2)).map
            (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)),
          map_div_natCast_betaBinomialMeasure_isProbabilityMeasure n
            (by norm_num) (by norm_num)⟩ : ProbabilityMeasure ℝ))
      atTop
      (𝓝 (⟨TauCeti.Probability.arcsineMeasure,
        TauCeti.Probability.isProbabilityMeasure_arcsineMeasure⟩ : ProbabilityMeasure ℝ)) ∧
    Tendsto
      (fun n : ℕ ↦
        variance id ((TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2)).map
          (fun k : ℕ ↦ (k : ℝ) / (n : ℝ))))
      atTop (𝓝 (1 / 8 : ℝ)) := by
  refine ⟨?_, ?_, tendsto_scaled_betaBinomialMeasure_half_half_to_arcsine, ?_⟩
  · intro n hn
    rw [scaled_betaBinomial_mean_eq hn (by norm_num) (by norm_num)]
    norm_num
  · intro n hn
    rw [scaled_betaBinomial_variance_eq hn (by norm_num) (by norm_num)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
    ring
  · have h := tendsto_scaled_betaBinomial_variance_to_beta (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num)
    rwa [← TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
      TauCeti.Probability.variance_id_arcsineMeasure] at h

end Witnesses

end ProbabilityTheory.BetaArcsineInterop
