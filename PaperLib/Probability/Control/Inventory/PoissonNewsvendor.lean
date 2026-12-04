/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.StochasticOrder
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Quantile.Discrete

/-!
# Discrete Poisson Newsvendor Problem

Theory of the classical single-period discrete newsvendor problem under Poisson demand, formalized
under standard Lean axioms.

## Main topics

1. **Expected sales under Poisson demand**:
   Bochner-integral formulation $\mathbb{E}[\min\{D, q\}]$ under a Poisson law of rate
   $\Lambda \ge 0$, integrability, boundary values at zero rate and zero stock, nonnegativity, rate
   and capacity upper bounds, forward-difference survival identity
   $\mathbb{E}[\min\{D, q + 1\}] - \mathbb{E}[\min\{D, q\}] = 1 - F(q, \Lambda)$, infinite-series
   expansion, and cumulative-distribution decompositions.
2. **Critical-fractile order quantity and optimality**:
   critical-fractile stock level $q^* = \lfloor F^{-1}(1 - c / p) \rfloor_+$ for unit cost
   $0 < c < p$, least cumulative-crossing characterization, integrality of the interior quantile,
   strict suboptimality below $q^*$, global optimality over $q \in \mathbb{N}$, strict uniqueness
   when $F(q^*, \Lambda) > 1 - c / p$, adjacent-integer indifference when
   $F(q^*, \Lambda) = 1 - c / p$, and the riskless profit upper bound $(p - c)\Lambda$.
3. **Jensen concavity gap, variance lower bound, rate monotonicity, and continuity**:
   weak and strict Jensen upper bounds $\mathbb{E}[\min\{D, q\}] < \min\{\Lambda, q\}$ for
   $\Lambda > 0$ and $q \ge 1$, the analytical Poisson variance lower bound
   $\mathbb{E}[\min\{D, q\}] \ge q - (\Lambda / (4 t) + t)$ for $q \le \Lambda$ and $t > 0$,
   monotonicity of $q^*$ in the demand rate $\Lambda$, and continuity of expected sales in
   $\Lambda$.

## References

* Kenneth J. Arrow, Theodore Harris, and Jacob Marschak, *Optimal inventory policy*,
  Econometrica **19** (1951), 250–272.
* Evan L. Porteus, *Foundations of Stochastic Inventory Theory*, Stanford University Press,
  2002, Chapter 1.
* Paul H. Zipkin, *Foundations of Inventory Management*, McGraw-Hill, 2000, Chapter 6.
-/

public section

noncomputable section

namespace PaperLib.ProbabilityTheory

open MeasureTheory _root_.ProbabilityTheory Real Set
open scoped _root_.ProbabilityTheory ENNReal NNReal Nat

/-! ### Expected sales under Poisson demand -/

/-- Expected unit sales $\mathbb{E}[\min\{D, q\}]$ when demand $D \sim \mathrm{Poisson}(\Lambda)$
is capped by an inventory quantity $q \in \mathbb{N}$. -/
@[expose]
def poissonExpectedSales (Λ : ℝ≥0) (q : ℕ) : ℝ :=
  ∫ k : ℕ, (min k q : ℝ) ∂Po(Λ)

/-- Definitional unfolding of expected sales under a Poisson demand law. -/
lemma poissonExpectedSales_def (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q = ∫ k : ℕ, (min k q : ℝ) ∂Po(Λ) := rfl

/-- Capped sales $k \mapsto \min(k, q)$ are Bochner integrable under any Poisson law of rate
$\Lambda$. -/
lemma integrable_min_poissonMeasure (Λ : ℝ≥0) (q : ℕ) :
    Integrable (fun k : ℕ ↦ (min k q : ℝ)) Po(Λ) := by
  refine (integrable_const (q : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (Nat.cast_nonneg q))]
  exact min_le_right (k : ℝ) (q : ℝ)

/-- Zero stock yields zero expected sales for every demand rate $\Lambda$. -/
@[simp]
lemma poissonExpectedSales_zero_right (Λ : ℝ≥0) : poissonExpectedSales Λ 0 = 0 := by
  rw [poissonExpectedSales_def]
  have hzero : (fun k : ℕ ↦ (min k (0 : ℕ) : ℝ)) = fun _ ↦ 0 := by
    ext k
    simp [Nat.cast_nonneg k]
  rw [hzero, integral_zero]

/-- Zero demand rate yields zero expected sales for every stock level $q$. -/
@[simp]
lemma poissonExpectedSales_zero_left (q : ℕ) : poissonExpectedSales 0 q = 0 := by
  rw [poissonExpectedSales_def, TauCeti.Probability.poissonMeasure_zero, integral_dirac]
  simp [Nat.cast_nonneg q]

/-- Expected sales are nonnegative for every demand rate $\Lambda$ and stock level $q$. -/
lemma poissonExpectedSales_nonneg (Λ : ℝ≥0) (q : ℕ) : 0 ≤ poissonExpectedSales Λ q :=
  integral_nonneg fun k ↦ le_min (Nat.cast_nonneg k) (Nat.cast_nonneg q)

/-- Expected sales never exceed the expected demand rate $\Lambda$. -/
lemma poissonExpectedSales_le_rate (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q ≤ (Λ : ℝ) := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) Po(Λ) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure Λ zero_le_one
  calc
    poissonExpectedSales Λ q ≤ ∫ k : ℕ, (k : ℝ) ∂Po(Λ) :=
      integral_mono (integrable_min_poissonMeasure Λ q) hint fun k ↦ min_le_left (k : ℝ) (q : ℝ)
    _ = (Λ : ℝ) := TauCeti.Probability.integral_natCast_poissonMeasure Λ

/-- Expected sales never exceed the stocked quantity $q$. -/
lemma poissonExpectedSales_le_qty (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q ≤ (q : ℝ) := by
  calc
    poissonExpectedSales Λ q ≤ ∫ _ : ℕ, (q : ℝ) ∂Po(Λ) :=
      integral_mono (integrable_min_poissonMeasure Λ q) (integrable_const (q : ℝ)) fun k ↦
        min_le_right (k : ℝ) (q : ℝ)
    _ = (q : ℝ) := by simp

private lemma poissonMeasure_real_Iic_eq_sum (Λ : ℝ≥0) (k : ℕ) :
    Po(Λ).real (Iic k) =
      ∑ i ∈ Finset.range (k + 1), exp (-(Λ : ℝ)) * (Λ : ℝ) ^ i / (i ! : ℝ) := by
  rw [TauCeti.Probability.poissonMeasure_real_Iic,
    ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poissonMeasure_real_singleton]

private lemma one_sub_poissonMeasure_real_Iic_eq_tsum (Λ : ℝ≥0) (q : ℕ) :
    1 - Po(Λ).real (Iic q) =
      exp (-(Λ : ℝ)) * ∑' j : ℕ, (Λ : ℝ) ^ (q + 1 + j) / ((q + 1 + j)! : ℝ) := by
  have htail :
      HasSum (fun j : ℕ ↦ exp (-(Λ : ℝ)) * (Λ : ℝ) ^ (j + (q + 1)) / ((j + (q + 1))! : ℝ))
        (1 - Po(Λ).real (Iic q)) := by
    rw [poissonMeasure_real_Iic_eq_sum]
    exact (hasSum_nat_add_iff' (q + 1)).mpr (hasSum_one_poissonMeasure Λ)
  rw [← htail.tsum_eq, ← tsum_mul_left]
  congr 1
  ext j
  rw [add_comm j (q + 1), mul_div_assoc]

/-- Forward difference of expected sales: adding one unit of stock increases expected sales by the
tail probability $1 - F(q, \Lambda)$. -/
theorem poissonExpectedSales_succ_sub (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ (q + 1) - poissonExpectedSales Λ q = 1 - Po(Λ).real (Iic q) := by
  rw [poissonExpectedSales_def, poissonExpectedSales_def,
    ← integral_sub (integrable_min_poissonMeasure Λ (q + 1))
      (integrable_min_poissonMeasure Λ q)]
  have hpt : (fun k : ℕ ↦ (min k (q + 1 : ℕ) : ℝ) - (min k q : ℝ)) = (Ioi q).indicator 1 := by
    ext k
    rcases le_or_gt k q with hkq | hkq
    · have h1 : (k : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hkq
      have h2 : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
      rw [min_eq_left h1, min_eq_left h2, sub_self, indicator_of_notMem (not_lt.mpr hkq)]
    · have h1 : ((q + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkq
      have h2 : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkq.le
      rw [min_eq_right h1, min_eq_right h2, indicator_of_mem hkq, Pi.one_apply]
      push_cast
      ring
  have hcompl : (Ioi q : Set ℕ) = (Iic q)ᶜ := by
    ext k
    simp
  rw [hpt, integral_indicator_one MeasurableSet.of_discrete, hcompl,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- Series form of the forward difference of expected sales. -/
theorem poissonExpectedSales_succ_sub_eq_tsum (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ (q + 1) - poissonExpectedSales Λ q =
      exp (-(Λ : ℝ)) * ∑' j : ℕ, (Λ : ℝ) ^ (q + 1 + j) / ((q + 1 + j)! : ℝ) := by
  rw [poissonExpectedSales_succ_sub, one_sub_poissonMeasure_real_Iic_eq_tsum]

/-- Series decomposition of expected sales into partial sales over $1 \le k \le q$ and stockout
sales at $k \ge q + 1$. -/
theorem poissonExpectedSales_eq_series (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q =
      exp (-(Λ : ℝ)) *
        ((∑ k ∈ Finset.Icc 1 q, (Λ : ℝ) ^ k / ((k - 1)! : ℝ)) +
          ∑' j : ℕ, (q : ℝ) * ((Λ : ℝ) ^ (q + 1 + j) / ((q + 1 + j)! : ℝ))) := by
  rw [poissonExpectedSales_def, integral_poissonMeasure]
  have hsum :
      Summable (fun n : ℕ ↦ (exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / (n ! : ℝ)) • (min n q : ℝ)) :=
    (hasSum_integral_poissonMeasure (integrable_min_poissonMeasure Λ q)).summable
  rw [← hsum.sum_add_tsum_nat_add (q + 1)]
  have hfin :
      (∑ n ∈ Finset.range (q + 1),
          (exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / (n ! : ℝ)) • (min n q : ℝ)) =
        exp (-(Λ : ℝ)) * ∑ k ∈ Finset.Icc 1 q, (Λ : ℝ) ^ k / ((k - 1)! : ℝ) := by
    have hsplit : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.mul_sum]
    have h0 :
        (exp (-(Λ : ℝ)) * (Λ : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)) • (min (0 : ℕ) q : ℝ) = 0 := by
      simp [Nat.cast_nonneg q]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_le : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk.2
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfact : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    rw [smul_eq_mul, min_eq_left hk_le, hfact]
    have hfm1 : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_ne, hfm1]
  have htail :
      (∑' j : ℕ,
          (exp (-(Λ : ℝ)) * (Λ : ℝ) ^ (j + (q + 1)) / ((j + (q + 1))! : ℝ)) •
            min ((j + (q + 1) : ℕ) : ℝ) (q : ℝ)) =
        exp (-(Λ : ℝ)) * ∑' j : ℕ, (q : ℝ) * ((Λ : ℝ) ^ (q + 1 + j) / ((q + 1 + j)! : ℝ)) := by
    rw [← tsum_mul_left]
    congr 1
    ext j
    have hq_le : (q : ℝ) ≤ ((q + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q ≤ q + 1 + j)
    rw [add_comm j (q + 1), smul_eq_mul, min_eq_right hq_le]
    ring
  rw [hfin, htail, mul_add]

/-- Cumulative-distribution decomposition $\mathbb{E}[\min\{D, q\}] = \Lambda \mathbb{P}(D < q) +
q (1 - F(q, \Lambda))$, valid for all $q \in \mathbb{N}$ including $q = 0$. -/
theorem poissonExpectedSales_eq_rate_mul_Iio_add_tail (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q =
      (Λ : ℝ) * Po(Λ).real (Iio q) + (q : ℝ) * (1 - Po(Λ).real (Iic q)) := by
  cases q with
  | zero => simp
  | succ m =>
    rw [poissonExpectedSales_eq_series, mul_add]
    have hIio : (Iio (m + 1) : Set ℕ) = Iic m := by
      ext k
      simp
    have hfirst :
        exp (-(Λ : ℝ)) * (∑ k ∈ Finset.Icc 1 (m + 1), (Λ : ℝ) ^ k / ((k - 1)! : ℝ)) =
          (Λ : ℝ) * Po(Λ).real (Iic m) := by
      have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 1 + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      have hbij :
          (∑ k ∈ Finset.Icc 1 (m + 1), (Λ : ℝ) ^ k / ((k - 1)! : ℝ)) =
            ∑ i ∈ Finset.range (m + 1), (Λ : ℝ) ^ (i + 1) / (i ! : ℝ) := by
        rw [hIcc, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_comm 1 i, Nat.add_sub_cancel]
      rw [hbij, poissonMeasure_real_Iic_eq_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]
      ring
    have hsecond :
        exp (-(Λ : ℝ)) *
            (∑' j : ℕ,
              ((m + 1 : ℕ) : ℝ) * ((Λ : ℝ) ^ (m + 1 + 1 + j) / ((m + 1 + 1 + j)! : ℝ))) =
          ((m + 1 : ℕ) : ℝ) * (1 - Po(Λ).real (Iic (m + 1))) := by
      rw [tsum_mul_left, ← mul_assoc, mul_comm (exp (-(Λ : ℝ))), mul_assoc,
        ← one_sub_poissonMeasure_real_Iic_eq_tsum Λ (m + 1)]
    rw [hIio, hfirst, hsecond]

/-- For $q \ge 1$, expected sales decompose as $\Lambda F(q - 1, \Lambda) + q(1 - F(q, \Lambda))$
without natural-subtraction truncation. -/
theorem poissonExpectedSales_eq_rate_mul_Iic_sub_one_add_tail (Λ : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) :
    poissonExpectedSales Λ q =
      (Λ : ℝ) * Po(Λ).real (Iic (q - 1)) + (q : ℝ) * (1 - Po(Λ).real (Iic q)) := by
  have hset : (Iio q : Set ℕ) = Iic (q - 1) := by
    ext k
    simp only [mem_Iio, mem_Iic]
    omega
  rw [poissonExpectedSales_eq_rate_mul_Iio_add_tail, hset]

/-! ### Critical-fractile order quantity and optimality -/

/-- Critical-fractile order quantity $q^* = \lfloor F^{-1}(1 - c / p) \rfloor_+$ for a Poisson
newsvendor with demand rate $\Lambda$, unit cost $c$, and selling price $p$. -/
@[expose]
def poissonCriticalFractile (Λ : ℝ≥0) (c p : ℝ) : ℕ :=
  ⌊Po(ℝ, Λ).quantile (1 - c / p)⌋₊

/-- Definitional unfolding of the Poisson newsvendor critical-fractile order quantity. -/
lemma poissonCriticalFractile_def (Λ : ℝ≥0) (c p : ℝ) :
    poissonCriticalFractile Λ c p = ⌊Po(ℝ, Λ).quantile (1 - c / p)⌋₊ := rfl

private lemma one_sub_div_mem_Ioo {c p : ℝ} (hc : 0 < c) (hcp : c < p) :
    1 - c / p ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < p := hc.trans hcp
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr hcp), sub_lt_self 1 (div_pos hc hp)⟩

/-- When $0 < c < p$, the critical-fractile stock level is the least natural number $k$
satisfying $F(k, \Lambda) \ge 1 - c / p$. -/
theorem isLeast_poissonCriticalFractile (Λ : ℝ≥0) {c p : ℝ} (hc : 0 < c) (hcp : c < p) :
    IsLeast {k : ℕ | 1 - c / p ≤ Po(Λ).real (Iic k)} (poissonCriticalFractile Λ c p) := by
  rw [poissonCriticalFractile_def]
  exact MeasureTheory.Measure.isLeast_quantile_map_natCast Po(Λ) (one_sub_div_mem_Ioo hc hcp)

/-- When $0 < c < p$, the real-valued quantile at level $1 - c / p$ is already a natural
number and equals the critical-fractile order quantity. -/
theorem coe_poissonCriticalFractile (Λ : ℝ≥0) {c p : ℝ} (hc : 0 < c) (hcp : c < p) :
    (poissonCriticalFractile Λ c p : ℝ) = Po(ℝ, Λ).quantile (1 - c / p) := by
  rw [poissonCriticalFractile_def]
  exact (MeasureTheory.Measure.quantile_map_natCast_eq_floor Po(Λ)
    (one_sub_div_mem_Ioo hc hcp)).symm

private lemma poissonNewsvendor_succ_sub (Λ : ℝ≥0) (c p : ℝ) (q : ℕ) :
    (p * poissonExpectedSales Λ (q + 1) - c * ((q + 1 : ℕ) : ℝ)) -
        (p * poissonExpectedSales Λ q - c * (q : ℝ)) =
      p * (1 - Po(Λ).real (Iic q)) - c := by
  calc
    (p * poissonExpectedSales Λ (q + 1) - c * ((q + 1 : ℕ) : ℝ)) -
        (p * poissonExpectedSales Λ q - c * (q : ℝ))
        = p * (poissonExpectedSales Λ (q + 1) - poissonExpectedSales Λ q) - c := by
            push_cast; ring
    _ = p * (1 - Po(Λ).real (Iic q)) - c := by rw [poissonExpectedSales_succ_sub]

private lemma lt_of_forall_succ_lt_up_to {f : ℕ → ℝ} {m : ℕ}
    (hstep : ∀ k < m, f k < f (k + 1)) {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    f a < f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hab'
    · exact hstep a (Nat.lt_of_succ_le hbm)
    · exact (ih hab' (Nat.le_of_succ_le hbm)).trans (hstep b (Nat.lt_of_succ_le hbm))

private lemma le_of_forall_succ_le_from {f : ℕ → ℝ} {m : ℕ}
    (hstep : ∀ k, m ≤ k → f (k + 1) ≤ f k) {b : ℕ} (hmb : m ≤ b) :
    f b ≤ f m := by
  induction b with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmb
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hmb with h_eq | hlt
    · rw [← h_eq]
    · have hmb' : m ≤ b := Nat.le_of_lt_succ hlt
      exact (hstep b hmb').trans (ih hmb')

/-- Strict suboptimality below the critical fractile: for $0 < c < p$ and any $q < q^*$, expected
newsvendor profit at $q$ is strictly smaller than at $q^*$. -/
theorem poissonNewsvendor_lt_at_criticalFractile_of_lt (Λ : ℝ≥0) {c p : ℝ}
    (hc : 0 < c) (hcp : c < p) {q : ℕ} (hq : q < poissonCriticalFractile Λ c p) :
    p * poissonExpectedSales Λ q - c * (q : ℝ) <
      p * poissonExpectedSales Λ (poissonCriticalFractile Λ c p) -
        c * (poissonCriticalFractile Λ c p : ℝ) := by
  have hp : 0 < p := hc.trans hcp
  have hleast := isLeast_poissonCriticalFractile Λ hc hcp
  refine lt_of_forall_succ_lt_up_to (f := fun k ↦ p * poissonExpectedSales Λ k - c * (k : ℝ))
    (fun k hk ↦ ?_) hq le_rfl
  have hcdf_lt : Po(Λ).real (Iic k) < 1 - c / p := by
    by_contra hnot
    exact hk.not_ge (hleast.2 (not_lt.mp hnot))
  have h1 : c / p < 1 - Po(Λ).real (Iic k) := by linarith
  have h2 := (div_lt_iff₀ hp).mp h1
  rw [mul_comm] at h2
  linarith [poissonNewsvendor_succ_sub Λ c p k]

/-- Global optimality of the critical fractile: for $0 < c < p$, the critical-fractile stock
level maximizes $p \mathbb{E}[\min\{D, q\}] - c q$ over all $q \in \mathbb{N}$. -/
theorem poissonNewsvendor_le_at_criticalFractile (Λ : ℝ≥0) {c p : ℝ}
    (hc : 0 < c) (hcp : c < p) (q : ℕ) :
    p * poissonExpectedSales Λ q - c * (q : ℝ) ≤
      p * poissonExpectedSales Λ (poissonCriticalFractile Λ c p) -
        c * (poissonCriticalFractile Λ c p : ℝ) := by
  rcases lt_or_ge q (poissonCriticalFractile Λ c p) with hlt | hge
  · exact (poissonNewsvendor_lt_at_criticalFractile_of_lt Λ hc hcp hlt).le
  · have hp : 0 < p := hc.trans hcp
    have hleast := isLeast_poissonCriticalFractile Λ hc hcp
    refine le_of_forall_succ_le_from (f := fun k ↦ p * poissonExpectedSales Λ k - c * (k : ℝ))
      (fun k hk ↦ ?_) hge
    have hcdf_ge : 1 - c / p ≤ Po(Λ).real (Iic k) :=
      hleast.1.trans (measureReal_mono (Iic_subset_Iic.mpr hk))
    have h1 : 1 - Po(Λ).real (Iic k) ≤ c / p := by linarith
    have h2 := (le_div_iff₀ hp).mp h1
    rw [mul_comm] at h2
    linarith [poissonNewsvendor_succ_sub Λ c p k]

/-- Strict uniqueness of the critical fractile when $F(q^*, \Lambda) > 1 - c / p$: every
$q \ne q^*$ yields strictly lower expected profit. -/
theorem poissonNewsvendor_lt_at_criticalFractile_of_ne (Λ : ℝ≥0) {c p : ℝ}
    (hc : 0 < c) (hcp : c < p)
    (hstrict : 1 - c / p < Po(Λ).real (Iic (poissonCriticalFractile Λ c p))) {q : ℕ}
    (hq : q ≠ poissonCriticalFractile Λ c p) :
    p * poissonExpectedSales Λ q - c * (q : ℝ) <
      p * poissonExpectedSales Λ (poissonCriticalFractile Λ c p) -
        c * (poissonCriticalFractile Λ c p : ℝ) := by
  rcases lt_trichotomy q (poissonCriticalFractile Λ c p) with hlt | rfl | hgt
  · exact poissonNewsvendor_lt_at_criticalFractile_of_lt Λ hc hcp hlt
  · exact False.elim (hq rfl)
  · have hp : 0 < p := hc.trans hcp
    set qStar := poissonCriticalFractile Λ c p
    have hleast := isLeast_poissonCriticalFractile Λ hc hcp
    have hle_succ :
        p * poissonExpectedSales Λ q - c * (q : ℝ) ≤
          p * poissonExpectedSales Λ (qStar + 1) - c * ((qStar + 1 : ℕ) : ℝ) := by
      refine le_of_forall_succ_le_from (f := fun k ↦ p * poissonExpectedSales Λ k - c * (k : ℝ))
        (fun k hk ↦ ?_) hgt
      have hcdf_ge : 1 - c / p ≤ Po(Λ).real (Iic k) :=
        hleast.1.trans (measureReal_mono (Iic_subset_Iic.mpr (Nat.le_of_succ_le hk)))
      have h1 : 1 - Po(Λ).real (Iic k) ≤ c / p := by linarith
      have h2 := (le_div_iff₀ hp).mp h1
      rw [mul_comm] at h2
      linarith [poissonNewsvendor_succ_sub Λ c p k]
    have hlt_succ :
        p * poissonExpectedSales Λ (qStar + 1) - c * ((qStar + 1 : ℕ) : ℝ) <
          p * poissonExpectedSales Λ qStar - c * (qStar : ℝ) := by
      have h1 : 1 - Po(Λ).real (Iic qStar) < c / p := by linarith
      have h2 := (lt_div_iff₀ hp).mp h1
      rw [mul_comm] at h2
      linarith [poissonNewsvendor_succ_sub Λ c p qStar]
    exact hle_succ.trans_lt hlt_succ

/-- Adjacent-integer tie when $F(q^*, \Lambda) = 1 - c / p$: both $q^*$ and $q^* + 1$ attain the
exact same optimal expected profit. -/
theorem poissonNewsvendor_succ_criticalFractile_eq (Λ : ℝ≥0) {c p : ℝ}
    (hc : 0 < c) (hcp : c < p)
    (htie : Po(Λ).real (Iic (poissonCriticalFractile Λ c p)) = 1 - c / p) :
    p * poissonExpectedSales Λ (poissonCriticalFractile Λ c p + 1) -
        c * ((poissonCriticalFractile Λ c p + 1 : ℕ) : ℝ) =
      p * poissonExpectedSales Λ (poissonCriticalFractile Λ c p) -
        c * (poissonCriticalFractile Λ c p : ℝ) := by
  have hp : p ≠ 0 := ne_of_gt (hc.trans hcp)
  have hstep := poissonNewsvendor_succ_sub Λ c p (poissonCriticalFractile Λ c p)
  rw [htie] at hstep
  have hzero : p * (1 - (1 - c / p)) - c = 0 := by
    field_simp [hp]
    ring
  linarith

/-- Riskless upper bound: for $0 \le c \le p$, expected newsvendor profit never exceeds the
full-information profit $(p - c)\Lambda$. -/
theorem poissonNewsvendor_le_riskless (Λ : ℝ≥0) {c p : ℝ} (hc : 0 ≤ c) (hcp : c ≤ p) (q : ℕ) :
    p * poissonExpectedSales Λ q - c * (q : ℝ) ≤ (p - c) * (Λ : ℝ) := by
  have hrate := poissonExpectedSales_le_rate Λ q
  have hqty := poissonExpectedSales_le_qty Λ q
  nlinarith

/-! ### Jensen bounds, variance lower bound, rate monotonicity, and continuity -/

/-- Weak Jensen upper bound: expected Poisson sales never exceed $\min\{\Lambda, q\}$. -/
theorem poissonExpectedSales_le_min (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q ≤ min (Λ : ℝ) (q : ℝ) :=
  le_min (poissonExpectedSales_le_rate Λ q) (poissonExpectedSales_le_qty Λ q)

/-- Strict Jensen concavity gap: for $\Lambda > 0$ and $q \ge 1$,
$\mathbb{E}[\min\{D, q\}] < \min\{\Lambda, q\}$. -/
theorem poissonExpectedSales_lt_min {Λ : ℝ≥0} {q : ℕ} (hΛ : 0 < Λ) (hq : 1 ≤ q) :
    poissonExpectedSales Λ q < min (Λ : ℝ) (q : ℝ) := by
  rcases le_or_gt (q : ℝ) (Λ : ℝ) with hqΛ | hΛq
  · rw [min_eq_right hqΛ]
    have hsub :
        (q : ℝ) - poissonExpectedSales Λ q = ∫ k : ℕ, ((q : ℝ) - (min k q : ℝ)) ∂Po(Λ) := by
      rw [integral_sub (integrable_const (q : ℝ)) (integrable_min_poissonMeasure Λ q),
        integral_const, poissonExpectedSales_def]
      simp
    have hle : ∀ k : ℕ, (({0} : Set ℕ).indicator (fun _ ↦ (q : ℝ)) k) ≤
        (q : ℝ) - (min k q : ℝ) := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [Nat.cast_nonneg q]
      · rw [indicator_of_notMem (by simp [hk])]; linarith [min_le_right (k : ℝ) (q : ℝ)]
    have hmono := integral_mono (f := ({0} : Set ℕ).indicator (fun _ ↦ (q : ℝ)))
      (g := fun k : ℕ ↦ (q : ℝ) - (min k q : ℝ))
      ((integrable_const (q : ℝ)).indicator MeasurableSet.of_discrete)
      ((integrable_const (q : ℝ)).sub (integrable_min_poissonMeasure Λ q)) hle
    rw [integral_indicator_const (q : ℝ) MeasurableSet.of_discrete, smul_eq_mul, ← hsub] at hmono
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    linarith [mul_pos (poissonMeasure_real_singleton_pos 0 hΛ) hq_pos]
  · rw [min_eq_left hΛq.le]
    have hint_k : Integrable (fun k : ℕ ↦ (k : ℝ)) Po(Λ) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure Λ zero_le_one
    have hsub :
        (Λ : ℝ) - poissonExpectedSales Λ q = ∫ k : ℕ, ((k : ℝ) - (min k q : ℝ)) ∂Po(Λ) := by
      rw [← TauCeti.Probability.integral_natCast_poissonMeasure Λ, poissonExpectedSales_def,
        ← integral_sub hint_k (integrable_min_poissonMeasure Λ q)]
    have hle : ∀ k : ℕ, (({q + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k) ≤
        (k : ℝ) - (min k q : ℝ) := fun k ↦ by
      by_cases hk : k = q + 1
      · subst hk
        have hle_q : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ q
        rw [indicator_of_mem (mem_singleton _), min_eq_right hle_q]
        push_cast
        linarith
      · rw [indicator_of_notMem (by simp [hk])]; linarith [min_le_left (k : ℝ) (q : ℝ)]
    have hmono := integral_mono (f := ({q + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)))
      (g := fun k : ℕ ↦ (k : ℝ) - (min k q : ℝ))
      ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)
      (hint_k.sub (integrable_min_poissonMeasure Λ q)) hle
    rw [integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      ← hsub] at hmono
    linarith [poissonMeasure_real_singleton_pos (q + 1) hΛ]

/-- Analytical Poisson variance lower bound on expected sales: for $q \le \Lambda$ and $t > 0$,
$\mathbb{E}[\min\{D, q\}] \ge q - (\Lambda / (4t) + t)$. -/
theorem poissonExpectedSales_ge_sub_variance_bound (Λ : ℝ≥0) {q : ℕ} {t : ℝ}
    (hq : (q : ℝ) ≤ (Λ : ℝ)) (ht : 0 < t) :
    (q : ℝ) - ((Λ : ℝ) / (4 * t) + t) ≤ poissonExpectedSales Λ q := by
  have hpt : ∀ k : ℕ, (q : ℝ) - (min k q : ℝ) ≤ ((k : ℝ) - (Λ : ℝ)) ^ 2 / (4 * t) + t :=
    fun k ↦ by
      rcases le_or_gt q k with hqk | hkq
      · rw [min_eq_right (by exact_mod_cast hqk), sub_self]; positivity
      · rw [min_eq_left (by exact_mod_cast hkq.le)]
        have hsq : 0 ≤ (((Λ : ℝ) - (k : ℝ)) - 2 * t) ^ 2 / (4 * t) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : (((Λ : ℝ) - (k : ℝ)) - 2 * t) ^ 2 / (4 * t) =
            ((k : ℝ) - (Λ : ℝ)) ^ 2 / (4 * t) + t - ((Λ : ℝ) - (k : ℝ)) := by
          field_simp [ht.ne']; ring
        linarith
  have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) Po(Λ) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure Λ zero_le_one
  have hint2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) Po(Λ) := by
    simpa [Real.rpow_two] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure Λ (by norm_num : (0 : ℝ) ≤ 2)
  have hint_diff : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (Λ : ℝ) * (k : ℝ)) Po(Λ) :=
    hint2.sub (hint1.const_mul (2 * (Λ : ℝ)))
  have hint_sq : Integrable (fun k : ℕ ↦ ((k : ℝ) - (Λ : ℝ)) ^ 2) Po(Λ) := by
    have hrew : (fun k : ℕ ↦ ((k : ℝ) - (Λ : ℝ)) ^ 2) =
        fun k : ℕ ↦ ((k : ℝ) ^ 2 - 2 * (Λ : ℝ) * (k : ℝ)) + (Λ : ℝ) ^ 2 := by ext k; ring
    rw [hrew]; exact hint_diff.add (integrable_const ((Λ : ℝ) ^ 2))
  have hmono := integral_mono (f := fun k : ℕ ↦ (q : ℝ) - (min k q : ℝ))
    (g := fun k : ℕ ↦ ((k : ℝ) - (Λ : ℝ)) ^ 2 / (4 * t) + t)
    ((integrable_const (q : ℝ)).sub (integrable_min_poissonMeasure Λ q))
    ((hint_sq.div_const (4 * t)).add (integrable_const t)) hpt
  have hmean := TauCeti.Probability.integral_natCast_poissonMeasure Λ
  have hraw2 : ∫ k : ℕ, (k : ℝ) ^ 2 ∂Po(Λ) = (Λ : ℝ) ^ 2 + (Λ : ℝ) := by
    have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure Λ
    rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
  have hvar : ∫ k : ℕ, ((k : ℝ) - (Λ : ℝ)) ^ 2 ∂Po(Λ) = (Λ : ℝ) := by
    have h1 : ∫ k : ℕ, ((k : ℝ) ^ 2 - 2 * (Λ : ℝ) * (k : ℝ)) ∂Po(Λ) =
        -(Λ : ℝ) ^ 2 + (Λ : ℝ) := by
      rw [integral_sub hint2 (hint1.const_mul (2 * (Λ : ℝ))), integral_const_mul, hraw2, hmean]
      ring
    have h2 : ∫ k : ℕ, ((k : ℝ) - (Λ : ℝ)) ^ 2 ∂Po(Λ) =
        (∫ k : ℕ, ((k : ℝ) ^ 2 - 2 * (Λ : ℝ) * (k : ℝ)) ∂Po(Λ)) +
          ∫ _ : ℕ, (Λ : ℝ) ^ 2 ∂Po(Λ) := by
      rw [← integral_add hint_diff (integrable_const ((Λ : ℝ) ^ 2))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by ring)
    rw [h2, h1, integral_const]; simp
  have hlhs :
      ∫ k : ℕ, ((q : ℝ) - (min k q : ℝ)) ∂Po(Λ) = (q : ℝ) - poissonExpectedSales Λ q := by
    rw [integral_sub (integrable_const (q : ℝ)) (integrable_min_poissonMeasure Λ q),
      integral_const, poissonExpectedSales_def]
    simp
  have hrhs : ∫ k : ℕ, (((k : ℝ) - (Λ : ℝ)) ^ 2 / (4 * t) + t) ∂Po(Λ) =
      (Λ : ℝ) / (4 * t) + t := by
    rw [integral_add (hint_sq.div_const (4 * t)) (integrable_const t), integral_div, hvar,
      integral_const]
    simp
  linarith

/-- Monotonicity of the critical fractile in the demand rate: if $\Lambda_1 \le \Lambda_2$ and
$0 < c < p$, then $q^*(\Lambda_1, c, p) \le q^*(\Lambda_2, c, p)$. -/
theorem poissonCriticalFractile_mono_rate {Λ₁ Λ₂ : ℝ≥0} (hΛ : Λ₁ ≤ Λ₂) {c p : ℝ}
    (hc : 0 < c) (hcp : c < p) :
    poissonCriticalFractile Λ₁ c p ≤ poissonCriticalFractile Λ₂ c p := by
  rw [poissonCriticalFractile_def, poissonCriticalFractile_def]
  exact Nat.floor_mono
    (TauCeti.Probability.quantile_map_cast_poissonMeasure_le hΛ (one_sub_div_mem_Ioo hc hcp))

private lemma poissonExpectedSales_eq_sub_sum_range (Λ : ℝ≥0) (q : ℕ) :
    poissonExpectedSales Λ q =
      (q : ℝ) -
        ∑ k ∈ Finset.range q,
          ((q : ℝ) - (k : ℝ)) * (exp (-(Λ : ℝ)) * (Λ : ℝ) ^ k / (k ! : ℝ)) := by
  have hsub :
      (q : ℝ) - poissonExpectedSales Λ q = ∫ k : ℕ, ((q : ℝ) - (min k q : ℝ)) ∂Po(Λ) := by
    rw [integral_sub (integrable_const (q : ℝ)) (integrable_min_poissonMeasure Λ q),
      integral_const, poissonExpectedSales_def]
    simp
  have hint :
      (∫ k : ℕ, ((q : ℝ) - (min k q : ℝ)) ∂Po(Λ)) =
        ∑ k ∈ Finset.range q,
          ((q : ℝ) - (k : ℝ)) * (exp (-(Λ : ℝ)) * (Λ : ℝ) ^ k / (k ! : ℝ)) := by
    rw [integral_poissonMeasure]
    rw [tsum_eq_sum (s := Finset.range q) ?_]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [min_eq_left (by exact_mod_cast hk.le), smul_eq_mul, mul_comm]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [min_eq_right (by exact_mod_cast hk), sub_self, smul_zero]
  linarith

/-- Continuity of expected Poisson sales $\Lambda \mapsto \mathbb{E}[\min\{D_\Lambda, q\}]$ in the
demand rate $\Lambda \in \mathbb{R}_{\ge 0}$ for every fixed stock level $q \in \mathbb{N}$. -/
theorem poissonExpectedSales_continuous (q : ℕ) :
    Continuous (fun Λ : ℝ≥0 ↦ poissonExpectedSales Λ q) := by
  simp_rw [poissonExpectedSales_eq_sub_sum_range]
  fun_prop

end PaperLib.ProbabilityTheory
