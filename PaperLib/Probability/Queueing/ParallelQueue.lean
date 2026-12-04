/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Queueing.SlottedBernoulli

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.Kernel.Reachability

/-!
# Tassiulas–Ephremides Randomly Connected Parallel Queues under LQF

Discrete-time slotted parallel queueing networks over a finite linearly ordered index type `ι`
with independent Bernoulli arrivals (`p`), channel connectivity (`c`), and service completions
(`q`) under Longest-Queue-First (LQF) scheduling, modeled via
`ProbabilityTheory.innovationTransition` and `ProbabilityTheory.innovationKernel`, with
single-queue reduction, irreducibility, exact `ℓ¹` backlog drift, supercritical escape, and
quadratic Foster–Lyapunov negative drift. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.bernoulliBoolWeight`: real-valued Bernoulli weight on `Bool`.
* `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate`: Tassiulas–Ephremides critical per-queue
  arrival rate `q * (1 - (1 - c) ^ N) / N` (with `0` at `N = 0`).
* `PaperLib.ProbabilityTheory.parallelPostArrival`,
  `PaperLib.ProbabilityTheory.parallelQueueBacklog`,
  `PaperLib.ProbabilityTheory.parallelQueueEnergy`,
  `PaperLib.ProbabilityTheory.parallelQueueActive`: post-arrival queue vector, total `ℓ¹` backlog,
  quadratic Lyapunov energy, and active queue finset.
* `PaperLib.ProbabilityTheory.lqfEligibleQueues`,
  `PaperLib.ProbabilityTheory.lqfMaxEligibleQueues`,
  `PaperLib.ProbabilityTheory.lqfSelectedQueue`,
  `PaperLib.ProbabilityTheory.lqfServiceStep`,
  `PaperLib.ProbabilityTheory.lqfSlotWeight`,
  `PaperLib.ProbabilityTheory.lqfSlotStep`,
  `PaperLib.ProbabilityTheory.lqfParallelTransition`,
  `PaperLib.ProbabilityTheory.lqfParallelKernel`: LQF eligibility, tie-broken queue selector, slot
  weights, transition weights, and canonical `Kernel (ι → ℕ) (ι → ℕ)`.

## Main results

* `PaperLib.ProbabilityTheory.natCast_mul_lqfCriticalArrivalRate`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_one`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_nonneg`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_pos`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_le_mul`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_lt_one`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_four_fifths`,
  `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate_four_fifths_four`: identities, monotonicity
  bounds, and closed-form specializations of the critical arrival rate.
* `PaperLib.ProbabilityTheory.lqfParallelTransition_nonneg`,
  `PaperLib.ProbabilityTheory.hasSum_lqfParallelTransition`,
  `PaperLib.ProbabilityTheory.tsum_lqfParallelTransition`,
  `PaperLib.ProbabilityTheory.measurable_lqfParallelTransition`,
  `PaperLib.ProbabilityTheory.abs_parallelQueueBacklog_sub_le_card_of_lqfParallelTransition_pos`,
  `PaperLib.ProbabilityTheory.abs_coord_sub_le_one_of_lqfParallelTransition_pos`,
  `PaperLib.ProbabilityTheory.lqfParallelTransition_unique_one`,
  `PaperLib.ProbabilityTheory.le_lqfParallelTransition_zero_zero`,
  `PaperLib.ProbabilityTheory.lqfParallelTransition_zero_zero_pos`,
  `PaperLib.ProbabilityTheory.isIrreducible_lqfParallelKernel`,
  `PaperLib.ProbabilityTheory.exists_isIrreducible_and_not_isIrreducible_lqfParallelKernel`:
  stochasticity, measurability, skip-free increment bounds, single-queue consistency against
  `ProbabilityTheory.slottedBernoulliTransition`, idle self-loop positivity, and counting-measure
  irreducibility.
* `PaperLib.ProbabilityTheory.tsum_lqfParallelTransition_backlog_drift`,
  `PaperLib.ProbabilityTheory.tsum_lqfParallelTransition_backlog_drift_zero`,
  `PaperLib.ProbabilityTheory.tsum_lqfParallelTransition_backlog_drift_of_forall_pos`,
  `PaperLib.ProbabilityTheory.integral_lqfParallelKernel_one_step_backlog`,
  `PaperLib.ProbabilityTheory.integral_lqfParallelKernel_one_step_backlog_of_forall_pos`,
  `PaperLib.ProbabilityTheory.le_tsum_lqfParallelTransition_backlog_drift`,
  `PaperLib.ProbabilityTheory.le_integral_lqfParallelKernel_backlog_drift`,
  `PaperLib.ProbabilityTheory.le_integral_lqfParallelKernel_backlog_of_lt`,
  `PaperLib.ProbabilityTheory.integral_lqfParallelKernel_backlog_pos_of_lt`,
  `PaperLib.ProbabilityTheory.tsum_lqfParallelTransition_energy_drift_le`,
  `PaperLib.ProbabilityTheory.tsum_lqfParallelTransition_energy_drift_le_neg_of_lt`: exact `ℓ¹`
  backlog drift, supercritical multi-step positive drift, and subcritical quadratic Foster–Lyapunov
  negative drift.

## References

* L. Tassiulas and A. Ephremides, *Dynamic server allocation to parallel queues with randomly
  varying connectivity* (1993), IEEE Transactions on Automatic Control 38(12).
* [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*][meyntweedie1993] (1993),
  1st ed., Springer London, Ch. 4, Ch. 8, and Ch. 14, ISBN 978-1-4471-3269-1.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 8 and
  Ch. 10, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

parallel queues, longest-queue-first, Foster-Lyapunov drift, irreducibility, Markov kernel
-/

public section

open Finset MeasureTheory TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal unitInterval

namespace PaperLib.ProbabilityTheory

section BernoulliWeightsAndCriticalRate

/-- Bernoulli weight on `Bool` assigning `r` to `true` and `1 - r` to `false`. -/
def bernoulliBoolWeight (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

/-- Definitional equation for `PaperLib.ProbabilityTheory.bernoulliBoolWeight`. -/
lemma bernoulliBoolWeight_def (r : ℝ) :
    bernoulliBoolWeight r = fun b ↦ if b then r else 1 - r := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.bernoulliBoolWeight` at `true`. -/
@[simp, grind =] lemma bernoulliBoolWeight_true (r : ℝ) : bernoulliBoolWeight r true = r := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.bernoulliBoolWeight` at `false`. -/
@[simp, grind =] lemma bernoulliBoolWeight_false (r : ℝ) :
    bernoulliBoolWeight r false = 1 - r := by rfl

/-- For every `r : ℝ`, `bernoulliBoolWeight r` sums over `Bool` to `1`. -/
@[grind =] theorem sum_bernoulliBoolWeight (r : ℝ) :
    (∑ b : Bool, bernoulliBoolWeight r b) = 1 := by rw [Fintype.sum_bool]; simp

/-- Nonnegativity of `bernoulliBoolWeight r b` when `r ∈ Set.Icc 0 1`. -/
theorem bernoulliBoolWeight_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bernoulliBoolWeight r b := by cases b <;> simp [hr.1, sub_nonneg.mpr hr.2]

/-- Product Bernoulli weights `∏ i, bernoulliBoolWeight r (v i)` sum over `v : ι → Bool` to `1`. -/
@[simp] theorem sum_prod_bernoulliBoolWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    (∑ v : ι → Bool, ∏ i : ι, bernoulliBoolWeight r (v i)) = 1 := by rw [← Fintype.prod_sum]; simp

private lemma sum_prod_bernoulliBoolWeight_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (φ : ι → Bool → ℝ) :
    (∑ v : ι → Bool, (∏ i : ι, bernoulliBoolWeight r (v i)) * ∏ i : ι, φ i (v i)) =
      ∏ i : ι, (r * φ i true + (1 - r) * φ i false) := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ bernoulliBoolWeight r b * φ i b)]
  exact prod_congr rfl fun i _ ↦ Fintype.sum_bool _

/-- Tassiulas–Ephremides critical arrival rate `q * (1 - (1 - c) ^ N) / N` (`0` at `N = 0`). -/
noncomputable def lqfCriticalArrivalRate (c q : ℝ) (N : ℕ) : ℝ := q * (1 - (1 - c) ^ N) / (N : ℝ)

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate`. -/
lemma lqfCriticalArrivalRate_def (c q : ℝ) (N : ℕ) :
    lqfCriticalArrivalRate c q N = q * (1 - (1 - c) ^ N) / (N : ℝ) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.lqfCriticalArrivalRate` at `N = 0`. -/
@[simp, grind =] lemma lqfCriticalArrivalRate_zero (c q : ℝ) : lqfCriticalArrivalRate c q 0 = 0 :=
  by simp [lqfCriticalArrivalRate_def]

/-- Single-queue specialization `lqfCriticalArrivalRate c q 1 = c * q`. -/
@[simp, grind =] theorem lqfCriticalArrivalRate_one (c q : ℝ) :
    lqfCriticalArrivalRate c q 1 = c * q := by rw [lqfCriticalArrivalRate_def]; ring

/-- Aggregate critical capacity `(N : ℝ) * lqfCriticalArrivalRate c q N = q * (1 - (1 - c) ^ N)`. -/
theorem natCast_mul_lqfCriticalArrivalRate (c q : ℝ) (N : ℕ) :
    (N : ℝ) * lqfCriticalArrivalRate c q N = q * (1 - (1 - c) ^ N) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  rw [lqfCriticalArrivalRate_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]

/-- Nonnegativity of `lqfCriticalArrivalRate c q N` for `c ∈ Set.Icc 0 1` and `0 ≤ q`. -/
theorem lqfCriticalArrivalRate_nonneg {c q : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : 0 ≤ q)
    (N : ℕ) : 0 ≤ lqfCriticalArrivalRate c q N := by
  rw [lqfCriticalArrivalRate_def]; exact div_nonneg (mul_nonneg hq (sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hc.2) (by linarith [hc.1])))) (Nat.cast_nonneg N)

/-- Strict positivity of `lqfCriticalArrivalRate c q N` for `c ∈ Set.Ioc 0 1`, `0 < q`, `0 < N`. -/
theorem lqfCriticalArrivalRate_pos {c q : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) (hq : 0 < q) {N : ℕ}
    (hN : 0 < N) : 0 < lqfCriticalArrivalRate c q N := by
  rw [lqfCriticalArrivalRate_def]; exact div_pos (mul_pos hq (sub_pos.mpr
    (pow_lt_one₀ (sub_nonneg.mpr hc.2) (by linarith [hc.1]) hN.ne'))) (Nat.cast_pos.mpr hN)

/-- Bernoulli upper bound `lqfCriticalArrivalRate c q N ≤ c * q` for `c ∈ Set.Icc 0 1`, `0 ≤ q`. -/
theorem lqfCriticalArrivalRate_le_mul {c q : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : 0 ≤ q)
    (N : ℕ) : lqfCriticalArrivalRate c q N ≤ c * q := by
  rcases eq_or_ne N 0 with rfl | hN; · simpa using mul_nonneg hc.1 hq
  rw [lqfCriticalArrivalRate_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
  have h1 : 1 - (1 - c) ^ N ≤ (N : ℝ) * c := by
    linarith [one_add_mul_sub_le_pow (a := 1 - c) (by linarith [hc.2]) N]
  calc q * (1 - (1 - c) ^ N) ≤ q * ((N : ℝ) * c) := mul_le_mul_of_nonneg_left h1 hq
    _ = c * q * (N : ℝ) := by ring

/-- Bound `lqfCriticalArrivalRate c q N < 1` for `c, q ∈ Set.Icc 0 1` and `c * q < 1 ∨ 2 ≤ N`. -/
theorem lqfCriticalArrivalRate_lt_one {c q : ℝ} {N : ℕ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (h : c * q < 1 ∨ 2 ≤ N) : lqfCriticalArrivalRate c q N < 1 := by
  rcases h with hcq | hN2; · exact (lqfCriticalArrivalRate_le_mul hc hq.1 N).trans_lt hcq
  rw [lqfCriticalArrivalRate_def, div_lt_one (Nat.cast_pos.mpr (by omega))]
  have h1 : q * (1 - (1 - c) ^ N) ≤ 1 := by
    nlinarith [hq.1, hq.2, pow_nonneg (sub_nonneg.mpr hc.2) N]
  linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2]

/-- Closed-form specialization `lqfCriticalArrivalRate (4 / 5) (4 / 5) N`. -/
theorem lqfCriticalArrivalRate_four_fifths (N : ℕ) :
    lqfCriticalArrivalRate (4 / 5) (4 / 5) N = (4 / 5) * ((1 - (1 / 5 : ℝ) ^ N) / (N : ℝ)) := by
  rw [lqfCriticalArrivalRate_def]; ring

/-- Four-queue numerical value `lqfCriticalArrivalRate (4 / 5) (4 / 5) 4 = 624 / 3125`. -/
theorem lqfCriticalArrivalRate_four_fifths_four :
    lqfCriticalArrivalRate (4 / 5) (4 / 5) 4 = 624 / 3125 := by
  rw [lqfCriticalArrivalRate_four_fifths]; norm_num

/-- Post-arrival queue configuration `fun i ↦ x i + if arr i then 1 else 0`. -/
def parallelPostArrival {ι : Type*} (x : ι → ℕ) (arr : ι → Bool) : ι → ℕ :=
  fun i ↦ x i + if arr i then 1 else 0

/-- Definitional equation for `PaperLib.ProbabilityTheory.parallelPostArrival`. -/
lemma parallelPostArrival_def {ι : Type*} (x : ι → ℕ) (arr : ι → Bool) :
    parallelPostArrival x arr = fun i ↦ x i + if arr i then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `PaperLib.ProbabilityTheory.parallelPostArrival`. -/
@[grind =] lemma parallelPostArrival_apply {ι : Type*} (x : ι → ℕ) (arr : ι → Bool)
    (i : ι) : parallelPostArrival x arr i = x i + if arr i then 1 else 0 := by rfl

/-- With zero arrivals, `PaperLib.ProbabilityTheory.parallelPostArrival` leaves the state
unchanged. -/
@[simp, grind =] lemma parallelPostArrival_false {ι : Type*} (x : ι → ℕ) :
    parallelPostArrival x (fun _ ↦ false) = x := by
  ext i; simp [parallelPostArrival_apply]

end BernoulliWeightsAndCriticalRate

section ObservablesAndEligibleQueues

variable {ι : Type*} [Fintype ι]

/-- Total `ℓ¹` backlog `∑ i : ι, (x i : ℝ)` of a parallel queue configuration `x : ι → ℕ`. -/
def parallelQueueBacklog (x : ι → ℕ) : ℝ := ∑ i : ι, (x i : ℝ)

/-- Definitional equation for `PaperLib.ProbabilityTheory.parallelQueueBacklog`. -/
lemma parallelQueueBacklog_def (x : ι → ℕ) : parallelQueueBacklog x = ∑ i : ι, (x i : ℝ) := by rfl

/-- The empty parallel queue configuration has zero backlog. -/
@[simp, grind =] lemma parallelQueueBacklog_zero : parallelQueueBacklog (0 : ι → ℕ) = 0 := by
  simp [parallelQueueBacklog_def]

/-- Cast-pulled-out form of `PaperLib.ProbabilityTheory.parallelQueueBacklog`. -/
lemma parallelQueueBacklog_eq_natCast_sum (x : ι → ℕ) :
    parallelQueueBacklog x = ((∑ i : ι, x i : ℕ) : ℝ) := by simp [parallelQueueBacklog_def]

/-- Nonnegativity `0 ≤ parallelQueueBacklog x` for every `x : ι → ℕ`. -/
theorem parallelQueueBacklog_nonneg (x : ι → ℕ) : 0 ≤ parallelQueueBacklog x :=
  sum_nonneg fun i _ ↦ Nat.cast_nonneg (x i)

/-- Total backlog vanishes if and only if every queue is empty. -/
@[simp, grind =] lemma parallelQueueBacklog_eq_zero_iff {x : ι → ℕ} :
    parallelQueueBacklog x = 0 ↔ x = 0 := by
  rw [parallelQueueBacklog_eq_natCast_sum, Nat.cast_eq_zero, sum_eq_zero_iff]; simp [funext_iff]

/-- Measurability of `parallelQueueBacklog` on `ι → ℕ`. -/
@[fun_prop] theorem measurable_parallelQueueBacklog :
    Measurable (parallelQueueBacklog (ι := ι)) := measurable_of_countable _

/-- Backlog increment under `PaperLib.ProbabilityTheory.parallelPostArrival`. -/
lemma parallelQueueBacklog_parallelPostArrival (x : ι → ℕ) (arr : ι → Bool) :
    parallelQueueBacklog (parallelPostArrival x arr) =
      parallelQueueBacklog x + ∑ i : ι, if arr i then (1 : ℝ) else 0 := by
  simp only [parallelQueueBacklog_def, parallelPostArrival_apply, Nat.cast_add, sum_add_distrib]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_; cases arr i <;> simp

/-- Quadratic Foster–Lyapunov energy `∑ i : ι, (x i : ℝ) ^ 2` of `x : ι → ℕ`. -/
def parallelQueueEnergy (x : ι → ℕ) : ℝ := ∑ i : ι, (x i : ℝ) ^ 2

/-- Definitional equation for `PaperLib.ProbabilityTheory.parallelQueueEnergy`. -/
lemma parallelQueueEnergy_def (x : ι → ℕ) : parallelQueueEnergy x = ∑ i : ι, (x i : ℝ) ^ 2 := by rfl

/-- The empty parallel queue configuration has zero quadratic energy. -/
@[simp, grind =] lemma parallelQueueEnergy_zero :
    parallelQueueEnergy (0 : ι → ℕ) = 0 := by simp [parallelQueueEnergy_def]

/-- Nonnegativity `0 ≤ parallelQueueEnergy x` for every `x : ι → ℕ`. -/
theorem parallelQueueEnergy_nonneg (x : ι → ℕ) : 0 ≤ parallelQueueEnergy x :=
  sum_nonneg fun i _ ↦ sq_nonneg (x i : ℝ)

/-- Quadratic energy increment under `PaperLib.ProbabilityTheory.parallelPostArrival`. -/
lemma parallelQueueEnergy_parallelPostArrival (x : ι → ℕ) (arr : ι → Bool) :
    parallelQueueEnergy (parallelPostArrival x arr) - parallelQueueEnergy x =
      ∑ i : ι, if arr i then 2 * (x i : ℝ) + 1 else 0 := by
  rw [parallelQueueEnergy_def, parallelQueueEnergy_def, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_; rw [parallelPostArrival_apply]; cases arr i <;>
    [simp; (simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring)]

/-- Finite set `{i : ι | 0 < x i}` of active (nonempty) queues in configuration `x : ι → ℕ`. -/
def parallelQueueActive (x : ι → ℕ) : Finset ι := univ.filter (fun i ↦ 0 < x i)

/-- Definitional equation for `PaperLib.ProbabilityTheory.parallelQueueActive`. -/
lemma parallelQueueActive_def (x : ι → ℕ) :
    parallelQueueActive x = univ.filter (fun i ↦ 0 < x i) := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.parallelQueueActive`. -/
@[simp, grind =] lemma mem_parallelQueueActive_iff {x : ι → ℕ} {i : ι} :
    i ∈ parallelQueueActive x ↔ 0 < x i := by simp [parallelQueueActive_def]

/-- No queues are active in the empty configuration. -/
@[simp, grind =] lemma parallelQueueActive_zero : parallelQueueActive (0 : ι → ℕ) = ∅ := by
  ext i; simp

/-- The active queue set is empty if and only if the configuration is identically zero. -/
@[simp, grind =] lemma parallelQueueActive_eq_empty_iff {x : ι → ℕ} :
    parallelQueueActive x = ∅ ↔ x = 0 := by simp [Finset.ext_iff, funext_iff]

/-- The active queue set is nonempty if and only if the configuration is nonzero. -/
@[simp, grind =] lemma parallelQueueActive_nonempty_iff {x : ι → ℕ} :
    (parallelQueueActive x).Nonempty ↔ x ≠ 0 := by
  rw [nonempty_iff_ne_empty, Ne, parallelQueueActive_eq_empty_iff]

/-- Cardinality of `PaperLib.ProbabilityTheory.parallelQueueActive` is bounded by
`Fintype.card ι`. -/
lemma card_parallelQueueActive_le (x : ι → ℕ) : (parallelQueueActive x).card ≤ Fintype.card ι :=
  card_filter_le univ _

/-- All queues are active if and only if every coordinate of `x` is strictly positive. -/
lemma card_parallelQueueActive_eq_card_iff {x : ι → ℕ} :
    (parallelQueueActive x).card = Fintype.card ι ↔ ∀ i, 0 < x i := by
  rw [parallelQueueActive_def, ← card_univ, card_filter_eq_iff]; simp

/-- Service-eligible queues `{i : ι | conn i = true ∧ 0 < z i}` for post-arrival vector `z`. -/
def lqfEligibleQueues (z : ι → ℕ) (conn : ι → Bool) : Finset ι :=
  univ.filter (fun i ↦ conn i = true ∧ 0 < z i)

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfEligibleQueues`. -/
lemma lqfEligibleQueues_def (z : ι → ℕ) (conn : ι → Bool) :
    lqfEligibleQueues z conn = univ.filter (fun i ↦ conn i = true ∧ 0 < z i) := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.lqfEligibleQueues`. -/
@[grind =] lemma mem_lqfEligibleQueues_iff {z : ι → ℕ} {conn : ι → Bool} {i : ι} :
    i ∈ lqfEligibleQueues z conn ↔ conn i = true ∧ 0 < z i := by simp [lqfEligibleQueues_def]

/-- No queues are eligible for service when the post-arrival state is zero. -/
@[simp, grind =] lemma lqfEligibleQueues_zero (conn : ι → Bool) :
    lqfEligibleQueues (0 : ι → ℕ) conn = ∅ := by
  ext i; simp [mem_lqfEligibleQueues_iff]

/-- No queues are eligible when every channel is disconnected. -/
@[simp, grind =] lemma lqfEligibleQueues_false (z : ι → ℕ) :
    lqfEligibleQueues z (fun _ ↦ false) = ∅ := by
  ext i; simp [mem_lqfEligibleQueues_iff]

/-- When every channel is connected, the eligible set equals `parallelQueueActive z`. -/
@[simp, grind =] lemma lqfEligibleQueues_true (z : ι → ℕ) :
    lqfEligibleQueues z (fun _ ↦ true) = parallelQueueActive z := by
  ext i; simp [mem_lqfEligibleQueues_iff]

/-- Subset of `lqfEligibleQueues z conn` attaining maximum queue length among eligible queues. -/
def lqfMaxEligibleQueues (z : ι → ℕ) (conn : ι → Bool) : Finset ι :=
  (lqfEligibleQueues z conn).filter (fun i ↦ ∀ j ∈ lqfEligibleQueues z conn, z j ≤ z i)

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfMaxEligibleQueues`. -/
lemma lqfMaxEligibleQueues_def (z : ι → ℕ) (conn : ι → Bool) :
    lqfMaxEligibleQueues z conn =
      (lqfEligibleQueues z conn).filter (fun i ↦ ∀ j ∈ lqfEligibleQueues z conn, z j ≤ z i) := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.lqfMaxEligibleQueues`. -/
@[grind =] lemma mem_lqfMaxEligibleQueues_iff {z : ι → ℕ} {conn : ι → Bool} {i : ι} :
    i ∈ lqfMaxEligibleQueues z conn ↔
      i ∈ lqfEligibleQueues z conn ∧ ∀ j ∈ lqfEligibleQueues z conn, z j ≤ z i := by
  simp [lqfMaxEligibleQueues_def]

/-- Maximum-length eligible queues exist if and only if some queue is eligible. -/
lemma lqfMaxEligibleQueues_nonempty_iff {z : ι → ℕ} {conn : ι → Bool} :
    (lqfMaxEligibleQueues z conn).Nonempty ↔ (lqfEligibleQueues z conn).Nonempty :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i, (mem_lqfMaxEligibleQueues_iff.mp hi).1⟩, fun h ↦
    let ⟨i, hi, hmax⟩ := exists_max_image (lqfEligibleQueues z conn) z h
    ⟨i, mem_lqfMaxEligibleQueues_iff.mpr ⟨hi, hmax⟩⟩⟩

/-- The maximum-length eligible set is empty if and only if the eligible set is empty. -/
@[simp, grind =] lemma lqfMaxEligibleQueues_eq_empty_iff {z : ι → ℕ} {conn : ι → Bool} :
    lqfMaxEligibleQueues z conn = ∅ ↔ lqfEligibleQueues z conn = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, lqfMaxEligibleQueues_nonempty_iff]

/-- Any queue in `PaperLib.ProbabilityTheory.lqfMaxEligibleQueues` dominates every connected
queue. -/
lemma le_of_mem_lqfMaxEligibleQueues {z : ι → ℕ} {conn : ι → Bool} {i j : ι}
    (hi : i ∈ lqfMaxEligibleQueues z conn) (hj : conn j = true) : z j ≤ z i :=
  (Nat.eq_zero_or_pos (z j)).elim (by omega) fun hzj ↦
    (mem_lqfMaxEligibleQueues_iff.mp hi).2 j (mem_lqfEligibleQueues_iff.mpr ⟨hj, hzj⟩)

/-- Product Bernoulli weight on the slot innovation space `((ι → Bool) × (ι → Bool) × Bool)`. -/
def lqfSlotWeight (p c q : ℝ) (ω : (ι → Bool) × (ι → Bool) × Bool) : ℝ :=
  (∏ i : ι, bernoulliBoolWeight p (ω.1 i)) *
    (∏ i : ι, bernoulliBoolWeight c (ω.2.1 i)) * bernoulliBoolWeight q ω.2.2

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfSlotWeight`. -/
lemma lqfSlotWeight_def (p c q : ℝ) :
    lqfSlotWeight (ι := ι) p c q = fun ω ↦ (∏ i : ι, bernoulliBoolWeight p (ω.1 i)) *
      (∏ i : ι, bernoulliBoolWeight c (ω.2.1 i)) * bernoulliBoolWeight q ω.2.2 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.lqfSlotWeight` on an explicit innovation triple. -/
@[simp, grind =] lemma lqfSlotWeight_mk (p c q : ℝ) (arr conn : ι → Bool) (serv : Bool) :
    lqfSlotWeight p c q (arr, conn, serv) = (∏ i : ι, bernoulliBoolWeight p (arr i)) *
      (∏ i : ι, bernoulliBoolWeight c (conn i)) * bernoulliBoolWeight q serv := by rfl

/-- Nonnegativity of `lqfSlotWeight p c q ω` for `p, c, q ∈ Set.Icc 0 1`. -/
theorem lqfSlotWeight_nonneg {p c q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ω : (ι → Bool) × (ι → Bool) × Bool) : 0 ≤ lqfSlotWeight p c q ω :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ ↦ bernoulliBoolWeight_nonneg hp (ω.1 i))
    (prod_nonneg fun i _ ↦ bernoulliBoolWeight_nonneg hc (ω.2.1 i)))
    (bernoulliBoolWeight_nonneg hq ω.2.2)

/-- Total mass identity `∑ ω, lqfSlotWeight p c q ω = 1`. -/
@[simp, grind =] theorem sum_lqfSlotWeight [DecidableEq ι] (p c q : ℝ) :
    (∑ ω : (ι → Bool) × (ι → Bool) × Bool, lqfSlotWeight p c q ω) = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, lqfSlotWeight_mk, ← mul_sum,
    sum_bernoulliBoolWeight, mul_one, ← mul_sum, sum_prod_bernoulliBoolWeight, mul_one,
    sum_prod_bernoulliBoolWeight]

end ObservablesAndEligibleQueues
section LqfServiceStepAndTransitionKernel

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Deterministic LQF queue selector choosing `Finset.min'` of `lqfMaxEligibleQueues z conn`. -/
def lqfSelectedQueue (z : ι → ℕ) (conn : ι → Bool) : Option ι :=
  if h : (lqfMaxEligibleQueues z conn).Nonempty then some ((lqfMaxEligibleQueues z conn).min' h)
  else none

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfSelectedQueue`. -/
lemma lqfSelectedQueue_def (z : ι → ℕ) (conn : ι → Bool) :
    lqfSelectedQueue z conn = if h : (lqfMaxEligibleQueues z conn).Nonempty then
      some ((lqfMaxEligibleQueues z conn).min' h) else none := by rfl

/-- No queue is selected if and only if no queue is eligible for service. -/
@[simp, grind =] lemma lqfSelectedQueue_eq_none_iff {z : ι → ℕ} {conn : ι → Bool} :
    lqfSelectedQueue z conn = none ↔ lqfEligibleQueues z conn = ∅ := by
  rw [lqfSelectedQueue_def]; split_ifs with h
  · simp [nonempty_iff_ne_empty.mp (lqfMaxEligibleQueues_nonempty_iff.mp h)]
  · simp only [true_iff]; rwa [← not_nonempty_iff_eq_empty, ← lqfMaxEligibleQueues_nonempty_iff]

/-- Characterization of `lqfSelectedQueue z conn = some i` as the minimum-index maximum eligible
queue. -/
@[grind =] lemma lqfSelectedQueue_eq_some_iff {z : ι → ℕ} {conn : ι → Bool} {i : ι} :
    lqfSelectedQueue z conn = some i ↔
      i ∈ lqfMaxEligibleQueues z conn ∧ ∀ j ∈ lqfMaxEligibleQueues z conn, i ≤ j := by
  rw [lqfSelectedQueue_def]; split_ifs with h
  · simp only [Option.some.injEq]; exact ⟨fun hi ↦ hi ▸ ⟨min'_mem _ h, fun j hj ↦ min'_le _ j hj⟩,
      fun ⟨hi, hle⟩ ↦ le_antisymm (min'_le _ i hi) (hle _ (min'_mem _ h))⟩
  · simp only [false_iff, not_and]; exact fun hi _ ↦ h ⟨i, hi⟩

/-- The LQF-selected queue belongs to `PaperLib.ProbabilityTheory.lqfMaxEligibleQueues`. -/
lemma mem_lqfMaxEligibleQueues_of_lqfSelectedQueue_eq_some {z : ι → ℕ} {conn : ι → Bool} {i : ι}
    (h : lqfSelectedQueue z conn = some i) : i ∈ lqfMaxEligibleQueues z conn :=
  (lqfSelectedQueue_eq_some_iff.mp h).1

/-- LQF service step decrementing `lqfSelectedQueue z conn` by `1` when `serv = true`. -/
def lqfServiceStep (z : ι → ℕ) (conn : ι → Bool) (serv : Bool) : ι → ℕ :=
  match serv, lqfSelectedQueue z conn with
  | true, some istar => Function.update z istar (z istar - 1)
  | _, _ => z

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfServiceStep`. -/
lemma lqfServiceStep_def (z : ι → ℕ) (conn : ι → Bool) (serv : Bool) :
    lqfServiceStep z conn serv = match serv, lqfSelectedQueue z conn with
      | true, some istar => Function.update z istar (z istar - 1)
      | _, _ => z := by rfl

/-- Without a service completion (`serv = false`), `PaperLib.ProbabilityTheory.lqfServiceStep` is
the identity. -/
@[simp, grind =] lemma lqfServiceStep_false (z : ι → ℕ) (conn : ι → Bool) :
    lqfServiceStep z conn false = z := by rfl

/-- When no queue is selected, `PaperLib.ProbabilityTheory.lqfServiceStep` leaves the state
unchanged. -/
lemma lqfServiceStep_of_eq_none {z : ι → ℕ} {conn : ι → Bool}
    (h : lqfSelectedQueue z conn = none) (serv : Bool) : lqfServiceStep z conn serv = z := by
  cases serv <;> simp [lqfServiceStep_def, h]

/-- Explicit coordinate update of `PaperLib.ProbabilityTheory.lqfServiceStep` when `serv = true`
and queue `istar` is selected. -/
lemma lqfServiceStep_true_of_eq_some {z : ι → ℕ} {conn : ι → Bool} {istar : ι}
    (h : lqfSelectedQueue z conn = some istar) :
    lqfServiceStep z conn true = Function.update z istar (z istar - 1) := by
  simp [lqfServiceStep_def, h]

/-- Total backlog change under `PaperLib.ProbabilityTheory.lqfServiceStep`. -/
lemma parallelQueueBacklog_lqfServiceStep (z : ι → ℕ) (conn : ι → Bool) (serv : Bool) :
    parallelQueueBacklog (lqfServiceStep z conn serv) = parallelQueueBacklog z -
      if serv = true ∧ (lqfEligibleQueues z conn).Nonempty then 1 else 0 := by
  cases serv; · simp
  rcases hsel : lqfSelectedQueue z conn with _ | istar
  · simp [lqfServiceStep_of_eq_none hsel, lqfSelectedQueue_eq_none_iff.mp hsel]
  · have hmem := (mem_lqfMaxEligibleQueues_iff.mp
      (mem_lqfMaxEligibleQueues_of_lqfSelectedQueue_eq_some hsel)).1
    have hne : (lqfEligibleQueues z conn).Nonempty := ⟨istar, hmem⟩
    rw [lqfServiceStep_true_of_eq_some hsel]
    simp only [true_and, hne, ↓reduceIte, parallelQueueBacklog_def,
      show (fun j ↦ (Function.update z istar (z istar - 1) j : ℝ)) =
          Function.update (fun j ↦ (z j : ℝ)) istar ((z istar - 1 : ℕ) : ℝ) from
        Function.comp_update Nat.cast z istar _,
      sum_update_of_mem (mem_univ istar),
      Nat.cast_sub (mem_lqfEligibleQueues_iff.mp hmem).2, Nat.cast_one]
    rw [sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ istar) (fun j ↦ (z j : ℝ))]; ring

/-- One-slot deterministic state transition under innovation `ω = (arr, conn, serv)`. -/
def lqfSlotStep (x : ι → ℕ) (ω : (ι → Bool) × (ι → Bool) × Bool) : ι → ℕ :=
  lqfServiceStep (parallelPostArrival x ω.1) ω.2.1 ω.2.2

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfSlotStep`. -/
lemma lqfSlotStep_def (x : ι → ℕ) (ω : (ι → Bool) × (ι → Bool) × Bool) :
    lqfSlotStep x ω = lqfServiceStep (parallelPostArrival x ω.1) ω.2.1 ω.2.2 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.lqfSlotStep` on an explicit innovation triple. -/
@[simp, grind =] lemma lqfSlotStep_mk (x : ι → ℕ) (arr conn : ι → Bool) (serv : Bool) :
    lqfSlotStep x (arr, conn, serv) = lqfServiceStep (parallelPostArrival x arr) conn serv := by rfl

/-- One-slot total backlog increment under `PaperLib.ProbabilityTheory.lqfSlotStep`. -/
lemma parallelQueueBacklog_lqfSlotStep (x : ι → ℕ) (arr conn : ι → Bool) (serv : Bool) :
    parallelQueueBacklog (lqfSlotStep x (arr, conn, serv)) - parallelQueueBacklog x =
      (∑ i : ι, if arr i then (1 : ℝ) else 0) -
        if serv = true ∧ (lqfEligibleQueues (parallelPostArrival x arr) conn).Nonempty
        then 1 else 0 := by
  rw [lqfSlotStep_mk, parallelQueueBacklog_lqfServiceStep, parallelQueueBacklog_parallelPostArrival]
  ring

/-- Uniform one-slot backlog increment bound `|L(lqfSlotStep x ω) - L(x)| ≤ Fintype.card ι`. -/
lemma abs_parallelQueueBacklog_lqfSlotStep_sub_le (x : ι → ℕ)
    (ω : (ι → Bool) × (ι → Bool) × Bool) :
    |parallelQueueBacklog (lqfSlotStep x ω) - parallelQueueBacklog x| ≤ (Fintype.card ι : ℝ) := by
  rcases ω with ⟨arr, conn, serv⟩; rw [parallelQueueBacklog_lqfSlotStep, abs_le]
  have harr_nn : 0 ≤ ∑ i : ι, if arr i then (1 : ℝ) else 0 :=
    sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have harr_le : (∑ i : ι, if arr i then (1 : ℝ) else 0) ≤ (Fintype.card ι : ℝ) :=
    (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by split_ifs <;> norm_num).trans_eq (by simp)
  refine ⟨?_, by split_ifs <;> linarith⟩; split_ifs with h
  · obtain ⟨i, _⟩ := h.2
    linarith [show (1 : ℝ) ≤ (Fintype.card ι : ℝ) by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩]
  · linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

/-- Transition weights `P^{\mathrm{LQF}}_{p, c, q}` via
`ProbabilityTheory.innovationTransition`. -/
noncomputable def lqfParallelTransition (p c q : ℝ) : (ι → ℕ) → (ι → ℕ) → ℝ :=
  innovationTransition (lqfSlotStep (ι := ι)) (lqfSlotWeight p c q)

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfParallelTransition`. -/
lemma lqfParallelTransition_def (p c q : ℝ) : lqfParallelTransition (ι := ι) p c q =
    innovationTransition (lqfSlotStep (ι := ι)) (lqfSlotWeight p c q) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.lqfParallelTransition` as an innovation
sum. -/
@[grind =] lemma lqfParallelTransition_apply (p c q : ℝ) (x y : ι → ℕ) :
    lqfParallelTransition p c q x y = ∑ ω : (ι → Bool) × (ι → Bool) × Bool,
      if lqfSlotStep x ω = y then lqfSlotWeight p c q ω else 0 := by
  rw [lqfParallelTransition_def, innovationTransition_eq_sum_ite]

/-- Nonnegativity of `lqfParallelTransition p c q x y` for `p, c, q ∈ Set.Icc 0 1`. -/
theorem lqfParallelTransition_nonneg {p c q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (x y : ι → ℕ) :
    0 ≤ lqfParallelTransition p c q x y :=
  innovationTransition_nonneg (lqfSlotWeight_nonneg hp hc hq) x y

/-- Row-sum `HasSum` identity `HasSum (lqfParallelTransition p c q x) 1`. -/
theorem hasSum_lqfParallelTransition (p c q : ℝ) (x : ι → ℕ) :
    HasSum (lqfParallelTransition p c q x) 1 := by
  simpa only [lqfParallelTransition_def, sum_lqfSlotWeight] using
    hasSum_innovationTransition (lqfSlotStep (ι := ι)) (lqfSlotWeight p c q) x

/-- Every row of `lqfParallelTransition p c q` sums to `1`. -/
theorem tsum_lqfParallelTransition (p c q : ℝ) (x : ι → ℕ) :
    (∑' y : ι → ℕ, lqfParallelTransition p c q x y) = 1 :=
  (hasSum_lqfParallelTransition p c q x).tsum_eq

/-- Canonical countable-state Markov kernel `Kernel (ι → ℕ) (ι → ℕ)` via
`ProbabilityTheory.innovationKernel`. -/
noncomputable def lqfParallelKernel (p c q : unitInterval) : Kernel (ι → ℕ) (ι → ℕ) :=
  innovationKernel (lqfSlotStep (ι := ι)) (lqfSlotWeight (p : ℝ) (c : ℝ) (q : ℝ))
    ⟨lqfSlotWeight_nonneg p.2 c.2 q.2, sum_lqfSlotWeight p c q⟩

/-- Definitional equation for `PaperLib.ProbabilityTheory.lqfParallelKernel`. -/
lemma lqfParallelKernel_def (p c q : unitInterval) : lqfParallelKernel (ι := ι) p c q =
    innovationKernel (lqfSlotStep (ι := ι)) (lqfSlotWeight (p : ℝ) (c : ℝ) (q : ℝ))
      ⟨lqfSlotWeight_nonneg p.2 c.2 q.2, sum_lqfSlotWeight p c q⟩ := by rfl

/-- `lqfParallelKernel p c q` is a Markov kernel on `ι → ℕ`. -/
instance instIsMarkovKernelLqfParallelKernel (p c q : unitInterval) :
    IsMarkovKernel (lqfParallelKernel (ι := ι) p c q) :=
  inferInstanceAs (IsMarkovKernel (innovationKernel _ _ _))

/-- Singleton extended-real mass of `PaperLib.ProbabilityTheory.lqfParallelKernel` at
`(x, {y})`. -/
@[simp, grind =] theorem lqfParallelKernel_apply_singleton (p c q : unitInterval) (x y : ι → ℕ) :
    lqfParallelKernel p c q x {y} = ENNReal.ofReal (lqfParallelTransition p c q x y) := by
  rw [lqfParallelKernel_def, innovationKernel_apply_singleton, lqfParallelTransition_def]

/-- Singleton real mass of `PaperLib.ProbabilityTheory.lqfParallelKernel` at `(x, {y})`. -/
@[simp, grind =] theorem lqfParallelKernel_real_singleton (p c q : unitInterval) (x y : ι → ℕ) :
    (lqfParallelKernel p c q x).real {y} = lqfParallelTransition p c q x y := by
  rw [lqfParallelKernel_def, innovationKernel_real_singleton, lqfParallelTransition_def]

/-- Product measurability of `lqfParallelTransition p c q` in the arrival parameter `p : ℝ`. -/
@[fun_prop] theorem measurable_lqfParallelTransition (c q : ℝ) :
    Measurable (fun p : ℝ ↦ lqfParallelTransition (ι := ι) p c q) := by
  rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro y
  simp only [lqfParallelTransition_apply]; refine Finset.measurable_sum univ fun ω _ ↦ ?_
  by_cases h : lqfSlotStep x ω = y
  · simp only [h, ↓reduceIte, lqfSlotWeight_def]
    refine ((Finset.measurable_prod univ fun i _ ↦ ?_).mul measurable_const).mul measurable_const
    cases ω.1 i <;> simp only [bernoulliBoolWeight_false, bernoulliBoolWeight_true] <;> fun_prop
  · simp only [h, ↓reduceIte]; exact measurable_const

private lemma exists_lqfSlotStep_eq_of_lqfParallelTransition_pos {p c q : ℝ} {x y : ι → ℕ}
    (hpos : 0 < lqfParallelTransition p c q x y) :
    ∃ ω : (ι → Bool) × (ι → Bool) × Bool, 0 < lqfSlotWeight p c q ω ∧ lqfSlotStep x ω = y := by
  rw [lqfParallelTransition_apply] at hpos
  obtain ⟨ω, -, hω⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt hpos)
  split_ifs at hω with h
  · exact ⟨ω, hω, h⟩
  · exact absurd hω (lt_irrefl 0)

/-- Uniform one-step `ℓ¹` backlog increment bound for positive-weight transitions. -/
theorem abs_parallelQueueBacklog_sub_le_card_of_lqfParallelTransition_pos {p c q : ℝ}
    {x y : ι → ℕ} (hpos : 0 < lqfParallelTransition p c q x y) :
    |parallelQueueBacklog y - parallelQueueBacklog x| ≤ (Fintype.card ι : ℝ) :=
  let ⟨ω, _, hω⟩ := exists_lqfSlotStep_eq_of_lqfParallelTransition_pos hpos
  hω ▸ abs_parallelQueueBacklog_lqfSlotStep_sub_le x ω

/-- Coordinatewise skip-free increment bound `|(y i : ℝ) - x i| ≤ 1` for positive transitions. -/
theorem abs_coord_sub_le_one_of_lqfParallelTransition_pos {p c q : ℝ} {x y : ι → ℕ}
    (hpos : 0 < lqfParallelTransition p c q x y) (i : ι) : |(y i : ℝ) - (x i : ℝ)| ≤ 1 := by
  obtain ⟨⟨arr, conn, serv⟩, _, rfl⟩ := exists_lqfSlotStep_eq_of_lqfParallelTransition_pos hpos
  rw [lqfSlotStep_mk]
  by_cases hsame : lqfServiceStep (parallelPostArrival x arr) conn serv i =
      parallelPostArrival x arr i
  · rw [hsame, parallelPostArrival_apply]; cases arr i <;> simp
  · cases serv; · exact absurd rfl hsame
    rcases hsel : lqfSelectedQueue (parallelPostArrival x arr) conn with _ | istar
    · exact absurd (congrFun (lqfServiceStep_of_eq_none hsel true) i) hsame
    · rw [lqfServiceStep_true_of_eq_some hsel] at hsame ⊢
      obtain rfl : i = istar := by by_contra hne; exact hsame (Function.update_of_ne hne _ _)
      have hpos_z := (mem_lqfEligibleQueues_iff.mp (mem_lqfMaxEligibleQueues_iff.mp
        (mem_lqfMaxEligibleQueues_of_lqfSelectedQueue_eq_some hsel)).1).2
      rw [Function.update_self]; rw [parallelPostArrival_apply] at hpos_z ⊢
      rcases harr : arr i with _ | _
      · rw [harr] at hpos_z; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpos_z ⊢
        rw [Nat.cast_sub hpos_z, Nat.cast_one, abs_le]; constructor <;> linarith
      · simp

private lemma reaches_lqfParallelKernel_of_lqfSlotStep_eq {p c q : unitInterval} {x y : ι → ℕ}
    {ω₀ : (ι → Bool) × (ι → Bool) × Bool} (hstep : lqfSlotStep x ω₀ = y)
    (hw : 0 < lqfSlotWeight (p : ℝ) (c : ℝ) (q : ℝ) ω₀) :
    (lqfParallelKernel p c q).Reaches x y := by
  refine Kernel.reaches_of_pos ?_
  rw [lqfParallelKernel_apply_singleton, ENNReal.ofReal_pos, lqfParallelTransition_apply]
  refine lt_of_lt_of_le (by simpa only [hstep, ↓reduceIte] using hw)
    (single_le_sum (fun ω _ ↦ ?_) (mem_univ ω₀))
  split_ifs <;> [exact lqfSlotWeight_nonneg p.2 c.2 q.2 _; exact le_rfl]

/-- Idle self-loop lower bound `(1 - p) ^ Fintype.card ι ≤ lqfParallelTransition p c q 0 0`. -/
theorem le_lqfParallelTransition_zero_zero {p c q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (1 - p) ^ Fintype.card ι ≤ lqfParallelTransition (ι := ι) p c q 0 0 := by
  rw [lqfParallelTransition_apply, Fintype.sum_prod_type]
  have hstep0 : ∀ (conn : ι → Bool) (serv : Bool),
      lqfSlotStep (0 : ι → ℕ) (fun _ ↦ false, conn, serv) = 0 := fun conn serv ↦ by
    rw [lqfSlotStep_mk, parallelPostArrival_false]
    exact lqfServiceStep_of_eq_none (lqfSelectedQueue_eq_none_iff.mpr (lqfEligibleQueues_zero _)) _
  have hsub : (1 - p) ^ Fintype.card ι = ∑ conn : ι → Bool, ∑ serv : Bool,
      if lqfSlotStep (0 : ι → ℕ) (fun _ ↦ false, conn, serv) = 0 then
        lqfSlotWeight p c q (fun _ ↦ false, conn, serv) else 0 := by
    simp_rw [hstep0, ite_true, lqfSlotWeight_mk, bernoulliBoolWeight_false, prod_const, card_univ,
      ← mul_sum, sum_bernoulliBoolWeight, mul_one, ← mul_sum, sum_prod_bernoulliBoolWeight, mul_one]
  rw [hsub]; simp_rw [Fintype.sum_prod_type]
  refine single_le_sum (f := fun arr : ι → Bool ↦ ∑ conn : ι → Bool, ∑ serv : Bool,
    if lqfSlotStep (0 : ι → ℕ) (arr, conn, serv) = 0 then
      lqfSlotWeight p c q (arr, conn, serv) else 0)
    (fun arr _ ↦ sum_nonneg fun conn _ ↦ sum_nonneg fun serv _ ↦ ?_) (mem_univ (fun _ : ι ↦ false))
  split_ifs <;> [exact lqfSlotWeight_nonneg hp hc hq _; exact le_rfl]

/-- Positivity `0 < lqfParallelTransition p c q 0 0` for `p ∈ Set.Ico 0 1`, `c, q ∈ Set.Icc 0 1`. -/
theorem lqfParallelTransition_zero_zero_pos {p c q : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 < lqfParallelTransition (ι := ι) p c q 0 0 :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hp.2) (Fintype.card ι))
    (le_lqfParallelTransition_zero_zero ⟨hp.1, hp.2.le⟩ hc hq)

private lemma reaches_lqf_to_zero {p c q : unitInterval} (hp1 : (p : ℝ) < 1)
    (hc0 : 0 < (c : ℝ)) (hq0 : 0 < (q : ℝ)) :
    ∀ (n : ℕ) (x : ι → ℕ), (∑ i : ι, x i) = n → (lqfParallelKernel p c q).Reaches x 0
  | 0, x, hx => by
    obtain rfl : x = 0 := funext fun i ↦ (sum_eq_zero_iff.mp hx) i (mem_univ i)
    exact Kernel.Reaches.refl (0 : ι → ℕ)
  | n + 1, x, hx => by
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    let ω₀ : (ι → Bool) × (ι → Bool) × Bool := (fun _ ↦ false, fun _ ↦ true, true)
    let x' := lqfSlotStep x ω₀
    have hw : 0 < lqfSlotWeight (p : ℝ) (c : ℝ) (q : ℝ) ω₀ := by
      simp only [ω₀, lqfSlotWeight_mk, bernoulliBoolWeight_false, bernoulliBoolWeight_true,
        prod_const, card_univ]
      exact mul_pos (mul_pos (pow_pos (sub_pos.mpr hp1) _) (pow_pos hc0 _)) hq0
    have h1 : parallelQueueBacklog x' - parallelQueueBacklog x = -1 := by
      simpa [x', ω₀, hx_ne] using
        parallelQueueBacklog_lqfSlotStep x (fun _ ↦ false) (fun _ ↦ true) true
    rw [parallelQueueBacklog_eq_natCast_sum x', parallelQueueBacklog_eq_natCast_sum x, hx,
      Nat.cast_add, Nat.cast_one] at h1
    have hx' : (∑ i, x' i) = n := by exact_mod_cast (show ((∑ i, x' i : ℕ) : ℝ) = n by linarith)
    exact (reaches_lqfParallelKernel_of_lqfSlotStep_eq (x := x) (y := x') rfl hw).trans
      (reaches_lqf_to_zero hp1 hc0 hq0 n x' hx')

private lemma reaches_lqf_from_zero {p c q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hc0 : 0 < (c : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∀ (n : ℕ) (y : ι → ℕ), (∑ i : ι, y i) = n → (lqfParallelKernel p c q).Reaches 0 y
  | 0, y, hy => by
    obtain rfl : y = 0 := funext fun i ↦ (sum_eq_zero_iff.mp hy) i (mem_univ i)
    exact Kernel.Reaches.refl (0 : ι → ℕ)
  | n + 1, y, hy => by
    obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero (hy.trans_ne (Nat.succ_ne_zero n))
    let y' : ι → ℕ := Function.update y i₀ (y i₀ - 1)
    have hsum_y' : (∑ i : ι, y' i) = n := by
      have h1 : (∑ i : ι, y' i) = y i₀ - 1 + ∑ i ∈ univ \ {i₀}, y i :=
        sum_update_of_mem (mem_univ i₀) y (y i₀ - 1)
      have h2 := sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i₀) y
      omega
    let ω₁ : (ι → Bool) × (ι → Bool) × Bool := (fun i ↦ decide (i = i₀), fun _ ↦ true, false)
    have hstep_eq : lqfSlotStep y' ω₁ = y := by
      ext j; simp only [ω₁, lqfSlotStep_mk, lqfServiceStep_false, parallelPostArrival_apply, y']
      by_cases hj : j = i₀
      · subst hj; simp only [Function.update_self, decide_true, ↓reduceIte]; omega
      · simp [hj]
    have hw : 0 < lqfSlotWeight (p : ℝ) (c : ℝ) (q : ℝ) ω₁ := by
      simp only [ω₁, lqfSlotWeight_mk, bernoulliBoolWeight_false]
      refine mul_pos (mul_pos (prod_pos fun i _ ↦ ?_) (prod_pos fun _ _ ↦ by simpa using hc0))
        (sub_pos.mpr hq1)
      by_cases hi : i = i₀ <;> simp [hi, hp0, sub_pos.mpr hp1]
    exact (reaches_lqf_from_zero hp0 hp1 hc0 hq1 n y' hsum_y').trans
      (reaches_lqfParallelKernel_of_lqfSlotStep_eq hstep_eq hw)

/-- Counting-measure irreducibility of `lqfParallelKernel p c q` for `p, q ∈ (0, 1)`, `0 < c`. -/
theorem isIrreducible_lqfParallelKernel {p c q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hc0 : 0 < (c : ℝ)) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Kernel.IsIrreducible Measure.count (lqfParallelKernel (ι := ι) p c q) :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦
    (reaches_lqf_to_zero hp1 hc0 hq0 _ x rfl).trans (reaches_lqf_from_zero hp0 hp1 hc0 hq1 _ y rfl)

end LqfServiceStepAndTransitionKernel

/-- Existence and non-universality of counting-measure irreducibility for
`PaperLib.ProbabilityTheory.lqfParallelKernel` on `Fin 2`: irreducibility holds at
`p = c = q = 1 / 2` and fails when `p = 0`. -/
theorem exists_isIrreducible_and_not_isIrreducible_lqfParallelKernel :
    (∃ p c q : unitInterval,
      Kernel.IsIrreducible Measure.count (lqfParallelKernel (ι := Fin 2) p c q)) ∧
    ∃ p c q : unitInterval,
      ¬ Kernel.IsIrreducible Measure.count (lqfParallelKernel (ι := Fin 2) p c q) := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have h0 : 0 < (half : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have h1 : (half : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  refine ⟨⟨half, half, half, isIrreducible_lqfParallelKernel h0 h1 h0 h0 h1⟩, 0, half, half, ?_⟩
  intro hirr; let y₁ : Fin 2 → ℕ := fun _ ↦ 1
  have hy₁_ne : (0 : Fin 2 → ℕ) ≠ y₁ := fun h ↦ by simpa [y₁] using congrFun h 0
  obtain ⟨n, hn⟩ := (Kernel.reaches_def 0 y₁).mp
    (Kernel.isIrreducible_count_iff_forall_reaches.mp hirr 0 y₁)
  have hstep0 : ∀ z : Fin 2 → ℕ, z ≠ 0 →
      lqfParallelTransition (ι := Fin 2) ((0 : unitInterval) : ℝ) (half : ℝ) (half : ℝ) 0 z = 0 :=
    fun z hz ↦ by
      rw [lqfParallelTransition_apply]
      refine sum_eq_zero fun ⟨arr, conn, serv⟩ _ ↦ ite_eq_right_iff.mpr fun hstep ↦ ?_
      by_cases harr : arr = fun _ ↦ false
      · subst harr; rw [lqfSlotStep_mk, parallelPostArrival_false,
          lqfServiceStep_of_eq_none (lqfSelectedQueue_eq_none_iff.mpr (lqfEligibleQueues_zero _))]
          at hstep; exact False.elim (hz hstep.symm)
      · obtain ⟨i, hi⟩ : ∃ i : Fin 2, arr i = true := by
          by_contra hall; exact harr (funext fun i ↦ Bool.eq_false_iff.mpr (hall ⟨i, ·⟩))
        rw [lqfSlotWeight_mk, prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul, zero_mul]
  have hzero : ∀ k : ℕ, (lqfParallelKernel (ι := Fin 2) 0 half half ^ k) 0 {y₁} = 0 := fun k ↦ by
    induction k with
    | zero =>
      have hp0 : (lqfParallelKernel (ι := Fin 2) 0 half half ^ 0) = Kernel.id := rfl
      rw [hp0, Kernel.id_apply, Measure.dirac_apply' 0 (measurableSet_singleton y₁)]; simp [hy₁_ne]
    | succ k ih =>
      rw [Nat.add_comm k 1, Kernel.pow_add_apply_singleton, pow_one]
      have hterm : ∀ z : Fin 2 → ℕ, lqfParallelKernel 0 half half 0 {z} *
          (lqfParallelKernel 0 half half ^ k) z {y₁} = 0 := fun z ↦
        (eq_or_ne z 0).elim (fun h ↦ by simp [h, ih]) fun hz ↦ by
          rw [lqfParallelKernel_apply_singleton, hstep0 z hz, ENNReal.ofReal_zero, zero_mul]
      simp_rw [hterm, tsum_zero]
  exact hn.ne' (hzero n)

section SingleQueueBridge

variable {ι : Type*} [Fintype ι] [Unique ι] [LinearOrder ι]

/-- Single-queue bridge: on `[Unique ι]` at `c = 1`, `lqfParallelTransition` reduces to
`ProbabilityTheory.slottedBernoulliTransition`. -/
theorem lqfParallelTransition_unique_one (p q : ℝ) (x y : ι → ℕ) :
    lqfParallelTransition p 1 q x y =
      slottedBernoulliTransition p q (x default) (y default) := by
  -- Step 1: Identify `(ι → Bool)` with `Bool` and simplify the deterministic slot step at `c = 1`.
  have hfun : ∀ u v : ι → ℕ, u = v ↔ u default = v default := fun u v ↦
    (Equiv.funUnique ι ℕ).injective.eq_iff.symm
  let eB : Bool ≃ (ι → Bool) := (Equiv.funUnique ι Bool).symm
  have hprod : ∀ (r : ℝ) (b : Bool),
      (∏ i : ι, bernoulliBoolWeight r (eB b i)) = bernoulliBoolWeight r b := fun r b ↦ by
    rw [univ_unique, prod_singleton]; simp [eB]
  have hstep : ∀ a s : Bool, lqfSlotStep x (eB a, eB true, s) default =
      (x default + if a then 1 else 0) - if s then 1 else 0 := fun a s ↦ by
    have heB : ∀ b : Bool, eB b = fun _ ↦ b := fun b ↦ funext fun i ↦ by simp [eB]
    rw [lqfSlotStep_mk, heB, heB]; cases s; · simp [parallelPostArrival_apply]
    by_cases hpos : 0 < x default + if a then 1 else 0
    · have hmem : (default : ι) ∈
          lqfMaxEligibleQueues (parallelPostArrival x fun _ ↦ a) (fun _ ↦ true) :=
        mem_lqfMaxEligibleQueues_iff.mpr
          ⟨mem_lqfEligibleQueues_iff.mpr ⟨rfl, hpos⟩, fun j _ ↦ by rw [Unique.eq_default j]⟩
      rw [lqfServiceStep_true_of_eq_some (lqfSelectedQueue_eq_some_iff.mpr
        ⟨hmem, fun j _ ↦ by rw [Unique.eq_default j]⟩)]
      simp [parallelPostArrival_apply]
    · have hemp : lqfEligibleQueues (parallelPostArrival x fun _ ↦ a) (fun _ ↦ true) = ∅ := by
        ext j; rw [Unique.eq_default j, mem_lqfEligibleQueues_iff]
        simp [hpos, parallelPostArrival_apply]
      rw [lqfServiceStep_of_eq_none (lqfSelectedQueue_eq_none_iff.mpr hemp),
        parallelPostArrival_apply, Nat.eq_zero_of_not_pos hpos]; rfl
  -- Step 2: Collapse the innovation sum over `(a, conn, s)` using `w_1(false) = 0`.
  rw [lqfParallelTransition_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [← eB.sum_comp]; simp_rw [← eB.sum_comp, lqfSlotWeight_mk, hprod]; rw [Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, bernoulliBoolWeight_false 1, sub_self, mul_zero, zero_mul, ite_self,
    add_zero, bernoulliBoolWeight_true 1, mul_one, hfun, hstep]
  -- Step 3: Match boundary `x default = 0` and interior `x default = m + 1` rows against
  -- `slottedBernoulliTransition`.
  generalize y default = n; rcases hxd : x default with _ | m
  · rw [slottedBernoulliTransition_zero]; rcases n with _ | _ | k
    · norm_num [bernoulliBoolWeight_true, bernoulliBoolWeight_false]; ring
    · norm_num [bernoulliBoolWeight_true, bernoulliBoolWeight_false]
    · simp [show 0 ≠ k + 2 by omega]
  · rw [slottedBernoulliTransition_succ]
    simp only [Bool.false_eq_true, ↓reduceIte, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 + 0 - 1 = m by omega, Nat.sub_zero, add_zero, bernoulliBoolWeight_true,
      bernoulliBoolWeight_false]
    rcases eq_or_ne n m with h0 | h0
    · rw [h0]; simp only [↓reduceIte, show m + 1 ≠ m by omega, show m + 1 + 1 ≠ m by omega]; ring
    · rcases eq_or_ne n (m + 1) with h1 | h1
      · rw [h1]; simp only [↓reduceIte, show m ≠ m + 1 by omega, show m + 1 ≠ m by omega,
          show m + 1 + 1 ≠ m + 1 by omega]; ring
      · rcases eq_or_ne n (m + 2) with h2 | h2
        · rw [h2]; simp only [↓reduceIte, show m ≠ m + 2 by omega, show m + 1 ≠ m + 2 by omega,
            show m + 2 ≠ m by omega, show m + 2 ≠ m + 1 by omega]; ring
        · simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, show m + 1 + 1 ≠ n from Ne.symm h2]

end SingleQueueBridge

section BernoulliMarginals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_prod_bernoulliBoolWeight_mul_weighted_sum (p : ℝ) (α : ι → ℝ) :
    (∑ arr : ι → Bool, (∏ i : ι, bernoulliBoolWeight p (arr i)) *
        ∑ j : ι, if arr j then α j else 0) = p * ∑ j : ι, α j := by
  rw [mul_sum]; simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ arr : ι → Bool, (if arr j then α j else 0) =
      ∏ i : ι, if i = j then (if arr i then α j else 0) else 1 := fun arr ↦ by
    rw [prod_ite_eq']; simp
  simp_rw [h1]
  rw [sum_prod_bernoulliBoolWeight_mul_prod p
    (fun i b ↦ if i = j then (if b then α j else 0) else 1)]
  trans (∏ i : ι, if i = j then p * α j else 1)
  · exact prod_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [hij]
  · simp

private lemma sum_conn_serv_bernoulliBoolWeight_mul (p c q : ℝ) (F : (ι → Bool) → ℝ) :
    (∑ arr : ι → Bool, ∑ conn : ι → Bool, ∑ serv : Bool,
        (∏ i : ι, bernoulliBoolWeight p (arr i)) * (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          bernoulliBoolWeight q serv * F arr) =
      ∑ arr : ι → Bool, (∏ i : ι, bernoulliBoolWeight p (arr i)) * F arr := by
  refine sum_congr rfl fun arr _ ↦ ?_
  have h1 : ∀ conn : ι → Bool, (∑ serv : Bool,
      (∏ i : ι, bernoulliBoolWeight p (arr i)) * (∏ i : ι, bernoulliBoolWeight c (conn i)) *
        bernoulliBoolWeight q serv * F arr) = (∏ i : ι, bernoulliBoolWeight p (arr i)) * F arr *
      ∏ i : ι, bernoulliBoolWeight c (conn i) := fun conn ↦ by
    rw [Fintype.sum_bool]; simp only [bernoulliBoolWeight_true, bernoulliBoolWeight_false]; ring
  simp_rw [h1, ← mul_sum, sum_prod_bernoulliBoolWeight, mul_one]

private lemma sum_serv_bernoulliBoolWeight_mul (p c q : ℝ) (H : (ι → Bool) → (ι → Bool) → ℝ) :
    (∑ arr : ι → Bool, ∑ conn : ι → Bool, ∑ serv : Bool,
        (∏ i : ι, bernoulliBoolWeight p (arr i)) * (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          bernoulliBoolWeight q serv * if serv then H arr conn else 0) =
      q * ∑ arr : ι → Bool, ∑ conn : ι → Bool,
        (∏ i : ι, bernoulliBoolWeight p (arr i)) * (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          H arr conn := by
  rw [mul_sum]; refine sum_congr rfl fun arr _ ↦ ?_; rw [mul_sum]
  refine sum_congr rfl fun conn _ ↦ ?_; rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, bernoulliBoolWeight_true]; ring

private lemma sum_prod_lqfEligibleQueues_eq_empty (p c : ℝ) (x : ι → ℕ) :
    (∑ arr : ι → Bool, ∑ conn : ι → Bool,
        (∏ i : ι, bernoulliBoolWeight p (arr i)) * (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          if lqfEligibleQueues (parallelPostArrival x arr) conn = ∅ then (1 : ℝ) else 0) =
      (1 - c) ^ (parallelQueueActive x).card *
        (1 - p * c) ^ (Fintype.card ι - (parallelQueueActive x).card) := by
  have hind : ∀ arr conn : ι → Bool,
      (if lqfEligibleQueues (parallelPostArrival x arr) conn = ∅ then (1 : ℝ) else 0) =
        ∏ i : ι, if conn i = true ∧ 0 < parallelPostArrival x arr i then (0 : ℝ) else 1 := by
    intro arr conn; split_ifs with hemp
    · symm; refine prod_eq_one fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      have hnot : i ∉ lqfEligibleQueues (parallelPostArrival x arr) conn := by simp [hemp]
      exact False.elim (hnot (mem_lqfEligibleQueues_iff.mpr h))
    · obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hemp; symm
      exact prod_eq_zero (mem_univ i₀) (ite_eq_left_iff.mpr fun h ↦
        False.elim (h (mem_lqfEligibleQueues_iff.mp hi₀)))
  have h1 : ∀ arr : ι → Bool, (∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight p (arr i)) *
      (∏ i : ι, bernoulliBoolWeight c (conn i)) *
      if lqfEligibleQueues (parallelPostArrival x arr) conn = ∅ then (1 : ℝ) else 0) =
      (∏ i : ι, bernoulliBoolWeight p (arr i)) *
        ∏ i : ι, if 0 < x i + (if arr i then 1 else 0) then 1 - c else 1 := fun arr ↦ by
    simp_rw [hind, show ∀ a b d : ℝ, a * b * d = a * (b * d) from mul_assoc, ← mul_sum]
    rw [sum_prod_bernoulliBoolWeight_mul_prod c
      (fun i b ↦ if b = true ∧ 0 < parallelPostArrival x arr i then (0 : ℝ) else 1)]
    congr 1; refine prod_congr rfl fun i _ ↦ ?_
    rw [parallelPostArrival_apply]; by_cases hz : 0 < x i + (if arr i then 1 else 0) <;> simp [hz]
  simp_rw [h1]
  rw [sum_prod_bernoulliBoolWeight_mul_prod p
    (fun i b ↦ if 0 < x i + (if b then 1 else 0) then (1 - c : ℝ) else 1)]
  trans (∏ i : ι, if i ∈ parallelQueueActive x then 1 - c else 1 - p * c)
  · refine prod_congr rfl fun i _ ↦ ?_
    simp only [mem_parallelQueueActive_iff]; by_cases hxi : 0 < x i
    · simp only [hxi, Nat.add_pos_left hxi, ↓reduceIte]; ring
    · simp only [Nat.eq_zero_of_not_pos hxi, zero_add, Bool.false_eq_true, zero_lt_one,
        lt_self_iff_false, ↓reduceIte]
      ring
  · simp_rw [prod_ite, prod_const, filter_mem_eq_inter, univ_inter]; congr 2
    rw [show univ.filter (fun i ↦ i ∉ parallelQueueActive x) = (parallelQueueActive x)ᶜ by
      ext i; simp, card_compl]

private lemma sum_prod_bernoulliBoolWeight_lastAt (c : ℝ) {N : ℕ} (e : Fin N ≃ ι) (k : Fin N) :
    (∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
        if conn (e k) = true ∧ ∀ j : Fin N, k < j → conn (e j) = false then (1 : ℝ) else 0) =
      c * (1 - c) ^ (N - 1 - (k : ℕ)) := by
  let φ : ι → Bool → ℝ := fun i b ↦ if e.symm i = k then (if b then 1 else 0)
    else if k < e.symm i then (if b then 0 else 1) else 1
  have hind : ∀ conn : ι → Bool,
      (if conn (e k) = true ∧ ∀ j : Fin N, k < j → conn (e j) = false then (1 : ℝ) else 0) =
        ∏ i : ι, φ i (conn i) := fun conn ↦ by
    rw [← e.prod_comp]; simp only [φ, Equiv.symm_apply_apply]; split_ifs with hlast
    · symm; refine prod_eq_one fun j _ ↦ ?_
      rcases eq_or_ne j k with rfl | hjk; · simp [hlast.1]
      by_cases hlt : k < j <;> simp [hjk, hlt, hlast.2 j]
    · symm; by_cases hek : conn (e k) = true
      · have hnot : ¬ ∀ j : Fin N, k < j → conn (e j) = false := fun h2 ↦ hlast ⟨hek, h2⟩
        push Not at hnot; obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hnot
        exact prod_eq_zero (mem_univ j₀)
          (by simp [ne_of_gt hj₀_lt, hj₀_lt, Bool.eq_true_of_not_eq_false hj₀_ne])
      · exact prod_eq_zero (mem_univ k) (by simp [hek])
  simp_rw [hind]; rw [sum_prod_bernoulliBoolWeight_mul_prod c φ, ← e.prod_comp]
  have hfac : ∀ j : Fin N, (c * φ (e j) true + (1 - c) * φ (e j) false) =
      if j = k then c else if k < j then 1 - c else 1 := fun j ↦ by
    simp only [φ, Equiv.symm_apply_apply]; rcases eq_or_ne j k with rfl | hjk; · simp
    by_cases hlt : k < j <;> simp [hjk, hlt]
  simp_rw [hfac, prod_ite, prod_const]
  have hc1 : (univ.filter (fun j : Fin N ↦ j = k)).card = 1 := by
    rw [show univ.filter (fun j : Fin N ↦ j = k) = {k} by ext j; simp, card_singleton]
  have hc2 : (univ.filter (fun j : Fin N ↦ ¬ j = k)).filter (fun j ↦ k < j) = Finset.Ioi k := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_Ioi]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
  rw [hc1, hc2, Fin.card_Ioi, pow_one, one_pow, mul_one]

end BernoulliMarginals

section BacklogAndEnergyDrift

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Exact one-step conditional `ℓ¹` backlog drift of `lqfParallelTransition` at `x : ι → ℕ`. -/
theorem tsum_lqfParallelTransition_backlog_drift (p c q : ℝ) (x : ι → ℕ) :
    (∑' y : ι → ℕ, lqfParallelTransition p c q x y *
        (parallelQueueBacklog y - parallelQueueBacklog x)) =
      (Fintype.card ι : ℝ) * p - q * (1 - (1 - c) ^ (parallelQueueActive x).card *
        (1 - p * c) ^ (Fintype.card ι - (parallelQueueActive x).card)) := by
  rw [lqfParallelTransition_def,
    tsum_innovationTransition_mul _ _ (fun y ↦ parallelQueueBacklog y - parallelQueueBacklog x) x,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, lqfSlotWeight_mk, parallelQueueBacklog_lqfSlotStep, mul_sub,
    sum_sub_distrib]; congr 1
  · rw [sum_conn_serv_bernoulliBoolWeight_mul, sum_prod_bernoulliBoolWeight_mul_weighted_sum]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]; ring
  · have hite : ∀ (arr conn : ι → Bool) (serv : Bool),
        (if serv = true ∧ (lqfEligibleQueues (parallelPostArrival x arr) conn).Nonempty
          then (1 : ℝ) else 0) = if serv then
            (1 - if lqfEligibleQueues (parallelPostArrival x arr) conn = ∅ then 1 else 0) else 0 :=
      fun arr conn serv ↦ by
        cases serv; · simp
        by_cases hne : (lqfEligibleQueues (parallelPostArrival x arr) conn).Nonempty
        · simp [hne, nonempty_iff_ne_empty.mp hne]
        · simp [not_nonempty_iff_eq_empty.mp hne]
    simp_rw [hite]; rw [sum_serv_bernoulliBoolWeight_mul]
    simp_rw [mul_sub, mul_one, sum_sub_distrib]; rw [sum_prod_lqfEligibleQueues_eq_empty]
    simp_rw [← mul_sum, sum_prod_bernoulliBoolWeight, mul_one, sum_prod_bernoulliBoolWeight]; ring

/-- Exact one-step `ℓ¹` backlog drift from the idle state `x = 0`. -/
theorem tsum_lqfParallelTransition_backlog_drift_zero (p c q : ℝ) :
    (∑' y : ι → ℕ, lqfParallelTransition (ι := ι) p c q 0 y *
        (parallelQueueBacklog y - parallelQueueBacklog (0 : ι → ℕ))) =
      (Fintype.card ι : ℝ) * p - q * (1 - (1 - p * c) ^ Fintype.card ι) := by
  rw [tsum_lqfParallelTransition_backlog_drift]; simp

/-- Exact interior one-step `ℓ¹` backlog drift when `∀ i, 0 < x i`. -/
theorem tsum_lqfParallelTransition_backlog_drift_of_forall_pos (p c q : ℝ) {x : ι → ℕ}
    (hx : ∀ i, 0 < x i) :
    (∑' y : ι → ℕ, lqfParallelTransition p c q x y *
        (parallelQueueBacklog y - parallelQueueBacklog x)) =
      (Fintype.card ι : ℝ) * (p - lqfCriticalArrivalRate c q (Fintype.card ι)) := by
  rw [tsum_lqfParallelTransition_backlog_drift, card_parallelQueueActive_eq_card_iff.mpr hx,
    Nat.sub_self, pow_zero, mul_one]; conv_rhs => rw [mul_sub, natCast_mul_lqfCriticalArrivalRate]

private lemma abs_backlog_sub_le_card_of_kernel_pos (p c q : unitInterval) (u v : ι → ℕ)
    (hpos : 0 < (lqfParallelKernel p c q u).real {v}) :
    |parallelQueueBacklog v - parallelQueueBacklog u| ≤ (Fintype.card ι : ℝ) := by
  rw [lqfParallelKernel_real_singleton] at hpos
  exact abs_parallelQueueBacklog_sub_le_card_of_lqfParallelTransition_pos hpos

/-- Path-measure expectation form of the exact one-step `ℓ¹` backlog drift. -/
theorem integral_lqfParallelKernel_one_step_backlog (p c q : unitInterval) (x : ι → ℕ) :
    ∫ ω, (parallelQueueBacklog (ω 1) - parallelQueueBacklog x)
      ∂(markovChainLaw (Measure.dirac x) (lqfParallelKernel p c q)) =
      (Fintype.card ι : ℝ) * (p : ℝ) - (q : ℝ) * (1 - (1 - (c : ℝ)) ^ (parallelQueueActive x).card *
        (1 - (p : ℝ) * (c : ℝ)) ^ (Fintype.card ι - (parallelQueueActive x).card)) := by
  rw [Kernel.integral_one_step_markovChainLaw_eq_tsum (lqfParallelKernel p c q)
    (abs_backlog_sub_le_card_of_kernel_pos p c q) x]; simp_rw [lqfParallelKernel_real_singleton]
  exact tsum_lqfParallelTransition_backlog_drift p c q x

/-- Interior specialization of `integral_lqfParallelKernel_one_step_backlog` when
`∀ i, 0 < x i`. -/
theorem integral_lqfParallelKernel_one_step_backlog_of_forall_pos (p c q : unitInterval)
    {x : ι → ℕ} (hx : ∀ i, 0 < x i) :
    ∫ ω, (parallelQueueBacklog (ω 1) - parallelQueueBacklog x)
      ∂(markovChainLaw (Measure.dirac x) (lqfParallelKernel p c q)) =
      (Fintype.card ι : ℝ) * ((p : ℝ) - lqfCriticalArrivalRate c q (Fintype.card ι)) := by
  rw [Kernel.integral_one_step_markovChainLaw_eq_tsum (lqfParallelKernel p c q)
    (abs_backlog_sub_le_card_of_kernel_pos p c q) x]; simp_rw [lqfParallelKernel_real_singleton]
  exact tsum_lqfParallelTransition_backlog_drift_of_forall_pos p c q hx

/-- Global one-step `ℓ¹` backlog drift lower bound for `p ≤ 1`, `c ∈ Set.Icc 0 1`, and `0 ≤ q`. -/
theorem le_tsum_lqfParallelTransition_backlog_drift {p c q : ℝ} (hp1 : p ≤ 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq0 : 0 ≤ q) (x : ι → ℕ) :
    (Fintype.card ι : ℝ) * (p - lqfCriticalArrivalRate c q (Fintype.card ι)) ≤
      ∑' y : ι → ℕ, lqfParallelTransition p c q x y *
        (parallelQueueBacklog y - parallelQueueBacklog x) := by
  rw [tsum_lqfParallelTransition_backlog_drift, mul_sub, natCast_mul_lqfCriticalArrivalRate]
  have hm_le : (parallelQueueActive x).card ≤ Fintype.card ι := card_parallelQueueActive_le x
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have hpow : (1 - c) ^ Fintype.card ι ≤ (1 - c) ^ (parallelQueueActive x).card *
      (1 - p * c) ^ (Fintype.card ι - (parallelQueueActive x).card) := by
    conv_lhs => rw [(Nat.add_sub_of_le hm_le).symm, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h1c_nn (by nlinarith [hc.1, hp1]) _) (pow_nonneg h1c_nn _)
  nlinarith

/-- Multi-step path-measure `ℓ¹` backlog drift lower bound under `markovChainLaw`. -/
theorem le_integral_lqfParallelKernel_backlog_drift (p c q : unitInterval) (k : ℕ) (x : ι → ℕ) :
    (k : ℝ) * (Fintype.card ι : ℝ) * ((p : ℝ) - lqfCriticalArrivalRate c q (Fintype.card ι)) ≤
      ∫ ω, (parallelQueueBacklog (ω k) - parallelQueueBacklog x)
        ∂(markovChainLaw (Measure.dirac x) (lqfParallelKernel p c q)) := by
  rw [mul_assoc]; refine Kernel.mul_le_integral_sub_of_le_tsum (lqfParallelKernel p c q)
    (Nat.cast_nonneg _) (abs_backlog_sub_le_card_of_kernel_pos p c q) (fun u ↦ ?_) k x
  simp_rw [lqfParallelKernel_real_singleton]
  exact le_tsum_lqfParallelTransition_backlog_drift p.2.2 c.2 q.2.1 u

/-- Supercritical multi-step `ℓ¹` backlog drift bound for `lqfCriticalArrivalRate < p₀ ≤ p`. -/
theorem le_integral_lqfParallelKernel_backlog_of_lt {p c q : unitInterval} {p₀ : ℝ}
    (hcrit : lqfCriticalArrivalRate c q (Fintype.card ι) < p₀) (hp₀ : p₀ ≤ (p : ℝ)) {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℕ) :
    (Fintype.card ι : ℝ) * (p₀ - lqfCriticalArrivalRate c q (Fintype.card ι)) ≤
      ∫ ω, (parallelQueueBacklog (ω k) - parallelQueueBacklog x)
        ∂(markovChainLaw (Measure.dirac x) (lqfParallelKernel p c q)) := by
  have hN_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hδ_nn := mul_nonneg hN_nn (sub_nonneg.mpr hcrit.le)
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine le_trans (b := (k : ℝ) * ((Fintype.card ι : ℝ) *
    (p₀ - lqfCriticalArrivalRate c q (Fintype.card ι)))) (by nlinarith)
    (le_trans ?_ (le_integral_lqfParallelKernel_backlog_drift p c q k x))
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith) hN_nn) (Nat.cast_nonneg k)

/-- Positivity of `k`-step `ℓ¹` backlog drift in the supercritical regime on `[Nonempty ι]`. -/
theorem integral_lqfParallelKernel_backlog_pos_of_lt [Nonempty ι] {p c q : unitInterval} {p₀ : ℝ}
    (hcrit : lqfCriticalArrivalRate c q (Fintype.card ι) < p₀) (hp₀ : p₀ ≤ (p : ℝ)) {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℕ) :
    0 < ∫ ω, (parallelQueueBacklog (ω k) - parallelQueueBacklog x)
      ∂(markovChainLaw (Measure.dirac x) (lqfParallelKernel p c q)) :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sub_pos.mpr hcrit))
    (le_integral_lqfParallelKernel_backlog_of_lt hcrit hp₀ hk x)

private lemma parallelQueueEnergy_lqfServiceStep_true_le (x : ι → ℕ) (arr conn : ι → Bool) :
    parallelQueueEnergy (lqfServiceStep (parallelPostArrival x arr) conn true) -
        parallelQueueEnergy (parallelPostArrival x arr) ≤
      -2 * (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) + 1 := by
  set z := parallelPostArrival x arr; set M : ℕ := (univ.filter (fun j ↦ conn j = true)).sup x
  have hdec : ∀ {istar : ι}, lqfSelectedQueue z conn = some istar →
      parallelQueueEnergy (lqfServiceStep z conn true) - parallelQueueEnergy z =
        -2 * (z istar : ℝ) + 1 := fun {istar} hsel ↦ by
    have hpos := (mem_lqfEligibleQueues_iff.mp (mem_lqfMaxEligibleQueues_iff.mp
      (mem_lqfMaxEligibleQueues_of_lqfSelectedQueue_eq_some hsel)).1).2
    rw [lqfServiceStep_true_of_eq_some hsel, parallelQueueEnergy_def, parallelQueueEnergy_def,
      show (fun j ↦ (Function.update z istar (z istar - 1) j : ℝ) ^ 2) =
          Function.update (fun j ↦ (z j : ℝ) ^ 2) istar (((z istar - 1 : ℕ) : ℝ) ^ 2) from
        Function.comp_update (fun m : ℕ ↦ (m : ℝ) ^ 2) z istar _,
      sum_update_of_mem (mem_univ istar),
      sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ istar) (fun j ↦ (z j : ℝ) ^ 2),
      Nat.cast_sub hpos, Nat.cast_one]; ring
  rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
  · rw [hM0, Nat.cast_zero, mul_zero, zero_add]
    rcases hsel : lqfSelectedQueue z conn with _ | istar
    · rw [lqfServiceStep_of_eq_none hsel]; linarith
    · rw [hdec hsel]; linarith [show (1 : ℝ) ≤ (z istar : ℝ) by
        exact_mod_cast (mem_lqfEligibleQueues_iff.mp (mem_lqfMaxEligibleQueues_iff.mp
          (mem_lqfMaxEligibleQueues_of_lqfSelectedQueue_eq_some hsel)).1).2]
  · have hS_ne : (univ.filter (fun j ↦ conn j = true)).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [M, hemp] at hM_pos
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := exists_mem_eq_sup _ hS_ne x
    have hconn_j₀ : conn j₀ = true := (mem_filter.mp hj₀_mem).2
    have hzj₀_ge : M ≤ z j₀ := by
      have hx_j₀ : x j₀ = M := hj₀_eq.symm; simp only [z, parallelPostArrival_apply]; omega
    have hj₀_elig := mem_lqfEligibleQueues_iff.mpr ⟨hconn_j₀, lt_of_lt_of_le hM_pos hzj₀_ge⟩
    rcases hsel : lqfSelectedQueue z conn with _ | istar
    · exact False.elim (nonempty_iff_ne_empty.mp ⟨j₀, hj₀_elig⟩
        (lqfSelectedQueue_eq_none_iff.mp hsel))
    · rw [hdec hsel]; linarith [show (M : ℝ) ≤ (z istar : ℝ) by
        exact_mod_cast hzj₀_ge.trans (le_of_mem_lqfMaxEligibleQueues
          (mem_lqfMaxEligibleQueues_of_lqfSelectedQueue_eq_some hsel) hconn_j₀)]

private lemma mul_backlog_le_card_mul_sum_sup_conn {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → ℕ) :
    (1 - (1 - c) ^ Fintype.card ι) * parallelQueueBacklog x ≤
      (Fintype.card ι : ℝ) * ∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
        (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) := by
  -- Step 1: Sort queue indices in nondecreasing order of `x` and define the last-connected event.
  set N := Fintype.card ι; let e0 : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin N ≃ ι := (Tuple.sort (x ∘ e0)).trans e0
  have hmono_x : Monotone (fun k : Fin N ↦ (x (e k) : ℝ)) := fun j k hjk ↦
    Nat.cast_le.mpr (Tuple.monotone_sort (x ∘ e0) hjk)
  let lastAt (k : Fin N) (conn : ι → Bool) : Prop :=
    conn (e k) = true ∧ ∀ j : Fin N, k < j → conn (e j) = false
  -- Step 2: Upper-bound the last-connected queue length by `sup` over connected queues.
  have hpt_le : ∀ conn : ι → Bool, (∑ k : Fin N, if lastAt k conn then (x (e k) : ℝ) else 0) ≤
      (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) := fun conn ↦ by
    by_cases hex : ∃ k : Fin N, lastAt k conn
    · obtain ⟨k₀, hk₀⟩ := hex; rw [sum_eq_single k₀]
      · simp only [hk₀, ↓reduceIte]
        exact_mod_cast le_sup (f := x) (mem_filter.mpr ⟨mem_univ _, hk₀.1⟩)
      · intro k _ hne; have hnk : ¬ lastAt k conn := fun hk ↦ (lt_or_gt_of_ne hne).elim
          (fun hlt ↦ Bool.false_ne_true ((hk.2 k₀ hlt).symm.trans hk₀.1))
          (fun hgt ↦ Bool.false_ne_true ((hk₀.2 k hgt).symm.trans hk.1))
        simp [hnk]
      · exact fun hnot ↦ False.elim (hnot (mem_univ k₀))
    · push Not at hex; rw [sum_eq_zero fun k _ ↦ by simp [hex k]]; exact Nat.cast_nonneg _
  -- Step 3: Apply Chebyshev's sum inequality to the monovarying last-connected weights and `x ∘ e`.
  have hmono_a : Monotone (fun k : Fin N ↦ c * (1 - c) ^ (N - 1 - (k : ℕ))) := fun j k hjk ↦ by
    refine mul_le_mul_of_nonneg_left ?_ hc.1; have hjk_nat : (j : ℕ) ≤ (k : ℕ) := hjk
    exact pow_le_pow_of_le_one (sub_nonneg.mpr hc.2) (by linarith [hc.1]) (by omega)
  have hsum_a : (∑ k : Fin N, c * (1 - c) ^ (N - 1 - (k : ℕ))) = 1 - (1 - c) ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ c * (1 - c) ^ (N - 1 - m)),
      sum_range_reflect (fun m ↦ c * (1 - c) ^ m) N, ← mul_sum]
    linarith [mul_neg_geom_sum (1 - c) N]
  -- Step 4: Marginalize over `conn` via `sum_prod_bernoulliBoolWeight_lastAt`.
  calc (1 - (1 - c) ^ N) * parallelQueueBacklog x
      = (∑ k : Fin N, c * (1 - c) ^ (N - 1 - (k : ℕ))) * (∑ k : Fin N, (x (e k) : ℝ)) := by
        rw [hsum_a, parallelQueueBacklog_def, ← e.sum_comp]
    _ ≤ (N : ℝ) * ∑ k : Fin N, (c * (1 - c) ^ (N - 1 - (k : ℕ))) * (x (e k) : ℝ) := by
        simpa [Fintype.card_fin] using (hmono_a.monovary hmono_x).sum_mul_sum_le_card_mul_sum
    _ = (N : ℝ) * ∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          ∑ k : Fin N, if lastAt k conn then (x (e k) : ℝ) else 0 := by
        congr 1
        have hstep : ∀ k : Fin N,
            (c * (1 - c) ^ (N - 1 - (k : ℕ))) * (x (e k) : ℝ) =
              ∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
                if lastAt k conn then (x (e k) : ℝ) else 0 := fun k ↦ by
          rw [← sum_prod_bernoulliBoolWeight_lastAt c e k, sum_mul]
          refine sum_congr rfl fun conn _ ↦ ?_
          dsimp only [lastAt]
          split_ifs <;> ring
        simp_rw [hstep]; rw [sum_comm]
        exact sum_congr rfl fun conn _ ↦ (mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * ∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun conn _ ↦ mul_le_mul_of_nonneg_left (hpt_le conn)
          (prod_nonneg fun i _ ↦ bernoulliBoolWeight_nonneg hc (conn i))) (Nat.cast_nonneg N)

/-- Tassiulas–Ephremides quadratic Foster–Lyapunov drift inequality for
`p, c, q ∈ Set.Icc 0 1`. -/
theorem tsum_lqfParallelTransition_energy_drift_le {p c q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : ι → ℕ) :
    (∑' y : ι → ℕ, lqfParallelTransition p c q x y *
        (parallelQueueEnergy y - parallelQueueEnergy x)) ≤
      2 * (p - lqfCriticalArrivalRate c q (Fintype.card ι)) * parallelQueueBacklog x +
        (Fintype.card ι : ℝ) * p + q := by
  -- Step 1: Split one-slot quadratic energy change into arrival and service increments.
  rw [lqfParallelTransition_def,
    tsum_innovationTransition_mul _ _ (fun y ↦ parallelQueueEnergy y - parallelQueueEnergy x) x]
  have hpt : ∀ ω : (ι → Bool) × (ι → Bool) × Bool,
      lqfSlotWeight p c q ω * (parallelQueueEnergy (lqfSlotStep x ω) - parallelQueueEnergy x) ≤
        lqfSlotWeight p c q ω * ((∑ i : ι, if ω.1 i then 2 * (x i : ℝ) + 1 else 0) +
          if ω.2.2 then -2 * (((univ.filter (fun j ↦ ω.2.1 j = true)).sup x : ℕ) : ℝ) + 1
          else 0) := by
    rintro ⟨arr, conn, serv⟩
    refine mul_le_mul_of_nonneg_left ?_ (lqfSlotWeight_nonneg hp hc hq (arr, conn, serv))
    have hsplit : parallelQueueEnergy (lqfSlotStep x (arr, conn, serv)) - parallelQueueEnergy x =
        (parallelQueueEnergy (parallelPostArrival x arr) - parallelQueueEnergy x) +
          (parallelQueueEnergy (lqfServiceStep (parallelPostArrival x arr) conn serv) -
            parallelQueueEnergy (parallelPostArrival x arr)) := by rw [lqfSlotStep_mk]; ring
    rw [hsplit, parallelQueueEnergy_parallelPostArrival]; refine add_le_add_right ?_ _
    cases serv <;> [simp; simpa using parallelQueueEnergy_lqfServiceStep_true_le x arr conn]
  -- Step 2: Average the arrival and service bounds independently over `(arr, conn, serv)`.
  refine (sum_le_sum fun ω _ ↦ hpt ω).trans ?_
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, lqfSlotWeight_mk, mul_add]
  simp_rw [sum_add_distrib]
  rw [sum_conn_serv_bernoulliBoolWeight_mul p c q
      (fun arr ↦ ∑ i : ι, if arr i then 2 * (x i : ℝ) + 1 else 0),
    sum_prod_bernoulliBoolWeight_mul_weighted_sum,
    sum_serv_bernoulliBoolWeight_mul p c q
      (fun _ conn ↦ -2 * (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) + 1)]
  simp_rw [show ∀ a b d : ℝ, a * b * d = a * (b * d) from mul_assoc, ← mul_sum, ← sum_mul,
    sum_prod_bernoulliBoolWeight, one_mul]
  have halg : p * ∑ j : ι, (2 * (x j : ℝ) + 1) + q * ∑ conn : ι → Bool,
      (∏ i : ι, bernoulliBoolWeight c (conn i)) *
        (-2 * (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) + 1) =
      2 * p * parallelQueueBacklog x + (Fintype.card ι : ℝ) * p - 2 * q *
        (∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ)) + q := by
    simp only [parallelQueueBacklog_def, mul_add, mul_one, sum_add_distrib, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul, sum_prod_bernoulliBoolWeight]
    simp_rw [show ∀ a b : ℝ, a * (-2 * b) = -2 * (a * b) by intros; ring, ← mul_sum]; ring
  -- Step 3: Bound the expected connected-queue maximum below by `lqfCriticalArrivalRate * B(x)`.
  rw [halg]; rcases eq_or_ne (Fintype.card ι) 0 with hN0 | hN_ne
  · have hB0 : parallelQueueBacklog x = 0 := by
      have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0
      simp [parallelQueueBacklog_def]
    have hS_nn : 0 ≤ ∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
        (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) :=
      sum_nonneg fun conn _ ↦ mul_nonneg
        (prod_nonneg fun i _ ↦ bernoulliBoolWeight_nonneg hc (conn i)) (Nat.cast_nonneg _)
    rw [hB0, hN0]; simp only [Nat.cast_zero, mul_zero]; nlinarith [hq.1, hS_nn]
  · have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
    have hdiv : lqfCriticalArrivalRate c q (Fintype.card ι) * parallelQueueBacklog x ≤
        q * ∑ conn : ι → Bool, (∏ i : ι, bernoulliBoolWeight c (conn i)) *
          (((univ.filter (fun j ↦ conn j = true)).sup x : ℕ) : ℝ) := by
      rw [lqfCriticalArrivalRate_def, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      linarith [mul_le_mul_of_nonneg_left (mul_backlog_le_card_mul_sum_sup_conn hc x) hq.1]
    linarith

/-- Subcritical negative quadratic Foster–Lyapunov drift outside a finite backlog ball. -/
theorem tsum_lqfParallelTransition_energy_drift_le_neg_of_lt {p c q δ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hsub : p < lqfCriticalArrivalRate c q (Fintype.card ι)) {x : ι → ℕ}
    (hx : ((Fintype.card ι : ℝ) * p + q + δ) /
        (2 * (lqfCriticalArrivalRate c q (Fintype.card ι) - p)) ≤ parallelQueueBacklog x) :
    (∑' y : ι → ℕ, lqfParallelTransition p c q x y *
        (parallelQueueEnergy y - parallelQueueEnergy x)) ≤ -δ := by
  rw [div_le_iff₀ (by linarith : 0 < 2 * (lqfCriticalArrivalRate c q (Fintype.card ι) - p))] at hx
  nlinarith [tsum_lqfParallelTransition_energy_drift_le hp hc hq x]

end BacklogAndEnergyDrift

end PaperLib.ProbabilityTheory
