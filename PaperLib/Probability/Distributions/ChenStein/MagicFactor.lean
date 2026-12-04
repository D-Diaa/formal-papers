/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.ChenStein.Basic
public import PaperLib.Probability.SteinMethod.ChenStein.Basic

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Barbour–Eagleson Magic-Factor Bounds for the Chen–Stein Solution

This module establishes the Barbour–Eagleson point-mass Green decomposition, sign monotonicity and
diagonal-jump decrease for point-mass Chen–Stein solutions `poissonSteinSetSol r {m}`, the sharp
magic-factor forward-difference bound `(1 - exp (-r)) / r` and supremum bound
`min 1 (4 / √r)` for `poissonSteinSol`, and the corresponding zero-rate, rescaled, indicator, and
discrete Lipschitz bounds, together with the exact positive-rate identification
`chenSteinSol r A k = poissonSteinSetSol r A k` and the uniform, first-difference, and global
discrete Lipschitz bounds for `chenSteinSol` in terms of `barbourEaglesonFactor`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* Point-mass Green kernel sign monotonicity and diagonal-jump decrease:
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_succ_sub_lt_zero_of_lt`,
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_succ_sub_pos`,
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_succ_sub_lt_zero_of_gt`,
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_zero_one_sub_zero`,
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_one_two_sub_one`,
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_succ_sub_strictAnti`,
  `PaperLib.ProbabilityTheory.poissonSteinSetSol_singleton_succ_sub_le`.
* Zero-rate bounds and magic-factor comparison:
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_zero_rate_le_one`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_zero_rate_succ_sub_le_one`,
  `PaperLib.ProbabilityTheory.one_sub_exp_neg_div_le_min`.
* Barbour–Eagleson magic-factor forward-difference, supremum, rescaled, indicator, and discrete
  Lipschitz bounds for `poissonSteinSol` / `poissonSteinSetSol`:
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_succ_sub_le`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_le_one`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_le_min`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_succ_sub_le_of_abs_le`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSol_le_of_abs_le`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSetSol_succ_sub_le`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSetSol_le_min`,
  `PaperLib.ProbabilityTheory.abs_poissonSteinSetSol_sub_le_mul_abs_sub`.
* Bridge to `chenSteinSol` and `barbourEaglesonFactor` bounds:
  `PaperLib.ProbabilityTheory.chenSteinSol_eq_poissonSteinSetSol`,
  `PaperLib.ProbabilityTheory.abs_chenSteinSol_le_one`,
  `PaperLib.ProbabilityTheory.abs_chenSteinSol_succ_sub_le`,
  `PaperLib.ProbabilityTheory.abs_chenSteinSol_sub_le`.

## References

* L. H. Y. Chen, *Poisson Approximation for Dependent Trials*, The Annals of Probability 3(3)
  (1975), 534–545, `doi:10.1214/aop/1176996359`.
* A. D. Barbour and G. K. Eagleson, *Poisson approximation for some statistics based on
  exchangeable trials*, Advances in Applied Probability 15(3) (1983), 585–600,
  `doi:10.1017/s0001867800021418`.
* A. D. Barbour and P. Hall, *On the rate of Poisson convergence*, Mathematical Proceedings of the
  Cambridge Philosophical Society 95(3) (1984), 473–480, `doi:10.1017/s0305004100061806`.
* C. Stein, *Approximate Computation of Expectations*, IMS Lecture Notes–Monograph Series 7,
  Institute of Mathematical Statistics, 1986, `doi:10.1214/lnms/1215466568`.
* A. D. Barbour, L. Holst, and S. Janson, *Poisson Approximation*, Oxford Studies in Probability 2,
  Oxford University Press, 1992, `doi:10.1093/oso/9780198522355.001.0001`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.

## Tags

probability, Stein method, Chen–Stein method, Poisson approximation, Barbour–Eagleson magic factor
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Nat ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Private integrability and tail-series helpers -/

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_meas : Measurable g) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    Integrable g μ := by
  obtain ⟨B, hB⟩ := hg
  exact Integrable.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa using hB x)

private lemma integrable_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma upper_tail_coeff_le (k l : ℕ) :
    (k ! : ℝ) / (((l + (k + 1))! : ℝ)) ≤ 1 / (l ! : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    ((Nat.factorial_mul_factorial_dvd_factorial_add k l).trans
      (Nat.factorial_dvd_factorial (by omega : k + l ≤ l + (k + 1))))

private lemma summable_upper_tail (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    Summable (fun l : ℕ ↦ (k ! : ℝ) * r ^ l / ((l + (k + 1))! : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
    (NormedSpace.expSeries_div_hasSum_exp r).summable
  calc (k ! : ℝ) * r ^ l / ((l + (k + 1))! : ℝ)
    _ = ((k ! : ℝ) / ((l + (k + 1))! : ℝ)) * r ^ l := by ring
    _ ≤ (1 / (l ! : ℝ)) * r ^ l :=
        mul_le_mul_of_nonneg_right (upper_tail_coeff_le k l) (by positivity)
    _ = r ^ l / (l ! : ℝ) := by ring

private lemma poissonSteinSetSol_singleton_succ_of_gt {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hmk : m ≤ k) :
    poissonSteinSetSol r {m} (k + 1) =
      (poissonMeasure r).real {m} *
        ∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ) := by
  rw [poissonSteinSetSol_def,
    poissonSteinSol_succ_eq_neg_tsum hr (integrable_indicator_one (measurableSet_singleton m)) k,
    integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one]
  have hrpow : (r : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (NNReal.coe_ne_zero.mpr hr)
  have hkfac : (k ! : ℝ) ≠ 0 := by positivity
  have htsum : ∑' l : ℕ,
      (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (l + (k + 1)) - Po(r).real {m}) *
        (r : ℝ) ^ (l + (k + 1)) / ((l + (k + 1))! : ℝ) =
      ∑' l : ℕ, (-Po(r).real {m} * (r : ℝ) ^ (k + 1) / (k ! : ℝ)) *
        ((k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) := by
    refine tsum_congr fun l ↦ ?_
    have hlm : l + (k + 1) ≠ m := by omega
    simp only [Set.mem_singleton_iff, hlm, not_false_eq_true, Set.indicator_of_notMem, zero_sub]
    rw [pow_add]; field_simp
  rw [htsum, tsum_mul_left]; field_simp

private lemma poissonSteinSetSol_singleton_succ_of_lt {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hkm : k < m) :
    poissonSteinSetSol r {m} (k + 1) =
      -((poissonMeasure r).real {m}) * ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
        ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
  rw [poissonSteinSetSol_apply, poissonSteinSol_succ_of_ne_zero hr,
    integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j - Po(r).real {m}) * (r : ℝ) ^ j / (j ! : ℝ) =
      -(Po(r).real {m}) * ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≠ m := by have := Finset.mem_range.mp hj; omega
    simp only [Set.mem_singleton_iff, hjm, not_false_eq_true, Set.indicator_of_notMem, zero_sub]
    ring
  rw [hsum]; ring

private lemma lower_factor_strictMono {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((k ! : ℝ) / r ^ (k + 1)) * ∑ j ∈ Finset.range (k + 1), r ^ j / (j ! : ℝ) <
      (((k + 1)! : ℝ) / r ^ (k + 2)) * ∑ j ∈ Finset.range (k + 2), r ^ j / (j ! : ℝ) := by
  have hrew (n : ℕ) :
      ((n ! : ℝ) / r ^ (n + 1)) * ∑ j ∈ Finset.range (n + 1), r ^ j / (j ! : ℝ) =
        r⁻¹ * ∑ i ∈ Finset.range (n + 1), (n ! : ℝ) / (((n - i)! : ℝ) * r ^ i) := by
    rw [← Finset.sum_range_reflect (fun j ↦ r ^ j / (j ! : ℝ)) (n + 1)]
    simp only [Nat.add_succ_sub_one, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : r ^ (n + 1) = r * r ^ i * r ^ (n - i) := by
      calc r ^ (n + 1) = r ^ (1 + i + (n - i)) := by congr 1; omega
        _ = r * r ^ i * r ^ (n - i) := by rw [pow_add, pow_add, pow_one]
    have hri : r ^ i ≠ 0 := pow_ne_zero _ hr.ne'
    have hrni : r ^ (n - i) ≠ 0 := pow_ne_zero _ hr.ne'
    have hfac : ((n - i)! : ℝ) ≠ 0 := by positivity
    rw [hpow]; field_simp
  rw [hrew k, hrew (k + 1), Finset.sum_range_succ _ (k + 1)]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hr)
  have hle : ∑ i ∈ Finset.range (k + 1), (k ! : ℝ) / (((k - i)! : ℝ) * r ^ i) ≤
      ∑ i ∈ Finset.range (k + 1), ((k + 1)! : ℝ) / (((k + 1 - i)! : ℝ) * r ^ i) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      show k + 1 - i = (k - i) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ k]
    push_cast
    nlinarith [show ((k - i : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.sub_le k i,
      show 0 ≤ (k ! : ℝ) * (((k - i)! : ℝ) * r ^ i) by positivity]
  linarith [show 0 < ((k + 1)! : ℝ) / (((k + 1 - (k + 1))! : ℝ) * r ^ (k + 1)) by positivity]

/-! ### Point-mass Green kernel sign monotonicity and diagonal jumps -/

/-- For `r ≠ 0` and `k < m`, `g_m (k + 1) - g_m k < 0` where `g_m := poissonSteinSetSol r {m}`. -/
theorem poissonSteinSetSol_singleton_succ_sub_lt_zero_of_lt {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hkm : k < m) :
    poissonSteinSetSol r {m} (k + 1) - poissonSteinSetSol r {m} k < 0 := by
  have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr
  have hmass : 0 < Po(r).real {m} := poissonMeasure_real_singleton_pos m hr_pos
  cases k with
  | zero =>
    rw [poissonSteinSetSol_apply r {m} 0, poissonSteinSol_zero, sub_zero,
      poissonSteinSetSol_singleton_succ_of_lt hr hkm]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, Finset.range_one,
      Finset.sum_singleton, pow_zero, div_one, mul_one]
    linarith [show 0 < Po(r).real {m} * (1 / (r : ℝ)) by positivity]
  | succ k =>
    rw [poissonSteinSetSol_singleton_succ_of_lt hr hkm,
      poissonSteinSetSol_singleton_succ_of_lt hr (Nat.lt_of_succ_lt hkm)]
    linarith [mul_lt_mul_of_pos_left (lower_factor_strictMono (NNReal.coe_pos.mpr hr_pos) k) hmass]

private lemma sum_range_pow_div_factorial_pos (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    0 < ∑ j ∈ Finset.range (m + 1), r ^ j / (j ! : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) ↦
    (by positivity : 0 ≤ r ^ (k + 1) / ((k + 1)! : ℝ))]

/-- For `r ≠ 0` and `m : ℕ`, `0 < g_m (m + 1) - g_m m` where `g_m := poissonSteinSetSol r {m}`. -/
theorem poissonSteinSetSol_singleton_succ_sub_pos {r : ℝ≥0} (hr : r ≠ 0) (m : ℕ) :
    0 < poissonSteinSetSol r {m} (m + 1) - poissonSteinSetSol r {m} m := by
  have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr
  have hmass : 0 < Po(r).real {m} := poissonMeasure_real_singleton_pos m hr_pos
  have htsum_pos : 0 < ∑' l : ℕ, (m ! : ℝ) * (r : ℝ) ^ l / ((l + (m + 1))! : ℝ) := by
    rw [← (summable_upper_tail (r : ℝ) r.coe_nonneg m).sum_add_tsum_nat_add 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add]
    have h0 : 0 < (m ! : ℝ) / (((m + 1)! : ℝ)) := by positivity
    have htail : 0 ≤ ∑' i : ℕ, (m ! : ℝ) * (r : ℝ) ^ (i + 1) / ((i + 1 + (m + 1))! : ℝ) :=
      tsum_nonneg fun _ ↦ by positivity
    linarith
  have hgm1 : 0 < poissonSteinSetSol r {m} (m + 1) := by
    rw [poissonSteinSetSol_singleton_succ_of_gt hr le_rfl]; exact mul_pos hmass htsum_pos
  cases m with
  | zero => rw [poissonSteinSetSol_apply r {0} 0, poissonSteinSol_zero, sub_zero]; exact hgm1
  | succ m =>
    rw [poissonSteinSetSol_singleton_succ_of_lt hr (Nat.lt_succ_self m)]
    have _ := sum_range_pow_div_factorial_pos (r : ℝ) r.coe_nonneg m
    linarith [show 0 < Po(r).real {m + 1} * ((m ! : ℝ) / (r : ℝ) ^ (m + 1)) *
      ∑ j ∈ Finset.range (m + 1), (r : ℝ) ^ j / (j ! : ℝ) by positivity]

/-- For `r ≠ 0` and `m < k`, `g_m (k + 1) - g_m k < 0` where `g_m := poissonSteinSetSol r {m}`. -/
theorem poissonSteinSetSol_singleton_succ_sub_lt_zero_of_gt {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hmk : m < k) :
    poissonSteinSetSol r {m} (k + 1) - poissonSteinSetSol r {m} k < 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmass : 0 < Po(r).real {m} := poissonMeasure_real_singleton_pos m (pos_iff_ne_zero.mpr hr)
  rw [poissonSteinSetSol_singleton_succ_of_gt hr (by omega : m ≤ k' + 1),
    poissonSteinSetSol_singleton_succ_of_gt hr (by omega : m ≤ k')]
  have hs1 := summable_upper_tail (r : ℝ) r.coe_nonneg (k' + 1)
  have hs2 := summable_upper_tail (r : ℝ) r.coe_nonneg k'
  have htsum_lt : ∑' l : ℕ, ((k' + 1)! : ℝ) * (r : ℝ) ^ l / ((l + (k' + 2))! : ℝ) <
      ∑' l : ℕ, (k' ! : ℝ) * (r : ℝ) ^ l / ((l + (k' + 1))! : ℝ) := by
    rw [← hs1.sum_add_tsum_nat_add 1, ← hs2.sum_add_tsum_nat_add 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add]
    have h0 : ((k' + 1)! : ℝ) / (((k' + 2)! : ℝ)) < (k' ! : ℝ) / (((k' + 1)! : ℝ)) := by
      have h1 : ((k' + 1)! : ℝ) / (((k' + 2)! : ℝ)) = 1 / ((k' + 2 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ (k' + 1), Nat.cast_mul]
        have : ((k' + 1)! : ℝ) ≠ 0 := by positivity
        field_simp
      have h2 : (k' ! : ℝ) / (((k' + 1)! : ℝ)) = 1 / ((k' + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ k', Nat.cast_mul]
        have : (k' ! : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h1, h2]
      exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self (k' + 1))
    have htail : ∑' i : ℕ, ((k' + 1)! : ℝ) * (r : ℝ) ^ (i + 1) / ((i + 1 + (k' + 2))! : ℝ) ≤
        ∑' i : ℕ, (k' ! : ℝ) * (r : ℝ) ^ (i + 1) / ((i + 1 + (k' + 1))! : ℝ) := by
      refine (hs1.comp_injective (add_left_injective 1)).tsum_le_tsum (fun i ↦ ?_)
        (hs2.comp_injective (add_left_injective 1))
      rw [div_le_div_iff₀ (by positivity) (by positivity),
        show i + 1 + (k' + 2) = (i + k' + 2) + 1 by omega,
        show i + 1 + (k' + 1) = i + k' + 2 by omega,
        Nat.factorial_succ (i + k' + 2), Nat.factorial_succ k']
      push_cast
      nlinarith [show ((k' + 1 : ℕ) : ℝ) ≤ ((i + k' + 2 + 1 : ℕ) : ℝ) by exact_mod_cast (by omega),
        show 0 ≤ (k' ! : ℝ) * (r : ℝ) ^ (i + 1) * ((i + k' + 2)! : ℝ) by positivity]
    linarith
  linarith [mul_lt_mul_of_pos_left htsum_lt hmass]

/-- Diagonal value at `m = 0`: `g_0(1) - g_0(0) = (1 - exp (-r)) / r` (`r ≠ 0`). -/
theorem poissonSteinSetSol_singleton_zero_one_sub_zero {r : ℝ≥0} (hr : r ≠ 0) :
    poissonSteinSetSol r {0} 1 - poissonSteinSetSol r {0} 0 =
      (1 - exp (-(r : ℝ))) / (r : ℝ) := by
  rw [poissonSteinSetSol_apply, poissonSteinSetSol_apply, poissonSteinSol_zero, sub_zero,
    poissonSteinSol_succ_of_ne_zero hr, integral_indicator_const _ (measurableSet_singleton 0),
    smul_eq_mul, mul_one, TauCeti.Probability.poissonMeasure_real_singleton_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, Finset.range_one,
    Finset.sum_singleton, Set.mem_singleton_iff, Set.indicator_of_mem, pow_zero, mul_one, div_one]
  ring

private lemma diag_formula {r : ℝ≥0} (hr : r ≠ 0) (k : ℕ) :
    poissonSteinSetSol r {k + 1} (k + 2) - poissonSteinSetSol r {k + 1} (k + 1) =
      exp (-(r : ℝ)) / (r : ℝ) *
          (exp (r : ℝ) - ∑ j ∈ Finset.range (k + 2), (r : ℝ) ^ j / (j ! : ℝ)) +
        exp (-(r : ℝ)) / ((k + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  rw [poissonSteinSetSol_apply, poissonSteinSetSol_apply,
    poissonSteinSol_succ_of_ne_zero hr _ (k + 1), poissonSteinSol_succ_of_ne_zero hr _ k,
    integral_indicator_const _ (measurableSet_singleton (k + 1)), smul_eq_mul, mul_one]
  have hs1 : ∑ j ∈ Finset.range (k + 1),
      (({k + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j - Po(r).real {k + 1}) *
        (r : ℝ) ^ j / (j ! : ℝ) =
      -(Po(r).real {k + 1}) * ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k + 1 := by have := Finset.mem_range.mp hj; omega
    simp only [Set.mem_singleton_iff, hjk, not_false_eq_true, Set.indicator_of_notMem, zero_sub]
    ring
  have hs2 : ∑ j ∈ Finset.range (k + 2),
      (({k + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j - Po(r).real {k + 1}) *
        (r : ℝ) ^ j / (j ! : ℝ) =
      (r : ℝ) ^ (k + 1) / ((k + 1)! : ℝ) -
        Po(r).real {k + 1} * ∑ j ∈ Finset.range (k + 2), (r : ℝ) ^ j / (j ! : ℝ) := by
    rw [Finset.sum_range_succ _ (k + 1), hs1,
      Finset.sum_range_succ (fun j ↦ (r : ℝ) ^ j / (j ! : ℝ)) (k + 1)]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem]; ring
  rw [hs1, hs2, poissonMeasure_real_singleton, pow_succ' (r : ℝ) (k + 1), Nat.factorial_succ,
    Nat.cast_mul]
  have hexp : exp (-(r : ℝ)) * exp (r : ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have : (k ! : ℝ) ≠ 0 := by positivity
  have : (r : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr0
  field_simp; linear_combination -((k + 1 : ℕ) : ℝ) * hexp

/-- Diagonal value at `m = 1`: `g_1(2) - g_1(1) = (1 - exp (-r)) / r` (`r ≠ 0`). -/
theorem poissonSteinSetSol_singleton_one_two_sub_one {r : ℝ≥0} (hr : r ≠ 0) :
    poissonSteinSetSol r {1} 2 - poissonSteinSetSol r {1} 1 =
      (1 - exp (-(r : ℝ))) / (r : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  have hexp : exp (-(r : ℝ)) * exp (r : ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [diag_formula hr 0]
  simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  field_simp; linear_combination hexp

/-- Strict decrease of the diagonal jumps `c_{k + 1} < c_k` for `k ≥ 1` and `r ≠ 0`. -/
theorem poissonSteinSetSol_singleton_succ_sub_strictAnti {r : ℝ≥0} (hr : r ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    poissonSteinSetSol r {k + 1} (k + 2) - poissonSteinSetSol r {k + 1} (k + 1) <
      poissonSteinSetSol r {k} (k + 1) - poissonSteinSetSol r {k} k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  have hdiff : (poissonSteinSetSol r {m + 2} (m + 3) - poissonSteinSetSol r {m + 2} (m + 2)) -
      (poissonSteinSetSol r {m + 1} (m + 2) - poissonSteinSetSol r {m + 1} (m + 1)) =
      -exp (-(r : ℝ)) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (m + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
    rw [diag_formula hr (m + 1), diag_formula hr m,
      Finset.sum_range_succ (fun j ↦ (r : ℝ) ^ j / (j ! : ℝ)) (m + 2),
      Finset.sum_range_succ (fun j ↦ (r : ℝ) ^ j / (j ! : ℝ)) (m + 1),
      Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ' (r : ℝ) (m + 1)]
    have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ((m + 1)! : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring
  have _ := sum_range_pow_div_factorial_pos (r : ℝ) r.coe_nonneg m
  have hneg : -exp (-(r : ℝ)) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (m + 1), (r : ℝ) ^ j / (j ! : ℝ) < 0 := by
    rw [neg_div, neg_mul]; exact neg_lt_zero.mpr (by positivity)
  linarith

/-- Every diagonal jump `g_k(k + 1) - g_k(k)` (`r ≠ 0`) is at most `(1 - exp (-r)) / r`. -/
theorem poissonSteinSetSol_singleton_succ_sub_le {r : ℝ≥0} (hr : r ≠ 0) (k : ℕ) :
    poissonSteinSetSol r {k} (k + 1) - poissonSteinSetSol r {k} k ≤
      (1 - exp (-(r : ℝ))) / (r : ℝ) := by
  cases k with
  | zero => exact (poissonSteinSetSol_singleton_zero_one_sub_zero hr).le
  | succ k =>
    induction k with
    | zero => exact (poissonSteinSetSol_singleton_one_two_sub_one hr).le
    | succ m ih =>
      exact (poissonSteinSetSol_singleton_succ_sub_strictAnti hr (Nat.succ_pos m)).le.trans ih

/-! ### Zero-rate bounds and Barbour–Eagleson magic-factor estimates for `poissonSteinSol` -/

/-- Zero-rate supremum bound `|poissonSteinSol 0 h k| ≤ 1` for `0 ≤ h j ≤ 1`. -/
theorem abs_poissonSteinSol_zero_rate_le_one {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol 0 h k| ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [poissonSteinSol_succ_zero_rate, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hnum : |-(h (k + 1) - h 0)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hh (k + 1)).2, (hh 0).1], by linarith [(hh (k + 1)).1, (hh 0).2]⟩
    exact div_le_one_of_le₀ (hnum.trans (by exact_mod_cast Nat.succ_pos k)) (by positivity)

/-- Zero-rate forward-difference bound `|Δ g_{0, h}(k)| ≤ 1` for `0 ≤ h j ≤ 1`. -/
theorem abs_poissonSteinSol_zero_rate_succ_sub_le_one {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1)
    (k : ℕ) :
    |poissonSteinSol 0 h (k + 1) - poissonSteinSol 0 h k| ≤ 1 := by
  cases k with
  | zero => rw [poissonSteinSol_zero, sub_zero]; exact abs_poissonSteinSol_zero_rate_le_one hh 1
  | succ k =>
    rw [poissonSteinSol_succ_zero_rate, poissonSteinSol_succ_zero_rate]
    have hprod_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by positivity
    rw [show -(h (k + 2) - h 0) / ((k + 2 : ℕ) : ℝ) - -(h (k + 1) - h 0) / ((k + 1 : ℕ) : ℝ) =
        (((k + 2 : ℕ) : ℝ) * h (k + 1) - ((k + 1 : ℕ) : ℝ) * h (k + 2) - h 0) /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) by field_simp; push_cast; ring,
      abs_div, abs_of_pos hprod_pos]
    refine div_le_one_of_le₀ (abs_le.mpr ?_) hprod_pos.le
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact ⟨by nlinarith [(hh (k + 1)).1, (hh (k + 2)).2, (hh 0).2],
      by nlinarith [(hh (k + 1)).2, (hh (k + 2)).1, (hh 0).1]⟩

/-- Elementary bound `(1 - exp (-r)) / r ≤ min 1 r⁻¹` for `r ≠ 0`. -/
theorem one_sub_exp_neg_div_le_min {r : ℝ≥0} (hr : r ≠ 0) :
    (1 - exp (-(r : ℝ))) / (r : ℝ) ≤ min 1 (r : ℝ)⁻¹ := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  exact le_min ((div_le_one hr_pos).mpr (by linarith [Real.add_one_le_exp (-(r : ℝ))]))
    (one_div (r : ℝ) ▸ div_le_div_of_nonneg_right (by linarith [exp_pos (-(r : ℝ))]) hr_pos.le)

private lemma hasSum_poissonSteinSol_pointMass {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : Integrable h Po(r)) (k : ℕ) :
    HasSum (fun m : ℕ ↦ h m * poissonSteinSetSol r {m} k) (poissonSteinSol r h k) := by
  cases k with
  | zero => simp only [poissonSteinSetSol_apply, poissonSteinSol_zero, mul_zero]; exact hasSum_zero
  | succ k =>
    have hs_int := hasSum_integral_poissonMeasure hh
    have hs_mass (j : ℕ) : HasSum (fun m : ℕ ↦ h m *
        (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j - Po(r).real {m}) * (r : ℝ) ^ j / (j ! : ℝ))
        ((h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ)) := by
      have h1 : HasSum (fun m : ℕ ↦ h m * ({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j) (h j) := by
        convert hasSum_single j
          (f := fun m : ℕ ↦ h m * ({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j)
          (fun m hm ↦ by simp [hm.symm]) using 1; simp
      have h2 : HasSum (fun m : ℕ ↦ h m * Po(r).real {m}) (∫ m, h m ∂Po(r)) := by
        convert hs_int using 1; ext m; rw [poissonMeasure_real_singleton, smul_eq_mul, mul_comm]
      convert (h1.sub h2).mul_right ((r : ℝ) ^ j / (j ! : ℝ)) using 1 <;> [ext m; skip] <;> ring
    convert (hasSum_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦ hs_mass j).mul_left
      ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) using 1
    · ext m
      rw [poissonSteinSetSol_apply, poissonSteinSol_succ_of_ne_zero hr,
        integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one,
        ← mul_assoc, mul_comm (h m), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [poissonSteinSol_succ_of_ne_zero hr]

/-- Barbour–Eagleson magic-factor bound on `Δ g_{r, h}` (`r ≠ 0`) for `0 ≤ h j ≤ 1`. -/
theorem abs_poissonSteinSol_succ_sub_le {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h (k + 1) - poissonSteinSol r h k| ≤
      (1 - exp (-(r : ℝ))) / (r : ℝ) := by
  have hint : Integrable h Po(r) := integrable_of_bounded .of_discrete
    ⟨1, fun j ↦ abs_le.mpr ⟨by linarith [(hh j).1], (hh j).2⟩⟩
  let d : ℕ → ℝ := fun m ↦ poissonSteinSetSol r {m} (k + 1) - poissonSteinSetSol r {m} k
  have hd_neg {m : ℕ} (hmk : m ≠ k) : d m < 0 := (lt_or_gt_of_ne hmk).elim
    (poissonSteinSetSol_singleton_succ_sub_lt_zero_of_gt hr)
    (poissonSteinSetSol_singleton_succ_sub_lt_zero_of_lt hr)
  have hd_pos : 0 < d k := poissonSteinSetSol_singleton_succ_sub_pos hr k
  have hs_h : HasSum (fun m ↦ h m * d m) (poissonSteinSol r h (k + 1) - poissonSteinSol r h k) := by
    simpa [d, mul_sub] using (hasSum_poissonSteinSol_pointMass hr hint (k + 1)).sub
      (hasSum_poissonSteinSol_pointMass hr hint k)
  have hs_one : HasSum d 0 := by
    simpa [d] using (hasSum_poissonSteinSol_pointMass hr (integrable_const (1 : ℝ)) (k + 1)).sub
      (hasSum_poissonSteinSol_pointMass hr (integrable_const (1 : ℝ)) k)
  have hs_off : HasSum (fun m ↦ if m = k then 0 else -d m) (d k) := by
    convert (hasSum_ite_eq k (d k)).sub hs_one using 1
    · ext m; by_cases hmk : m = k <;> simp [hmk]
    · ring
  have hs_split : HasSum (fun m ↦ if m = k then 0 else h m * (-d m))
      (h k * d k - (poissonSteinSol r h (k + 1) - poissonSteinSol r h k)) := by
    convert (hasSum_ite_eq k (h k * d k)).sub hs_h using 1
    ext m; by_cases hmk : m = k <;> simp [hmk]
  have hoff_nn : 0 ≤ h k * d k - (poissonSteinSol r h (k + 1) - poissonSteinSol r h k) :=
    hs_split.nonneg fun m ↦ by
      by_cases hmk : m = k
      · simp [hmk]
      · simp only [hmk, ↓reduceIte]; exact mul_nonneg (hh m).1 (by linarith [hd_neg hmk])
  have hoff_le : h k * d k - (poissonSteinSol r h (k + 1) - poissonSteinSol r h k) ≤ d k :=
    hasSum_le (fun m ↦ by
      by_cases hmk : m = k
      · simp [hmk]
      · simp only [hmk, ↓reduceIte]
        exact mul_le_of_le_one_left (by linarith [hd_neg hmk]) (hh m).2) hs_split hs_off
  exact (abs_le.mpr ⟨by linarith [mul_nonneg (hh k).1 hd_pos.le],
    by linarith [mul_le_of_le_one_left hd_pos.le (hh k).2]⟩).trans
    (poissonSteinSetSol_singleton_succ_sub_le hr k)

private lemma choose_le_of_lt_of_add_le {n k j : ℕ} (hj : j < k) (hjk : j + k ≤ n) :
    n.choose j ≤ n.choose k := by
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) : n.choose a ≤ n.choose b := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => simp
    | succ d ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hk2 : k ≤ n / 2
  · exact hmono hj.le hk2
  · rw [← Nat.choose_symm (by omega : k ≤ n)]; exact hmono (by omega) (by omega)

private lemma sum_range_min_factorial_le (k n : ℕ) :
    ∑ j ∈ Finset.range (min (n + 1) (k + 1)),
        (k ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ)) ≤ 1 / (n ! : ℝ) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (min (n + 1) (k + 1))) :
      (k ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ)) ≤
        1 / (((k + 1 : ℕ) : ℝ) * (n ! : ℝ)) := by
    have hj_lt := Finset.mem_range.mp hj
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : (k + 1) * k ! * n ! * (k + 1 + n).choose j ≤
        (k + 1)! * n ! * (k + 1 + n).choose (k + 1) := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (choose_le_of_lt_of_add_le (by omega) (by omega))
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ k + 1 + n)
    rw [Nat.add_sub_cancel_left] at h2
    have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ k + 1 + n)
    exact_mod_cast Nat.le_of_mul_le_mul_right
      (by nlinarith : k ! * ((k + 1) * n !) * (k + 1 + n).choose j ≤
        j ! * (k + 1 + n - j)! * (k + 1 + n).choose j)
      (Nat.choose_pos (by omega : j ≤ k + 1 + n))
  calc ∑ j ∈ Finset.range (min (n + 1) (k + 1)),
        (k ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ))
    _ ≤ ∑ _j ∈ Finset.range (min (n + 1) (k + 1)),
        1 / (((k + 1 : ℕ) : ℝ) * (n ! : ℝ)) := Finset.sum_le_sum hterm
    _ = ((min (n + 1) (k + 1) : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (n ! : ℝ)) := by
        simp [div_eq_mul_inv]
    _ ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (n ! : ℝ)) := by
        gcongr; exact_mod_cast min_le_right (n + 1) (k + 1)
    _ = 1 / (n ! : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

private lemma exp_neg_mul_sum_mul_tsum_le_one (r : ℝ≥0) (k : ℕ) :
    exp (-(r : ℝ)) * (∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ)) *
      (∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) ≤ 1 := by
  let f : ℕ → ℝ := ({j : ℕ | j < k + 1}).indicator (fun j ↦ (r : ℝ) ^ j / (j ! : ℝ))
  let g : ℕ → ℝ := fun l ↦ (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)
  have hf_zero (j : ℕ) (hj : j ∉ Finset.range (k + 1)) : f j = 0 :=
    Set.indicator_of_notMem (fun hm : j < k + 1 ↦ hj (Finset.mem_range.mpr hm)) _
  have hf_sum : ∑' j, f j = ∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ) := by
    rw [tsum_eq_sum hf_zero]
    exact Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (Finset.mem_range.mp hj) _
  have hf_norm : Summable (fun j ↦ ‖f j‖) :=
    summable_of_ne_finset_zero fun j hj ↦ norm_eq_zero.mpr (hf_zero j hj)
  have hg_norm : Summable (fun l ↦ ‖g l‖) := by
    convert summable_upper_tail (r : ℝ) r.coe_nonneg k using 1
    ext l; exact Real.norm_of_nonneg (by positivity)
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  rw [hf_sum] at hcauchy
  have hprod_le : (∑ j ∈ Finset.range (k + 1), (r : ℝ) ^ j / (j ! : ℝ)) * (∑' l, g l) ≤
      exp (r : ℝ) := by
    rw [hcauchy, exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq]
    refine (summable_sum_mul_range_of_summable_mul
      (summable_mul_of_summable_norm hf_norm hg_norm)).tsum_le_tsum (fun n ↦ ?_)
      (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
    have hterm_eq (j : ℕ) (hjn : j < n + 1) (hjk : j < k + 1) :
        f j * g (n - j) =
          ((k ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ))) * (r : ℝ) ^ n := by
      have hf_mem : f j = (r : ℝ) ^ j / (j ! : ℝ) := Set.indicator_of_mem hjk _
      rw [hf_mem]; dsimp only [g]
      rw [show n - j + (k + 1) = k + 1 + n - j by omega,
        show (r : ℝ) ^ j / (j ! : ℝ) * ((k ! : ℝ) * (r : ℝ) ^ (n - j) / ((k + 1 + n - j)! : ℝ)) =
          ((k ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ))) *
            ((r : ℝ) ^ j * (r : ℝ) ^ (n - j))
          by ring,
        ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hjn)]
    have hsplit : ∑ j ∈ Finset.range (n + 1), f j * g (n - j) =
        ∑ j ∈ Finset.range (min (n + 1) (k + 1)),
          ((k ! : ℝ) / ((j ! : ℝ) * ((k + 1 + n - j)! : ℝ))) * (r : ℝ) ^ n := by
      rcases le_total (n + 1) (k + 1) with hnk | hkn
      · rw [min_eq_left hnk]; exact Finset.sum_congr rfl fun j hj ↦
          hterm_eq j (Finset.mem_range.mp hj) (lt_of_lt_of_le (Finset.mem_range.mp hj) hnk)
      · rw [min_eq_right hkn, ← Finset.sum_subset (Finset.range_mono hkn)
          (fun j _ hjk ↦ by rw [hf_zero j hjk, zero_mul])]
        exact Finset.sum_congr rfl fun j hj ↦
          hterm_eq j (lt_of_lt_of_le (Finset.mem_range.mp hj) hkn) (Finset.mem_range.mp hj)
    rw [hsplit, ← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (sum_range_min_factorial_le k n) (by positivity)).trans_eq
      (by ring)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hprod_le (exp_pos _).le).trans_eq
    (by rw [← exp_add, neg_add_cancel, exp_zero])

/-- Uniform bound `|poissonSteinSol r h k| ≤ 1` for all `r : ℝ≥0`, `k : ℕ`, and `0 ≤ h j ≤ 1`. -/
theorem abs_poissonSteinSol_le_one (r : ℝ≥0) {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h k| ≤ 1 := by
  by_cases hr : r = 0
  · subst hr; exact abs_poissonSteinSol_zero_rate_le_one hh k
  · cases k with
    | zero => simp
    | succ k =>
      have hint : Integrable h Po(r) := integrable_of_bounded .of_discrete
        ⟨1, fun j ↦ abs_le.mpr ⟨by linarith [(hh j).1], (hh j).2⟩⟩
      let u : ℕ → ℝ := fun m ↦ poissonSteinSetSol r {m} (k + 1)
      have hu_pos {m : ℕ} (hmk : m < k + 1) : 0 ≤ u m := by
        rw [show u m = _ from poissonSteinSetSol_singleton_succ_of_gt hr (Nat.lt_succ_iff.mp hmk)]
        exact mul_nonneg measureReal_nonneg (tsum_nonneg fun _ ↦ by positivity)
      have hu_neg {m : ℕ} (hmk : k + 1 ≤ m) : u m ≤ 0 := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [show u (m' + 1) = _ from poissonSteinSetSol_singleton_succ_of_lt hr (by omega)]
        linarith [mul_nonneg (mul_nonneg (measureReal_nonneg (μ := Po(r)) (s := {m' + 1}))
          (by positivity : 0 ≤ (k ! : ℝ) / (r : ℝ) ^ (k + 1)))
          (Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k + 1)) ↦
            (by positivity : 0 ≤ (r : ℝ) ^ j / (j ! : ℝ)))]
      have hs_h := hasSum_poissonSteinSol_pointMass hr hint (k + 1)
      have hs_one : HasSum u 0 := by
        simpa [u] using hasSum_poissonSteinSol_pointMass hr (integrable_const (1 : ℝ)) (k + 1)
      have htail_eq := hs_one.summable.sum_add_tsum_nat_add (k + 1)
      rw [hs_one.tsum_eq] at htail_eq
      have hsum_u_le_one : ∑ m ∈ Finset.range (k + 1), u m ≤ 1 := by
        have hsum_eq : ∑ m ∈ Finset.range (k + 1), u m =
            exp (-(r : ℝ)) * (∑ m ∈ Finset.range (k + 1), (r : ℝ) ^ m / (m ! : ℝ)) *
              (∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) := by
          rw [Finset.sum_congr rfl fun m hm ↦ poissonSteinSetSol_singleton_succ_of_gt hr
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), ← Finset.sum_mul]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [poissonMeasure_real_singleton]; ring
        exact hsum_eq ▸ exp_neg_mul_sum_mul_tsum_le_one r k
      have hsplit_h := hs_h.summable.sum_add_tsum_nat_add (k + 1)
      rw [hs_h.tsum_eq] at hsplit_h
      have h1_nn : 0 ≤ ∑ m ∈ Finset.range (k + 1), h m * u m :=
        Finset.sum_nonneg fun m hm ↦ mul_nonneg (hh m).1 (hu_pos (Finset.mem_range.mp hm))
      have h1_le : ∑ m ∈ Finset.range (k + 1), h m * u m ≤ ∑ m ∈ Finset.range (k + 1), u m :=
        Finset.sum_le_sum fun m hm ↦
          mul_le_of_le_one_left (hu_pos (Finset.mem_range.mp hm)) (hh m).2
      have h2_np : ∑' i : ℕ, h (i + (k + 1)) * u (i + (k + 1)) ≤ 0 :=
        tsum_nonpos fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hh _).1 (hu_neg (by omega))
      have h2_ge : ∑' i : ℕ, u (i + (k + 1)) ≤ ∑' i : ℕ, h (i + (k + 1)) * u (i + (k + 1)) :=
        (hs_one.summable.comp_injective (add_left_injective (k + 1))).tsum_le_tsum
          (fun i ↦ by nlinarith [(hh (i + (k + 1))).2, hu_neg (by omega : k + 1 ≤ i + (k + 1))])
          (hs_h.summable.comp_injective (add_left_injective (k + 1)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Barbour–Eagleson supremum bound `|poissonSteinSol r h k| ≤ min 1 (4 / √r)` (`r ≠ 0`,
`0 ≤ h j ≤ 1`). -/
theorem abs_poissonSteinSol_le_min {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) (k : ℕ) :
    |poissonSteinSol r h k| ≤ min 1 (4 / Real.sqrt (r : ℝ)) := by
  refine le_min (abs_poissonSteinSol_le_one r hh k) ?_
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hsq_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  by_cases hr1 : (r : ℝ) < 1
  · exact (abs_poissonSteinSol_le_one r hh k).trans
      ((le_div_iff₀ hsq_pos).mpr (by linarith [Real.sqrt_le_one.mpr hr1.le]))
  · push Not at hr1
    let g := poissonSteinSol r h
    have hint : Integrable h Po(r) := integrable_of_bounded .of_discrete
      ⟨1, fun j ↦ abs_le.mpr ⟨by linarith [(hh j).1], (hh j).2⟩⟩
    have hlip : ∀ a b : ℕ, |g a - g b| ≤ (r : ℝ)⁻¹ * |(a : ℝ) - (b : ℝ)| :=
      abs_sub_le_mul_abs_sub_of_fwdDiff_le fun j ↦
        (abs_poissonSteinSol_succ_sub_le hr hh j).trans
          ((one_sub_exp_neg_div_le_min hr).trans (min_le_right _ _))
    have hpoint (j : ℕ) : |(r : ℝ) - (j : ℝ)| * |g j| ≤ 2 := by
      have heq := poissonSteinOp_poissonSteinSol r hint j
      rw [poissonSteinOp_apply] at heq
      have habs := congrArg abs (show ((r : ℝ) - (j : ℝ)) * g j =
        (h j - ∫ m, h m ∂Po(r)) - (r : ℝ) * (g (j + 1) - g j) by linarith)
      rw [abs_mul] at habs
      have hint0 : 0 ≤ ∫ m, h m ∂Po(r) := integral_nonneg fun m ↦ (hh m).1
      have hint1 : ∫ m, h m ∂Po(r) ≤ 1 :=
        (integral_mono hint (integrable_const 1) fun m ↦ (hh m).2).trans_eq (by simp)
      have hrdiff : |(r : ℝ) * (g (j + 1) - g j)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact (mul_le_mul_of_nonneg_left (abs_poissonSteinSol_succ_sub_le hr hh j) hr_pos.le).trans
          (by rw [mul_div_cancel₀ _ hr_pos.ne']; linarith [exp_pos (-(r : ℝ))])
      exact habs.trans_le ((abs_sub _ _).trans (by
        linarith [abs_le.mpr (⟨by linarith [(hh j).1], by linarith [(hh j).2]⟩ :
          -1 ≤ h j - ∫ m, h m ∂Po(r) ∧ h j - ∫ m, h m ∂Po(r) ≤ 1)]))
    let m : ℕ := ⌊Real.sqrt (r : ℝ)⌋₊ + 1
    have hm_gt : Real.sqrt (r : ℝ) < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (Real.sqrt (r : ℝ))
    have hm_le : (m : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
      dsimp only [m]; push_cast
      linarith [Real.one_le_sqrt.mpr hr1, Nat.floor_le (Real.sqrt_nonneg (r : ℝ))]
    have hm_div : (m : ℝ) / (r : ℝ) ≤ 2 / Real.sqrt (r : ℝ) := by
      rw [div_le_div_iff₀ hr_pos hsq_pos]
      exact (mul_le_mul_of_nonneg_right hm_le hsq_pos.le).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt hr_pos.le])
    have hclose (k₀ : ℕ) (hdist : Real.sqrt (r : ℝ) ≤ |(r : ℝ) - (k₀ : ℝ)|)
        (hd : |(k : ℝ) - (k₀ : ℝ)| = (m : ℝ)) : |g k| ≤ 4 / Real.sqrt (r : ℝ) := by
      have hgk₀ : |g k₀| ≤ 2 / Real.sqrt (r : ℝ) := (le_div_iff₀ hsq_pos).mpr <|
        mul_comm |g k₀| _ ▸ (mul_le_mul_of_nonneg_right hdist (abs_nonneg _)).trans (hpoint k₀)
      have hstep : |g k - g k₀| ≤ 2 / Real.sqrt (r : ℝ) :=
        (by simpa [hd] using hlip k k₀ : |g k - g k₀| ≤ (r : ℝ)⁻¹ * (m : ℝ)).trans
          (div_eq_inv_mul (m : ℝ) (r : ℝ) ▸ hm_div)
      calc |g k| = |(g k - g k₀) + g k₀| := by ring_nf
        _ ≤ |g k - g k₀| + |g k₀| := abs_add_le _ _
        _ ≤ 2 / Real.sqrt (r : ℝ) + 2 / Real.sqrt (r : ℝ) := add_le_add hstep hgk₀
        _ = 4 / Real.sqrt (r : ℝ) := by ring
    by_cases hkr : (r : ℝ) ≤ (k : ℝ)
    · refine hclose (k + m) ?_ ?_
      · push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · push_cast; rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg m)]
    · push Not at hkr
      by_cases hkm : k ≤ m
      · have hd : |(k : ℝ) - ((0 : ℕ) : ℝ)| = (k : ℝ) := by
          rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        have hstep : |g k - g 0| ≤ 2 / Real.sqrt (r : ℝ) :=
          (by simpa [hd] using hlip k 0 : |g k - g 0| ≤ (r : ℝ)⁻¹ * (k : ℝ)).trans <|
            (div_eq_inv_mul (k : ℝ) (r : ℝ)).symm.le.trans <|
              (div_le_div_of_nonneg_right (by exact_mod_cast hkm) hr_pos.le).trans hm_div
        rw [show g 0 = 0 from poissonSteinSol_zero r h, sub_zero] at hstep
        exact hstep.trans (div_le_div_of_nonneg_right (by norm_num) hsq_pos.le)
      · push Not at hkm
        refine hclose (k - m) ?_ ?_
        · rw [Nat.cast_sub hkm.le, abs_of_nonneg (by linarith)]; linarith
        · rw [Nat.cast_sub hkm.le, sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg m)]

private lemma poissonSteinSol_rescale_of_abs_le {r : ℝ≥0} {h : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hh : ∀ j, |h j| ≤ M) :
    ∃ h₀ : ℕ → ℝ, (∀ j, 0 ≤ h₀ j ∧ h₀ j ≤ 1) ∧
      ∀ n, poissonSteinSol r h n = 2 * M * poissonSteinSol r h₀ n := by
  refine ⟨fun j ↦ (2 * M)⁻¹ * (h j + M), fun j ↦ ?_, fun n ↦ ?_⟩
  · have hj := abs_le.mp (hh j)
    dsimp only; rw [inv_mul_eq_div]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  · have h1 := poissonSteinSol_const_mul r (2 * M) (fun j ↦ (2 * M)⁻¹ * (h j + M)) n
    have hfn : (fun j ↦ 2 * M * ((2 * M)⁻¹ * (h j + M))) = fun j ↦ h j + M := by ext j; field_simp
    rwa [hfn, poissonSteinSol_add_const r (integrable_of_bounded .of_discrete ⟨M, hh⟩) M n] at h1

/-- Rescaled Barbour–Eagleson forward-difference bound for `|h j| ≤ M` (`0 ≤ M`, `r ≠ 0`). -/
theorem abs_poissonSteinSol_succ_sub_le_of_abs_le {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ j, |h j| ≤ M) (k : ℕ) :
    |poissonSteinSol r h (k + 1) - poissonSteinSol r h k| ≤
      2 * M * ((1 - exp (-(r : ℝ))) / (r : ℝ)) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [show h = fun _ ↦ 0 from funext fun j ↦ abs_nonpos_iff.mp (hh j)]; simp
  · obtain ⟨h₀, hh₀, hrel⟩ := poissonSteinSol_rescale_of_abs_le hM_pos hh (r := r)
    rw [hrel (k + 1), hrel k, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * M)]
    exact mul_le_mul_of_nonneg_left (abs_poissonSteinSol_succ_sub_le hr hh₀ k) (by positivity)

/-- Rescaled Barbour–Eagleson supremum bound for `|h j| ≤ M` (`0 ≤ M`, `r ≠ 0`). -/
theorem abs_poissonSteinSol_le_of_abs_le {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ j, |h j| ≤ M) (k : ℕ) :
    |poissonSteinSol r h k| ≤ 2 * M * min 1 (4 / Real.sqrt (r : ℝ)) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [show h = fun _ ↦ 0 from funext fun j ↦ abs_nonpos_iff.mp (hh j)]; simp
  · obtain ⟨h₀, hh₀, hrel⟩ := poissonSteinSol_rescale_of_abs_le hM_pos hh (r := r)
    rw [hrel k, abs_mul, abs_of_pos (by positivity : 0 < 2 * M)]
    exact mul_le_mul_of_nonneg_left (abs_poissonSteinSol_le_min hr hh₀ k) (by positivity)

/-- Indicator specialization of Barbour–Eagleson's forward-difference bound (`r ≠ 0`). -/
theorem abs_poissonSteinSetSol_succ_sub_le {r : ℝ≥0} (hr : r ≠ 0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSetSol r A (k + 1) - poissonSteinSetSol r A k| ≤
      (1 - exp (-(r : ℝ))) / (r : ℝ) := by
  rw [poissonSteinSetSol_apply, poissonSteinSetSol_apply]
  exact abs_poissonSteinSol_succ_sub_le hr (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k

/-- Indicator specialization of Barbour–Eagleson's supremum bound (`r ≠ 0`). -/
theorem abs_poissonSteinSetSol_le_min {r : ℝ≥0} (hr : r ≠ 0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSetSol r A k| ≤ min 1 (4 / Real.sqrt (r : ℝ)) := by
  rw [poissonSteinSetSol_apply]
  exact abs_poissonSteinSol_le_min hr (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k

/-- Discrete Lipschitz bound for `poissonSteinSetSol r A` (`r ≠ 0`) across `a, b : ℕ`. -/
theorem abs_poissonSteinSetSol_sub_le_mul_abs_sub {r : ℝ≥0} (hr : r ≠ 0) (A : Set ℕ) (a b : ℕ) :
    |poissonSteinSetSol r A a - poissonSteinSetSol r A b| ≤
      ((1 - exp (-(r : ℝ))) / (r : ℝ)) * |(a : ℝ) - (b : ℝ)| :=
  abs_sub_le_mul_abs_sub_of_fwdDiff_le (abs_poissonSteinSetSol_succ_sub_le hr A) a b

/-! ### Bridge to `chenSteinSol` and `barbourEaglesonFactor` bounds -/

private lemma sum_range_measureReal_singleton_eq_Iio (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    ∑ j ∈ Finset.range k, μ.real {j} = μ.real (Set.Iio k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show Set.Iio (m + 1) = Set.Iio m ∪ {m} by
        ext j; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by simp) MeasurableSet.of_discrete]

private lemma sum_range_indicator_mul_measureReal_eq_inter_Iio (μ : Measure ℕ) [IsFiniteMeasure μ]
    (A : Set ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, A.indicator (fun _ ↦ (1 : ℝ)) j * μ.real {j} =
      μ.real (A ∩ Set.Iio k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show Set.Iio (m + 1) = Set.Iio m ∪ {m} by
        ext j; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]; omega,
      Set.inter_union_distrib_left,
      measureReal_union (Disjoint.mono inter_subset_right inter_subset_right (by simp))
        MeasurableSet.of_discrete]
    congr 1
    by_cases hm : m ∈ A
    · rw [Set.indicator_of_mem hm, one_mul,
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hm)]
    · rw [Set.indicator_of_notMem hm, zero_mul,
        Disjoint.inter_eq (Set.disjoint_singleton_right.mpr hm), measureReal_empty]

/-- For every positive rate `0 < r`, `chenSteinSol r A` agrees pointwise with
`poissonSteinSetSol r A`. -/
theorem chenSteinSol_eq_poissonSteinSetSol {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    chenSteinSol r A k = poissonSteinSetSol r A k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show chenSteinSol r A (m + 1) =
        (Real.exp (r : ℝ) * (m ! : ℝ) / (r : ℝ) ^ (m + 1)) *
          ((poissonMeasure r).real (A ∩ Set.Iio (m + 1)) -
            (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio (m + 1))) by
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
        chenSteinSol_of_pos hr A (Nat.succ_pos m)]
    rw [poissonSteinSetSol_apply, poissonSteinSol_succ_eq_sum_poissonMeasure hr.ne',
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    congr 1
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_range_indicator_mul_measureReal_eq_inter_Iio (poissonMeasure r) A (m + 1),
      sum_range_measureReal_singleton_eq_Iio (poissonMeasure r) (m + 1)]

/-- Uniform sup-norm bound `|chenSteinSol r A k| ≤ 1` for every `0 < r`, `A ⊆ ℕ`, and `k : ℕ`. -/
theorem abs_chenSteinSol_le_one {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    |chenSteinSol r A k| ≤ 1 := by
  rw [chenSteinSol_eq_poissonSteinSetSol hr A k, poissonSteinSetSol_apply]
  exact abs_poissonSteinSol_le_one r (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k

/-- Barbour–Eagleson first-difference magic-factor bound: for `0 < r`, `A ⊆ ℕ`, and `k : ℕ`,
`|chenSteinSol r A (k + 1) - chenSteinSol r A k| ≤ barbourEaglesonFactor r`. -/
theorem abs_chenSteinSol_succ_sub_le {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    |chenSteinSol r A (k + 1) - chenSteinSol r A k| ≤ barbourEaglesonFactor r := by
  rw [chenSteinSol_eq_poissonSteinSetSol hr A (k + 1), chenSteinSol_eq_poissonSteinSetSol hr A k,
    barbourEaglesonFactor_of_ne_zero (NNReal.coe_pos.mpr hr).ne']
  exact abs_poissonSteinSetSol_succ_sub_le hr.ne' A k

/-- Global discrete Lipschitz estimate for `chenSteinSol`: for `0 < r`, `A ⊆ ℕ`, and `u, v : ℕ`,
`|chenSteinSol r A u - chenSteinSol r A v| ≤ barbourEaglesonFactor r * |(u : ℝ) - (v : ℝ)|`. -/
theorem abs_chenSteinSol_sub_le {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (u v : ℕ) :
    |chenSteinSol r A u - chenSteinSol r A v| ≤
      barbourEaglesonFactor r * |(u : ℝ) - (v : ℝ)| := by
  rw [chenSteinSol_eq_poissonSteinSetSol hr A u, chenSteinSol_eq_poissonSteinSetSol hr A v,
    barbourEaglesonFactor_of_ne_zero (NNReal.coe_pos.mpr hr).ne']
  exact abs_poissonSteinSetSol_sub_le_mul_abs_sub hr.ne' A u v

end PaperLib.ProbabilityTheory
