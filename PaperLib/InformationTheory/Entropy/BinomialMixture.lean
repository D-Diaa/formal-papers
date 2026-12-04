/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Binomial-Mixture Logarithmic Expectation Asymptotics

This module proves one-sided and two-sided asymptotic transfer theorems for expectations of
logarithmically growing sequences `f : ℕ → ℝ` evaluated along binomial distributions `Bin(N, p)`
with `0 < p ≤ 1`, all under standard Lean axioms:

1. **One-sided lower-bound transfer
   (`PaperLib.InformationTheory.eventually_le_binomial_expectation_log`)**:
   if `0 < p ≤ 1`, `f 0 = 0`, `|f n - (c * log n + d)| ≤ B * (1 + log n)` for all `n ≥ 1`, and
   `c * log n + d - ε ≤ f n` eventually, then
   `c * log (N * p) + d - ε ≤ ∑ n ∈ Finset.Iic N, (N.choose n) * p^n * (1 - p)^(N - n) * f n`
   eventually as `N → ∞`.
2. **Two-sided asymptotic transfer
   (`PaperLib.InformationTheory.tendsto_binomial_expectation_log_asymptotics`)**:
   if `0 < p ≤ 1`, `f 0 = 0`, and `f n - (c * log n + d) → 0` as `n → ∞`, then
   `∑ n ∈ Finset.Iic N, (N.choose n) * p^n * (1 - p)^(N - n) * f n - (c * log (N * p) + d) → 0`
   as `N → ∞`.

## Main results

- `PaperLib.InformationTheory.eventually_le_binomial_expectation_log`: one-sided lower-bound
  binomial-mixture logarithmic expectation asymptotics.
- `PaperLib.InformationTheory.tendsto_binomial_expectation_log_asymptotics`: two-sided
  binomial-mixture logarithmic expectation asymptotics.

## References

- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9, Zbl 1256.94002.

## Tags

binomial distribution, logarithmic asymptotics, expectation transfer, concentration
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

namespace PaperLib.InformationTheory

/-! ### 1. Binomial Moment and Concentration Preliminaries -/

section BinomialPreliminaries

private lemma abs_log_sub_log_le_of_half_le {x y : ℝ} (hy : 0 < y) (hlo : y / 2 ≤ x) :
    |Real.log x - Real.log y| ≤ (2 / y) * |x - y| := by
  have hx : 0 < x := by linarith
  have hr : 1 / 2 ≤ x / y := by rw [div_le_div_iff₀ two_pos hy]; linarith
  have h1 : Real.log (x / y) ≤ 2 * |x / y - 1| := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    linarith [le_abs_self (x / y - 1), abs_nonneg (x / y - 1)]
  have h2 : -Real.log (x / y) ≤ 2 * |x / y - 1| := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hx hy))
    rw [Real.log_inv] at h
    have hinv : (x / y)⁻¹ - 1 = (1 - x / y) / (x / y) := by field_simp [(div_pos hx hy).ne']
    have hdiv : (1 - x / y) / (x / y) ≤ |x / y - 1| / (1 / 2) := by
      refine div_le_div₀ (abs_nonneg _) ?_ (by norm_num) hr
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [show |x / y - 1| / (1 / 2) = 2 * |x / y - 1| by ring]
  rw [← Real.log_div hx.ne' hy.ne']
  have habs : |Real.log (x / y)| ≤ 2 * |x / y - 1| := abs_le.mpr ⟨by linarith, h1⟩
  have hid : x / y - 1 = (x - y) / y := by field_simp [hy.ne']
  rw [hid, abs_div, abs_of_pos hy] at habs
  linarith [show 2 * (|x - y| / y) = (2 / y) * |x - y| by ring]

private lemma sum_binomial_weights_eq_one (N : ℕ) (p : ℝ) :
    ∑ n ∈ Finset.Iic N, (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  have h := (add_pow p (1 - p) N).symm
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun n _ ↦ by ring).trans h

private lemma sum_binomial_sq_sub_eq (N : ℕ) (q : unitInterval) :
    ∑ n ∈ Finset.Iic N,
      (N.choose n : ℝ) * (q : ℝ) ^ n * (1 - (q : ℝ)) ^ (N - n) * ((n : ℝ) - (q : ℝ) * N) ^ 2 =
      (N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) Bin(ℝ, N, q) Bin(ℝ, N, q) := ⟨aemeasurable_id, Measure.map_id⟩
  have hvar := TauCeti.Probability.variance_of_hasLaw_binomial hlaw
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, N, q) = (q : ℝ) * N := integral_of_hasLaw_binomial hlaw
  rw [variance_eq_integral aemeasurable_id] at hvar
  dsimp only [id] at hvar
  rw [hmean, integral_map_cast_binomial] at hvar
  have hsum : ∑ k ∈ Finset.Iic N,
      (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (N - k) * ((k : ℝ) - (q : ℝ) * N) ^ 2 =
      ∑ k ∈ Finset.Iic N,
        ((N.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (N - k)) •
          ((k : ℝ) - (q : ℝ) * N) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
  rw [hsum, hvar]
  ring

private lemma sum_binomial_abs_sub_le_sqrt {N : ℕ} (hN : 1 ≤ N) (q : unitInterval) :
    ∑ n ∈ Finset.Iic N,
      (N.choose n : ℝ) * (q : ℝ) ^ n * (1 - (q : ℝ)) ^ (N - n) * |(n : ℝ) - (q : ℝ) * N| ≤
      √(N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let t : ℝ := √(N : ℝ)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hN_pos
  have ht_sq : t ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  let w : ℕ → ℝ := fun n ↦ (N.choose n : ℝ) * (q : ℝ) ^ n * (1 - (q : ℝ)) ^ (N - n)
  have hpt : ∀ n ∈ Finset.Iic N,
      w n * |(n : ℝ) - (q : ℝ) * N| ≤
        w n * (t / 2 + ((n : ℝ) - (q : ℝ) * N) ^ 2 / (2 * t)) := fun n _ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ binomial_nonneg
    have hsq := sq_nonneg (|(n : ℝ) - (q : ℝ) * N| - t)
    rw [sub_sq, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : 2 * t * |(n : ℝ) - (q : ℝ) * N| ≤ t ^ 2 + ((n : ℝ) - (q : ℝ) * N) ^ 2)
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * t))
    have hid1 : (2 * t * |(n : ℝ) - (q : ℝ) * N|) * (2 * t)⁻¹ = |(n : ℝ) - (q : ℝ) * N| := by
      field_simp [ht_pos.ne']
    have hid2 : (t ^ 2 + ((n : ℝ) - (q : ℝ) * N) ^ 2) * (2 * t)⁻¹ =
        t / 2 + ((n : ℝ) - (q : ℝ) * N) ^ 2 / (2 * t) := by
      field_simp [ht_pos.ne']
    linarith
  have hq_prod : (q : ℝ) * (1 - (q : ℝ)) ≤ 1 := by
    have h0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
    have h1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
    nlinarith
  calc ∑ n ∈ Finset.Iic N, w n * |(n : ℝ) - (q : ℝ) * N|
    _ ≤ ∑ n ∈ Finset.Iic N, w n * (t / 2 + ((n : ℝ) - (q : ℝ) * N) ^ 2 / (2 * t)) :=
        Finset.sum_le_sum hpt
    _ = (t / 2) * (∑ n ∈ Finset.Iic N, w n) +
          (1 / (2 * t)) * (∑ n ∈ Finset.Iic N, w n * ((n : ℝ) - (q : ℝ) * N) ^ 2) := by
        have hsplit : ∀ n ∈ Finset.Iic N,
            w n * (t / 2 + ((n : ℝ) - (q : ℝ) * N) ^ 2 / (2 * t)) =
              (t / 2) * w n + (1 / (2 * t)) * (w n * ((n : ℝ) - (q : ℝ) * N) ^ 2) :=
          fun n _ ↦ by ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = t / 2 + (1 / (2 * t)) * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
        rw [sum_binomial_weights_eq_one N (q : ℝ), sum_binomial_sq_sub_eq N q, mul_one]
    _ ≤ t / 2 + (1 / (2 * t)) * (N : ℝ) := by gcongr; nlinarith
    _ = t / 2 + (1 / (2 * t)) * t ^ 2 := by rw [ht_sq]
    _ = t := by field_simp [ht_pos.ne']; ring

private lemma tendsto_one_add_log_mul_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) * Real.exp (-α * (N : ℝ))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun N : ℕ ↦ α * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hα
  have hlim : Tendsto (fun N : ℕ ↦ α⁻¹ * ((α * (N : ℝ)) ^ 1 * Real.exp (-(α * (N : ℝ)))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul α⁻¹
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hlog_le : 1 + Real.log (N : ℝ) ≤ (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hN_pos]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  calc (1 + Real.log (N : ℝ)) * Real.exp (-α * (N : ℝ))
    _ ≤ (N : ℝ) * Real.exp (-α * (N : ℝ)) := mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
    _ = α⁻¹ * ((α * (N : ℝ)) ^ 1 * Real.exp (-(α * (N : ℝ)))) := by
        rw [pow_one, neg_mul]; field_simp [hα.ne']

end BinomialPreliminaries

/-! ### 2. Binomial-Mixture Logarithmic Expectation Asymptotics -/

section BinomialLogMixture

private lemma abs_sub_affine_log_le_of_bound {p c d B : ℝ} (hp1 : p ≤ 1)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hB_nn : 0 ≤ B)
    (hB : ∀ n : ℕ, 1 ≤ n → |f n - (c * Real.log (n : ℝ) + d)| ≤ B * (1 + Real.log (n : ℝ)))
    {N : ℕ} (hNp_ge1 : 1 ≤ (N : ℝ) * p) :
    ∀ n ∈ Finset.Iic N,
      |f n - (c * Real.log ((N : ℝ) * p) + d)| ≤
        ((B + |d|) + (B + |c|) + 1) * (1 + Real.log (N : ℝ)) := by
  have hlogNp_nn : 0 ≤ Real.log ((N : ℝ) * p) := Real.log_nonneg hNp_ge1
  have hlogNp_le : Real.log ((N : ℝ) * p) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  let K : ℝ := (B + |d|) + (B + |c|) + 1
  intro n hn
  have hn_le_N : n ≤ N := Finset.mem_Iic.mp hn
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [hf0, zero_sub]
    calc |-(c * Real.log ((N : ℝ) * p) + d)|
      _ = |c * Real.log ((N : ℝ) * p) + d| := abs_neg _
      _ ≤ |c * Real.log ((N : ℝ) * p)| + |d| := abs_add_le _ _
      _ = |c| * Real.log ((N : ℝ) * p) + |d| := by rw [abs_mul, abs_of_nonneg hlogNp_nn]
      _ ≤ |c| * Real.log (N : ℝ) + |d| := by gcongr
      _ ≤ K * (1 + Real.log (N : ℝ)) := by
          dsimp only [K]; nlinarith [hB_nn, abs_nonneg c, abs_nonneg d, hlogNp_nn.trans hlogNp_le]
  · have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn_pos)
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hn_pos) (Nat.cast_le.mpr hn_le_N)
    have hlog_diff : |Real.log (n : ℝ) - Real.log ((N : ℝ) * p)| ≤ Real.log (N : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |f n - (c * Real.log ((N : ℝ) * p) + d)|
      _ = |(f n - (c * Real.log (n : ℝ) + d)) +
            c * (Real.log (n : ℝ) - Real.log ((N : ℝ) * p))| := by ring_nf
      _ ≤ |f n - (c * Real.log (n : ℝ) + d)| +
            |c| * |Real.log (n : ℝ) - Real.log ((N : ℝ) * p)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ B * (1 + Real.log (n : ℝ)) + |c| * Real.log (N : ℝ) :=
          add_le_add (hB n hn_pos) (mul_le_mul_of_nonneg_left hlog_diff (abs_nonneg c))
      _ ≤ B * (1 + Real.log (N : ℝ)) + |c| * Real.log (N : ℝ) := by gcongr
      _ ≤ K * (1 + Real.log (N : ℝ)) := by
          dsimp only [K]; nlinarith [hB_nn, abs_nonneg c, abs_nonneg d, hlogNp_nn.trans hlogNp_le]

private lemma binomial_tail_weights_le_two_exp (N : ℕ) (q : unitInterval) :
    let P_in : ℕ → Prop := fun n ↦ |(n : ℝ) - (q : ℝ) * (N : ℝ)| ≤ (q : ℝ) * (N : ℝ) / 2
    ∀ [DecidablePred P_in],
      ∑ n ∈ (Finset.Iic N).filter (fun n ↦ ¬ P_in n),
        (N.choose n : ℝ) * (q : ℝ) ^ n * (1 - (q : ℝ)) ^ (N - n) ≤
        2 * Real.exp (-((3 / 28 : ℝ) * (q : ℝ)) * (N : ℝ)) := by
  classical
  intro P_in _
  let S_out : Finset ℕ := (Finset.Iic N).filter (fun n ↦ ¬ P_in n)
  let E : Set ℕ := {k : ℕ | (q : ℝ) * (N : ℝ) / 2 ≤ |(k : ℝ) - (q : ℝ) * (N : ℝ)|}
  have hsub : (S_out : Set ℕ) ⊆ E := fun n hn ↦ by
    have hnot := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    dsimp only [P_in] at hnot
    exact (lt_of_not_ge hnot).le
  have hsum_eq :
      ∑ n ∈ S_out, (N.choose n : ℝ) * (q : ℝ) ^ n * (1 - (q : ℝ)) ^ (N - n) =
        Bin(N, q).real (S_out : Set ℕ) := by
    simp_rw [← binomial_real_singleton (n := N) (p := q)]
    rw [← sum_measureReal_singleton]
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  have hbern := PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le_exp N q
    (δ := (q : ℝ) * (N : ℝ) / 2) (by positivity)
  have hexp_le :
      -((q : ℝ) * (N : ℝ) / 2) ^ 2 /
          (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + ((q : ℝ) * (N : ℝ) / 2) / 3)) ≤
        -((3 / 28 : ℝ) * (q : ℝ)) * (N : ℝ) := by
    let x : ℝ := (q : ℝ) * (N : ℝ)
    rcases eq_or_lt_of_le (show 0 ≤ x by positivity) with hx0 | _
    · have hqN0 : (q : ℝ) * (N : ℝ) = 0 := hx0.symm
      have hNq0 : (N : ℝ) * (q : ℝ) = 0 := by rw [mul_comm]; exact hqN0
      have hrhs : -((3 / 28 : ℝ) * (q : ℝ)) * (N : ℝ) = 0 := by
        rw [neg_mul, mul_assoc, hqN0]; ring
      rw [hqN0, hNq0, hrhs]
      norm_num
    · have hden_pos : 0 < 2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + (x / 2) / 3) := by
        have hvar_nn : 0 ≤ (N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hq0) (sub_nonneg.mpr hq1)
        linarith
      have hden_le : 2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + (x / 2) / 3) ≤ (7 / 3 : ℝ) * x := by
        have h1 : (N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) ≤ x * 1 := by dsimp only [x]; nlinarith
        linarith
      have hdiv : ((3 / 28 : ℝ) * x) * (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + (x / 2) / 3)) ≤
          (x / 2) ^ 2 :=
        (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans_eq (by ring)
      have hfrac := (le_div_iff₀ hden_pos).mpr hdiv
      have hid1 : -(x / 2) ^ 2 / (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + (x / 2) / 3)) =
          -((x / 2) ^ 2 / (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + (x / 2) / 3))) := by ring
      have hid2 : -((3 / 28 : ℝ) * (q : ℝ)) * (N : ℝ) = -((3 / 28 : ℝ) * x) := by
        dsimp only [x]; ring
      dsimp only [x] at hid1 hid2 hfrac
      linarith [hid1, hid2]
  calc ∑ n ∈ S_out, (N.choose n : ℝ) * (q : ℝ) ^ n * (1 - (q : ℝ)) ^ (N - n)
    _ = Bin(N, q).real (S_out : Set ℕ) := hsum_eq
    _ ≤ Bin(N, q).real E := measureReal_mono hsub
    _ ≤ 2 * Real.exp (-((q : ℝ) * (N : ℝ) / 2) ^ 2 /
          (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + ((q : ℝ) * (N : ℝ) / 2) / 3))) := hbern
    _ ≤ 2 * Real.exp (-((3 / 28 : ℝ) * (q : ℝ)) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two

private lemma binomial_bulk_sum_ge {p c d ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → ℝ} {N N₀ : ℕ} (hN_ge1 : 1 ≤ N)
    (hNp_ge2 : 2 * max (N₀ : ℝ) 1 ≤ p * (N : ℝ))
    (hN₀ : ∀ n : ℕ, N₀ ≤ n → c * Real.log (n : ℝ) + d - ε / 4 ≤ f n)
    (hbulk_eps : (2 * |c| / p) / √(N : ℝ) < ε / 4) :
    let P_in : ℕ → Prop := fun n ↦ |(n : ℝ) - p * (N : ℝ)| ≤ p * (N : ℝ) / 2
    ∀ [DecidablePred P_in],
      -(ε / 2) ≤ ∑ n ∈ (Finset.Iic N).filter P_in,
        (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) *
          (f n - (c * Real.log ((N : ℝ) * p) + d)) := by
  intro P_in _
  let q : unitInterval := ⟨p, hp0.le, hp1⟩
  let w : ℕ → ℝ := fun n ↦ (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by
    simpa only [w] using binomial_nonneg (n := N) (p := q) (k := n)
  let S_in : Finset ℕ := (Finset.Iic N).filter P_in
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hε_pos : 0 < ε := by
    have h0 : 0 ≤ (2 * |c| / p) / √(N : ℝ) := by positivity
    linarith
  have hpt : ∀ n ∈ S_in,
      w n * (-(2 * |c| / ((N : ℝ) * p)) * |(n : ℝ) - p * (N : ℝ)| - ε / 4) ≤
        w n * (f n - (c * Real.log ((N : ℝ) * p) + d)) := fun n hn ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn n)
    have hn_in : |(n : ℝ) - p * (N : ℝ)| ≤ p * (N : ℝ) / 2 := (Finset.mem_filter.mp hn).2
    have hn_lo : p * (N : ℝ) / 2 ≤ (n : ℝ) := by linarith [(neg_le_abs _).trans hn_in]
    have hn_ge_N0 : N₀ ≤ n :=
      Nat.cast_le.mp (by linarith [le_max_left (N₀ : ℝ) 1] : (N₀ : ℝ) ≤ (n : ℝ))
    have hfn := hN₀ n hn_ge_N0
    have hlog_bd := abs_log_sub_log_le_of_half_le (by positivity : 0 < (N : ℝ) * p)
      (by linarith : (N : ℝ) * p / 2 ≤ (n : ℝ))
    have hc_bd : -(|c| * |Real.log (n : ℝ) - Real.log ((N : ℝ) * p)|) ≤
        c * (Real.log (n : ℝ) - Real.log ((N : ℝ) * p)) := by
      have h := neg_abs_le (c * (Real.log (n : ℝ) - Real.log ((N : ℝ) * p)))
      rwa [abs_mul] at h
    have hmul_bd : |c| * |Real.log (n : ℝ) - Real.log ((N : ℝ) * p)| ≤
        (2 * |c| / ((N : ℝ) * p)) * |(n : ℝ) - p * (N : ℝ)| := by
      calc |c| * |Real.log (n : ℝ) - Real.log ((N : ℝ) * p)|
        _ ≤ |c| * ((2 / ((N : ℝ) * p)) * |(n : ℝ) - (N : ℝ) * p|) :=
            mul_le_mul_of_nonneg_left hlog_bd (abs_nonneg c)
        _ = (2 * |c| / ((N : ℝ) * p)) * |(n : ℝ) - p * (N : ℝ)| := by
            rw [mul_comm (N : ℝ) p]; ring
    linarith
  have habs_sum : ∑ n ∈ S_in, w n * |(n : ℝ) - p * (N : ℝ)| ≤ √(N : ℝ) := by
    calc ∑ n ∈ S_in, w n * |(n : ℝ) - p * (N : ℝ)|
      _ ≤ ∑ n ∈ Finset.Iic N, w n * |(n : ℝ) - p * (N : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ ↦ mul_nonneg (hw_nn n) (abs_nonneg _))
      _ ≤ √(N : ℝ) := by
          simpa only [w] using sum_binomial_abs_sub_le_sqrt hN_ge1 q
  have hw_in_le1 : ∑ n ∈ S_in, w n ≤ 1 := by
    calc ∑ n ∈ S_in, w n
      _ ≤ ∑ n ∈ Finset.Iic N, w n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ ↦ hw_nn n)
      _ = 1 := sum_binomial_weights_eq_one N p
  have hcoeff_nn : 0 ≤ 2 * |c| / ((N : ℝ) * p) := by positivity
  have hratio : (2 * |c| / ((N : ℝ) * p)) * √(N : ℝ) = (2 * |c| / p) / √(N : ℝ) := by
    have hsq : (N : ℝ) = √(N : ℝ) ^ 2 := (Real.sq_sqrt hN_pos.le).symm
    calc (2 * |c| / ((N : ℝ) * p)) * √(N : ℝ)
      _ = (2 * |c| / (√(N : ℝ) ^ 2 * p)) * √(N : ℝ) := by rw [← hsq]
      _ = (2 * |c| / p) / √(N : ℝ) := by
          field_simp [(Real.sqrt_pos.mpr hN_pos).ne', hp0.ne']
  calc -(ε / 2)
    _ ≤ -((2 * |c| / p) / √(N : ℝ)) - ε / 4 := by linarith
    _ = -(2 * |c| / ((N : ℝ) * p)) * √(N : ℝ) - (ε / 4) * 1 := by
        rw [hratio.symm]; ring
    _ ≤ -(2 * |c| / ((N : ℝ) * p)) * (∑ n ∈ S_in, w n * |(n : ℝ) - p * (N : ℝ)|) -
          (ε / 4) * (∑ n ∈ S_in, w n) := by
        have h1 := mul_le_mul_of_nonneg_left habs_sum hcoeff_nn
        have h2 := mul_le_mul_of_nonneg_left hw_in_le1 (by positivity : 0 ≤ ε / 4)
        linarith
    _ = ∑ n ∈ S_in, w n * (-(2 * |c| / ((N : ℝ) * p)) * |(n : ℝ) - p * (N : ℝ)| - ε / 4) := by
        have hsplit : ∀ n ∈ S_in,
            w n * (-(2 * |c| / ((N : ℝ) * p)) * |(n : ℝ) - p * (N : ℝ)| - ε / 4) =
              -(2 * |c| / ((N : ℝ) * p)) * (w n * |(n : ℝ) - p * (N : ℝ)|) -
                (ε / 4) * w n := fun n _ ↦ by ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ ∑ n ∈ S_in, w n * (f n - (c * Real.log ((N : ℝ) * p) + d)) :=
        Finset.sum_le_sum hpt

/-- **One-sided lower-bound binomial-mixture logarithmic expectation asymptotics**:
if `0 < p ≤ 1`, `f 0 = 0`, `|f n - (c * log n + d)| ≤ B * (1 + log n)` for all `n ≥ 1`, and
`c * log n + d - ε ≤ f n` eventually, then `c * log (N * p) + d - ε ≤ E_{n ~ Bin(N, p)}[f n]`
eventually as `N → ∞`. -/
theorem eventually_le_binomial_expectation_log
    {p c d : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hbdd : ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n →
      |f n - (c * Real.log (n : ℝ) + d)| ≤ B * (1 + Real.log (n : ℝ)))
    (hlow : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, c * Real.log (n : ℝ) + d - ε ≤ f n) :
    ∀ ε > 0, ∀ᶠ N : ℕ in Filter.atTop,
      c * Real.log ((N : ℝ) * p) + d - ε ≤
        ∑ n ∈ Finset.Iic N, (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) * f n := by
  classical
  intro ε hε
  -- Step 1: Extract nonnegative growth bound `B` and asymptotic lower-bound threshold `N₀`.
  let q : unitInterval := ⟨p, hp0.le, hp1⟩
  let w : ℕ → ℕ → ℝ := fun N n ↦ (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n)
  have hw_nn : ∀ N n : ℕ, 0 ≤ w N n := fun N n ↦ by
    simpa only [w] using binomial_nonneg (n := N) (p := q) (k := n)
  obtain ⟨B₀, hB₀⟩ := hbdd
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hB : ∀ n : ℕ, 1 ≤ n → |f n - (c * Real.log (n : ℝ) + d)| ≤ B * (1 + Real.log (n : ℝ)) :=
    fun n hn ↦ (hB₀ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlow (ε / 4) (by positivity))
  let K : ℝ := (B + |d|) + (B + |c|) + 1
  have hK_pos : 0 < K := by positivity
  let α : ℝ := (3 / 28 : ℝ) * p
  have hα_pos : 0 < α := by positivity
  -- Step 2: Combine large-`N` thresholds for the bulk cutoff, tail decay, and bulk error.
  have htail_lim : Tendsto
      (fun N : ℕ ↦ 2 * K * ((1 + Real.log (N : ℝ)) * Real.exp (-α * (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_add_log_mul_exp_neg_mul hα_pos).const_mul (2 * K)
  have hbulk_lim : Tendsto (fun N : ℕ ↦ (2 * |c| / p) / √(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hN_large : ∀ᶠ N : ℕ in Filter.atTop, 2 * max (N₀ : ℝ) 1 ≤ p * (N : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hp0).eventually_ge_atTop (2 * max (N₀ : ℝ) 1)
  filter_upwards [hN_large,
    (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))),
    (hbulk_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))]
    with N hNp htail_eps hbulk_eps
  have hNp_ge2 : 2 ≤ p * (N : ℝ) := by linarith [le_max_right (N₀ : ℝ) 1]
  have hNp_ge1 : 1 ≤ (N : ℝ) * p := by linarith
  have hN_ge1 : 1 ≤ N := by
    by_contra hlt
    have h0 : N = 0 := by omega
    rw [h0] at hNp_ge2; simp only [Nat.cast_zero, mul_zero] at hNp_ge2; linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN_ge1)
  -- Step 3: Split the centered expectation sum into bulk (`S_in`) and tail (`S_out`).
  let P_in : ℕ → Prop := fun n ↦ |(n : ℝ) - p * (N : ℝ)| ≤ p * (N : ℝ) / 2
  let S_in : Finset ℕ := (Finset.Iic N).filter P_in
  let S_out : Finset ℕ := (Finset.Iic N).filter (fun n ↦ ¬ P_in n)
  have hsum_split : (∑ n ∈ Finset.Iic N, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d))) =
      (∑ n ∈ S_in, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d))) +
        (∑ n ∈ S_out, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Iic N) P_in _).symm
  -- Step 4: Bound the tail contribution by `-(ε / 4)` and the bulk contribution by `-(ε / 2)`.
  have hgr_all := abs_sub_affine_log_le_of_bound hp1 hf0 hB_nn hB hNp_ge1
  have htail_prob : ∑ n ∈ S_out, w N n ≤ 2 * Real.exp (-α * (N : ℝ)) := by
    simpa only [w, α] using binomial_tail_weights_le_two_exp N q
  have htail_ge : -(ε / 4) ≤
      ∑ n ∈ S_out, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d)) := by
    have hpt : ∀ n ∈ S_out,
        w N n * (-K * (1 + Real.log (N : ℝ))) ≤
          w N n * (f n - (c * Real.log ((N : ℝ) * p) + d)) := fun n hn ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn N n)
      linarith [(neg_le_abs _).trans (hgr_all n (Finset.mem_filter.mp hn).1)]
    calc -(ε / 4)
      _ ≤ -(2 * K * ((1 + Real.log (N : ℝ)) * Real.exp (-α * (N : ℝ)))) := by linarith
      _ = (-K * (1 + Real.log (N : ℝ))) * (2 * Real.exp (-α * (N : ℝ))) := by ring
      _ ≤ (-K * (1 + Real.log (N : ℝ))) * (∑ n ∈ S_out, w N n) := by
          refine mul_le_mul_of_nonpos_left htail_prob ?_; nlinarith [hK_pos, hlogN_nn]
      _ = ∑ n ∈ S_out, w N n * (-K * (1 + Real.log (N : ℝ))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ ∑ n ∈ S_out, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d)) :=
          Finset.sum_le_sum hpt
  have hbulk_ge : -(ε / 2) ≤
      ∑ n ∈ S_in, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d)) :=
    binomial_bulk_sum_ge hp0 hp1 hN_ge1 hNp hN₀ hbulk_eps
  have hw_one : ∑ n ∈ Finset.Iic N, w N n = 1 := sum_binomial_weights_eq_one N p
  have htotal : (∑ n ∈ Finset.Iic N, w N n * f n) - (c * Real.log ((N : ℝ) * p) + d) =
      ∑ n ∈ Finset.Iic N, w N n * (f n - (c * Real.log ((N : ℝ) * p) + d)) := by
    have hsplit : ∀ n ∈ Finset.Iic N,
        w N n * (f n - (c * Real.log ((N : ℝ) * p) + d)) =
          w N n * f n - w N n * (c * Real.log ((N : ℝ) * p) + d) := fun n _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_one, one_mul]
  change c * Real.log ((N : ℝ) * p) + d - ε ≤ ∑ n ∈ Finset.Iic N, w N n * f n
  linarith

/-- **Binomial-mixture logarithmic expectation asymptotics**:
if `0 < p ≤ 1`, `f 0 = 0`, and `f n - (c * log n + d) → 0` as `n → ∞`, then
`E_{n ~ Bin(N, p)}[f n] - (c * log (N * p) + d) → 0` as `N → ∞`. -/
theorem tendsto_binomial_expectation_log_asymptotics
    {p c d : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf : Filter.Tendsto (fun n : ℕ ↦ f n - (c * Real.log (n : ℝ) + d)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Iic N, (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) * f n) -
          (c * Real.log ((N : ℝ) * p) + d))
      Filter.atTop (nhds 0) := by
  -- Step 1: Deduce global logarithmic growth and eventual lower bounds for `f`.
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let B : ℝ := 1 + ∑ k ∈ Finset.range M, |f k - (c * Real.log (k : ℝ) + d)|
  have hB_nn : 0 ≤ B := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hbdd_f : ∃ B' : ℝ, ∀ n : ℕ, 1 ≤ n →
      |f n - (c * Real.log (n : ℝ) + d)| ≤ B' * (1 + Real.log (n : ℝ)) := by
    refine ⟨B, fun n hn ↦ ?_⟩
    have hle_B : |f n - (c * Real.log (n : ℝ) + d)| ≤ B := by
      rcases le_or_gt M n with hMn | hnM
      · have hdist := hM n hMn; rw [Real.dist_eq, sub_zero] at hdist
        linarith [Finset.sum_nonneg (s := Finset.range M)
          (f := fun k ↦ |f k - (c * Real.log (k : ℝ) + d)|) (fun _ _ ↦ abs_nonneg _)]
      · have hmem := Finset.single_le_sum (f := fun k ↦ |f k - (c * Real.log (k : ℝ) + d)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hnM)
        linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    calc |f n - (c * Real.log (n : ℝ) + d)|
      _ ≤ B := hle_B
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hB_nn
  have hlow_f : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, c * Real.log (n : ℝ) + d - ε ≤ f n := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn; linarith [(neg_le_abs _).trans hn.le]
  -- Step 2: Transfer the same hypotheses to `-f` with negated coefficients `(-c, -d)`.
  let g : ℕ → ℝ := fun n ↦ -f n
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hbdd_g : ∃ B' : ℝ, ∀ n : ℕ, 1 ≤ n →
      |g n - ((-c) * Real.log (n : ℝ) + (-d))| ≤ B' * (1 + Real.log (n : ℝ)) := by
    obtain ⟨B', hB'⟩ := hbdd_f
    refine ⟨B', fun n hn ↦ ?_⟩
    have heq : g n - ((-c) * Real.log (n : ℝ) + (-d)) = -(f n - (c * Real.log (n : ℝ) + d)) := by
      dsimp only [g]; ring
    rw [heq, abs_neg]; exact hB' n hn
  have hlow_g : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (-c) * Real.log (n : ℝ) + (-d) - ε ≤ g n := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn; dsimp only [g]; linarith [(le_abs_self _).trans hn.le]
  -- Step 3: Apply the one-sided transfer theorem to both `f` and `-f`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (eventually_le_binomial_expectation_log hp0 hp1 hf0 hbdd_f hlow_f (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (eventually_le_binomial_expectation_log hp0 hp1 hg0 hbdd_g hlow_g (ε / 2) (half_pos hε))
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N ((le_max_left _ _).trans hN)
  have h2 := hN₂ N ((le_max_right _ _).trans hN)
  have hsum_neg : (∑ n ∈ Finset.Iic N,
      (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) * g n) =
      -(∑ n ∈ Finset.Iic N, (N.choose n : ℝ) * p ^ n * (1 - p) ^ (N - n) * f n) := by
    dsimp only [g]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum_neg] at h2; rw [Real.dist_eq, sub_zero]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

end BinomialLogMixture

/-! ### 3. Non-Degenerate Sanity Example -/

example :
    Nontrivial unitInterval ∧
      let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.log (n : ℝ)
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Iic N,
            (N.choose n : ℝ) * (1 / 2 : ℝ) ^ n * (1 - 1 / 2 : ℝ) ^ (N - n) * f n) -
            Real.log ((N : ℝ) * (1 / 2)))
        Filter.atTop (nhds 0) := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.log (n : ℝ)
  have hf :
      Filter.Tendsto (fun n : ℕ ↦ f n - (1 * Real.log (n : ℝ) + 0)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hn
    have hne : n ≠ 0 := by omega
    simp [f, hne]
  simpa only [one_mul, add_zero] using
    tendsto_binomial_expectation_log_asymptotics (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by simp [f]) hf

end PaperLib.InformationTheory
end
