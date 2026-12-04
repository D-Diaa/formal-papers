/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy
import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Asymptotic Shannon Entropy of the Multinomial Distribution

This module proves Kaji's (2015) exact decomposition and asymptotic Shannon entropy expansion
for the multinomial distribution `TauCeti.Probability.multinomialMeasure N p`:

1. **Finiteness and exact finite-sum / log-factorial decomposition
   (`InformationTheory.shannonEntropy_multinomialMeasure_ne_top`,
   `InformationTheory.toReal_shannonEntropy_multinomialMeasure_eq`,
   `InformationTheory.toReal_shannonEntropy_multinomialMeasure_eq_log_factorial`,
   `InformationTheory.toReal_shannonEntropy_multinomialMeasure_eq_binomial_integral`)**: for any
   finite index type `ι`, sample size `N : ℕ`, and `p : Convexity.StdSimplex NNReal ι`,
   `shannonEntropy (multinomialMeasure N p)` is finite and equals
   `∑ k ∈ Finset.piAntidiag Finset.univ N, Real.negMulLog (multinomialWeightReal p.weights k)`,
   decomposing when `∀ i, 0 < p.weights i` into
   `-log (N !) + ∑ i, E_{X_i ~ Bin(N, p_i)}[log (X_i !)] - N * ∑ i, p_i * log p_i`.
2. **Kaji's asymptotic Shannon entropy theorem
   (`InformationTheory.tendsto_shannonEntropy_multinomialMeasure`,
   `InformationTheory.tendsto_shannonEntropy_multinomialMeasure_rpow`)**: for `2 ≤ Fintype.card ι`
   and strictly positive cell weights `∀ i : ι, 0 < p.weights i`, as `N → ∞`,
   $$H(M_{N, p}) - \left(\frac{|\iota| - 1}{2} \log(2\pi e N)
     + \frac{1}{2} \sum_{i \in \iota} \log p_i\right) \to 0$$
   and equivalently in geometric-mean form
   $$H(M_{N, p}) - \frac{|\iota| - 1}{2}
     \log\!\left(2\pi e N \Big(\prod_{i \in \iota} p_i\Big)^{1/(|\iota| - 1)}\right) \to 0.$$
3. **Concrete `[Nontrivial]` witness (`InformationTheory.multinomial_entropy_fin_two_witness`)**:
   instantiates the exact and asymptotic formulas on `ι := Fin 2` with uniform weights `(1/2, 1/2)`.

## Main declarations

- `InformationTheory.shannonEntropy_multinomialMeasure_ne_top`: finiteness of multinomial Shannon
  entropy for all `N : ℕ` and `p : Convexity.StdSimplex NNReal ι`.
- `InformationTheory.toReal_shannonEntropy_multinomialMeasure_eq`: exact finite antidiagonal sum
  formula for `(shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal`.
- `InformationTheory.toReal_shannonEntropy_multinomialMeasure_eq_log_factorial`: log-factorial
  expectation decomposition when `∀ i, 0 < p.weights i`.
- `InformationTheory.toReal_shannonEntropy_multinomialMeasure_eq_binomial_integral`: binomial
  marginal expectation form of the log-factorial decomposition.
- `InformationTheory.tendsto_shannonEntropy_multinomialMeasure`: Kaji's (2015) asymptotic Shannon
  entropy expansion for `2 ≤ Fintype.card ι` and `∀ i, 0 < p.weights i`.
- `InformationTheory.tendsto_shannonEntropy_multinomialMeasure_rpow`: geometric-mean rpow form of
  Kaji's asymptotic Shannon entropy theorem.
- `InformationTheory.multinomial_entropy_fin_two_witness`: concrete `[Nontrivial]` witness on
  `Fin 2` with uniform weights `(1/2, 1/2)`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology unitInterval

namespace InformationTheory

/-! ### 1. Finiteness and Exact Log-Factorial Decomposition -/

private lemma shannonEntropy_multinomialMeasure_eq_ofReal_sum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (N : ℕ) (p : Convexity.StdSimplex NNReal ι) :
    shannonEntropy (TauCeti.Probability.multinomialMeasure N p) =
      ENNReal.ofReal (∑ k ∈ Finset.piAntidiag Finset.univ N,
        Real.negMulLog (TauCeti.Probability.multinomialWeightReal p.weights k)) := by
  let μ := TauCeti.Probability.multinomialMeasure N p
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p
  have hreal (k : ι → ℕ) :
      μ.real {k} =
        if ∑ i, k i = N then TauCeti.Probability.multinomialWeightReal p.weights k else 0 := by
    rw [Measure.real, TauCeti.Probability.multinomialMeasure_singleton]
    by_cases hk : ∑ i, k i = N
    · simp [hk, TauCeti.Probability.multinomialWeight_toReal]
    · simp [hk]
  have hle1 (k : ι → ℕ) : μ.real {k} ≤ 1 := by
    have h := measureReal_mono (μ := μ) (Set.subset_univ ({k} : Set (ι → ℕ)))
    rwa [probReal_univ] at h
  have hnn : ∀ k ∈ Finset.piAntidiag Finset.univ N,
      0 ≤ Real.negMulLog (TauCeti.Probability.multinomialWeightReal p.weights k) := by
    intro k hk
    have hsum : ∑ i, k i = N := (Finset.mem_piAntidiag.mp hk).1
    have h0 := Real.negMulLog_nonneg measureReal_nonneg (hle1 k)
    simpa [hreal k, hsum] using h0
  rw [shannonEntropy_def, tsum_eq_sum (s := Finset.piAntidiag Finset.univ N)]
  · have hcongr : ∑ k ∈ Finset.piAntidiag Finset.univ N,
        ENNReal.ofReal (Real.negMulLog (μ.real {k})) =
        ∑ k ∈ Finset.piAntidiag Finset.univ N,
          ENNReal.ofReal
            (Real.negMulLog (TauCeti.Probability.multinomialWeightReal p.weights k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsum : ∑ i, k i = N := (Finset.mem_piAntidiag.mp hk).1
      simp [hreal k, hsum]
    exact hcongr.trans (ENNReal.ofReal_sum_of_nonneg hnn).symm
  · intro k hk
    have hsum : ¬ (∑ i, k i = N) := fun h ↦ hk (Finset.mem_piAntidiag.mpr ⟨h, by simp⟩)
    simp [μ, hreal k, hsum]

/-- The extended discrete Shannon entropy of `TauCeti.Probability.multinomialMeasure N p` is
finite for every sample size `N : ℕ` and simplex weight vector `p`. -/
theorem shannonEntropy_multinomialMeasure_ne_top {ι : Type*} [Fintype ι] (N : ℕ)
    (p : Convexity.StdSimplex NNReal ι) :
    shannonEntropy (TauCeti.Probability.multinomialMeasure N p) ≠ ⊤ := by
  classical
  rw [shannonEntropy_multinomialMeasure_eq_ofReal_sum]
  exact ENNReal.ofReal_ne_top

/-- Exact finite antidiagonal sum formula for the real-valued Shannon entropy of
`TauCeti.Probability.multinomialMeasure N p`. -/
theorem toReal_shannonEntropy_multinomialMeasure_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (p : Convexity.StdSimplex NNReal ι) :
    (shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal =
      ∑ k ∈ Finset.piAntidiag Finset.univ N,
        Real.negMulLog (TauCeti.Probability.multinomialWeightReal p.weights k) := by
  let μ := TauCeti.Probability.multinomialMeasure N p
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p
  rw [shannonEntropy_multinomialMeasure_eq_ofReal_sum, ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hsum : ∑ i, k i = N := (Finset.mem_piAntidiag.mp hk).1
  have hle1 : μ.real {k} ≤ 1 := by
    have h := measureReal_mono (μ := μ) (Set.subset_univ ({k} : Set (ι → ℕ)))
    rwa [probReal_univ] at h
  have hreal : μ.real {k} = TauCeti.Probability.multinomialWeightReal p.weights k := by
    rw [Measure.real, TauCeti.Probability.multinomialMeasure_singleton]
    simp [hsum, TauCeti.Probability.multinomialWeight_toReal]
  rw [← hreal]
  exact Real.negMulLog_nonneg measureReal_nonneg hle1

/-- Log-factorial expectation decomposition of the real-valued Shannon entropy of
`TauCeti.Probability.multinomialMeasure N p` when all cell weights are strictly positive. -/
theorem toReal_shannonEntropy_multinomialMeasure_eq_log_factorial
    {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (p : Convexity.StdSimplex NNReal ι)
    (hp : ∀ i : ι, 0 < p.weights i) :
    (shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal =
      -Real.log (N ! : ℝ) +
        (∑ i : ι, ∑ k ∈ Finset.piAntidiag Finset.univ N,
          TauCeti.Probability.multinomialWeightReal p.weights k * Real.log ((k i)! : ℝ)) -
        (N : ℝ) * ∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ) := by
  rw [toReal_shannonEntropy_multinomialMeasure_eq]
  have hterm : ∀ k ∈ Finset.piAntidiag Finset.univ N,
      Real.negMulLog (TauCeti.Probability.multinomialWeightReal p.weights k) =
        -(TauCeti.Probability.multinomialWeightReal p.weights k) * Real.log (N ! : ℝ) +
          (∑ i : ι, TauCeti.Probability.multinomialWeightReal p.weights k *
            Real.log ((k i)! : ℝ)) -
          ∑ i : ι, (TauCeti.Probability.multinomialWeightReal p.weights k * (k i : ℝ)) *
            Real.log (p.weights i : ℝ) := by
    intro k hk
    have hk_sum : ∑ i, k i = N := (Finset.mem_piAntidiag.mp hk).1
    have hN_fac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hfac_prod_pos : (0 : ℝ) < ∏ i : ι, ((k i)! : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (k i))
    have hpow_prod_pos : (0 : ℝ) < ∏ i : ι, (p.weights i : ℝ) ^ k i :=
      Finset.prod_pos fun i _ ↦ pow_pos (NNReal.coe_pos.mpr (hp i)) (k i)
    have hmult_eq : (Nat.multinomial Finset.univ k : ℝ) =
        (N ! : ℝ) / ∏ i : ι, ((k i)! : ℝ) := by
      rw [eq_div_iff hfac_prod_pos.ne', mul_comm]
      have hspec := Nat.multinomial_spec Finset.univ k
      rw [hk_sum] at hspec
      exact_mod_cast hspec
    have hw_eq : TauCeti.Probability.multinomialWeightReal p.weights k =
        ((N ! : ℝ) / ∏ i : ι, ((k i)! : ℝ)) * ∏ i : ι, (p.weights i : ℝ) ^ k i := by
      rw [TauCeti.Probability.multinomialWeightReal_def, hmult_eq]
    have hlog_fac_prod : Real.log (∏ i : ι, ((k i)! : ℝ)) =
        ∑ i : ι, Real.log ((k i)! : ℝ) :=
      Real.log_prod fun i _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos (k i))).ne'
    have hlog_pow_prod : Real.log (∏ i : ι, (p.weights i : ℝ) ^ k i) =
        ∑ i : ι, (k i : ℝ) * Real.log (p.weights i : ℝ) := by
      rw [Real.log_prod fun i _ ↦ (pow_pos (NNReal.coe_pos.mpr (hp i)) (k i)).ne']
      exact Finset.sum_congr rfl fun i _ ↦ Real.log_pow (p.weights i : ℝ) (k i)
    have hlog_w : Real.log (TauCeti.Probability.multinomialWeightReal p.weights k) =
        Real.log (N ! : ℝ) - (∑ i : ι, Real.log ((k i)! : ℝ)) +
          ∑ i : ι, (k i : ℝ) * Real.log (p.weights i : ℝ) := by
      rw [hw_eq, Real.log_mul (div_pos hN_fac_pos hfac_prod_pos).ne' hpow_prod_pos.ne',
        Real.log_div hN_fac_pos.ne' hfac_prod_pos.ne', hlog_fac_prod, hlog_pow_prod]
    rw [Real.negMulLog, hlog_w, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ i : ι, -TauCeti.Probability.multinomialWeightReal p.weights k *
          Real.log ((k i)! : ℝ) =
        -(∑ i : ι, TauCeti.Probability.multinomialWeightReal p.weights k *
          Real.log ((k i)! : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ i : ι, -TauCeti.Probability.multinomialWeightReal p.weights k *
          ((k i : ℝ) * Real.log (p.weights i : ℝ)) =
        -(∑ i : ι, (TauCeti.Probability.multinomialWeightReal p.weights k * (k i : ℝ)) *
          Real.log (p.weights i : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hsum2]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.piAntidiag Finset.univ N,
      -(TauCeti.Probability.multinomialWeightReal p.weights k) * Real.log (N ! : ℝ) =
      -Real.log (N ! : ℝ) := by
    have hneg : ∀ k ∈ Finset.piAntidiag Finset.univ N,
        -(TauCeti.Probability.multinomialWeightReal p.weights k) * Real.log (N ! : ℝ) =
          -(TauCeti.Probability.multinomialWeightReal p.weights k * Real.log (N ! : ℝ)) :=
      fun k _ ↦ by ring
    have hsum_one : ∑ k ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal p.weights k = 1 := by
      have h := TauCeti.Probability.sum_multinomialWeightReal_eq_one N p
      convert h using 2
      ext k
      simp only [Finset.mem_piAntidiag]
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_one, one_mul]
  have h2 : (∑ k ∈ Finset.piAntidiag Finset.univ N, ∑ i : ι,
        TauCeti.Probability.multinomialWeightReal p.weights k * Real.log ((k i)! : ℝ)) =
      ∑ i : ι, ∑ k ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal p.weights k * Real.log ((k i)! : ℝ) :=
    Finset.sum_comm
  have h3 : (∑ k ∈ Finset.piAntidiag Finset.univ N, ∑ i : ι,
        (TauCeti.Probability.multinomialWeightReal p.weights k * (k i : ℝ)) *
          Real.log (p.weights i : ℝ)) =
      (N : ℝ) * ∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    have hmean : ∑ k ∈ Finset.piAntidiag Finset.univ N,
        TauCeti.Probability.multinomialWeightReal p.weights k * (k i : ℝ) =
        (N : ℝ) * (p.weights i : ℝ) := by
      have hint := TauCeti.Probability.integral_multinomialMeasure
        (fun k : ι → ℕ ↦ (k i : ℝ)) N p
      rw [TauCeti.Probability.integral_cast_apply_multinomialMeasure] at hint
      have hconv : ∑ k ∈ Finset.piAntidiag Finset.univ N,
          TauCeti.Probability.multinomialWeightReal p.weights k * (k i : ℝ) =
          ∑ k ∈ Finset.piAntidiag Finset.univ N,
            TauCeti.Probability.multinomialWeightReal p.weights k • (k i : ℝ) := by
        simp only [smul_eq_mul]
      rw [hconv]
      convert hint.symm using 2
      ext k
      simp only [Finset.mem_piAntidiag]
    rw [hmean, mul_assoc]
  rw [h1, h2, h3]

/-- Binomial-marginal expectation decomposition of the real-valued Shannon entropy of
`TauCeti.Probability.multinomialMeasure N p` when all cell weights are strictly positive. -/
theorem toReal_shannonEntropy_multinomialMeasure_eq_binomial_integral
    {ι : Type*} [Fintype ι] (N : ℕ) (p : Convexity.StdSimplex NNReal ι)
    (hp : ∀ i : ι, 0 < p.weights i) :
    (shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal =
      -Real.log (N ! : ℝ) +
        (∑ i : ι, ∫ m : ℕ, Real.log (m ! : ℝ)
          ∂ProbabilityTheory.binomial N (p.multinomialCellProbability i)) -
        (N : ℝ) * ∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ) := by
  classical
  rw [toReal_shannonEntropy_multinomialMeasure_eq_log_factorial N p hp]
  refine congrArg (fun x ↦ -Real.log (N ! : ℝ) + x -
    (N : ℝ) * ∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ)) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint := TauCeti.Probability.integral_multinomialMeasure
    (fun k : ι → ℕ ↦ Real.log ((k i)! : ℝ)) N p
  rw [← TauCeti.Probability.map_eval_multinomialMeasure N p i,
    integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  simpa only [smul_eq_mul] using hint.symm

/-! ### 2. Binomial Log-Factorial Moment Asymptotics -/

private lemma abs_log_one_add_le {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |Real.log (1 + y)| ≤ 2 * |y| := by
  have h1y_pos : 0 < 1 + y := by linarith
  rcases le_total 0 y with hy_nn | hy_np
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hy_nn]
    linarith [Real.log_le_sub_one_of_pos h1y_pos]
  · have hinv_le : Real.log (1 / (1 + y)) ≤ 1 / (1 + y) - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr h1y_pos)
    rw [Real.log_div one_ne_zero h1y_pos.ne', Real.log_one, zero_sub] at hinv_le
    have hdiv_le : 1 / (1 + y) - 1 ≤ -2 * y := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1y_pos]
      nlinarith
    rw [abs_of_nonpos (Real.log_nonpos h1y_pos.le (by linarith)), abs_of_nonpos hy_np]
    linarith

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (d : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial d : ℝ) / x ^ d := by
  have hd_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hpow : x ^ d / (Nat.factorial d : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le d
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_eq_mul_div,
    div_le_one hd_pos] at hmul
  rw [le_div_iff₀ (pow_pos hx d), mul_comm]
  exact hmul

private lemma factorial_le_pow_of_le {m N : ℕ} (hmn : m ≤ N) : m ! ≤ N ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : m = 0 := by omega
    simp
  · have hpow : ∀ k ≤ N, k ! ≤ N ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul hk (ih (by omega))
    exact (hpow m hmn).trans (Nat.pow_le_pow_right hN hmn)

private lemma log_factorial_eq_stirling_add_rem {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) =
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
        Real.log (Stirling.stirlingSeq m / √Real.pi) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact Stirling.stirlingSeq'_pos j
  have hlog_div : Real.log (Stirling.stirlingSeq m / √Real.pi) =
      Real.log (Stirling.stirlingSeq m) - Real.log √Real.pi :=
    Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hlog_div, Stirling.log_stirlingSeq_formula m, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) hm_pos.ne', Real.log_mul (by positivity) hm_pos.ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma log_factorial_sub_stirling_center {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ) :
    let y : ℝ := ((m : ℝ) - μ) / μ
    Real.log (m ! : ℝ) - (μ * Real.log μ - μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * μ)) =
      ((m : ℝ) - μ) * Real.log μ + ((m : ℝ) - μ) ^ 2 / (2 * μ) +
        μ * ((1 + y) * Real.log (1 + y) - y - y ^ 2 / 2) +
        (1 / 2 : ℝ) * Real.log (1 + y) +
        Real.log (Stirling.stirlingSeq m / √Real.pi) := by
  dsimp only
  set y : ℝ := ((m : ℝ) - μ) / μ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1y : 1 + y = (m : ℝ) / μ := by
    dsimp only [y]
    field_simp [hμ.ne']
    ring
  have hlog_1y : Real.log (1 + y) = Real.log (m : ℝ) - Real.log μ := by
    rw [h1y, Real.log_div hm_pos.ne' hμ.ne']
  have hlog_2pim : Real.log (2 * Real.pi * (m : ℝ)) = Real.log (2 * Real.pi) + Real.log (m : ℝ) :=
    Real.log_mul (by positivity) hm_pos.ne'
  have hlog_2piμ : Real.log (2 * Real.pi * μ) = Real.log (2 * Real.pi) + Real.log μ :=
    Real.log_mul (by positivity) hμ.ne'
  have hμy : μ * y = (m : ℝ) - μ := by
    dsimp only [y]
    field_simp [hμ.ne']
  have hμ1y : μ * (1 + y) = (m : ℝ) := by
    rw [mul_add, mul_one, hμy]
    ring
  have hμy2 : μ * (y ^ 2 / 2) = ((m : ℝ) - μ) ^ 2 / (2 * μ) := by
    dsimp only [y]
    field_simp [hμ.ne']
  rw [log_factorial_eq_stirling_add_rem hm, hlog_2pim, hlog_2piμ, hlog_1y]
  have hkl : μ * ((1 + y) * (Real.log (m : ℝ) - Real.log μ) - y - y ^ 2 / 2) =
      (m : ℝ) * (Real.log (m : ℝ) - Real.log μ) - ((m : ℝ) - μ) -
        ((m : ℝ) - μ) ^ 2 / (2 * μ) := by
    calc μ * ((1 + y) * (Real.log (m : ℝ) - Real.log μ) - y - y ^ 2 / 2)
        = (μ * (1 + y)) * (Real.log (m : ℝ) - Real.log μ) - μ * y - μ * (y ^ 2 / 2) := by ring
      _ = (m : ℝ) * (Real.log (m : ℝ) - Real.log μ) - ((m : ℝ) - μ) -
            ((m : ℝ) - μ) ^ 2 / (2 * μ) := by rw [hμ1y, hμy, hμy2]
  rw [hkl]
  ring

private lemma binomial_log_factorial_bulk_bound {N m : ℕ} (hN : 1 ≤ N) {q : ℝ}
    (hq0 : 0 < q) (hN_large : 2 / q ≤ (N : ℝ) ^ ((1 : ℝ) / 5))
    (hbulk : |(m : ℝ) - (N : ℝ) * q| ≤ ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 3) :
    let μ : ℝ := (N : ℝ) * q
    let C : ℝ := μ * Real.log μ - μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * μ)
    |(Real.log (m ! : ℝ) - C) - ((m : ℝ) - μ) * Real.log μ -
        ((m : ℝ) - μ) ^ 2 / (2 * μ)| ≤
      (1 / (3 * q ^ 2) + 1 / q + 1 / (6 * q)) / (N : ℝ) ^ ((1 : ℝ) / 5) := by
  dsimp only
  set s : ℝ := (N : ℝ) ^ ((1 : ℝ) / 5)
  set μ : ℝ := (N : ℝ) * q
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
  have hs_ge1 : 1 ≤ s := Real.one_le_rpow hN_ge1 (by norm_num)
  have hs5 : s ^ 5 = (N : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hμ_pos : 0 < μ := mul_pos hN_pos hq0
  have hμ_eq : μ = q * s ^ 5 := by
    dsimp only [μ]
    rw [← hs5]
    ring
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith
  have hs_le_s5 : s ≤ s ^ 5 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 5 := pow_le_pow_right₀ hs_ge1 (by omega)
  have hqs2_ge2 : 2 ≤ q * s ^ 2 := by
    have h1 : 2 / q ≤ s ^ 2 := hN_large.trans hs_le_s2
    rw [div_le_iff₀ hq0] at h1
    linarith
  have hs3_le_half_μ : s ^ 3 ≤ (1 / 2 : ℝ) * μ := by
    rw [hμ_eq]
    nlinarith [pow_pos hs_pos 3]
  have hm_ge_half_μ : (1 / 2 : ℝ) * μ ≤ (m : ℝ) := by
    linarith [(abs_le.mp hbulk).1]
  have hm_ge1_real : (1 : ℝ) ≤ (m : ℝ) := by
    rw [hμ_eq] at hm_ge_half_μ
    nlinarith [pow_pos hs_pos 3]
  have hm : 1 ≤ m := by exact_mod_cast hm_ge1_real
  set y : ℝ := ((m : ℝ) - μ) / μ
  have hy_abs : |y| ≤ 1 / (q * s ^ 2) := by
    dsimp only [y]
    rw [abs_div, abs_of_pos hμ_pos]
    calc |(m : ℝ) - μ| / μ ≤ s ^ 3 / μ := div_le_div_of_nonneg_right hbulk hμ_pos.le
      _ = 1 / (q * s ^ 2) := by
          rw [hμ_eq]
          field_simp [hq0.ne', hs_pos.ne']
  have hy_abs_le_half : |y| ≤ 1 / 2 :=
    hy_abs.trans (one_div_le_one_div_of_le zero_lt_two hqs2_ge2)
  have hy_ge : -(1 / 2 : ℝ) ≤ y := neg_le_of_abs_le hy_abs_le_half
  have hident := log_factorial_sub_stirling_center hm hμ_pos
  dsimp only at hident
  have hdiff_eq :
      (Real.log (m ! : ℝ) - (μ * Real.log μ - μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * μ))) -
          ((m : ℝ) - μ) * Real.log μ - ((m : ℝ) - μ) ^ 2 / (2 * μ) =
        μ * ((1 + y) * Real.log (1 + y) - y - y ^ 2 / 2) +
          (1 / 2 : ℝ) * Real.log (1 + y) +
          Real.log (Stirling.stirlingSeq m / √Real.pi) := by
    rw [hident]
    dsimp only [y]
    ring
  rw [hdiff_eq]
  have hb1 : |μ * ((1 + y) * Real.log (1 + y) - y - y ^ 2 / 2)| ≤ (1 / (3 * q ^ 2)) / s := by
    rw [abs_mul, abs_of_pos hμ_pos]
    calc μ * |(1 + y) * Real.log (1 + y) - y - y ^ 2 / 2|
        ≤ μ * (|y| ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left (ProbabilityTheory.kl_remainder_abs_le hy_ge) hμ_pos.le
      _ ≤ μ * ((1 / (q * s ^ 2)) ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy_abs 3) (by norm_num))
            hμ_pos.le
      _ = (1 / (3 * q ^ 2)) / s := by
          rw [hμ_eq]
          field_simp [hq0.ne', hs_pos.ne']
  have hb2 : |(1 / 2 : ℝ) * Real.log (1 + y)| ≤ (1 / q) / s := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.log (1 + y)|
        ≤ (1 / 2 : ℝ) * (2 * |y|) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_le hy_ge) (by norm_num)
      _ = |y| := by ring
      _ ≤ 1 / (q * s ^ 2) := hy_abs
      _ ≤ 1 / (q * s) :=
          one_div_le_one_div_of_le (mul_pos hq0 hs_pos)
            (mul_le_mul_of_nonneg_left hs_le_s2 hq0.le)
      _ = (1 / q) / s := by rw [div_div]
  have hb3 : |Real.log (Stirling.stirlingSeq m / √Real.pi)| ≤ (1 / (6 * q)) / s := by
    rw [abs_of_nonneg (Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hm)]
    calc Real.log (Stirling.stirlingSeq m / √Real.pi)
        ≤ 1 / (12 * (m : ℝ)) := Stirling.log_stirlingSeq_div_sqrt_pi_le hm
      _ ≤ 1 / (12 * ((1 / 2 : ℝ) * μ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 / (6 * q * s ^ 5) := by
          rw [hμ_eq]
          ring
      _ ≤ 1 / (6 * q * s) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hs_le_s5 (by positivity))
      _ = (1 / (6 * q)) / s := by rw [div_div]
  have htri1 := abs_add_le
    (μ * ((1 + y) * Real.log (1 + y) - y - y ^ 2 / 2) + (1 / 2 : ℝ) * Real.log (1 + y))
    (Real.log (Stirling.stirlingSeq m / √Real.pi))
  have htri2 := abs_add_le
    (μ * ((1 + y) * Real.log (1 + y) - y - y ^ 2 / 2))
    ((1 / 2 : ℝ) * Real.log (1 + y))
  have hsum_div :
      (1 / (3 * q ^ 2)) / s + (1 / q) / s + (1 / (6 * q)) / s =
        (1 / (3 * q ^ 2) + 1 / q + 1 / (6 * q)) / s := by
    rw [add_div, add_div]
  linarith

private lemma binomial_log_factorial_tail_integrand_bound {N m : ℕ} (hN : 1 ≤ N)
    (hmn : m ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let μ : ℝ := (N : ℝ) * q
    let C : ℝ := μ * Real.log μ - μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * μ)
    |(Real.log (m ! : ℝ) - C) - ((m : ℝ) - μ) * Real.log μ -
        ((m : ℝ) - μ) ^ 2 / (2 * μ)| ≤
      (5 + 3 * |Real.log q| + (1 / 2 : ℝ) * |Real.log (2 * Real.pi)| + 1 / (2 * q)) *
        (N : ℝ) ^ 2 := by
  dsimp only
  set μ : ℝ := (N : ℝ) * q
  set C : ℝ := μ * Real.log μ - μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * μ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hN_pos]
  have hμ_pos : 0 < μ := mul_pos hN_pos hq0
  have hμ_le_N : μ ≤ (N : ℝ) := mul_le_of_le_one_right hN_pos.le hq1.le
  have habs_logμ : |Real.log μ| ≤ (N : ℝ) + |Real.log q| := by
    rw [show μ = (N : ℝ) * q from rfl, Real.log_mul hN_pos.ne' hq0.ne']
    have htri := abs_add_le (Real.log (N : ℝ)) (Real.log q)
    rw [abs_of_nonneg hlogN_nn] at htri
    linarith
  have habs_logfac : |Real.log (m ! : ℝ)| ≤ (N : ℝ) ^ 2 := by
    have hm_fac_ge1 : (1 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hm_fac_le : (m ! : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast factorial_le_pow_of_le hmn
    rw [abs_of_nonneg (Real.log_nonneg hm_fac_ge1)]
    calc Real.log (m ! : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log (by positivity) hm_fac_le
      _ = (N : ℝ) * Real.log (N : ℝ) := Real.log_pow (N : ℝ) N
      _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hlogN_le hN_pos.le
      _ = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
  have habs_C : |C| ≤
      (3 + 2 * |Real.log q| + (1 / 2 : ℝ) * |Real.log (2 * Real.pi)|) * (N : ℝ) ^ 2 := by
    have h1 : |μ * Real.log μ| ≤ (1 + |Real.log q|) * (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos hμ_pos]
      have hmul_q := mul_le_mul_of_nonneg_left hN_le_sq (abs_nonneg (Real.log q))
      calc μ * |Real.log μ| ≤ (N : ℝ) * ((N : ℝ) + |Real.log q|) :=
            mul_le_mul hμ_le_N habs_logμ (abs_nonneg _) hN_pos.le
        _ = (N : ℝ) ^ 2 + |Real.log q| * (N : ℝ) := by ring
        _ ≤ (N : ℝ) ^ 2 + |Real.log q| * (N : ℝ) ^ 2 := by linarith
        _ = (1 + |Real.log q|) * (N : ℝ) ^ 2 := by ring
    have h2 : |μ| ≤ (N : ℝ) ^ 2 := by
      rw [abs_of_pos hμ_pos]
      exact hμ_le_N.trans hN_le_sq
    have h3 : |(1 / 2 : ℝ) * Real.log (2 * Real.pi * μ)| ≤
        ((1 / 2 : ℝ) * |Real.log (2 * Real.pi)| + 1 + |Real.log q|) * (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.log_mul (by positivity) hμ_pos.ne']
      have hlog_sum : |Real.log (2 * Real.pi) + Real.log μ| ≤
          (|Real.log (2 * Real.pi)| + 1 + |Real.log q|) * (N : ℝ) ^ 2 := by
        calc |Real.log (2 * Real.pi) + Real.log μ|
            ≤ |Real.log (2 * Real.pi)| + |Real.log μ| := abs_add_le _ _
          _ ≤ |Real.log (2 * Real.pi)| + (N : ℝ) + |Real.log q| := by linarith
          _ ≤ |Real.log (2 * Real.pi)| * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 +
                |Real.log q| * (N : ℝ) ^ 2 := by
              nlinarith [abs_nonneg (Real.log (2 * Real.pi)), abs_nonneg (Real.log q)]
          _ = (|Real.log (2 * Real.pi)| + 1 + |Real.log q|) * (N : ℝ) ^ 2 := by ring
      calc (1 / 2 : ℝ) * |Real.log (2 * Real.pi) + Real.log μ|
          ≤ (1 / 2 : ℝ) * ((|Real.log (2 * Real.pi)| + 1 + |Real.log q|) * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_sum (by norm_num)
        _ ≤ ((1 / 2 : ℝ) * |Real.log (2 * Real.pi)| + 1 + |Real.log q|) * (N : ℝ) ^ 2 := by
            nlinarith [abs_nonneg (Real.log q), sq_nonneg (N : ℝ)]
    have htriC1 := abs_add_le (μ * Real.log μ - μ) ((1 / 2 : ℝ) * Real.log (2 * Real.pi * μ))
    have htriC2 := abs_sub (μ * Real.log μ) μ
    dsimp only [C]
    linarith [sq_nonneg (N : ℝ)]
  have hm_sub_abs : |(m : ℝ) - μ| ≤ (N : ℝ) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmn
    rw [abs_le]
    constructor <;> linarith
  have habs_lin : |((m : ℝ) - μ) * Real.log μ| ≤ (1 + |Real.log q|) * (N : ℝ) ^ 2 := by
    rw [abs_mul]
    calc |(m : ℝ) - μ| * |Real.log μ|
        ≤ (N : ℝ) * ((N : ℝ) + |Real.log q|) :=
          mul_le_mul hm_sub_abs habs_logμ (abs_nonneg _) hN_pos.le
      _ ≤ (1 + |Real.log q|) * (N : ℝ) ^ 2 := by
          nlinarith [abs_nonneg (Real.log q)]
  have habs_quad : |((m : ℝ) - μ) ^ 2 / (2 * μ)| ≤ (1 / (2 * q)) * (N : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hsq_le : ((m : ℝ) - μ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hm_sub_abs 2
    have h2μ_ge : 2 * q ≤ 2 * μ := by
      dsimp only [μ]
      nlinarith
    calc ((m : ℝ) - μ) ^ 2 / (2 * μ)
        ≤ (N : ℝ) ^ 2 / (2 * μ) := div_le_div_of_nonneg_right hsq_le (by positivity)
      _ ≤ (N : ℝ) ^ 2 / (2 * q) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2μ_ge
      _ = (1 / (2 * q)) * (N : ℝ) ^ 2 := by ring
  have htri1 := abs_sub ((Real.log (m ! : ℝ) - C) - ((m : ℝ) - μ) * Real.log μ)
    (((m : ℝ) - μ) ^ 2 / (2 * μ))
  have htri2 := abs_sub (Real.log (m ! : ℝ) - C) (((m : ℝ) - μ) * Real.log μ)
  have htri3 := abs_sub (Real.log (m ! : ℝ)) C
  linarith [sq_nonneg (N : ℝ)]

private lemma integral_binomial_sub_linear_sub_quad {N : ℕ} (hN : 1 ≤ N) (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (C : ℝ) :
    let μ : ℝ := (N : ℝ) * (q : ℝ)
    (∫ m : ℕ, ((Real.log (m ! : ℝ) - C) - ((m : ℝ) - μ) * Real.log μ -
        ((m : ℝ) - μ) ^ 2 / (2 * μ)) ∂ProbabilityTheory.binomial N q) =
      (∫ m : ℕ, Real.log (m ! : ℝ) ∂ProbabilityTheory.binomial N q) - C -
        (1 - (q : ℝ)) / 2 := by
  dsimp only
  set μ : ℝ := (N : ℝ) * (q : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmean_m : ∫ m : ℕ, (m : ℝ) ∂ProbabilityTheory.binomial N q = μ := by
    have h1 := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, N, q)))
    rw [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id] at h1
    simpa [μ, mul_comm] using h1
  have hsq_m : ∫ m : ℕ, (m : ℝ) ^ 2 ∂ProbabilityTheory.binomial N q =
      (q : ℝ) * (1 - (q : ℝ)) * (N : ℝ) + μ ^ 2 := by
    have h2 := TauCeti.Probability.integral_sq_id_map_cast_binomial N q
    rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h2
    simpa [μ, mul_comm] using h2
  have hint1 : ∫ m : ℕ, (Real.log (m ! : ℝ) - C) ∂ProbabilityTheory.binomial N q =
      (∫ m : ℕ, Real.log (m ! : ℝ) ∂ProbabilityTheory.binomial N q) - C := by
    rw [integral_sub (integrable_binomial _) (integrable_const C),
      integral_const, probReal_univ, one_smul]
  have hint2 : ∫ m : ℕ, ((m : ℝ) - μ) * Real.log μ ∂ProbabilityTheory.binomial N q = 0 := by
    rw [integral_mul_const, integral_sub (integrable_binomial _) (integrable_const μ),
      hmean_m, integral_const, probReal_univ, one_smul, sub_self, zero_mul]
  have hint_sq_dev : ∫ m : ℕ, ((m : ℝ) - μ) ^ 2 ∂ProbabilityTheory.binomial N q =
      (N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
    have hfun : (fun m : ℕ ↦ ((m : ℝ) - μ) ^ 2) =
        fun m : ℕ ↦ ((m : ℝ) ^ 2 - 2 * μ * (m : ℝ)) + μ ^ 2 := by
      ext m
      ring
    rw [hfun,
      integral_add (integrable_binomial (fun m : ℕ ↦ (m : ℝ) ^ 2 - 2 * μ * (m : ℝ)))
        (integrable_const (μ ^ 2)),
      integral_sub (integrable_binomial (fun m : ℕ ↦ (m : ℝ) ^ 2))
        (integrable_binomial (fun m : ℕ ↦ 2 * μ * (m : ℝ))),
      integral_const_mul, integral_const, probReal_univ, one_smul, hsq_m, hmean_m]
    ring
  have hint3 : ∫ m : ℕ, ((m : ℝ) - μ) ^ 2 / (2 * μ) ∂ProbabilityTheory.binomial N q =
      (1 - (q : ℝ)) / 2 := by
    rw [integral_div, hint_sq_dev]
    dsimp only [μ]
    field_simp [hN_pos.ne', hq0.ne']
  rw [integral_sub
        (integrable_binomial (fun m : ℕ ↦ (Real.log (m ! : ℝ) - C) - ((m : ℝ) - μ) * Real.log μ))
        (integrable_binomial (fun m : ℕ ↦ ((m : ℝ) - μ) ^ 2 / (2 * μ))),
      integral_sub (integrable_binomial (fun m : ℕ ↦ Real.log (m ! : ℝ) - C))
        (integrable_binomial (fun m : ℕ ↦ ((m : ℝ) - μ) * Real.log μ)),
      hint1, hint2, hint3]
  ring

private lemma tendsto_integral_log_factorial_sub_stirling_binomial (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∫ m : ℕ, Real.log (m ! : ℝ) ∂ProbabilityTheory.binomial N q) -
          ((N : ℝ) * (q : ℝ) * Real.log ((N : ℝ) * (q : ℝ)) - (N : ℝ) * (q : ℝ) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (q : ℝ)))) -
          (1 - (q : ℝ)) / 2)
      Filter.atTop (nhds 0) := by
  let C_bulk : ℝ := 1 / (3 * (q : ℝ) ^ 2) + 1 / (q : ℝ) + 1 / (6 * (q : ℝ))
  let C_tail : ℝ :=
    (2 * (Nat.factorial 15 : ℝ) * (8 / 3 : ℝ) ^ 15) *
      (5 + 3 * |Real.log (q : ℝ)| + (1 / 2 : ℝ) * |Real.log (2 * Real.pi)| + 1 / (2 * (q : ℝ)))
  let N₀ : ℕ := max 1 ⌈(2 / (q : ℝ)) ^ 5⌉₊
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      ‖(∫ m : ℕ, Real.log (m ! : ℝ) ∂ProbabilityTheory.binomial N q) -
          ((N : ℝ) * (q : ℝ) * Real.log ((N : ℝ) * (q : ℝ)) - (N : ℝ) * (q : ℝ) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (q : ℝ)))) -
          (1 - (q : ℝ)) / 2‖ ≤
        C_bulk / (N : ℝ) ^ ((1 : ℝ) / 5) + C_tail / (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    set s : ℝ := (N : ℝ) ^ ((1 : ℝ) / 5)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
    have hs_ge1 : 1 ≤ s := Real.one_le_rpow hN_ge1 (by norm_num)
    have hs5 : s ^ 5 = (N : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
    have hN_large : 2 / (q : ℝ) ≤ s := by
      have hceil : (2 / (q : ℝ)) ^ 5 ≤ (N : ℝ) := by
        calc (2 / (q : ℝ)) ^ 5 ≤ (⌈(2 / (q : ℝ)) ^ 5⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 _).trans hN
      have hrp := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrp
      norm_num at hrp
      exact hrp
    set μ : ℝ := (N : ℝ) * (q : ℝ)
    set C : ℝ := μ * Real.log μ - μ + (1 / 2 : ℝ) * Real.log (2 * Real.pi * μ)
    let g : ℕ → ℝ := fun m ↦
      (Real.log (m ! : ℝ) - C) - ((m : ℝ) - μ) * Real.log μ - ((m : ℝ) - μ) ^ 2 / (2 * μ)
    rw [Real.norm_eq_abs, ← integral_binomial_sub_linear_sub_quad hN1 q hq0 C,
      integral_binomial g]
    have hsum_w_eq : (∑ m ∈ Finset.Iic N,
        ((N.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ (N - m)) • g m) =
        ∑ m ∈ Finset.Iic N, Bin(N, q).real {m} * g m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_eq_mul, binomial_real_singleton]
    rw [hsum_w_eq]
    let P : ℕ → Prop := fun m ↦ |(m : ℝ) - μ| ≤ s ^ 3
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic N) P
      (fun m ↦ Bin(N, q).real {m} * g m)]
    have hsum_Iic : ∑ m ∈ Finset.Iic N, Bin(N, q).real {m} = 1 := by
      have h1 := integral_binomial (n := N) (p := q) (fun _ : ℕ ↦ (1 : ℝ))
      rw [integral_const, probReal_univ, one_smul] at h1
      calc ∑ m ∈ Finset.Iic N, Bin(N, q).real {m}
          = ∑ m ∈ Finset.Iic N,
              ((N.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ (N - m)) • (1 : ℝ) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [smul_eq_mul, mul_one, binomial_real_singleton]
        _ = 1 := h1.symm
    have hbulk_sum : |∑ m ∈ (Finset.Iic N).filter P, Bin(N, q).real {m} * g m| ≤
        C_bulk / s := by
      calc |∑ m ∈ (Finset.Iic N).filter P, Bin(N, q).real {m} * g m|
          ≤ ∑ m ∈ (Finset.Iic N).filter P, |Bin(N, q).real {m} * g m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ (Finset.Iic N).filter P, Bin(N, q).real {m} * |g m| := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        _ ≤ ∑ m ∈ (Finset.Iic N).filter P, Bin(N, q).real {m} * (C_bulk / s) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmP : |(m : ℝ) - μ| ≤ s ^ 3 := (Finset.mem_filter.mp hm).2
            exact mul_le_mul_of_nonneg_left
              (binomial_log_factorial_bulk_bound hN1 hq0 hN_large hmP) measureReal_nonneg
        _ = (∑ m ∈ (Finset.Iic N).filter P, Bin(N, q).real {m}) * (C_bulk / s) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ m ∈ Finset.Iic N, Bin(N, q).real {m}) * (C_bulk / s) := by
            refine mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ measureReal_nonneg) (by positivity)
        _ = C_bulk / s := by rw [hsum_Iic, one_mul]
    let T : Finset ℕ := (Finset.Iic N).filter (fun m ↦ ¬P m)
    have htail_prob : ∑ m ∈ T, Bin(N, q).real {m} ≤
        (2 * (Nat.factorial 15 : ℝ) * (8 / 3 : ℝ) ^ 15) / (N : ℝ) ^ 3 := by
      have hdisj : (↑T : Set ℕ).PairwiseDisjoint (fun m : ℕ ↦ ({m} : Set ℕ)) :=
        fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
      have heq_set : (⋃ m ∈ T, ({m} : Set ℕ)) = (↑T : Set ℕ) := by ext x; simp
      have hsum_eq : ∑ m ∈ T, Bin(N, q).real {m} = Bin(N, q).real (↑T : Set ℕ) := by
        rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _, heq_set]
      have hsub : (↑T : Set ℕ) ⊆ {m : ℕ | s ^ 3 ≤ |(m : ℝ) - (q : ℝ) * (N : ℝ)|} := by
        intro m hm
        have hm' : ¬(|(m : ℝ) - (N : ℝ) * (q : ℝ)| ≤ s ^ 3) :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
        rw [Set.mem_ofPred_eq, mul_comm (q : ℝ) (N : ℝ)]
        exact le_of_lt (not_le.mp hm')
      have hbern := PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le_exp N q
        (δ := s ^ 3) (pow_nonneg hs_pos.le 3)
      have hq1q : (q : ℝ) * (1 - (q : ℝ)) ≤ 1 := by
        nlinarith [unitInterval.nonneg q, unitInterval.le_one q]
      have hs3_le_s5 : s ^ 3 ≤ s ^ 5 := by nlinarith [sq_nonneg s]
      have hexp_arg : (3 / 8 : ℝ) * s ≤
          (s ^ 3) ^ 2 / (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + s ^ 3 / 3)) := by
        have hden : 2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + s ^ 3 / 3) ≤
            (8 / 3 : ℝ) * s ^ 5 := by
          rw [← hs5]
          nlinarith
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg (s ^ 3)) (by positivity) hden
        have hid : (s ^ 3) ^ 2 / ((8 / 3 : ℝ) * s ^ 5) = (3 / 8 : ℝ) * s := by
          field_simp [hs_pos.ne']
        linarith
      have hexp_le : Real.exp (-(s ^ 3) ^ 2 /
          (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + s ^ 3 / 3))) ≤
          Real.exp (-((3 / 8 : ℝ) * s)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]
        exact neg_le_neg hexp_arg
      have hfac15 := exp_neg_le_factorial_div_pow (x := (3 / 8 : ℝ) * s) (by positivity) 15
      have hs15 : s ^ 15 = (N : ℝ) ^ 3 := by
        calc s ^ 15 = (s ^ 5) ^ 3 := by ring
          _ = (N : ℝ) ^ 3 := by rw [hs5]
      calc ∑ m ∈ T, Bin(N, q).real {m}
          = Bin(N, q).real (↑T : Set ℕ) := hsum_eq
        _ ≤ Bin(N, q).real {m : ℕ | s ^ 3 ≤ |(m : ℝ) - (q : ℝ) * (N : ℝ)|} :=
            measureReal_mono hsub
        _ ≤ 2 * Real.exp (-(s ^ 3) ^ 2 /
              (2 * ((N : ℝ) * (q : ℝ) * (1 - (q : ℝ)) + s ^ 3 / 3))) := hbern
        _ ≤ 2 * Real.exp (-((3 / 8 : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left hexp_le zero_le_two
        _ ≤ 2 * ((Nat.factorial 15 : ℝ) / ((3 / 8 : ℝ) * s) ^ 15) :=
            mul_le_mul_of_nonneg_left hfac15 zero_le_two
        _ = (2 * (Nat.factorial 15 : ℝ) * (8 / 3 : ℝ) ^ 15) / (N : ℝ) ^ 3 := by
            rw [← hs15, mul_pow]
            field_simp [hs_pos.ne']
    let M_tail : ℝ :=
      5 + 3 * |Real.log (q : ℝ)| + (1 / 2 : ℝ) * |Real.log (2 * Real.pi)| + 1 / (2 * (q : ℝ))
    have hM_nn : 0 ≤ M_tail := by positivity
    have htail_sum : |∑ m ∈ T, Bin(N, q).real {m} * g m| ≤ C_tail / (N : ℝ) := by
      calc |∑ m ∈ T, Bin(N, q).real {m} * g m|
          ≤ ∑ m ∈ T, |Bin(N, q).real {m} * g m| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ T, Bin(N, q).real {m} * |g m| := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        _ ≤ ∑ m ∈ T, Bin(N, q).real {m} * (M_tail * (N : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmn : m ≤ N := Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1
            exact mul_le_mul_of_nonneg_left
              (binomial_log_factorial_tail_integrand_bound hN1 hmn hq0 hq1) measureReal_nonneg
        _ = (∑ m ∈ T, Bin(N, q).real {m}) * (M_tail * (N : ℝ) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((2 * (Nat.factorial 15 : ℝ) * (8 / 3 : ℝ) ^ 15) / (N : ℝ) ^ 3) *
              (M_tail * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right htail_prob (by positivity)
        _ = C_tail / (N : ℝ) := by
            dsimp only [C_tail, M_tail]
            field_simp [hN_pos.ne']
    exact (abs_add_le _ _).trans (add_le_add hbulk_sum htail_sum)
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ C_bulk / (N : ℝ) ^ ((1 : ℝ) / 5))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop)
  have hlim2 : Filter.Tendsto (fun N : ℕ ↦ C_tail / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ C_bulk / (N : ℝ) ^ ((1 : ℝ) / 5) + C_tail / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  exact squeeze_zero_norm' hev hlim

/-! ### 3. Kaji's Asymptotic Multinomial Shannon Entropy Theorem -/

private lemma weights_lt_one_of_two_le_card {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (p : Convexity.StdSimplex NNReal ι)
    (hp : ∀ i : ι, 0 < p.weights i) (i : ι) :
    (p.weights i : ℝ) < 1 := by
  classical
  have herase_pos : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp herase_pos
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hsum_le : p.weights i + p.weights j ≤ 1 := by
    calc p.weights i + p.weights j
        = ∑ k ∈ ({i, j} : Finset ι), p.weights k := (Finset.sum_pair hji.symm).symm
      _ ≤ ∑ k ∈ Finset.univ, p.weights k :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 1 := p.total_of_fintype
  have hlt : p.weights i < 1 := lt_of_lt_of_le (lt_add_of_pos_right _ (hp j)) hsum_le
  exact_mod_cast hlt

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Kaji's (2015) asymptotic Shannon entropy theorem for the multinomial distribution**: for a
finite index type `ι` with `2 ≤ Fintype.card ι` and strictly positive cell weights
`∀ i : ι, 0 < p.weights i`, the difference between
`(shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal` and
`((Fintype.card ι - 1) / 2) * log (2 * π * e * N) + (1 / 2) * ∑ i, log (p.weights i)`
tends to `0` as `N → ∞`. -/
theorem tendsto_shannonEntropy_multinomialMeasure {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (p : Convexity.StdSimplex NNReal ι)
    (hp : ∀ i : ι, 0 < p.weights i) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal -
          (((Fintype.card ι : ℝ) - 1) / 2 *
            Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ)) +
            (1 / 2) * ∑ i : ι, Real.log (p.weights i : ℝ)))
      Filter.atTop (nhds 0) := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι), Filter.Tendsto
      (fun N : ℕ ↦
        (∫ m : ℕ, Real.log (m ! : ℝ)
            ∂ProbabilityTheory.binomial N (p.multinomialCellProbability i)) -
          ((N : ℝ) * (p.weights i : ℝ) * Real.log ((N : ℝ) * (p.weights i : ℝ)) -
            (N : ℝ) * (p.weights i : ℝ) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (p.weights i : ℝ)))) -
          (1 - (p.weights i : ℝ)) / 2)
      Filter.atTop (nhds 0) := by
    intro i _
    have h0 : 0 < (p.multinomialCellProbability i : ℝ) := by
      rw [Convexity.StdSimplex.coe_multinomialCellProbability]
      exact NNReal.coe_pos.mpr (hp i)
    have h1 : (p.multinomialCellProbability i : ℝ) < 1 := by
      rw [Convexity.StdSimplex.coe_multinomialCellProbability]
      exact weights_lt_one_of_two_le_card hcard p hp i
    simpa only [Convexity.StdSimplex.coe_multinomialCellProbability] using
      tendsto_integral_log_factorial_sub_stirling_binomial (p.multinomialCellProbability i) h0 h1
  have hsum_lim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ i : ι,
        ((∫ m : ℕ, Real.log (m ! : ℝ)
            ∂ProbabilityTheory.binomial N (p.multinomialCellProbability i)) -
          ((N : ℝ) * (p.weights i : ℝ) * Real.log ((N : ℝ) * (p.weights i : ℝ)) -
            (N : ℝ) * (p.weights i : ℝ) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (p.weights i : ℝ)))) -
          (1 - (p.weights i : ℝ)) / 2))
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ hcoord
  have hRN_lim : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq N / √Real.pi))
      Filter.atTop (nhds 0) := by
    have h12 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (12 * (N : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).congr fun N ↦ by ring
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) h12
    rw [Real.norm_eq_abs, abs_of_nonneg (Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hN)]
    exact Stirling.log_stirlingSeq_div_sqrt_pi_le hN
  have hdiff_lim : Filter.Tendsto
      (fun N : ℕ ↦
        (∑ i : ι,
          ((∫ m : ℕ, Real.log (m ! : ℝ)
              ∂ProbabilityTheory.binomial N (p.multinomialCellProbability i)) -
            ((N : ℝ) * (p.weights i : ℝ) * Real.log ((N : ℝ) * (p.weights i : ℝ)) -
              (N : ℝ) * (p.weights i : ℝ) +
              (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (p.weights i : ℝ)))) -
            (1 - (p.weights i : ℝ)) / 2)) -
        Real.log (Stirling.stirlingSeq N / √Real.pi))
      Filter.atTop (nhds 0) := by
    simpa only [sub_zero] using hsum_lim.sub hRN_lim
  refine hdiff_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  dsimp only
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_sum : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hfac_N : Real.log (N ! : ℝ) =
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ)) +
        Real.log (Stirling.stirlingSeq N / √Real.pi) :=
    log_factorial_eq_stirling_add_rem hN
  have hsum_terms : (∑ i : ι,
      ((N : ℝ) * (p.weights i : ℝ) * Real.log ((N : ℝ) * (p.weights i : ℝ)) -
        (N : ℝ) * (p.weights i : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (p.weights i : ℝ))))) =
      (N : ℝ) * Real.log (N : ℝ) +
        (N : ℝ) * (∑ i : ι, (p.weights i : ℝ) * Real.log (p.weights i : ℝ)) - (N : ℝ) +
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi * (N : ℝ)) +
        (1 / 2 : ℝ) * ∑ i : ι, Real.log (p.weights i : ℝ) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        (N : ℝ) * (p.weights i : ℝ) * Real.log ((N : ℝ) * (p.weights i : ℝ)) -
          (N : ℝ) * (p.weights i : ℝ) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((N : ℝ) * (p.weights i : ℝ))) =
          ((p.weights i : ℝ) * ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)) +
            (N : ℝ) * ((p.weights i : ℝ) * Real.log (p.weights i : ℝ))) +
            ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ)) +
              (1 / 2 : ℝ) * Real.log (p.weights i : ℝ)) := by
      intro i _
      have hpi_pos : (0 : ℝ) < p.weights i := NNReal.coe_pos.mpr (hp i)
      rw [Real.log_mul hN_pos.ne' hpi_pos.ne',
        show 2 * Real.pi * ((N : ℝ) * (p.weights i : ℝ)) =
          (2 * Real.pi * (N : ℝ)) * (p.weights i : ℝ) by ring,
        Real.log_mul (by positivity) hpi_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hp_sum]
    ring
  have hsum_var : (∑ i : ι, (1 - (p.weights i : ℝ)) / 2) =
      ((Fintype.card ι : ℝ) - 1) / 2 := by
    have hsplit : ∀ i ∈ (Finset.univ : Finset ι),
        (1 - (p.weights i : ℝ)) / 2 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * (p.weights i : ℝ) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, hp_sum]
    ring
  have hlog_e : Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ)) =
      Real.log (2 * Real.pi * (N : ℝ)) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * (N : ℝ) = (2 * Real.pi * (N : ℝ)) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [toReal_shannonEntropy_multinomialMeasure_eq_binomial_integral N p hp, hfac_N,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_terms, hsum_var, hlog_e]
  ring

/-- **Geometric-mean form of Kaji's (2015) asymptotic multinomial Shannon entropy theorem**: for
`2 ≤ Fintype.card ι` and `∀ i : ι, 0 < p.weights i`, the difference between
`(shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal` and
`((Fintype.card ι - 1) / 2) * log (2 * π * e * N * (∏ i, p.weights i) ^ (Fintype.card ι - 1)⁻¹)`
tends to `0` as `N → ∞`. -/
theorem tendsto_shannonEntropy_multinomialMeasure_rpow {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (p : Convexity.StdSimplex NNReal ι)
    (hp : ∀ i : ι, 0 < p.weights i) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal -
          (((Fintype.card ι : ℝ) - 1) / 2 *
            Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) *
              (∏ i : ι, (p.weights i : ℝ)) ^ (((Fintype.card ι : ℝ) - 1)⁻¹))))
      Filter.atTop (nhds 0) := by
  refine (tendsto_shannonEntropy_multinomialMeasure hcard p hp).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd_sub_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have hd : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hprod_pos : 0 < ∏ i : ι, (p.weights i : ℝ) :=
    Finset.prod_pos fun i _ ↦ NNReal.coe_pos.mpr (hp i)
  have hlog_prod : Real.log (∏ i : ι, (p.weights i : ℝ)) =
      ∑ i : ι, Real.log (p.weights i : ℝ) :=
    Real.log_prod fun i _ ↦ (NNReal.coe_pos.mpr (hp i)).ne'
  dsimp only
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hprod_pos _).ne',
    Real.log_rpow hprod_pos, hlog_prod, mul_add, ← mul_assoc,
    show ((Fintype.card ι : ℝ) - 1) / 2 * ((Fintype.card ι : ℝ) - 1)⁻¹ = 1 / 2 by
      field_simp [hd_sub_ne]]

/-! ### 4. Concrete `[Nontrivial]` Witness -/

/-- Concrete `[Nontrivial]` witness on `Fin 2` with uniform weights `(1 / 2, 1 / 2)`:
verifies `Nontrivial (Fin 2)`, strict positivity of weights, exact Shannon entropy
`(3 / 2) * log 2` at `N = 2`, and asymptotic convergence of
`(shannonEntropy (multinomialMeasure N p)).toReal - (1 / 2) * log (π * e * N / 2)` to `0`
as `N → ∞`. -/
theorem multinomial_entropy_fin_two_witness :
    let p : Convexity.StdSimplex NNReal (Fin 2) :=
      ⟨Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0),
        fun _ ↦ by positivity,
        by simp [Finsupp.sum_fintype]⟩
    Nontrivial (Fin 2) ∧
    (∀ i : Fin 2, 0 < p.weights i) ∧
    (shannonEntropy (TauCeti.Probability.multinomialMeasure 2 p)).toReal =
      (3 / 2 : ℝ) * Real.log 2 ∧
    Filter.Tendsto
      (fun N : ℕ ↦
        (shannonEntropy (TauCeti.Probability.multinomialMeasure N p)).toReal -
          (1 / 2 : ℝ) * Real.log (Real.pi * Real.exp 1 * (N : ℝ) / 2))
      Filter.atTop (nhds 0) := by
  intro p
  have hp : ∀ i : Fin 2, 0 < p.weights i := fun i ↦ by fin_cases i <;> simp [p]
  have hp_val : ∀ i : Fin 2, (p.weights i : ℝ) = 1 / 2 := fun i ↦ by fin_cases i <;> simp [p]
  have hexact : (shannonEntropy (TauCeti.Probability.multinomialMeasure 2 p)).toReal =
      (3 / 2 : ℝ) * Real.log 2 := by
    rw [toReal_shannonEntropy_multinomialMeasure_eq_binomial_integral 2 p hp]
    have hbin : ∀ i : Fin 2,
        (∫ m : ℕ, Real.log (m ! : ℝ)
          ∂ProbabilityTheory.binomial 2 (p.multinomialCellProbability i)) =
          (1 / 4 : ℝ) * Real.log 2 := by
      intro i
      rw [integral_binomial, show Finset.Iic 2 = Finset.range 3 from rfl,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, Convexity.StdSimplex.coe_multinomialCellProbability, hp_val i]
      norm_num [Nat.factorial]
    have hsum_bin : (∑ i : Fin 2,
        ∫ m : ℕ, Real.log (m ! : ℝ)
          ∂ProbabilityTheory.binomial 2 (p.multinomialCellProbability i)) =
        (1 / 2 : ℝ) * Real.log 2 := by
      rw [Fin.sum_univ_two, hbin 0, hbin 1]
      ring
    have hsum_plogp : ∑ i : Fin 2, (p.weights i : ℝ) * Real.log (p.weights i : ℝ) =
        -Real.log 2 := by
      rw [Fin.sum_univ_two, hp_val 0, hp_val 1, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
      ring
    rw [hsum_bin, hsum_plogp, show Nat.factorial 2 = 2 by decide]
    push_cast
    ring
  refine ⟨inferInstance, hp, hexact, ?_⟩
  refine (tendsto_shannonEntropy_multinomialMeasure (by simp) p hp).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_log : ∑ i : Fin 2, Real.log (p.weights i : ℝ) = -2 * Real.log 2 := by
    rw [Fin.sum_univ_two, hp_val 0, hp_val 1, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  have hlog_eq : Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ)) =
      2 * Real.log 2 + Real.log (Real.pi * Real.exp 1 * (N : ℝ) / 2) := by
    have hprod : 2 * Real.pi * Real.exp 1 * (N : ℝ) =
        4 * (Real.pi * Real.exp 1 * (N : ℝ) / 2) := by ring
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    rw [hprod, Real.log_mul (by norm_num) (by positivity), h4]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [hsum_log, hlog_eq]
  ring

end InformationTheory
