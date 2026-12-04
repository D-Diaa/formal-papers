/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.ZetaValues

/-!
# Favard Constants and Kolmogorov Interpolation Constants

This module defines the classical Favard constants `PaperLib.Real.favardConst` and Kolmogorov's
sharp derivative interpolation constants `PaperLib.Real.kolmogorovConst`, establishes convergence
of the defining partial sums (including the conditionally convergent `j = 0` Leibniz series),
proves exact values at `0`, `1`, and `2`, and derives strict even monotonicity, strict odd
antitonicity, and sharp interval enclosures under standard Lean axioms.

## Main definitions

* `PaperLib.Real.favardConst`, `PaperLib.Real.favardConst_def`: the `j`-th Favard constant `K_j`.
* `PaperLib.Real.kolmogorovConst`, `PaperLib.Real.kolmogorovConst_def`: Kolmogorov's constants
  `C_{k, n} = K_{n - k} ^ n / K_n ^ (n - k)`.

## Main results

* `PaperLib.Real.tendsto_favardConst_partialSum`, `PaperLib.Real.favardConst_eq_tsum`:
  convergence of partial sums and `tsum` representation for `1 ≤ j`.
* `PaperLib.Real.favardConst_zero`, `PaperLib.Real.favardConst_one`,
  `PaperLib.Real.favardConst_two`: exact values `K_0 = 1`, `K_1 = π / 2`, and `K_2 = π ^ 2 / 8`.
* `PaperLib.Real.favardConst_even_strictMono`, `PaperLib.Real.favardConst_even_mem_Ico`: strict
  monotonicity of `j ↦ K_{2j}` inside `[1, 4 / π)`.
* `PaperLib.Real.favardConst_odd_strictAnti`, `PaperLib.Real.four_div_pi_lt_favardConst_odd`,
  `PaperLib.Real.favardConst_odd_le_pi_div_two`, `PaperLib.Real.favardConst_odd_mem_Ioc`: strict
  antitonicity of `j ↦ K_{2j+1}` inside `(4 / π, π / 2] ⊆ (π / 4, π / 2]`.
* `PaperLib.Real.one_le_favardConst`, `PaperLib.Real.favardConst_pos`: positivity and `1 ≤ K_j`.
* `PaperLib.Real.kolmogorovConst_zero`, `PaperLib.Real.kolmogorovConst_self`,
  `PaperLib.Real.kolmogorovConst_pos`, `PaperLib.Real.kolmogorovConst_one_two`: boundary values
  `C_{0, n} = C_{n, n} = 1`, positivity, and `C_{1, 2} = 2`.

## References

* Nikolai P. Korneichuk, *Exact Constants in Approximation Theory*, Cambridge University Press,
  1991, `doi:10.1017/cbo9781107325791`.
* Ronald A. DeVore and George G. Lorentz, *Constructive Approximation*, Springer-Verlag, Berlin,
  1993, `doi:10.1007/978-3-662-02888-9`.
* Antoni Zygmund and Robert Fefferman, *Trigonometric Series*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9781316036587`.
* Alfred S. Cavaretta, *An Elementary Proof of Kolmogorov's Theorem*, The American Mathematical
  Monthly (1974), `doi:10.1080/00029890.1974.11993590`.
* Isaac J. Schoenberg, *The Elementary Cases of Landau's Problem of Inequalities Between
  Derivatives*, The American Mathematical Monthly (1973), `doi:10.1080/00029890.1973.11993247`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Real

namespace PaperLib.Real

/-- The `j`-th Favard constant `K_j`, defined as the limit as `N → ∞` of the partial sums
`(4 / π) * ∑ r ∈ Finset.range N, (-1 : ℝ) ^ (r * (j + 1)) / (2 * r + 1 : ℝ) ^ (j + 1)`.
Using `Filter.limUnder` covers `j = 0`, where the Leibniz series converges only conditionally. -/
@[expose] def favardConst (j : ℕ) : ℝ :=
  Filter.limUnder atTop fun N : ℕ ↦
    (4 / π) * ∑ r ∈ Finset.range N, (-1 : ℝ) ^ (r * (j + 1)) / (2 * r + 1 : ℝ) ^ (j + 1)

/-- Definitional equation for `PaperLib.Real.favardConst`. -/
theorem favardConst_def (j : ℕ) :
    favardConst j = Filter.limUnder atTop fun N : ℕ ↦
      (4 / π) * ∑ r ∈ Finset.range N, (-1 : ℝ) ^ (r * (j + 1)) / (2 * r + 1 : ℝ) ^ (j + 1) :=
  rfl

private lemma summable_one_div_two_mul_add_one_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable fun r : ℕ ↦ (1 : ℝ) / (2 * (r : ℝ) + 1) ^ p := by
  have hcomp : Summable fun r : ℕ ↦ (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ p :=
    (Real.summable_one_div_nat_pow.mpr (by omega)).comp_injective
      fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  exact hcomp.congr fun r ↦ by push_cast; rfl

private lemma summable_favardTerm {j : ℕ} (hj : 1 ≤ j) :
    Summable fun r : ℕ ↦ (-1 : ℝ) ^ (r * (j + 1)) / (2 * (r : ℝ) + 1) ^ (j + 1) := by
  refine Summable.of_norm_bounded (summable_one_div_two_mul_add_one_pow (p := j + 1) (by omega))
    fun r ↦ ?_
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_div]

private lemma exists_tendsto_favardPartialSum_raw (j : ℕ) :
    ∃ l : ℝ, Tendsto (fun N : ℕ ↦
      ∑ r ∈ Finset.range N, (-1 : ℝ) ^ (r * (j + 1)) / (2 * (r : ℝ) + 1) ^ (j + 1))
      atTop (𝓝 l) := by
  rcases Nat.even_or_odd j with hj | hj
  · have hpow : ∀ r : ℕ, (-1 : ℝ) ^ (r * (j + 1)) = (-1 : ℝ) ^ r := fun r ↦ by
      rw [mul_comm, pow_mul, Odd.neg_one_pow (hj.add_one)]
    have hanti : Antitone fun r : ℕ ↦ (1 : ℝ) / (2 * (r : ℝ) + 1) ^ (j + 1) := fun a b hab ↦
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by gcongr) _)
    have htend : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (2 * (r : ℝ) + 1) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.succ_ne_zero j)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)))).congr
        fun r ↦ by simp [one_div]
    obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero htend
    exact ⟨l, hl.congr fun N ↦ Finset.sum_congr rfl fun r _ ↦ by rw [mul_one_div, hpow]⟩
  · obtain ⟨k, rfl⟩ := hj
    exact ⟨_, (summable_favardTerm (by omega : 1 ≤ 2 * k + 1)).hasSum.tendsto_sum_nat⟩

/-- The defining partial sums of `favardConst j` converge to `favardConst j` for every `j : ℕ`. -/
theorem tendsto_favardConst_partialSum (j : ℕ) :
    Tendsto (fun N : ℕ ↦
      (4 / π) * ∑ r ∈ Finset.range N, (-1 : ℝ) ^ (r * (j + 1)) / (2 * (r : ℝ) + 1) ^ (j + 1))
      atTop (𝓝 (favardConst j)) := by
  obtain ⟨l, hl⟩ := exists_tendsto_favardPartialSum_raw j
  exact tendsto_nhds_limUnder ⟨(4 / π) * l, hl.const_mul (4 / π)⟩

/-- For `1 ≤ j`, `favardConst j` equals `(4 / π)` times the convergent `tsum` of its series. -/
theorem favardConst_eq_tsum {j : ℕ} (hj : 1 ≤ j) :
    favardConst j =
      (4 / π) * ∑' r : ℕ, (-1 : ℝ) ^ (r * (j + 1)) / (2 * (r : ℝ) + 1) ^ (j + 1) :=
  tendsto_nhds_unique (tendsto_favardConst_partialSum j)
    ((summable_favardTerm hj).hasSum.tendsto_sum_nat.const_mul (4 / π))

/-- Exact value `favardConst 0 = 1`. -/
@[simp]
theorem favardConst_zero : favardConst 0 = 1 := by
  have hpi : (4 / π) * (π / 4) = 1 := by have hne : π ≠ 0 := Real.pi_ne_zero; field_simp
  exact tendsto_nhds_unique (tendsto_favardConst_partialSum 0) (by
    simpa [mul_one, pow_one, hpi] using Real.tendsto_sum_pi_div_four.const_mul (4 / π))

/-- Exact value `favardConst 1 = π / 2`. -/
@[simp]
theorem favardConst_one : favardConst 1 = π / 2 := by
  rw [favardConst_eq_tsum le_rfl]
  have hzeta : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have heven : (∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) =
      (1 / 4 : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · push_cast; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk; field_simp; norm_num
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
    (hzeta.comp_injective fun _ _ h ↦ by omega) (hzeta.comp_injective fun _ _ h ↦ by omega)
  have hzeta_val : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hodd_sum : (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) = π ^ 2 / 8 := by
    have hsub : (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
        ∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := tsum_congr fun k ↦ by push_cast; rfl
    have h1 := hsplit.trans hzeta_val; rw [heven, hzeta_val, hsub] at h1; linarith
  have hseries : (∑' r : ℕ, (-1 : ℝ) ^ (r * (1 + 1)) / (2 * (r : ℝ) + 1) ^ (1 + 1)) =
      π ^ 2 / 8 := by
    rw [← hodd_sum]; exact tsum_congr fun r ↦ by
      rw [show r * (1 + 1) = 2 * r by ring, pow_mul, neg_one_sq, one_pow, show 1 + 1 = 2 by rfl]
  rw [hseries]; have hpi : π ≠ 0 := Real.pi_ne_zero
  calc (4 / π) * (π ^ 2 / 8) = (4 * π * π) / (8 * π) := by ring
    _ = π / 2 := by rw [mul_div_mul_right _ _ hpi]; ring

/-- Exact value `favardConst 2 = π ^ 2 / 8`. -/
theorem favardConst_two : favardConst 2 = π ^ 2 / 8 := by
  rw [favardConst_eq_tsum (by omega)]
  have hs := hasSum_L_function_mod_four_eval_three
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 3 * Real.sin (π * (n : ℝ) / 2)
  have hsplit := tsum_even_add_odd (f := f)
    (hs.summable.comp_injective fun _ _ h ↦ by omega)
    (hs.summable.comp_injective fun _ _ h ↦ by omega)
  have heven : (∑' k : ℕ, f (2 * k)) = 0 := by
    have h0 : ∀ k : ℕ, f (2 * k) = 0 := fun k ↦ by
      have hs0 : Real.sin (π * ((2 * k : ℕ) : ℝ) / 2) = 0 := by
        rw [show π * ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) * π by push_cast; ring]
        exact Real.sin_nat_mul_pi k
      dsimp only [f]; rw [hs0, mul_zero]
    simp only [h0, tsum_zero]
  have hodd : (∑' r : ℕ, f (2 * r + 1)) = π ^ 3 / 32 := by
    rw [← hs.tsum_eq, ← hsplit, heven, zero_add]
  have hseries : (∑' r : ℕ, (-1 : ℝ) ^ (r * (2 + 1)) / (2 * (r : ℝ) + 1) ^ (2 + 1)) =
      π ^ 3 / 32 := by
    rw [← hodd]; refine tsum_congr fun r ↦ ?_
    have hsin : Real.sin (π * ((2 * r + 1 : ℕ) : ℝ) / 2) = (-1 : ℝ) ^ r := by
      rw [show π * ((2 * r + 1 : ℕ) : ℝ) / 2 = π / 2 + (r : ℝ) * π by push_cast; ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    have hpow : (-1 : ℝ) ^ (r * (2 + 1)) = (-1 : ℝ) ^ r := by
      rw [mul_comm, pow_mul, show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num]
    simp only [f, hsin, hpow]; push_cast; ring
  rw [hseries]; have hpi : π ≠ 0 := Real.pi_ne_zero
  calc (4 / π) * (π ^ 3 / 32) = (4 * π ^ 2 * π) / (32 * π) := by ring
    _ = π ^ 2 / 8 := by rw [mul_div_mul_right _ _ hpi]; ring

private lemma favardEvenPair_pos (j m : ℕ) :
    0 < (1 : ℝ) / (4 * (m : ℝ) + 3) ^ (2 * j + 1) -
      (1 : ℝ) / (4 * (m : ℝ) + 5) ^ (2 * j + 1) :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)))

private lemma favardEvenPair_strictAnti_step (j m : ℕ) :
    (1 : ℝ) / (4 * (m : ℝ) + 3) ^ (2 * (j + 1) + 1) -
        (1 : ℝ) / (4 * (m : ℝ) + 5) ^ (2 * (j + 1) + 1) <
      (1 : ℝ) / (4 * (m : ℝ) + 3) ^ (2 * j + 1) -
        (1 : ℝ) / (4 * (m : ℝ) + 5) ^ (2 * j + 1) := by
  set x : ℝ := 4 * (m : ℝ) + 3
  set y : ℝ := 4 * (m : ℝ) + 5
  set p : ℕ := 2 * j + 1
  have hx3 : 3 ≤ x := by simp only [x]; linarith
  have hxy : x < y := by simp only [x, y]; linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy_alg : x ^ 3 * (y ^ 2 - 1) < y ^ 3 * (x ^ 2 - 1) := by
    have hcore : x ^ 2 + x * y + y ^ 2 < x ^ 2 * y ^ 2 := by
      nlinarith [show 9 ≤ x ^ 2 by nlinarith, show 9 ≤ x * y by nlinarith,
        show 9 ≤ y ^ 2 by nlinarith]
    nlinarith
  have hmain : x ^ (p + 2) * (y ^ 2 - 1) < y ^ (p + 2) * (x ^ 2 - 1) := by
    rw [show p + 2 = (p - 1) + 3 by omega, pow_add, pow_add, mul_assoc, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxy.le _)
      (mul_pos (pow_pos hx0 3) (by nlinarith)).le) (mul_lt_mul_of_pos_left hxy_alg (pow_pos hy0 _))
  have hdiff : (1 / x ^ p - 1 / x ^ (p + 2)) - (1 / y ^ p - 1 / y ^ (p + 2)) =
      (y ^ (p + 2) * (x ^ 2 - 1) - x ^ (p + 2) * (y ^ 2 - 1)) / (x ^ (p + 2) * y ^ (p + 2)) := by
    rw [pow_add x p 2, pow_add y p 2]
    field_simp [pow_ne_zero p hx0.ne', pow_ne_zero p hy0.ne', hx0.ne', hy0.ne']
  have hpos : 0 < (1 / x ^ p - 1 / x ^ (p + 2)) - (1 / y ^ p - 1 / y ^ (p + 2)) := by
    rw [hdiff]; exact div_pos (sub_pos.mpr hmain) (mul_pos (pow_pos hx0 _) (pow_pos hy0 _))
  rw [show 2 * (j + 1) + 1 = p + 2 by omega]; linarith

private lemma hasSum_favardEvenPair (j : ℕ) :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (4 * (m : ℝ) + 3) ^ (2 * j + 1) -
      (1 : ℝ) / (4 * (m : ℝ) + 5) ^ (2 * j + 1)) (1 - (π / 4) * favardConst (2 * j)) := by
  set a : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1) ^ (2 * j + 1)
  have ht_raw : Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range N, a r) atTop
      (𝓝 ((π / 4) * favardConst (2 * j))) := by
    refine ((tendsto_favardConst_partialSum (2 * j)).const_mul (π / 4)).congr'
      (Eventually.of_forall fun N ↦ ?_)
    have hpi : π ≠ 0 := Real.pi_ne_zero
    rw [← mul_assoc, show (π / 4) * (4 / π) = 1 by field_simp, one_mul]
    have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow (by simp)
    exact Finset.sum_congr rfl fun r _ ↦ by simp [a, mul_comm r _, pow_mul, hpow]
  have hodd_sub : Tendsto (fun M : ℕ ↦ ∑ r ∈ Finset.range (2 * M + 1), a r) atTop
      (𝓝 ((π / 4) * favardConst (2 * j))) :=
    ht_raw.comp (tendsto_atTop_mono (fun M ↦ by dsimp; omega) tendsto_id)
  have hpair_id : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      ((1 : ℝ) / (4 * (m : ℝ) + 3) ^ (2 * j + 1) -
        (1 : ℝ) / (4 * (m : ℝ) + 5) ^ (2 * j + 1)) =
      1 - ∑ r ∈ Finset.range (2 * M + 1), a r := fun M ↦ by
    induction M with
    | zero => simp [a]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega,
        Finset.sum_range_succ _ (2 * M + 2), Finset.sum_range_succ _ (2 * M + 1)]
      have h1 : a (2 * M + 1) = -((1 : ℝ) / (4 * (M : ℝ) + 3) ^ (2 * j + 1)) := by
        simp only [a, pow_succ, (even_two.mul_right M).neg_one_pow, mul_neg, mul_one, neg_div]
        push_cast; ring_nf
      have h2 : a (2 * M + 2) = (1 : ℝ) / (4 * (M : ℝ) + 5) ^ (2 * j + 1) := by
        simp only [a, show 2 * M + 2 = 2 * (M + 1) by omega,
          (even_two.mul_right (M + 1)).neg_one_pow]
        push_cast; ring_nf
      rw [h1, h2]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ (favardEvenPair_pos j m).le)]
  simpa only [hpair_id] using hodd_sub.const_sub 1

/-- The subsequence of even-indexed Favard constants is strictly increasing. -/
theorem favardConst_even_strictMono : StrictMono fun j : ℕ ↦ favardConst (2 * j) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have h1 := hasSum_favardEvenPair j
  have h2 := hasSum_favardEvenPair (j + 1)
  have hlt : 1 - (π / 4) * favardConst (2 * (j + 1)) < 1 - (π / 4) * favardConst (2 * j) := by
    rw [← h2.tsum_eq, ← h1.tsum_eq]
    exact h2.summable.tsum_lt_tsum (fun m ↦ (favardEvenPair_strictAnti_step j m).le)
      (favardEvenPair_strictAnti_step j 0) h1.summable
  have hpi : 0 < π / 4 := by positivity
  nlinarith

/-- Every even-indexed Favard constant lies in `[1, 4 / π)`. -/
theorem favardConst_even_mem_Ico (j : ℕ) : favardConst (2 * j) ∈ Set.Ico 1 (4 / π) := by
  refine ⟨by simpa using favardConst_even_strictMono.monotone (Nat.zero_le j), ?_⟩
  have hsum := hasSum_favardEvenPair j
  have hpos : 0 < 1 - (π / 4) * favardConst (2 * j) := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.tsum_pos (fun m ↦ (favardEvenPair_pos j m).le) 0 (favardEvenPair_pos j 0)
  rw [lt_div_iff₀ Real.pi_pos]; linarith

/-- The subsequence of odd-indexed Favard constants is strictly decreasing. -/
theorem favardConst_odd_strictAnti : StrictAnti fun j : ℕ ↦ favardConst (2 * j + 1) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  rw [favardConst_eq_tsum (by omega), favardConst_eq_tsum (by omega)]
  refine mul_lt_mul_of_pos_left ?_ (div_pos (by norm_num) Real.pi_pos)
  have hterm : ∀ k r : ℕ, (-1 : ℝ) ^ (r * (2 * k + 1 + 1)) / (2 * (r : ℝ) + 1) ^ (2 * k + 1 + 1) =
      (1 : ℝ) / (2 * (r : ℝ) + 1) ^ (2 * k + 2) := fun k r ↦ by
    rw [show r * (2 * k + 1 + 1) = 2 * (r * (k + 1)) by ring, pow_mul, neg_one_sq, one_pow,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
  have hs1 := (summable_favardTerm (j := 2 * j + 1) (by omega)).congr (hterm j)
  have hs2 := (summable_favardTerm (j := 2 * (j + 1) + 1) (by omega)).congr (hterm (j + 1))
  simp_rw [hterm]
  refine hs2.tsum_lt_tsum (i := 1) (fun r ↦ one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by omega))) ?_ hs1
  simpa only [Nat.cast_one, show 2 * (1 : ℝ) + 1 = 3 by norm_num] using
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) (by omega : 2 * j + 2 < 2 * (j + 1) + 2))

/-- Strict lower bound `4 / π < favardConst (2 * j + 1)` for all odd Favard constants. -/
theorem four_div_pi_lt_favardConst_odd (j : ℕ) : 4 / π < favardConst (2 * j + 1) := by
  rw [favardConst_eq_tsum (by omega)]
  refine lt_mul_of_one_lt_right (div_pos (by norm_num) Real.pi_pos) ?_
  have hs := summable_favardTerm (j := 2 * j + 1) (by omega)
  have hev : ∀ r : ℕ, (-1 : ℝ) ^ (r * (2 * j + 1 + 1)) = 1 := fun r ↦ by
    rw [show r * (2 * j + 1 + 1) = 2 * (r * (j + 1)) by ring, pow_mul, neg_one_sq, one_pow]
  have hsum2 := hs.sum_le_tsum (Finset.range 2) fun r _ ↦ by rw [hev r]; positivity
  have h1_term : 0 < (-1 : ℝ) ^ (1 * (2 * j + 1 + 1)) / (2 * (1 : ℝ) + 1) ^ (2 * j + 1 + 1) := by
    rw [hev 1]; positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum2
  simp only [Nat.cast_zero, zero_mul, pow_zero, mul_zero, zero_add, one_pow, div_one,
    Nat.cast_one] at hsum2
  linarith

/-- Upper bound `favardConst (2 * j + 1) ≤ π / 2` for all odd Favard constants. -/
theorem favardConst_odd_le_pi_div_two (j : ℕ) : favardConst (2 * j + 1) ≤ π / 2 := by
  simpa using favardConst_odd_strictAnti.antitone (Nat.zero_le j)

/-- Every odd-indexed Favard constant lies in `(π / 4, π / 2]` (and in fact `(4 / π, π / 2]`). -/
theorem favardConst_odd_mem_Ioc (j : ℕ) : favardConst (2 * j + 1) ∈ Set.Ioc (π / 4) (π / 2) := by
  have hpi4 : π / 4 < 4 / π := by
    have hlt : π ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  exact ⟨hpi4.trans (four_div_pi_lt_favardConst_odd j), favardConst_odd_le_pi_div_two j⟩

/-- Every Favard constant satisfies `1 ≤ favardConst j`. -/
theorem one_le_favardConst (j : ℕ) : 1 ≤ favardConst j := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · exact (favardConst_even_mem_Ico m).1
  · exact ((one_lt_div Real.pi_pos).mpr Real.pi_lt_four |>.trans
      (four_div_pi_lt_favardConst_odd m)).le

/-- Every Favard constant is strictly positive. -/
theorem favardConst_pos (j : ℕ) : 0 < favardConst j :=
  zero_lt_one.trans_le (one_le_favardConst j)

/-- The sharp Kolmogorov constant `C_{k, n} = K_{n - k} ^ n / K_n ^ (n - k)`. -/
@[expose] def kolmogorovConst (k n : ℕ) : ℝ :=
  (favardConst (n - k)) ^ n / (favardConst n) ^ (n - k)

/-- Definitional equation for `PaperLib.Real.kolmogorovConst`. -/
theorem kolmogorovConst_def (k n : ℕ) :
    kolmogorovConst k n = (favardConst (n - k)) ^ n / (favardConst n) ^ (n - k) :=
  rfl

/-- At order `k = 0`, the Kolmogorov constant equals `1`. -/
@[simp]
theorem kolmogorovConst_zero (n : ℕ) : kolmogorovConst 0 n = 1 := by
  simp only [kolmogorovConst_def, Nat.sub_zero]
  exact div_self (pow_ne_zero n (favardConst_pos n).ne')

/-- At order `k = n`, the Kolmogorov constant equals `1`. -/
@[simp]
theorem kolmogorovConst_self (n : ℕ) : kolmogorovConst n n = 1 := by
  simp [kolmogorovConst_def]

/-- Every Kolmogorov constant is strictly positive. -/
theorem kolmogorovConst_pos (k n : ℕ) : 0 < kolmogorovConst k n :=
  div_pos (pow_pos (favardConst_pos _) _) (pow_pos (favardConst_pos _) _)

/-- Exact Landau–Hadamard value `kolmogorovConst 1 2 = 2`. -/
theorem kolmogorovConst_one_two : kolmogorovConst 1 2 = 2 := by
  rw [kolmogorovConst_def, show 2 - 1 = 1 by rfl, favardConst_one, favardConst_two]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

end PaperLib.Real
