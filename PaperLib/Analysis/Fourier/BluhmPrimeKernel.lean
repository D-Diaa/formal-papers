/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BluhmGenerator
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

/-!
# Bluhm's Prime-Averaged Periodic Kernel

This module formalizes Bluhm's prime-averaged smooth `1`-periodic kernel `Fourier.bluhmPrimeKernel`
(`g_{M,k}`), decay weight `Fourier.bluhmTheta` (`θ_k`), and the unconditional Chebyshev prime-count
lower bound on `(M, 2M]`, built on `PaperLib.Analysis.Fourier.BluhmGenerator` (with the uniform
Fourier approximation lemma proved downstream in `PaperLib.Analysis.Fourier.BluhmApproximation`):

1. **Primes in `(M, 2M]` (`Fourier.primeInterval`)**: nonemptiness via Bertrand's postulate and
   an unconditional Chebyshev lower bound `c₀ * M / Real.log M ≤ (primeInterval M).card`.
2. **Bluhm's weight `Fourier.bluhmTheta`**:
   `(1 + |ξ|) ^ (-(1 / (2 + k))) * log(e + |ξ|) * log(e + log(e + |ξ|))`.
3. **Prime-averaged kernel `Fourier.bluhmPrimeKernel`**: average over `p ∈ primeInterval M` of
   rescaled `1`-periodized Bluhm generators with radius `bluhmPrimeRadius p k` and scale
   `bluhmPrimeScale p k`, proving `C^∞` smoothness, non-negativity, `1`-periodicity, unit integral,
   prime-rational support localization, and Poisson Fourier series expansion.
4. **Explicit point evaluations**: positivity at `0` and `1 / 3` (`M = 2, k = 1`), and
   vanishing at `1 / 2` (`M = 2, k = 1`) and `1 / 5` (`M = 1, k = 1`).

## Main declarations

* `Fourier.primeInterval`, `Fourier.mem_primeInterval`, `Fourier.primeInterval_nonempty`,
  `Fourier.card_primeInterval_pos`, `Fourier.exists_mul_div_log_le_card_primeInterval`.
* `Fourier.bluhmTheta`, `Fourier.bluhmTheta_def`, `Fourier.bluhmTheta_pos`,
  `Fourier.bluhmTheta_nonneg`, `Fourier.continuous_bluhmTheta`, `Fourier.bluhmTheta_neg`,
  `Fourier.one_le_log_exp_add_abs`, `Fourier.rpow_neg_le_bluhmTheta`.
* `Fourier.bluhmPrimeRadius`, `Fourier.bluhmPrimeRadius_def`, `Fourier.bluhmPrimeScale`,
  `Fourier.bluhmPrimeScale_def`, `Fourier.bluhmPrimeRadius_pos`, `Fourier.bluhmPrimeRadius_lt_half`,
  `Fourier.bluhmPrimeScale_pos`, `Fourier.bluhmPrimeScale_eq_of_three_le`,
  `Fourier.bluhmPrimeKernel`, `Fourier.bluhmPrimeKernel_def`, `Fourier.contDiff_bluhmPrimeKernel`,
  `Fourier.contDiff_two_bluhmPrimeKernel`, `Fourier.continuous_bluhmPrimeKernel`,
  `Fourier.bluhmPrimeKernel_nonneg`, `Fourier.bluhmPrimeKernel_periodic`,
  `Fourier.integral_bluhmPrimeKernel`, `Fourier.support_bluhmPrimeKernel_subset`,
  `Fourier.tsupport_bluhmPrimeKernel_subset`, `Fourier.hasSum_bluhmPrimeKernel_fourier`.
* `Fourier.sum_Icc_inv_sq_le`, `Fourier.sum_inv_sq_Igt_le`, `Fourier.tsum_inv_sq_Igt_le`,
  `Fourier.summable_inv_sq_ne_zero`, `Fourier.summable_bluhmGeneratorFourier_mul_int`.
* `Fourier.bluhmPrimeKernel_zero_pos`, `Fourier.bluhmPrimeKernel_two_one_third_pos`,
  `Fourier.bluhmPrimeKernel_two_one_half_eq_zero`, `Fourier.bluhmPrimeKernel_one_one_fifth_eq_zero`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology BigOperators

namespace Fourier

/-! ### 1. Dyadic Prime Interval `(M, 2M]` and Unconditional Chebyshev Lower Bound -/

section PrimeInterval

/-- The finite set of primes in `(M, 2 * M]`. -/
def primeInterval (M : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2 * M)).filter Nat.Prime

/-- Membership characterization for `Fourier.primeInterval`. -/
@[simp, grind =]
theorem mem_primeInterval {M p : ℕ} :
    p ∈ primeInterval M ↔ M < p ∧ p ≤ 2 * M ∧ p.Prime := by
  simp only [primeInterval, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- For every `M ≥ 1`, `Fourier.primeInterval M` is nonempty (by Bertrand's postulate). -/
theorem primeInterval_nonempty {M : ℕ} (hM : 1 ≤ M) : (primeInterval M).Nonempty := by
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  exact ⟨p, mem_primeInterval.mpr ⟨hMp, hp2M, hp⟩⟩

/-- For every `M ≥ 1`, `Fourier.primeInterval M` has positive cardinality. -/
theorem card_primeInterval_pos {M : ℕ} (hM : 1 ≤ M) : 0 < (primeInterval M).card :=
  Finset.card_pos.mpr (primeInterval_nonempty hM)

private def sumLog (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.log k

private lemma sumLog_eq_sum_vonMangoldt (n : ℕ) :
    sumLog n = ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  rw [sumLog]
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log k =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
        if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine (Finset.sum_congr (by
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨_, hdk⟩ ↦ ⟨hdk, Nat.ne_of_gt hk.1⟩,
        fun ⟨hdk, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdk hk.1,
          (Nat.le_of_dvd hk.1 hdk).trans hk.2⟩, hdk⟩⟩) fun _ _ ↦ rfl).symm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 n).filter (d ∣ ·)).card = (Finset.Icc 1 (n / d)).card :=
    Finset.card_bij (fun k _ ↦ k / d)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
                     exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hd.1,
                       Nat.div_le_div_right hk.1.2⟩)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_filter] at ha hb
        rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab])
      (fun q hq ↦ by
        simp only [Finset.mem_Icc] at hq
        exact ⟨d * q, by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨Nat.mul_pos hd.1 hq.1, (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le n d)⟩,
            dvd_mul_right d q⟩, Nat.mul_div_cancel_left q hd.1⟩)
  rw [hcard, Nat.card_Icc, add_tsub_cancel_right]

private def chebCoeff30 (q : ℕ) : ℤ :=
  (q : ℤ) - ↑(q / 2) - ↑(q / 3) - ↑(q / 5) + ↑(q / 30)

private lemma chebCoeff30_bounds (q : ℕ) : 0 ≤ chebCoeff30 q ∧ chebCoeff30 q ≤ 1 := by
  have hmod : chebCoeff30 q = chebCoeff30 (q % 30) := by
    simp only [chebCoeff30]
    have hq : q = 30 * (q / 30) + q % 30 := (Nat.div_add_mod q 30).symm
    have h2 : q / 2 = 15 * (q / 30) + (q % 30) / 2 := by omega
    have h3 : q / 3 = 10 * (q / 30) + (q % 30) / 3 := by omega
    have h5 : q / 5 = 6 * (q / 30) + (q % 30) / 5 := by omega
    have h30 : (q % 30) / 30 = 0 := Nat.div_eq_of_lt (Nat.mod_lt q (by norm_num))
    omega
  rw [hmod]
  exact (by decide : ∀ r : Fin 30, 0 ≤ chebCoeff30 r.1 ∧ chebCoeff30 r.1 ≤ 1)
    ⟨q % 30, Nat.mod_lt q (by norm_num)⟩

private lemma chebCoeff30_eq_one {q : ℕ} (hq1 : 1 ≤ q) (hq6 : q < 6) : chebCoeff30 q = 1 :=
  (by decide : ∀ r : Fin 6, 1 ≤ r.1 → chebCoeff30 r.1 = 1) ⟨q, hq6⟩ hq1

private lemma cheb30_sum_bounds (M : ℕ) :
    Chebyshev.psi (M : ℝ) - Chebyshev.psi ((M / 6 : ℕ) : ℝ) ≤
      sumLog M - sumLog (M / 2) - sumLog (M / 3) - sumLog (M / 5) + sumLog (M / 30) := by
  have extend (a : ℕ) :
      sumLog (M / a) =
        ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt d * (((M / a) / d : ℕ) : ℝ) := by
    rw [sumLog_eq_sum_vonMangoldt]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self M a)) fun d _ hnot ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hd0 | hgt
    · have : d = 0 := by omega
      subst this; simp
    · rw [Nat.div_eq_of_lt hgt]; simp
  have h1 := extend 1; simp only [Nat.div_one] at h1
  have hS : sumLog M - sumLog (M / 2) - sumLog (M / 3) - sumLog (M / 5) + sumLog (M / 30) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt d * (chebCoeff30 (M / d) : ℝ) := by
    rw [h1, extend 2, extend 3, extend 5, extend 30]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [chebCoeff30, Int.cast_add, Int.cast_sub, Int.cast_natCast,
      Nat.div_div_eq_div_mul, mul_comm d 2, mul_comm d 3, mul_comm d 5, mul_comm d 30]; ring
  have hpsi (k : ℕ) :
      Chebyshev.psi (k : ℝ) = ∑ d ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt d := by
    rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have hdiff : Chebyshev.psi (M : ℝ) - Chebyshev.psi ((M / 6 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, if M / 6 < d then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [hpsi M, hpsi (M / 6),
      ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right (Nat.div_le_self M 6)),
      add_sub_cancel_right, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext d; simp; omega) fun _ _ ↦ rfl
  rw [hS, hdiff]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  split_ifs with hgt
  · have hq6 : M / d < 6 := by
      rw [Nat.div_lt_iff_lt_mul hd.1]
      nlinarith [Nat.lt_mul_div_succ M (by norm_num : 0 < 6)]
    rw [chebCoeff30_eq_one (Nat.div_pos hd.2 hd.1) hq6, Int.cast_one, mul_one]
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (by exact_mod_cast (chebCoeff30_bounds (M / d)).1)

private lemma sumLog_le (n : ℕ) : sumLog n ≤ (n + 1 : ℝ) * Real.log (n + 1) - n := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log k ≤ ((k + 1 : ℝ) * Real.log (k + 1) - (k + 1 : ℝ)) -
        ((k : ℝ) * Real.log k - (k : ℝ)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) / ((k : ℝ) + 1))
    rw [Real.log_div hk_pos.ne' (by positivity)] at hlog
    have hdiv : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]; ring
    rw [hdiv] at hlog
    have h1 : 1 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log k) :=
      calc 1 = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by
              field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]
        _ ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log k) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [sumLog]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rcases eq_or_ne m 0 with rfl | hm
    · have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
        nlinarith [mul_inv_cancel₀ hpos.ne']
      have hexp1 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add, ← sq]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
      have h := Real.log_le_log (Real.exp_pos 1) hexp1
      rw [Real.log_exp, Real.log_pow] at h
      simp only [Nat.cast_ofNat] at h
      norm_num at h ⊢; linarith
    · have hs := hstep (m + 1) (by omega); push_cast at hs ih ⊢; linarith

private lemma le_sumLog (n : ℕ) : (n : ℝ) * Real.log n - n ≤ sumLog n := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℝ) * Real.log (k + 1) - (k + 1 : ℝ)) -
        ((k : ℝ) * Real.log k - (k : ℝ)) ≤ Real.log (k + 1) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 1) / k)
    rw [Real.log_div (by positivity) hk_pos.ne'] at hlog
    have hdiv : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp [hk_pos.ne']; ring
    rw [hdiv] at hlog
    have h1 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlog hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])
    linarith
  rw [sumLog]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hs := hstep m (by omega); push_cast at hs ih ⊢; linarith

private lemma pos_sumLog_bd {M a : ℕ} (hM : 30 ≤ M) (ha : 1 ≤ a) (ha30 : a ≤ 30) :
    sumLog (M / a) ≤
      ((M : ℝ) / a) * Real.log ((M : ℝ) / a) - (M : ℝ) / a + 2 * Real.log (M + 1) + 2 := by
  let x : ℝ := (M : ℝ) / a
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hx1 : 1 ≤ x := (le_div_iff₀ ha_pos).mpr (by
    have : (a : ℝ) ≤ 30 := by exact_mod_cast ha30
    have : (30 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have hq_le : ((M / a : ℕ) : ℝ) ≤ x := by
    rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self M a
  have hq_ge : x - 1 ≤ ((M / a : ℕ) : ℝ) := by
    have h' : (M : ℝ) < a * (((M / a : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ M (by omega : 0 < a)
    dsimp [x]; rw [div_sub_one ha_pos.ne', div_le_iff₀ ha_pos]; linarith
  have hlog_diff : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    rw [← Real.log_div (by linarith) (by linarith), show (x + 1) / x = 1 + 1 / x by
      field_simp [show x ≠ 0 by linarith]]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 := sumLog_le (M / a)
  have h2 : (((M / a : ℕ) : ℝ) + 1) * Real.log (((M / a : ℕ) : ℝ) + 1) ≤
      (x + 1) * Real.log (x + 1) :=
    mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith)) (by positivity)
  have h2' : (x + 1) * Real.log (x + 1) = x * Real.log (x + 1) + Real.log (x + 1) := by ring
  have h3 : x * Real.log (x + 1) ≤ x * Real.log x + 1 := by
    have : x * (Real.log (x + 1) - Real.log x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlog_diff (by positivity)).trans_eq (by
        field_simp [show x ≠ 0 by linarith])
    linarith
  have h4 : Real.log (x + 1) ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log (by positivity) (by
    have : x ≤ M := div_le_self (by positivity) (by exact_mod_cast ha); linarith)
  have hM30_real : (30 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM1_nn : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith)
  change sumLog (M / a) ≤ x * Real.log x - x + 2 * Real.log ((M : ℝ) + 1) + 2; linarith

private lemma neg_sumLog_bd {M a : ℕ} (hM : 30 ≤ M) (ha : 2 ≤ a) (ha5 : a ≤ 5) :
    ((M : ℝ) / a) * Real.log ((M : ℝ) / a) - (M : ℝ) / a - Real.log (M + 1) - 2 ≤
      sumLog (M / a) := by
  let x : ℝ := (M : ℝ) / a
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 1 ≤ a)
  have hx6 : 6 ≤ x := (le_div_iff₀ ha_pos).mpr (by
    have : (a : ℝ) ≤ 5 := by exact_mod_cast ha5
    have : (30 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have hq_le : ((M / a : ℕ) : ℝ) ≤ x := by
    rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self M a
  have hq_ge : x - 1 ≤ ((M / a : ℕ) : ℝ) := by
    have h' : (M : ℝ) < a * (((M / a : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ M (by omega : 0 < a)
    dsimp [x]; rw [div_sub_one ha_pos.ne', div_le_iff₀ ha_pos]; linarith
  have hlog_diff : Real.log x - Real.log (x - 1) ≤ 1 / (x - 1) := by
    rw [← Real.log_div (by linarith) (by linarith), show x / (x - 1) = 1 + 1 / (x - 1) by
      field_simp [show x - 1 ≠ 0 by linarith]; ring]
    exact (Real.log_le_sub_one_of_pos (by
      have : 0 < 1 / (x - 1) := div_pos zero_lt_one (by linarith); linarith)).trans (by linarith)
  have h1 := le_sumLog (M / a)
  have h2 : (x - 1) * Real.log (x - 1) ≤ ((M / a : ℕ) : ℝ) * Real.log ((M / a : ℕ) : ℝ) :=
    mul_le_mul hq_ge (Real.log_le_log (by linarith) hq_ge)
      (Real.log_nonneg (by linarith)) (by linarith)
  have h2' : (x - 1) * Real.log (x - 1) = x * Real.log (x - 1) - Real.log (x - 1) := by ring
  have h3 : x * (Real.log x - Real.log (x - 1)) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hlog_diff (by positivity)).trans
      (by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith)
  have h4 : Real.log (x - 1) ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log (by linarith) (by
    have : x ≤ M := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ a)); linarith)
  change x * Real.log x - x - Real.log ((M : ℝ) + 1) - 2 ≤ sumLog (M / a); linarith

private lemma psi_le_cheb30 {M : ℕ} (hM : 30 ≤ M) :
    Chebyshev.psi (M : ℝ) ≤
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 + Real.log 4 / 6) * M +
        2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) + 8 * Real.log (M + 1) + 12 := by
  have hS := cheb30_sum_bounds M
  have p1 := pos_sumLog_bd (a := 1) hM le_rfl (by norm_num)
  have p30 := pos_sumLog_bd (a := 30) hM (by norm_num) le_rfl
  have n2 := neg_sumLog_bd (a := 2) hM le_rfl (by norm_num)
  have n3 := neg_sumLog_bd (a := 3) hM (by norm_num) (by norm_num)
  have n5 := neg_sumLog_bd (a := 5) hM (by norm_num) le_rfl
  simp only [Nat.div_one, Nat.cast_one, div_one, Nat.cast_ofNat] at p1 p30 n2 n3 n5
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM30_real : (30 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM1_nn : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith)
  have halg : ((M : ℝ) * Real.log M - M) -
      ((M : ℝ) / 2 * Real.log ((M : ℝ) / 2) - M / 2) -
      ((M : ℝ) / 3 * Real.log ((M : ℝ) / 3) - M / 3) -
      ((M : ℝ) / 5 * Real.log ((M : ℝ) / 5) - M / 5) +
      ((M : ℝ) / 30 * Real.log ((M : ℝ) / 30) - M / 30) =
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * M := by
    rw [Real.log_div hM_pos.ne' (by norm_num), Real.log_div hM_pos.ne' (by norm_num),
      Real.log_div hM_pos.ne' (by norm_num), Real.log_div hM_pos.ne' (by norm_num)]; ring
  have hpsi6 : Chebyshev.psi ((M / 6 : ℕ) : ℝ) ≤
      Real.log 4 / 6 * M + 2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
    have hq6_ge : (1 : ℝ) ≤ (M / 6 : ℕ) := by exact_mod_cast (by omega : 1 ≤ M / 6)
    have hq6_le : ((M / 6 : ℕ) : ℝ) ≤ (M : ℝ) / 6 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by exact_mod_cast Nat.div_mul_le_self M 6)
    have hq6_leM : ((M / 6 : ℕ) : ℝ) ≤ M := hq6_le.trans (div_le_self hM_pos.le (by norm_num))
    have hbase := Chebyshev.psi_le hq6_ge
    have hsqrt : Real.sqrt ((M / 6 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hq6_leM
    have hlog : Real.log ((M / 6 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by linarith) hq6_leM
    nlinarith [Real.log_nonneg hq6_ge, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4),
      Real.sqrt_nonneg (M : ℝ)]
  linarith

/-- **Unconditional Chebyshev prime-count lower bound on `(M, 2 * M]`**: there exist `c₀ > 0`
and `M₁ ≥ 2` such that `c₀ * M / Real.log M ≤ (primeInterval M).card` for all `M ≥ M₁`. -/
theorem exists_mul_div_log_le_card_primeInterval :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₁ : ℕ, 2 ≤ M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
      c₀ * (M : ℝ) / Real.log (M : ℝ) ≤ ((primeInterval M).card : ℝ) := by
  let A : ℝ := Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 + Real.log 4 / 6
  let cgap : ℝ := 2 * Real.log 2 - A
  have hcgap_eq : 30 * cgap = Real.log ((2 : ℝ) ^ 36 / (3 ^ 9 * 5 ^ 5)) := by
    dsimp only [cgap, A]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    rw [h4, h30, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hcgap_pos : 0 < cgap := by
    have : 0 < Real.log ((2 : ℝ) ^ 36 / (3 ^ 9 * 5 ^ 5)) := Real.log_pos (by norm_num)
    linarith
  have hlarge := (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (256 / cgap)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (30 : ℝ))
  rw [eventually_atTop] at hlarge
  obtain ⟨M₀, hM₀⟩ := hlarge
  refine ⟨cgap / 4, by positivity, max M₀ 30, by omega, fun M hM ↦ ?_⟩
  have hM30 : 30 ≤ M := le_trans (le_max_right M₀ 30) hM
  have hMr := hM₀ M (le_trans (le_max_left M₀ 30) hM)
  dsimp only [Function.comp_def] at hMr
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_ge30 : (30 : ℝ) ≤ M := by exact_mod_cast hM30
  have htheta_ub := (Chebyshev.theta_le_psi M).trans (psi_le_cheb30 hM30)
  have htheta_lb := Chebyshev.theta_ge (2 * M)
  have hdiff_sum : Chebyshev.theta (2 * M : ℝ) - Chebyshev.theta (M : ℝ) ≤
      ((primeInterval M).card : ℝ) * Real.log (2 * M) := by
    have hset : Chebyshev.theta (2 * M : ℝ) - Chebyshev.theta (M : ℝ) =
        ∑ p ∈ primeInterval M, Real.log p := by
      simp only [Chebyshev.theta, Nat.floor_natCast,
        show (2 * (M : ℝ)) = ((2 * M : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
      rw [← Finset.sum_sdiff (Finset.filter_subset_filter _
          (Finset.Ioc_subset_Ioc_right (by omega) : Finset.Ioc 0 M ⊆ Finset.Ioc 0 (2 * M))),
        add_sub_cancel_right]
      congr 1; ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, mem_primeInterval]
      exact ⟨fun ⟨⟨⟨_, hp2M⟩, hp⟩, hnot⟩ ↦
        ⟨not_le.mp fun h ↦ hnot ⟨⟨hp.pos, h⟩, hp⟩, hp2M, hp⟩,
        fun ⟨hMp, hp2M, hp⟩ ↦ ⟨⟨⟨by omega, hp2M⟩, hp⟩, fun ⟨⟨_, h⟩, _⟩ ↦ by omega⟩⟩
    rw [hset, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp ↦
      Real.log_le_log (by exact_mod_cast (mem_primeInterval.mp hp).2.2.pos)
        (by exact_mod_cast (mem_primeInterval.mp hp).2.1)
  have hlog_bd (t : ℝ) (ht : 1 ≤ t) : Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) :=
    (Real.log_le_rpow_div (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by ring)
  have hrpow_le (c e : ℝ) (hc : 1 ≤ c) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
      (c * (M : ℝ)) ^ e ≤ c * (M : ℝ) ^ e := by
    rw [Real.mul_rpow (by linarith) hM_pos.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hc he1).trans_eq (by simp)) (by positivity)
  have h2r := hrpow_le 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have h3r := hrpow_le 3 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt (2 * (M : ℝ)) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]; exact hrpow_le 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hm34 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 4) = (M : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have herr : Real.log (2 * (M : ℝ) + 1) + 2 * Real.sqrt (2 * (M : ℝ)) * Real.log (2 * (M : ℝ)) +
      2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) + 8 * Real.log ((M : ℝ) + 1) + 12 ≤
      128 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
    have hr1 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hr34 : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h12 : (12 : ℝ) ≤ 12 * (M : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
    have ha : Real.log (2 * (M : ℝ) + 1) ≤ 12 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
      have := (Real.log_le_log (by positivity) (by linarith : 2 * (M : ℝ) + 1 ≤ 3 * M)).trans
        (hlog_bd _ (by linarith))
      linarith
    have hb : 8 * Real.log ((M : ℝ) + 1) ≤ 64 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
      have := (Real.log_le_log (by positivity) (by linarith : (M : ℝ) + 1 ≤ 2 * M)).trans
        (hlog_bd _ (by linarith))
      linarith
    have hc : 2 * Real.sqrt (2 * (M : ℝ)) * Real.log (2 * (M : ℝ)) ≤
        32 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
      have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
      have := hlog_bd (2 * (M : ℝ)) (by linarith)
      calc 2 * Real.sqrt (2 * (M : ℝ)) * Real.log (2 * (M : ℝ))
          ≤ 2 * (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) * (8 * (M : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr; linarith
        _ = 32 * (M : ℝ) ^ ((3 : ℝ) / 4) := by rw [← hm34]; ring
    have hd : 2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ 8 * (M : ℝ) ^ ((3 : ℝ) / 4) := by
      have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
      have := hlog_bd (M : ℝ) (by linarith)
      calc 2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ)
          ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) * (4 * (M : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [Real.sqrt_eq_rpow]; gcongr
        _ = 8 * (M : ℝ) ^ ((3 : ℝ) / 4) := by rw [← hm34]; ring
    linarith
  have herr_half : 128 * (M : ℝ) ^ ((3 : ℝ) / 4) ≤ cgap / 2 * (M : ℝ) := by
    have hcM : 256 ≤ cgap * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      simpa only [mul_comm] using (div_le_iff₀ hcgap_pos).mp hMr.1
    have hsplit : (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    calc 128 * (M : ℝ) ^ ((3 : ℝ) / 4)
        ≤ ((cgap * (M : ℝ) ^ ((1 : ℝ) / 4)) / 2) * (M : ℝ) ^ ((3 : ℝ) / 4) := by
          gcongr; linarith
      _ = cgap / 2 * ((M : ℝ) ^ ((3 : ℝ) / 4) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = cgap / 2 * (M : ℝ) := by rw [← hsplit]
  have htheta_diff :
      cgap / 2 * (M : ℝ) ≤ Chebyshev.theta (2 * M : ℝ) - Chebyshev.theta (M : ℝ) := by
    have hlb2 : (2 * (M : ℝ)) * Real.log 2 - Real.log (2 * (M : ℝ) + 1) -
        2 * Real.sqrt (2 * (M : ℝ)) * Real.log (2 * (M : ℝ)) ≤ Chebyshev.theta (2 * M : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using htheta_lb
    dsimp only [cgap, A] at herr_half ⊢
    linarith
  have hlog2M_le : Real.log (2 * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) hM_pos.ne']
    linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ M)]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlog2M_pos : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by linarith)
  calc cgap / 4 * (M : ℝ) / Real.log (M : ℝ)
      = cgap / 2 * (M : ℝ) / (2 * Real.log (M : ℝ)) := by ring
    _ ≤ cgap / 2 * (M : ℝ) / Real.log (2 * (M : ℝ)) := by gcongr
    _ ≤ ((primeInterval M).card : ℝ) := (div_le_iff₀ hlog2M_pos).mpr (htheta_diff.trans hdiff_sum)

end PrimeInterval

/-! ### 2. Bluhm Decay Weight `Fourier.bluhmTheta` -/

section BluhmTheta

/-- Bluhm's Fourier approximation weight:
`bluhmTheta k ξ = (1 + |ξ|) ^ (-(1 / (2 + k))) * log(e + |ξ|) * log(e + log(e + |ξ|))`. -/
def bluhmTheta (k : ℕ) (ξ : ℝ) : ℝ :=
  (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|) *
    Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|))

/-- Definitional formula for `Fourier.bluhmTheta`. -/
theorem bluhmTheta_def (k : ℕ) (ξ : ℝ) :
    bluhmTheta k ξ =
      (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|) *
        Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) := rfl

/-- Lower bound `1 ≤ Real.log (Real.exp 1 + |ξ|)` used in `Fourier.bluhmTheta` estimates. -/
theorem one_le_log_exp_add_abs (ξ : ℝ) : 1 ≤ Real.log (Real.exp 1 + |ξ|) := by
  have hle : Real.exp 1 ≤ Real.exp 1 + |ξ| := le_add_of_nonneg_right (abs_nonneg ξ)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle

private lemma one_le_log_exp_add_log (ξ : ℝ) :
    1 ≤ Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) := by
  have hle : Real.exp 1 ≤ Real.exp 1 + Real.log (Real.exp 1 + |ξ|) :=
    le_add_of_nonneg_right (by linarith [one_le_log_exp_add_abs ξ])
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle

/-- `Fourier.bluhmTheta k` is strictly positive everywhere on `ℝ`. -/
theorem bluhmTheta_pos (k : ℕ) (ξ : ℝ) : 0 < bluhmTheta k ξ := by
  rw [bluhmTheta_def]
  have h1 : 0 < (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) :=
    Real.rpow_pos_of_pos (by linarith [abs_nonneg ξ]) _
  have h2 : 0 < Real.log (Real.exp 1 + |ξ|) := by linarith [one_le_log_exp_add_abs ξ]
  have h3 : 0 < Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) := by
    linarith [one_le_log_exp_add_log ξ]
  exact mul_pos (mul_pos h1 h2) h3

/-- `Fourier.bluhmTheta k` is everywhere non-negative on `ℝ`. -/
theorem bluhmTheta_nonneg (k : ℕ) (ξ : ℝ) : 0 ≤ bluhmTheta k ξ :=
  (bluhmTheta_pos k ξ).le

/-- `Fourier.bluhmTheta k` is continuous on `ℝ`. -/
theorem continuous_bluhmTheta (k : ℕ) : Continuous (bluhmTheta k) := by
  unfold bluhmTheta
  have h1 : Continuous fun ξ : ℝ ↦ (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) :=
    (continuous_const.add continuous_abs).rpow_const fun ξ ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg ξ)))
  have h2 : Continuous fun ξ : ℝ ↦ Real.log (Real.exp 1 + |ξ|) :=
    Real.continuousOn_log.comp_continuous (continuous_const.add continuous_abs) fun ξ ↦
      ne_of_gt (by linarith [Real.exp_pos 1, abs_nonneg ξ])
  have h3 : Continuous fun ξ : ℝ ↦ Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) :=
    Real.continuousOn_log.comp_continuous (continuous_const.add h2) fun ξ ↦
      ne_of_gt (by linarith [Real.exp_pos 1, one_le_log_exp_add_abs ξ])
  exact (h1.mul h2).mul h3

/-- `Fourier.bluhmTheta k` is even. -/
@[simp, grind =]
theorem bluhmTheta_neg (k : ℕ) (ξ : ℝ) : bluhmTheta k (-ξ) = bluhmTheta k ξ := by
  simp only [bluhmTheta_def, abs_neg]

/-- Lower bound `(1 + |ξ|) ^ (-(1 / (2 + k))) ≤ bluhmTheta k ξ`. -/
theorem rpow_neg_le_bluhmTheta (k : ℕ) (ξ : ℝ) :
    (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) ≤ bluhmTheta k ξ := by
  rw [bluhmTheta_def]
  have hrp : 0 ≤ (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) := by positivity
  have h1 := le_mul_of_one_le_right hrp (one_le_log_exp_add_abs ξ)
  exact le_mul_of_one_le_right (mul_nonneg hrp (by linarith [one_le_log_exp_add_abs ξ]))
    (one_le_log_exp_add_log ξ) |>.trans' h1

end BluhmTheta

/-! ### 3. Prime-Averaged Kernel `Fourier.bluhmPrimeKernel` -/

section BluhmPrimeKernel

/-- Spatial localization radius `δ_{p,k}` for prime `p` and level `k`: `1 / 4` when
`(p, k) = (2, 0)`, and `p ^ (-(1 + k))` otherwise, ensuring `0 < δ_{p,k} ≤ 1 / 3 < 1 / 2` and
`δ_{p,k} ≤ p ^ (-(1 + k))` for every prime `p ≥ 2`. -/
def bluhmPrimeRadius (p k : ℕ) : ℝ :=
  if p = 2 ∧ k = 0 then (1 / 4 : ℝ) else (p : ℝ) ^ (-((1 + k : ℤ)))

/-- Definitional formula for `Fourier.bluhmPrimeRadius`. -/
theorem bluhmPrimeRadius_def (p k : ℕ) :
    bluhmPrimeRadius p k = if p = 2 ∧ k = 0 then (1 / 4 : ℝ) else (p : ℝ) ^ (-((1 + k : ℤ))) :=
  rfl

/-- Spatial dilation scale `a_{p,k} = 4 * δ_{p,k}` for the rescaled Bluhm atom at `(p, k)`. -/
def bluhmPrimeScale (p k : ℕ) : ℝ :=
  4 * bluhmPrimeRadius p k

/-- Definitional formula for `Fourier.bluhmPrimeScale`. -/
theorem bluhmPrimeScale_def (p k : ℕ) :
    bluhmPrimeScale p k = 4 * bluhmPrimeRadius p k := rfl

/-- Strict positivity of `Fourier.bluhmPrimeRadius p k` for `2 ≤ p`. -/
theorem bluhmPrimeRadius_pos {p k : ℕ} (hp : 2 ≤ p) : 0 < bluhmPrimeRadius p k := by
  rw [bluhmPrimeRadius_def]; split_ifs
  · norm_num
  · exact zpow_pos (by exact_mod_cast (by omega : 0 < p)) _

private lemma bluhmPrimeRadius_le_third {p k : ℕ} (hp : 2 ≤ p) : bluhmPrimeRadius p k ≤ 1 / 3 := by
  rw [bluhmPrimeRadius_def]; split_ifs with h
  · norm_num
  · have hexp : -((1 + k : ℤ)) = -((1 + k : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast]
    by_cases hp2 : p = 2
    · subst hp2; have hk : 1 ≤ k := by omega
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (1 + k) :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (inv_anti₀ (by norm_num) hpow).trans (by norm_num)
    · have hpow : (3 : ℝ) ≤ (p : ℝ) ^ (1 + k) :=
        (by exact_mod_cast (by omega : 3 ≤ p) : (3 : ℝ) ≤ p).trans
          ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p))
            (by omega)))
      exact (inv_anti₀ (by norm_num) hpow).trans_eq (by norm_num)

/-- Disjointness radius bound `bluhmPrimeRadius p k < 1 / 2` for `2 ≤ p`. -/
theorem bluhmPrimeRadius_lt_half {p k : ℕ} (hp : 2 ≤ p) : bluhmPrimeRadius p k < 1 / 2 :=
  (bluhmPrimeRadius_le_third hp).trans_lt (by norm_num)

private lemma bluhmPrimeRadius_le_zpow {p k : ℕ} (hp : 2 ≤ p) :
    bluhmPrimeRadius p k ≤ (p : ℝ) ^ (-((1 + k : ℤ))) := by
  rw [bluhmPrimeRadius_def]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; norm_num
  · exact le_rfl

/-- Strict positivity of `Fourier.bluhmPrimeScale p k` for `2 ≤ p`. -/
theorem bluhmPrimeScale_pos {p k : ℕ} (hp : 2 ≤ p) : 0 < bluhmPrimeScale p k :=
  mul_pos (by norm_num) (bluhmPrimeRadius_pos hp)

/-- Explicit scale formula `bluhmPrimeScale p k = 4 * p ^ (-(1 + k))` for `3 ≤ p`. -/
theorem bluhmPrimeScale_eq_of_three_le {p k : ℕ} (hp : 3 ≤ p) :
    bluhmPrimeScale p k = 4 * (p : ℝ) ^ (-((1 + k : ℤ))) := by
  have hne : ¬ (p = 2 ∧ k = 0) := by omega
  simp [bluhmPrimeScale_def, bluhmPrimeRadius_def, hne]

/-- Telescoping bound `∑ j ∈ Icc a b, (j : ℝ)⁻² ≤ 2 / a` for `1 ≤ a`. -/
theorem sum_Icc_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc a b, ((j : ℝ) ^ 2)⁻¹ ≤ 2 / (a : ℝ) := by
  have hstep : ∀ j ∈ Finset.Icc a b,
      ((j : ℝ) ^ 2)⁻¹ ≤ 2 * ((j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hdiff : 2 * ((j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹) = 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
      field_simp [hj_pos.ne', show (j : ℝ) + 1 ≠ 0 by linarith]; ring
    rw [hdiff, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hj_pos) (by positivity)]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    nlinarith
  have htele : ∀ n : ℕ, a ≤ n →
      ∑ j ∈ Finset.Icc a n, ((j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹) = (a : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ := by
    intro n han; induction n, han using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega : a ≤ m + 1), ih]; push_cast; ring
  by_cases hab : a ≤ b
  · calc ∑ j ∈ Finset.Icc a b, ((j : ℝ) ^ 2)⁻¹
        ≤ 2 * ∑ j ∈ Finset.Icc a b, ((j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
      _ = 2 * ((a : ℝ)⁻¹ - (b + 1 : ℝ)⁻¹) := by rw [htele b hab]
      _ ≤ 2 * (a : ℝ)⁻¹ := by gcongr; linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ b + 1)]
      _ = 2 / (a : ℝ) := by rw [div_eq_mul_inv]
  · simp only [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Finite integer tail bound `∑_{|m| > K} (m : ℝ)⁻² ≤ 4 / (K + 1)`. -/
theorem sum_inv_sq_Igt_le (K : ℕ) (s : Finset ℤ) :
    ∑ m ∈ s, (if K < m.natAbs then ((m : ℝ) ^ 2)⁻¹ else 0) ≤ 4 / ((K + 1 : ℕ) : ℝ) := by
  let B : ℕ := s.sup Int.natAbs
  let f : ℕ → Finset ℤ := fun j ↦ {(j : ℤ), -(j : ℤ)}
  let U : Finset ℤ := (Finset.Icc (K + 1) B).biUnion f
  have hsub : s.filter (fun m ↦ K < m.natAbs) ⊆ U := fun m hm ↦ by
    rw [Finset.mem_filter] at hm; rw [Finset.mem_biUnion]
    refine ⟨m.natAbs, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hm.2, Finset.le_sup hm.1⟩, ?_⟩
    simp only [f, Finset.mem_insert, Finset.mem_singleton]
    exact Int.natAbs_eq m
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (K + 1) B : Set ℕ) f := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro z hzi hzj
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hzi hzj
    omega
  calc ∑ m ∈ s, (if K < m.natAbs then ((m : ℝ) ^ 2)⁻¹ else 0)
      = ∑ m ∈ s.filter (fun m ↦ K < m.natAbs), ((m.natAbs : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsq : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [hsq, sq_abs]
    _ ≤ ∑ m ∈ U, ((m.natAbs : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ Finset.Icc (K + 1) B, ∑ m ∈ f j, ((m.natAbs : ℝ) ^ 2)⁻¹ :=
        Finset.sum_biUnion hdisj
    _ = 2 * ∑ j ∈ Finset.Icc (K + 1) B, ((j : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : (j : ℤ) ≠ -(j : ℤ) := by rw [Finset.mem_Icc] at hj; omega
        simp only [f, Finset.sum_pair hne, Int.natAbs_natCast, Int.natAbs_neg]
        ring
    _ ≤ 2 * (2 / ((K + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le (a := K + 1) (b := B) (by omega)) zero_le_two
    _ = 4 / ((K + 1 : ℕ) : ℝ) := by ring

/-- Infinite integer tail bound `∑'_{|m| > K} (m : ℝ)⁻² ≤ 4 / (K + 1)`. -/
theorem tsum_inv_sq_Igt_le (K : ℕ) :
    ∑' m : ℤ, (if K < m.natAbs then ((m : ℝ) ^ 2)⁻¹ else 0) ≤ 4 / ((K + 1 : ℕ) : ℝ) :=
  (summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity) (sum_inv_sq_Igt_le K)).tsum_le_of_sum_le
    (sum_inv_sq_Igt_le K)

/-- Summability of `r ↦ (r : ℝ)⁻²` over nonzero integers. -/
theorem summable_inv_sq_ne_zero :
    Summable (fun r : ℤ ↦ if r = 0 then (0 : ℝ) else ((r : ℝ) ^ 2)⁻¹) := by
  have heq : (fun r : ℤ ↦ if r = 0 then (0 : ℝ) else ((r : ℝ) ^ 2)⁻¹) =
      fun r : ℤ ↦ if (0 : ℕ) < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0 := by
    ext r; rcases eq_or_ne r 0 with rfl | hr <;> simp [*, Int.natAbs_pos]
  rw [heq]; exact summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity) (sum_inv_sq_Igt_le 0)

private lemma summable_inv_one_add_abs_sq : Summable (fun r : ℤ ↦ ((1 + |(r : ℝ)|) ^ 2)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    (summable_inv_sq_ne_zero.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp only [hr, ↓reduceIte, add_zero]
    exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hr))
      (by nlinarith [sq_abs (r : ℝ), abs_nonneg (r : ℝ)])

private def rescaledBase (δ y : ℝ) : ℝ := (4 * δ)⁻¹ * bluhmGenerator (y / (4 * δ))

private def rescaledAtom (δ y : ℝ) : ℝ := ∑' m : ℤ, rescaledBase δ (y + m)

private lemma rescaledBase_contDiff {δ : ℝ} : ContDiff ℝ ∞ (rescaledBase δ) :=
  contDiff_const.mul (contDiff_bluhmGenerator.comp (contDiff_id.div_const (4 * δ)))

private lemma rescaledBase_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : 0 ≤ rescaledBase δ y :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (bluhmGenerator_nonneg _)

private lemma rescaledBase_eq_zero_of_le_abs {δ y : ℝ} (hδ : 0 < δ) (hy : δ ≤ |y|) :
    rescaledBase δ y = 0 := by
  rw [rescaledBase, bluhmGenerator_eq_zero_of_le_abs (by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * δ), le_div_iff₀ (by positivity)]; linarith),
    mul_zero]

private lemma integral_rescaledBase {δ : ℝ} (hδ : 0 < δ) : ∫ y : ℝ, rescaledBase δ y = 1 := by
  have ha : 0 < 4 * δ := by positivity
  have hmul : rescaledBase δ = fun y : ℝ ↦ (4 * δ)⁻¹ * bluhmGenerator ((4 * δ)⁻¹ * y) := by
    ext y; rw [rescaledBase, div_eq_inv_mul]
  rw [hmul, integral_const_mul, Measure.integral_comp_mul_left bluhmGenerator (4 * δ)⁻¹,
    smul_eq_mul, inv_inv, abs_of_pos ha, integral_bluhmGenerator, mul_one,
    inv_mul_cancel₀ ha.ne']

private lemma fourier_rescaledBase {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fun y : ℝ ↦ (rescaledBase δ y : ℂ)) ξ = (bluhmGeneratorFourier (4 * δ * ξ) : ℂ) := by
  have ha : 0 < 4 * δ := by positivity
  rw [Real.fourier_eq]
  have hsub : (fun y : ℝ ↦ 𝐞 (-inner ℝ y ξ) • (rescaledBase δ y : ℂ)) =
      fun y : ℝ ↦ ((4 * δ : ℝ)⁻¹ : ℂ) *
        (𝐞 (-inner ℝ ((4 * δ)⁻¹ * y) (4 * δ * ξ)) • (bluhmGenerator ((4 * δ)⁻¹ * y) : ℂ)) := by
    ext y
    have harg : inner ℝ ((4 * δ)⁻¹ * y) (4 * δ * ξ) = inner ℝ y ξ := by
      simp only [RCLike.inner_apply, conj_trivial]; field_simp [ha.ne']
    simp only [Circle.smul_def, Real.fourierChar_apply, rescaledBase, div_eq_inv_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul, harg]
    ring
  rw [hsub, integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦
      𝐞 (-inner ℝ u (4 * δ * ξ)) • (bluhmGenerator u : ℂ)) (4 * δ)⁻¹,
    Complex.real_smul, inv_inv, abs_of_pos ha, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_mul, ← Real.fourier_eq,
    ← ofReal_bluhmGeneratorFourier (4 * δ * ξ)]

private lemma rescaledAtom_add_eq_zero_of_ne_neg_round {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    {y : ℝ} {m : ℤ} (hm : m ≠ -round y) : rescaledBase δ (y + m) = 0 := by
  refine rescaledBase_eq_zero_of_le_abs hδ ?_
  have hge1 : (1 : ℝ) ≤ |((m + round y : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : m + round y ≠ 0)
  have htri := abs_sub_abs_le_abs_sub ((m + round y : ℤ) : ℝ) (-(y - (round y : ℝ)))
  rw [show ((m + round y : ℤ) : ℝ) - (-(y - (round y : ℝ))) = y + (m : ℝ) by push_cast; ring,
    abs_neg] at htri
  linarith [abs_sub_round y]

private lemma rescaledAtom_eq_sub_round {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (y : ℝ) :
    rescaledAtom δ y = rescaledBase δ (y - round y) := by
  rw [rescaledAtom, tsum_eq_single (-round y)
    fun m hm ↦ rescaledAtom_add_eq_zero_of_ne_neg_round hδ hδ1 hm]
  congr 1; push_cast; ring

private lemma rescaledAtom_hasSum {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (y : ℝ) :
    HasSum (fun m : ℤ ↦ rescaledBase δ (y + m)) (rescaledAtom δ y) := by
  rw [rescaledAtom_eq_sub_round hδ hδ1,
    show rescaledBase δ (y - round y) = rescaledBase δ (y + ((-round y : ℤ) : ℝ)) by
      congr 1; push_cast; ring]
  exact hasSum_single (-round y) fun m hm ↦ rescaledAtom_add_eq_zero_of_ne_neg_round hδ hδ1 hm

private lemma rescaledAtom_periodic {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    Function.Periodic (rescaledAtom δ) 1 := fun y ↦ by
  rw [rescaledAtom_eq_sub_round hδ hδ1, rescaledAtom_eq_sub_round hδ hδ1,
    show y + 1 = y + ((1 : ℤ) : ℝ) by norm_num, round_add_intCast]
  congr 1; push_cast; ring

private lemma rescaledAtom_contDiff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ContDiff ℝ ∞ (rescaledAtom δ) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let S : Finset ℤ := Finset.Icc ⌊-y₀ - 1⌋ ⌈-y₀ + 1⌉
  have hagree : ∀ y ∈ Metric.ball y₀ (1 / 4 : ℝ),
      rescaledAtom δ y = ∑ m ∈ S, rescaledBase δ (y + m) := fun y hy ↦
    tsum_eq_sum fun m hm ↦ rescaledBase_eq_zero_of_le_abs hδ (by
      have hnot : m < ⌊-y₀ - 1⌋ ∨ ⌈-y₀ + 1⌉ < m := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm; exact hm
      have hdy : |y - y₀| < 1 / 4 := by simpa [Real.dist_eq] using hy
      have hym : 1 < |y₀ + m| := by
        rcases hnot with hlt | hgt
        · have : (m : ℝ) ≤ (⌊-y₀ - 1⌋ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [abs_of_neg (by linarith [Int.floor_le (-y₀ - 1)])]
          linarith [Int.floor_le (-y₀ - 1)]
        · have : (⌈-y₀ + 1⌉ : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
          rw [abs_of_pos (by linarith [Int.le_ceil (-y₀ + 1)])]
          linarith [Int.le_ceil (-y₀ + 1)]
      have htri := abs_sub_abs_le_abs_sub (y₀ + m) (y₀ - y)
      rw [show (y₀ + m) - (y₀ - y) = y + m by ring, abs_sub_comm] at htri; linarith)
  exact ((ContDiff.sum fun m _ ↦ rescaledBase_contDiff.comp (contDiff_id.add
    contDiff_const)).contDiffAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds y₀ (by norm_num)) hagree)

private lemma rescaledAtom_eq_of_abs_le_half {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    {y : ℝ} (hy : |y| ≤ 1 / 2) : rescaledAtom δ y = rescaledBase δ y := by
  rcases lt_or_eq_of_le hy with hlt | heq
  · rw [rescaledAtom, tsum_eq_single (0 : ℤ)]
    · simp
    · intro m hm; refine rescaledBase_eq_zero_of_le_abs hδ ?_
      have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-y)
      rw [sub_neg_eq_add, add_comm, abs_neg] at htri; linarith
  · have hdist : Real.distToInt y = 1 / 2 := by
      rw [Real.distToInt_eq_abs_of_abs_le_half hy, heq]
    rw [rescaledAtom_eq_sub_round hδ hδ1,
      rescaledBase_eq_zero_of_le_abs hδ (by rw [← Real.distToInt_def, hdist]; linarith),
      rescaledBase_eq_zero_of_le_abs hδ (by rw [heq]; linarith)]

private lemma rescaledAtom_integral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∫ y in (0 : ℝ)..1, rescaledAtom δ y = 1 := by
  have hshift := (rescaledAtom_periodic hδ hδ1).intervalIntegral_add_eq 0 (-1 / 2)
  rw [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
  rw [hshift, show ∫ y in (-1 / 2 : ℝ)..(1 / 2), rescaledAtom δ y =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), rescaledBase δ y from
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hy
      exact rescaledAtom_eq_of_abs_le_half hδ hδ1 (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩),
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_rescaledBase hδ
  · intro y hy
    refine rescaledBase_eq_zero_of_le_abs hδ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Summability of `r ↦ bluhmGeneratorFourier (a * r)` over `ℤ` for `a > 0`. -/
theorem summable_bluhmGeneratorFourier_mul_int {a : ℝ} (ha : 0 < a) :
    Summable (fun r : ℤ ↦ bluhmGeneratorFourier (a * r)) := by
  obtain ⟨C, hCpos, hC⟩ := bluhmGeneratorFourier_decay 2
  let M : ℝ := max 1 a⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ bluhmGeneratorFourier_nonneg _) (fun r ↦ ?_)
    (summable_inv_one_add_abs_sq.mul_left (M ^ 2 * C))
  have hm1 : 1 ≤ M := le_max_left _ _
  have hm2 : 1 ≤ M * a :=
    calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
      _ ≤ M * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
  have h1 : 1 + |(r : ℝ)| ≤ M * (1 + |a * (r : ℝ)|) := by
    rw [abs_mul, abs_of_pos ha, mul_add, mul_one, ← mul_assoc]
    nlinarith [abs_nonneg (r : ℝ)]
  have hsq : (1 + |(r : ℝ)|) ^ 2 ≤ M ^ 2 * (1 + |a * (r : ℝ)|) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
  have hbd := hC (a * r)
  rw [abs_of_nonneg (bluhmGeneratorFourier_nonneg _)] at hbd
  calc bluhmGeneratorFourier (a * r)
      ≤ C / (1 + |a * (r : ℝ)|) ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ M ^ 2 * C / (1 + |(r : ℝ)|) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hCpos.le]
    _ = M ^ 2 * C * ((1 + |(r : ℝ)|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]

private lemma rescaledAtom_hasSum_fourier {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (y : ℝ) :
    HasSum (fun r : ℤ ↦ (bluhmGeneratorFourier (4 * δ * r) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * r * y)) (rescaledAtom δ y : ℂ) := by
  have hg_cs : HasCompactSupport (rescaledBase δ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ))
      fun u hu ↦ abs_le.mp (le_of_not_gt fun hgt ↦ hu (rescaledBase_eq_zero_of_le_abs hδ hgt.le))
  let gS : 𝓢(ℝ, ℂ) := (hg_cs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp rescaledBase_contDiff)
  have hpois := SchwartzMap.tsum_eq_tsum_fourier gS y
  have hlhs : (∑' m : ℤ, gS (y + m)) = (rescaledAtom δ y : ℂ) :=
    (Complex.ofRealCLM.hasSum (rescaledAtom_hasSum hδ hδ1 y)).tsum_eq
  have hrhs : ∀ r : ℤ, 𝓕 gS r * fourier r (y : UnitAddCircle) =
      (bluhmGeneratorFourier (4 * δ * r) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * r * y) :=
    fun r ↦ by
      rw [SchwartzMap.fourier_coe]
      change 𝓕 (fun u : ℝ ↦ (rescaledBase δ u : ℂ)) r * fourier r (y : UnitAddCircle) = _
      rw [fourier_rescaledBase hδ r, fourier_coe_apply, Complex.ofReal_one, div_one]
  simp_rw [hlhs, hrhs] at hpois
  have hsum : Summable (fun r : ℤ ↦ (bluhmGeneratorFourier (4 * δ * r) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * r * y)) := by
    refine Summable.of_norm ?_
    have hnorm : ∀ r : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I * r * y)‖ = 1 := fun r ↦ by
      rw [show (2 * Real.pi * Complex.I * r * y : ℂ) =
          ((2 * Real.pi * r * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp_rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (bluhmGeneratorFourier_nonneg _)]
    exact summable_bluhmGeneratorFourier_mul_int (by positivity : 0 < 4 * δ)
  rw [hpois]; exact hsum.hasSum

/-- Bluhm's prime-averaged smooth `1`-periodic kernel `g_{M,k}`: the uniform average over primes
`p ∈ (M, 2M]` of the rescaled `1`-periodized Bluhm generators `x ↦ Φ_{p,k}(p * x)` (defaulting to
the constant function `1` when `M = 0`). -/
def bluhmPrimeKernel (M k : ℕ) (x : ℝ) : ℝ :=
  if (primeInterval M).Nonempty then
    ((primeInterval M).card : ℝ)⁻¹ * ∑ p ∈ primeInterval M,
      ∑' m : ℤ, (bluhmPrimeScale p k)⁻¹ *
        bluhmGenerator (((p : ℝ) * x + m) / bluhmPrimeScale p k)
  else 1

private def bluhmPrimeAtomPeriod (p k : ℕ) (y : ℝ) : ℝ :=
  rescaledAtom (bluhmPrimeRadius p k) y

private def bluhmPrimeAtom (p k : ℕ) (x : ℝ) : ℝ :=
  bluhmPrimeAtomPeriod p k ((p : ℝ) * x)

private lemma bluhmPrimeKernel_eq_atom {M k : ℕ} (hne : (primeInterval M).Nonempty) :
    bluhmPrimeKernel M k = fun x : ℝ ↦
      ((primeInterval M).card : ℝ)⁻¹ * ∑ p ∈ primeInterval M, bluhmPrimeAtom p k x := by
  ext x
  simp only [bluhmPrimeKernel, hne, ↓reduceIte, bluhmPrimeAtom, bluhmPrimeAtomPeriod,
    rescaledAtom, rescaledBase, bluhmPrimeScale_def]

/-- Definitional formula for `Fourier.bluhmPrimeKernel` when `1 ≤ M`. -/
theorem bluhmPrimeKernel_def {M k : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    bluhmPrimeKernel M k x =
      ((primeInterval M).card : ℝ)⁻¹ *
        ∑ p ∈ primeInterval M,
          ∑' m : ℤ, (bluhmPrimeScale p k)⁻¹ *
            bluhmGenerator (((p : ℝ) * x + m) / bluhmPrimeScale p k) := by
  simp only [bluhmPrimeKernel, primeInterval_nonempty hM, ↓reduceIte]

/-- `Fourier.bluhmPrimeKernel M k` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_bluhmPrimeKernel (M k : ℕ) : ContDiff ℝ ∞ (bluhmPrimeKernel M k) := by
  by_cases hne : (primeInterval M).Nonempty
  · rw [bluhmPrimeKernel_eq_atom hne]
    refine contDiff_const.mul (ContDiff.sum fun p hp ↦ ?_)
    have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
    exact (rescaledAtom_contDiff (bluhmPrimeRadius_pos (k := k) hp2)
      (bluhmPrimeRadius_lt_half (k := k) hp2)).comp (contDiff_const.mul contDiff_id)
  · have hfun : bluhmPrimeKernel M k = fun _ : ℝ ↦ 1 := by ext x; simp [bluhmPrimeKernel, hne]
    rw [hfun]; exact contDiff_const

/-- `Fourier.bluhmPrimeKernel M k` is `C²` smooth on `ℝ`. -/
theorem contDiff_two_bluhmPrimeKernel (M k : ℕ) : ContDiff ℝ 2 (bluhmPrimeKernel M k) :=
  (contDiff_bluhmPrimeKernel M k).of_le (by simp)

/-- `Fourier.bluhmPrimeKernel M k` is continuous on `ℝ`. -/
theorem continuous_bluhmPrimeKernel (M k : ℕ) : Continuous (bluhmPrimeKernel M k) :=
  (contDiff_bluhmPrimeKernel M k).continuous

/-- `Fourier.bluhmPrimeKernel M k` is everywhere non-negative. -/
theorem bluhmPrimeKernel_nonneg (M k : ℕ) (x : ℝ) : 0 ≤ bluhmPrimeKernel M k x := by
  by_cases hne : (primeInterval M).Nonempty
  · rw [bluhmPrimeKernel_eq_atom hne]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
    rw [bluhmPrimeAtom, bluhmPrimeAtomPeriod,
      rescaledAtom_eq_sub_round (bluhmPrimeRadius_pos (k := k) hp2)
        (bluhmPrimeRadius_lt_half (k := k) hp2)]
    exact rescaledBase_nonneg (bluhmPrimeRadius_pos (k := k) hp2) _
  · simp [bluhmPrimeKernel, hne]

/-- `Fourier.bluhmPrimeKernel M k` is `1`-periodic on `ℝ`. -/
theorem bluhmPrimeKernel_periodic (M k : ℕ) : Function.Periodic (bluhmPrimeKernel M k) 1 := by
  intro x
  by_cases hne : (primeInterval M).Nonempty
  · rw [bluhmPrimeKernel_eq_atom hne]; dsimp only; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
    simp only [bluhmPrimeAtom, bluhmPrimeAtomPeriod, mul_add, mul_one]
    simpa only [mul_one] using (rescaledAtom_periodic (bluhmPrimeRadius_pos (k := k) hp2)
      (bluhmPrimeRadius_lt_half (k := k) hp2)).nat_mul p ((p : ℝ) * x)
  · simp [bluhmPrimeKernel, hne]

private lemma intervalIntegral_periodic_nat {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_per : Function.Periodic Φ 1) (m : ℕ) :
    ∫ u in (0 : ℝ)..(m : ℝ), Φ u = (m : ℝ) * ∫ u in (0 : ℝ)..1, Φ u := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← intervalIntegral.integral_add_adjacent_intervals
      (hΦ_cont.intervalIntegrable 0 n) (hΦ_cont.intervalIntegrable n (n + 1)), ih,
      hΦ_per.intervalIntegral_add_eq (n : ℝ) 0, zero_add]; ring

/-- The integral of `Fourier.bluhmPrimeKernel M k` over `[0, 1]` equals `1`. -/
@[simp]
theorem integral_bluhmPrimeKernel (M k : ℕ) :
    ∫ x in (0 : ℝ)..1, bluhmPrimeKernel M k x = 1 := by
  by_cases hne : (primeInterval M).Nonempty
  · rw [bluhmPrimeKernel_eq_atom hne, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum]
    · have hatom : ∀ p ∈ primeInterval M, ∫ x in (0 : ℝ)..1, bluhmPrimeAtom p k x = 1 := by
        intro p hp
        have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have hper := rescaledAtom_periodic (bluhmPrimeRadius_pos (k := k) hp2)
          (bluhmPrimeRadius_lt_half (k := k) hp2)
        have hcont := (rescaledAtom_contDiff (bluhmPrimeRadius_pos (k := k) hp2)
          (bluhmPrimeRadius_lt_half (k := k) hp2)).continuous
        change ∫ x in (0 : ℝ)..1, rescaledAtom (bluhmPrimeRadius p k) ((p : ℝ) * x) = 1
        rw [intervalIntegral.integral_comp_mul_left (f := rescaledAtom (bluhmPrimeRadius p k))
          hp_pos.ne', mul_zero, mul_one, intervalIntegral_periodic_nat hcont hper p,
          rescaledAtom_integral (bluhmPrimeRadius_pos (k := k) hp2)
            (bluhmPrimeRadius_lt_half (k := k) hp2),
          mul_one, smul_eq_mul, inv_mul_cancel₀ hp_pos.ne']
      rw [Finset.sum_congr rfl hatom, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')
    · intro p hp
      have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
      exact ((rescaledAtom_contDiff (bluhmPrimeRadius_pos (k := k) hp2)
        (bluhmPrimeRadius_lt_half (k := k) hp2)).continuous.comp
          (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  · have hfun : bluhmPrimeKernel M k = fun _ : ℝ ↦ 1 := by ext x; simp [bluhmPrimeKernel, hne]
    rw [hfun]; simp

/-- Open support localization for `bluhmPrimeKernel M k` (`1 ≤ M`): contained in
`⋃ p ∈ primeInterval M, {x : ℝ | Real.distToInt (p * x) < p ^ (-(1 + k))}`. -/
theorem support_bluhmPrimeKernel_subset {M k : ℕ} (hM : 1 ≤ M) :
    Function.support (bluhmPrimeKernel M k) ⊆
      ⋃ p ∈ primeInterval M,
        {x : ℝ | Real.distToInt ((p : ℝ) * x) < (p : ℝ) ^ (-((1 + k : ℤ)))} := by
  intro x hx; by_contra hnot; apply hx
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
  rw [bluhmPrimeKernel_eq_atom (primeInterval_nonempty hM)]
  have hsum : ∑ p ∈ primeInterval M, bluhmPrimeAtom p k x = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
    rw [bluhmPrimeAtom, bluhmPrimeAtomPeriod,
      rescaledAtom_eq_sub_round (bluhmPrimeRadius_pos (k := k) hp2)
        (bluhmPrimeRadius_lt_half (k := k) hp2)]
    refine rescaledBase_eq_zero_of_le_abs (bluhmPrimeRadius_pos (k := k) hp2) ?_
    rw [← Real.distToInt_def]; exact (bluhmPrimeRadius_le_zpow (k := k) hp2).trans (hnot p hp)
  simp [hsum]

/-- Topological support localization for `bluhmPrimeKernel M k` (`1 ≤ M`): contained in
`⋃ p ∈ primeInterval M, {x : ℝ | Real.distToInt (p * x) ≤ p ^ (-(1 + k))}`. -/
theorem tsupport_bluhmPrimeKernel_subset {M k : ℕ} (hM : 1 ≤ M) :
    tsupport (bluhmPrimeKernel M k) ⊆
      ⋃ p ∈ primeInterval M,
        {x : ℝ | Real.distToInt ((p : ℝ) * x) ≤ (p : ℝ) ^ (-((1 + k : ℤ)))} := by
  have hclosed : IsClosed (⋃ p ∈ primeInterval M,
      {x : ℝ | Real.distToInt ((p : ℝ) * x) ≤ (p : ℝ) ^ (-((1 + k : ℤ)))}) :=
    (primeInterval M).finite_toSet.isClosed_biUnion fun _ _ ↦
      isClosed_Iic.preimage (Real.continuous_distToInt.comp (continuous_const.mul continuous_id))
  refine closure_minimal ((support_bluhmPrimeKernel_subset hM).trans fun x hx ↦ ?_) hclosed
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨p, hp, hlt⟩ := hx; exact ⟨p, hp, hlt.le⟩

/-- Direct Poisson `HasSum` Fourier series representation of `Fourier.bluhmPrimeKernel M k`
over `{p // p ∈ primeInterval M} × ℤ` for `1 ≤ M`. -/
theorem hasSum_bluhmPrimeKernel_fourier {M k : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    HasSum
      (fun p_r : {p // p ∈ primeInterval M} × ℤ ↦
        ((primeInterval M).card : ℂ)⁻¹ *
          (bluhmGeneratorFourier (bluhmPrimeScale p_r.1.1 k * p_r.2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (p_r.1.1 : ℝ) * (p_r.2 : ℝ) * x))
      (bluhmPrimeKernel M k x : ℂ) := by
  let F : {p // p ∈ primeInterval M} → ℤ → ℂ := fun p r ↦
    ((primeInterval M).card : ℂ)⁻¹ *
      (bluhmGeneratorFourier (bluhmPrimeScale p.1 k * r) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ) * (r : ℝ) * x)
  have hpiece : ∀ i : {p // p ∈ primeInterval M},
      HasSum (fun q : {p // p ∈ primeInterval M} × ℤ ↦ if q.1 = i then F i q.2 else 0)
        (((primeInterval M).card : ℂ)⁻¹ * (bluhmPrimeAtom i.1 k x : ℂ)) := fun i ↦ by
    have hi2 : 2 ≤ i.1 := (mem_primeInterval.mp i.2).2.2.two_le
    have hmul := (rescaledAtom_hasSum_fourier (bluhmPrimeRadius_pos (k := k) hi2)
      (bluhmPrimeRadius_lt_half (k := k) hi2) ((i.1 : ℝ) * x)).mul_left
      (((primeInterval M).card : ℂ)⁻¹)
    refine (Function.Injective.hasSum_iff
      (g := fun r : ℤ ↦ (i, r)) (fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun q hnot ↦ by
        simp [show q.1 ≠ i from fun heq ↦ hnot ⟨q.2, by ext <;> simp [heq]⟩])).mp ?_
    convert hmul using 1
    · ext r
      simp only [Function.comp_def, ↓reduceIte, F, bluhmPrimeScale_def]
      rw [mul_assoc]
      congr 2
      exact congrArg Complex.exp (by push_cast; ring)
    · rfl
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hpiece i
  have hfun : (fun q : {p // p ∈ primeInterval M} × ℤ ↦
      ∑ i : {p // p ∈ primeInterval M}, if q.1 = i then F i q.2 else 0) = fun q ↦ F q.1 q.2 := by
    ext q; simp
  have hval : (∑ i : {p // p ∈ primeInterval M},
      ((primeInterval M).card : ℂ)⁻¹ * (bluhmPrimeAtom i.1 k x : ℂ)) =
      (bluhmPrimeKernel M k x : ℂ) := by
    rw [bluhmPrimeKernel_eq_atom (primeInterval_nonempty hM)]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      ← Finset.mul_sum]
    congr 1; exact Finset.sum_coe_sort (primeInterval M) (fun p ↦ (bluhmPrimeAtom p k x : ℂ))
  rw [hfun, hval] at hsum; exact hsum

end BluhmPrimeKernel

/-! ### 4. Positive and Sharpness Localization Witnesses -/

section Witnesses

/-- `Fourier.bluhmPrimeKernel M k` is strictly positive at `0` for all `M, k : ℕ`. -/
theorem bluhmPrimeKernel_zero_pos (M k : ℕ) : 0 < bluhmPrimeKernel M k 0 := by
  by_cases hne : (primeInterval M).Nonempty
  · rw [bluhmPrimeKernel_eq_atom hne]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))) ?_
    refine Finset.sum_pos (fun p hp ↦ ?_) hne
    have hp2 : 2 ≤ p := (mem_primeInterval.mp hp).2.2.two_le
    rw [bluhmPrimeAtom, bluhmPrimeAtomPeriod, mul_zero,
      rescaledAtom_eq_of_abs_le_half (bluhmPrimeRadius_pos (k := k) hp2)
        (bluhmPrimeRadius_lt_half (k := k) hp2) (by norm_num),
      rescaledBase, zero_div]
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) (bluhmPrimeRadius_pos (k := k) hp2)))
      bluhmGenerator_zero_pos
  · simp [bluhmPrimeKernel, hne]

/-- **Positive witness**: for `M = 2, k = 1`, `primeInterval 2 = {3}` so
`bluhmPrimeKernel 2 1 (1 / 3) > 0`. -/
theorem bluhmPrimeKernel_two_one_third_pos : 0 < bluhmPrimeKernel 2 1 (1 / 3) := by
  have hpi : primeInterval 2 = {3} := by decide
  have hne : (primeInterval 2).Nonempty := ⟨3, by simp [hpi]⟩
  rw [bluhmPrimeKernel_eq_atom hne]
  simp only [hpi, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton]
  have hp2 : (2 : ℕ) ≤ 3 := by norm_num
  have hper := rescaledAtom_periodic (bluhmPrimeRadius_pos (p := 3) (k := 1) hp2)
    (bluhmPrimeRadius_lt_half (p := 3) (k := 1) hp2)
  dsimp only [bluhmPrimeAtom, bluhmPrimeAtomPeriod]
  rw [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 0 + 1 by norm_num,
    hper 0, rescaledAtom_eq_of_abs_le_half (bluhmPrimeRadius_pos (k := 1) hp2)
      (bluhmPrimeRadius_lt_half (k := 1) hp2) (by norm_num),
    rescaledBase, zero_div]
  exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) (bluhmPrimeRadius_pos (p := 3) (k := 1) hp2)))
    bluhmGenerator_zero_pos

/-- **Sharpness / prime-avoidance witness**: for `M = 2, k = 1`, `primeInterval 2 = {3}` and
`distToInt (3 * (1 / 2)) = 1 / 2 > 1 / 9`, so `bluhmPrimeKernel 2 1 (1 / 2) = 0`. -/
theorem bluhmPrimeKernel_two_one_half_eq_zero : bluhmPrimeKernel 2 1 (1 / 2) = 0 := by
  have hpi : primeInterval 2 = {3} := by decide
  by_contra hne0
  have hmem := support_bluhmPrimeKernel_subset (M := 2) (k := 1) (by norm_num) hne0
  simp only [hpi, Finset.mem_singleton, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨_, rfl, hlt⟩
  have hdist : Real.distToInt ((3 / 2 : ℝ)) = 1 / 2 := by
    have hper : (3 / 2 : ℝ) = 1 / 2 + ((1 : ℤ) : ℝ) := by norm_num
    rw [hper, Real.distToInt_add_intCast]
    exact (Real.distToInt_eq_abs_of_abs_le_half (x := (1 / 2 : ℝ)) (by norm_num)).trans
      (by norm_num)
  norm_num at hlt
  rw [hdist] at hlt
  norm_num at hlt

/-- **Sharpness / prime-avoidance witness**: for `M = 1, k = 1`, `primeInterval 1 = {2}` and
`distToInt (2 * (1 / 5)) = 2 / 5 > 1 / 4`, so `bluhmPrimeKernel 1 1 (1 / 5) = 0`. -/
theorem bluhmPrimeKernel_one_one_fifth_eq_zero : bluhmPrimeKernel 1 1 (1 / 5) = 0 := by
  have hpi : primeInterval 1 = {2} := by decide
  by_contra hne0
  have hmem := support_bluhmPrimeKernel_subset (M := 1) (k := 1) le_rfl hne0
  simp only [hpi, Finset.mem_singleton, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨_, rfl, hlt⟩
  have hdist : Real.distToInt ((2 / 5 : ℝ)) = 2 / 5 :=
    (Real.distToInt_eq_abs_of_abs_le_half (x := (2 / 5 : ℝ)) (by norm_num)).trans
      (by norm_num)
  norm_num at hlt
  rw [hdist] at hlt
  norm_num at hlt

end Witnesses

end Fourier

