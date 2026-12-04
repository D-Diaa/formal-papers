module

public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelNormalOrder
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

/-!
# Auxiliary Moment and Remainder Bounds for Carmichael's Lambda Function

This module supplies mean, variance, and $L^1$-remainder bounds for prime-power valuations in
shifted primes $p - 1$, in $n$, and in Carmichael's function $\lambda(n)$, for general prime
cutoffs $y$. These bounds are used to establish the unconditional Erdős–Pomerance–Schmutz (1991)
two-term normal asymptotic for $\log(n / \lambda(n))$.

Write $L_2 = \log\log N$ and $L_3 = \log\log\log N$.

## Main Results

- `PaperLib.ArithmeticFunction.exists_abs_sum_primesLE_carmichael_weight_sub_le`: general-cutoff
  mean approximation for $\sum_{p \le N} p^{-1} \sum_{q \le y} \nu_q(p - 1) \log q$ with error
  $O((\log y)^2 + y L_2 / \log N)$ (and its $y_2 = L_2 L_3$ specialization
  `exists_abs_mean_S_sub_le`).
- `PaperLib.ArithmeticFunction.sum_primesLE_carmichael_weight_var_le`: Turán–Kubilius variance
  weight bound $\sum_{p \le N} (\sum_{q \le y} \nu_q(p - 1) \log q)^2 / p \le
  122080 L_2 (\log y)^2$ for any cutoff $y > e$ (aliased as
  `sum_primesLE_carmichael_weight_var_y2_le`).
- `PaperLib.ArithmeticFunction.sum_Icc_large_primes_totient_div_carmichael_le`: $L^1$ bound
  $384000 N L_2^2 / y$ on the large-prime remainder
  $\sum_{n = 1}^N \sum_{y < q \le N} (\nu_q(\varphi(n)) - \nu_q(\lambda(n))) \log q$ above any
  cutoff $y > 2$ (aliased as `sum_Icc_large_primes_totient_div_carmichael_y2_le`).
- `PaperLib.ArithmeticFunction.sum_Icc_factorization_sub_one_weighted_le`: uniform $8 N$ bound
  on $\sum_{n = 1}^N \sum_{q \le M} (\nu_q(n) - 1)_+ \log q$.
- `PaperLib.ArithmeticFunction.sum_Icc_higher_pow_carmichael_le_of_four_le_log_log`: $L^1$ bound
  $(L_3 + 4400)\sqrt{L_2}\, N$ on the higher-prime-power excess
  $\sum_{n = 1}^N \sum_{q \le M} (\nu_q(\lambda(n)) - 1)_+ \log q$ for $L_2 \ge 4$ (also
  available with explicit $N > e^e$ as `sum_Icc_higher_pow_carmichael_le`).

## References

- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
-/

public section

open Finset

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

section PrivateHelpers

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_nonneg 1]
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
  rwa [Real.log_exp] at this

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hp : (2 : ℝ) * Real.log (Real.sqrt x) = Real.log (Real.sqrt x ^ (2 : ℕ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [hp, Real.sq_sqrt hx.le]
  linarith

private lemma factorization_le_log_two_succ {m N q : ℕ} (hm : m ≠ 0) (hmN : m ≤ N)
    (hq : q.Prime) : m.factorization q ≤ Nat.log 2 N + 1 := by
  have h1 : 2 ^ (m.factorization q) ≤ q ^ (m.factorization q) :=
    Nat.pow_le_pow_left hq.two_le _
  have h2 : q ^ (m.factorization q) ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m q)
  have h3 : 2 ^ (m.factorization q) ≤ N := (h1.trans h2).trans hmN
  by_cases hN0 : N = 0
  · subst hN0; omega
  · exact (Nat.le_log_of_pow_le one_lt_two h3).trans (Nat.le_succ _)

private lemma factorization_eq_sum_Icc_dvd {m q K : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hK : m.factorization q ≤ K) :
    (m.factorization q : ℝ) = ∑ α ∈ Icc 1 K, if q ^ α ∣ m then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Icc 1 K).filter (fun α ↦ q ^ α ∣ m) = Icc 1 (m.factorization q) := by
    ext α; simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hm]
    omega
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

private lemma factorization_sub_one_eq_sum_Icc_dvd {m q K : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hK : m.factorization q ≤ K) :
    ((m.factorization q - 1 : ℕ) : ℝ) = ∑ α ∈ Icc 2 K, if q ^ α ∣ m then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Icc 2 K).filter (fun α ↦ q ^ α ∣ m) = Icc 2 (m.factorization q) := by
    ext α; simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hm]
    omega
  rw [hfilt, Nat.card_Icc]
  congr 1

private lemma primesLE_filter_dvd_sub_one_eq (d N : ℕ) :
    (Nat.primesLE N).filter (fun p ↦ d ∣ p - 1) = Nat.primesCongrOne d (N : ℝ) := by
  ext p
  simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff]
  constructor
  · rintro ⟨⟨hpN, hpr⟩, hd⟩
    exact ⟨hpr, by exact_mod_cast hpN,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hd⟩).modEq⟩
  · rintro ⟨hpr, hpN, hmod⟩
    exact ⟨⟨by exact_mod_cast hpN, hpr⟩,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2⟩

private lemma primeFactors_eq_primesLE_filter_dvd {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.primeFactors = (Nat.primesLE N).filter (· ∣ n) := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨hpr, hdvd, _⟩
    exact ⟨⟨(Nat.le_of_dvd hn1 hdvd).trans hnN, hpr⟩, hdvd⟩
  · rintro ⟨⟨_, hpr⟩, hdvd⟩
    exact ⟨hpr, hdvd, by omega⟩

private lemma sum_Icc_one_div_pow_le {q : ℕ} (hq : q.Prime) (a K : ℕ) :
    ∑ α ∈ Icc a K, (1 / (q : ℝ)) ^ α ≤ 2 / (q : ℝ) ^ a := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hqp : (0 : ℝ) < (q : ℝ) := by linarith
  by_cases haK : a ≤ K
  · rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    simp_rw [pow_add, ← mul_sum]
    have hr : (1 / (q : ℝ)) ≠ 1 := by
      rw [one_div, inv_ne_one]; linarith
    rw [geom_sum_eq hr]
    have h1 : ((1 / (q : ℝ)) ^ (Order.succ K - a) - 1) / (1 / (q : ℝ) - 1) ≤ 2 := by
      have hden : (1 : ℝ) - 1 / (q : ℝ) ≥ 1 / 2 := by
        have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two hq2
        linarith
      have hnum : 1 - (1 / (q : ℝ)) ^ (Order.succ K - a) ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ (Order.succ K - a) := by positivity
        linarith
      have heq : ((1 / (q : ℝ)) ^ (Order.succ K - a) - 1) / (1 / (q : ℝ) - 1) =
          (1 - (1 / (q : ℝ)) ^ (Order.succ K - a)) / (1 - 1 / (q : ℝ)) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq, div_le_iff₀ (by linarith)]
      linarith
    calc (1 / (q : ℝ)) ^ a *
          (((1 / (q : ℝ)) ^ (Order.succ K - a) - 1) / (1 / (q : ℝ) - 1))
        ≤ (1 / (q : ℝ)) ^ a * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 / (q : ℝ) ^ a := by rw [one_div_pow]; ring
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity

private lemma half_prime_pow_le_totient {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α) :
    ((q ^ α : ℕ) : ℝ) / 2 ≤ ((q ^ α).totient : ℝ) := by
  rw [Nat.totient_prime_pow hq hα]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hpow : (q ^ α : ℕ) = q ^ (α - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hα]
  rw [hpow]
  push_cast [hq.one_le]
  have hnn : (0 : ℝ) ≤ (q : ℝ) ^ (α - 1) := by positivity
  nlinarith

private lemma sum_Icc_mul_inv_totient_prime_pow_le {q : ℕ} (hq : q.Prime) (K : ℕ) :
    ∑ β ∈ Icc 1 K, (β : ℝ) / (((q ^ β).totient : ℕ) : ℝ) ≤ 16 / (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hqp : (0 : ℝ) < (q : ℝ) := by linarith
  have hlin : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => norm_num
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        rw [pow_succ]; push_cast at ih ⊢; nlinarith
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  have hpt : ∀ j ∈ range (Order.succ K - 1),
      ((1 + j : ℕ) : ℝ) / (((q ^ (1 + j)).totient : ℕ) : ℝ) ≤
        (4 / (q : ℝ)) * (3 / 4 : ℝ) ^ j := fun j _ ↦ by
    have hpow_pos : (0 : ℝ) < ((q ^ (1 + j) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos hq.pos (1 + j))
    have hqpow : (q : ℝ) * (2 : ℝ) ^ j ≤ ((q ^ (1 + j) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, add_comm, pow_succ, mul_comm _ (q : ℝ)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hq2 j) hqp.le
    calc _ ≤ 2 * ((j + 1 : ℕ) : ℝ) / ((q ^ (1 + j) : ℕ) : ℝ) :=
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hpow_pos)
            (half_prime_pow_le_totient hq (by omega))).trans_eq
            (by rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), add_comm 1 j])
      _ ≤ (2 * (2 * (3 / 2 : ℝ) ^ j)) / ((q : ℝ) * (2 : ℝ) ^ j) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hlin j) zero_le_two) (by positivity) hqpow
      _ = (4 / (q : ℝ)) * (3 / 4 : ℝ) ^ j := by
          rw [show (2 * (2 * (3 / 2 : ℝ) ^ j)) / ((q : ℝ) * (2 : ℝ) ^ j) =
            (4 / (q : ℝ)) * ((3 / 2 : ℝ) ^ j / (2 : ℝ) ^ j) by ring, ← div_pow]; norm_num
  have hgeom : ∑ j ∈ range (Order.succ K - 1), (3 / 4 : ℝ) ^ j ≤ 4 := by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (Order.succ K - 1) := by positivity
    rw [show ((3 / 4 : ℝ) ^ (Order.succ K - 1) - 1) / (3 / 4 - 1) =
      4 - 4 * (3 / 4 : ℝ) ^ (Order.succ K - 1) by ring]; linarith
  calc _ ≤ (4 / (q : ℝ)) * 4 := ((sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = 16 / (q : ℝ) := by ring

private lemma sum_inv_primesCongrOne_prime_pow_le {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α)
    {x : ℝ} (hx : Real.exp (Real.exp 1) < x) :
    ∑ p ∈ Nat.primesCongrOne (q ^ α) x, (1 / (p : ℝ)) ≤
      218 * Real.log (Real.log x) / ((q ^ α : ℕ) : ℝ) := by
  have h1 : 1 ≤ q ^ α := Nat.one_le_pow α q hq.pos
  have hbt := Nat.sum_inv_primesCongrOne_le h1 hx
  have hpow_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos α)
  have hllx : 0 ≤ Real.log (Real.log x) := by
    have : 1 < Real.log (Real.log x) := by
      have h1' : Real.exp 1 < Real.log x := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1'
    linarith
  have htot := half_prime_pow_le_totient hq hα
  calc ∑ p ∈ Nat.primesCongrOne (q ^ α) x, (1 / (p : ℝ))
      ≤ 109 * Real.log (Real.log x) / ((q ^ α).totient : ℝ) := hbt.trans_eq (by ring)
    _ ≤ 109 * Real.log (Real.log x) / (((q ^ α : ℕ) : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hpow_pos) htot
    _ = 218 * Real.log (Real.log x) / ((q ^ α : ℕ) : ℝ) := by ring

private lemma sum_primesCongrOne_card_dvd_le {N q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤
      218 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hNee
  calc ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (((Icc 1 N).filter (p ∣ ·)).card : ℝ)
      ≤ ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (N : ℝ) * (1 / (p : ℝ)) := by
        refine sum_le_sum fun p hp ↦ ?_
        have hpr := (Nat.mem_primesCongrOne_iff.mp hp).1
        have hle : (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
          simpa [Nat.floor_natCast] using Nat.card_filter_dvd_Icc_le hpr.pos hNR_pos.le
        exact hle.trans_eq (by ring)
    _ = (N : ℝ) * ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (1 / (p : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (218 * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_primesCongrOne_prime_pow_le hq hα hNee) hNR_pos.le
    _ = 218 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by ring

private lemma sum_primesLE_inv_mul_sqrt_le (M : ℕ) :
    ∑ q ∈ Nat.primesLE M, (1 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ 2 := by
  have hsub : Nat.primesLE M ⊆ Icc 2 (max M 2) := fun q hq ↦ by
    rcases Nat.mem_primesLE.mp hq with ⟨hqM, hpr⟩
    exact mem_Icc.mpr ⟨hpr.two_le, le_trans hqM (le_max_left _ _)⟩
  have hpt : ∀ n ∈ Icc 2 (max M 2),
      (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hs1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hdiff : 2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) =
        2 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n : ℝ) - 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      field_simp [hs1.ne', hs2.ne',
        (by linarith : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≠ 0)]
      nlinarith [hsq]
    rw [hdiff]
    have hle_den : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hs_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hmul : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ)
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right hs_le hs2.le
          _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      nlinarith [hs_le, hmul, hs2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htel : ∑ n ∈ Icc 2 (max M 2),
      (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ)) ≤ 2 := by
    let g : ℕ → ℝ := fun k ↦ 2 / Real.sqrt (k : ℝ)
    have hrew : ∑ n ∈ Icc 2 (max M 2),
        (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ)) =
        ∑ k ∈ range (max M 2 - 1), (g (k + 1) - g (k + 2)) := by
      rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      have h1 : ((2 + k : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have h2 : ((2 + k : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, h2]
    rw [hrew, sum_range_sub' (fun k ↦ g (k + 1))]
    dsimp only [g]
    have hnn : 0 ≤ 2 / Real.sqrt ((max M 2 - 1 + 1 : ℕ) : ℝ) := by positivity
    have h0 : 2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) = 2 := by norm_num
    linarith
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((sum_le_sum hpt).trans htel)

private lemma sum_Icc_sub_one_factorization_sub_one_le {N q : ℕ} (hqp : q.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ) ≤
      436 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / (q : ℝ) ^ 2 := by
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hy_gt1 : 1 < y := by
    have h1 : Real.exp 1 < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hNee
  let K : ℕ := Nat.log 2 N + 1
  have hrew : (∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) =
      ∑ α ∈ Icc 2 K, ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ),
        (((Icc 1 N).filter (p ∣ ·)).card : ℝ) := by
    have hn_rw : ∀ n ∈ Icc 1 N, (∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) =
        ∑ p ∈ Nat.primesLE N, ∑ α ∈ Icc 2 K,
          if q ^ α ∣ p - 1 ∧ p ∣ n then (1 : ℝ) else 0 := fun n hn ↦ by
      rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
      rw [primeFactors_eq_primesLE_filter_dvd hn1 hnN, sum_filter]
      refine sum_congr rfl fun p hp ↦ ?_
      by_cases hpd : p ∣ n
      · rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpr⟩
        have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpr.one_lt
        simp only [hpd, ↓reduceIte, and_true]
        exact factorization_sub_one_eq_sum_Icc_dvd hp1 hqp
          (factorization_le_log_two_succ hp1 ((Nat.sub_le p 1).trans hpN) hqp)
      · simp [hpd]
    rw [sum_congr rfl hn_rw, sum_comm]; simp_rw [sum_comm (s := Icc 1 N)]
    rw [sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
    have hp_card : ∀ p ∈ Nat.primesLE N,
        (∑ n ∈ Icc 1 N, if q ^ α ∣ p - 1 ∧ p ∣ n then (1 : ℝ) else 0) =
        if q ^ α ∣ p - 1 then (((Icc 1 N).filter (p ∣ ·)).card : ℝ) else 0 := fun p _ ↦ by
      by_cases hqa : q ^ α ∣ p - 1
      · simp only [hqa, true_and, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      · simp [hqa]
    rw [sum_congr rfl hp_card, ← sum_filter, primesLE_filter_dvd_sub_one_eq]
  rw [hrew]
  calc _ ≤ (218 * (N : ℝ) * y) * (2 / (q : ℝ) ^ 2) :=
        ((sum_le_sum fun α hα ↦ (sum_primesCongrOne_card_dvd_le hqp
            (by have := (mem_Icc.mp hα).1; omega) hNee).trans_eq
            (by rw [Nat.cast_pow, one_div_pow]; ring)).trans_eq (mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hqp 2 K) (by positivity))
    _ = 436 * (N : ℝ) * y / (q : ℝ) ^ 2 := by ring

private lemma sum_Icc_card_primeFactors_congrOne_sub_one_le {N q : ℕ} (hqp : q.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, (((n.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) ≤
      47524 * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 / (q : ℝ) ^ 2 := by
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hNee
  let Pq := Nat.primesCongrOne q (N : ℝ)
  have hn_pair : ∀ n ∈ Icc 1 N,
      (((n.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) ≤
        ∑ p₁ ∈ Pq, ∑ p₂ ∈ Pq.filter (p₁ < ·), if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := fun n hn ↦ by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩; set sn := n.primeFactors.filter (fun p ↦ q ∣ p - 1)
    have hsn_sub : sn ⊆ Pq := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpf, hd⟩; have hpr := Nat.prime_of_mem_primeFactors hpf
      exact Nat.mem_primesCongrOne_iff.mpr
        ⟨hpr, by exact_mod_cast (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hpf)).trans hnN,
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hd⟩).modEq⟩
    refine (Nat.card_sub_one_le_sum_ordered_pairs sn).trans ((sum_le_sum fun p₁ hp₁ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsn_sub
        fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
    have hp₁_pf := (mem_filter.mp hp₁).1
    refine (sum_le_sum (f := fun _ ↦ (1 : ℝ))
      (g := fun p₂ ↦ if p₁ * p₂ ∣ n then (1 : ℝ) else 0) fun p₂ hp₂ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsn_sub)
        fun _ _ _ ↦ by split_ifs <;> positivity)
    rcases mem_filter.mp hp₂ with ⟨hp₂s, hlt⟩; have hp₂_pf := (mem_filter.mp hp₂s).1
    simp [((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁_pf)
      (Nat.prime_of_mem_primeFactors hp₂_pf)).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp₁_pf) (Nat.dvd_of_mem_primeFactors hp₂_pf)]
  have hbt_q : ∑ p ∈ Pq, (1 / (p : ℝ)) ≤ 218 * y / (q : ℝ) := by
    simpa [Pq] using sum_inv_primesCongrOne_prime_pow_le hqp le_rfl hNee
  calc _ ≤ ∑ p₁ ∈ Pq, ∑ p₂ ∈ Pq.filter (p₁ < ·),
          ∑ n ∈ Icc 1 N, (if p₁ * p₂ ∣ n then (1 : ℝ) else 0) :=
        (sum_le_sum hn_pair).trans_eq (by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm)
    _ ≤ (N : ℝ) * (∑ p ∈ Pq, 1 / (p : ℝ)) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_le_sum fun p₁ hp₁ ↦ ?_; rw [mul_sum]
        refine (sum_le_sum fun p₂ hp₂ ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hd1 := Nat.mul_pos (Nat.mem_primesCongrOne_iff.mp hp₁).1.pos
          (Nat.mem_primesCongrOne_iff.mp (mem_filter.mp hp₂).1).1.pos
        have hle : (((Icc 1 N).filter (p₁ * p₂ ∣ ·)).card : ℝ) ≤
            (N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ) := by
          simpa [Nat.floor_natCast] using Nat.card_filter_dvd_Icc_le hd1 hNR_pos.le
        exact hle.trans_eq (by push_cast; ring)
    _ ≤ (N : ℝ) * (218 * y / (q : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hbt_q 2) hNR_pos.le
    _ = 47524 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 := by ring

private lemma exp_exp_one_lt_of_four_le_log_log {N : ℕ}
    (hL2_4 : 4 ≤ Real.log (Real.log (N : ℝ))) : Real.exp (Real.exp 1) < (N : ℝ) := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, Real.log_zero, Real.log_zero] at hL2_4
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    rcases hlogN_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero] at hL2_4; linarith
    · exact hpos
  have hlogN_gt : Real.exp 1 < Real.log (N : ℝ) := by
    calc Real.exp 1 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
      _ ≤ Real.exp (Real.log (Real.log (N : ℝ))) := Real.exp_le_exp.mpr hL2_4
      _ = Real.log (N : ℝ) := Real.exp_log hlogN_pos
  calc Real.exp (Real.exp 1) < Real.exp (Real.log (N : ℝ)) := Real.exp_lt_exp.mpr hlogN_gt
    _ = (N : ℝ) := Real.exp_log hN_pos

end PrivateHelpers

/-! ### Exported Moment and Remainder Bounds -/

/-- Mean approximation for the truncated shifted-prime valuation sum
$\sum_{p \le N} p^{-1} \sum_{q \le y} \nu_q(p - 1) \log q$: for any integer $N > e^e$ and real
cutoff $y > e$, the deviation from
$(\log\log N) \sum_{q \le y} \frac{q \log q}{(q - 1)^2}$ is bounded by
$C ((\log y)^2 + y (\log\log N) / \log N)$ for an absolute constant $C > 0$. -/
theorem exists_abs_sum_primesLE_carmichael_weight_sub_le :
    ∃ C > 0, ∀ (N : ℕ) (y : ℝ), Real.exp (Real.exp 1) < (N : ℝ) → Real.exp 1 < y →
      |(∑ p ∈ Nat.primesLE N,
          (∑ q ∈ Nat.primesLE ⌊y⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
        Real.log (Real.log (N : ℝ)) * (∑ q ∈ Nat.primesLE ⌊y⌋₊,
          (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)| ≤
        C * ((Real.log y) ^ 2 + y * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
  obtain ⟨C₁, hC₁, hSW⟩ := Nat.exists_abs_sum_primesLE_factorization_sub_one_div_sub_le 1 one_pos
  refine ⟨3 * C₁, by positivity, fun N y hNee hy ↦ ?_⟩
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  have hlogN_e : Real.exp 1 < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos 1) hlogN_e
  have hL2_gt1 : 1 < L₂ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlogN_e
  have hL2_pos : 0 < L₂ := by linarith
  have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy
  let Q := Nat.primesLE ⌊y⌋₊
  have hrew : (∑ p ∈ Nat.primesLE N,
        (∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
      L₂ * (∑ q ∈ Q, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) =
      ∑ q ∈ Q, Real.log (q : ℝ) *
        ((∑ p ∈ Nat.primesLE N, ((p - 1).factorization q : ℝ) / (p : ℝ)) -
          ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * L₂) := by
    simp_rw [sum_div]; rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [mul_sub, mul_sum]; congr 1
    · exact sum_congr rfl fun _ _ ↦ by ring
    · ring
  rw [hrew]
  have hpt : ∀ q ∈ Q, |Real.log (q : ℝ) *
      ((∑ p ∈ Nat.primesLE N, ((p - 1).factorization q : ℝ) / (p : ℝ)) -
        ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * L₂)| ≤
      C₁ * ((Real.log (q : ℝ)) ^ 2 / (q : ℝ)) +
        (C₁ * L₂ / Real.log (N : ℝ)) * Real.log (q : ℝ) := fun q hq ↦ by
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]
    have hsw := hSW q (Nat.mem_primesLE.mp hq).2 (N : ℝ) hNee.le
    rw [Nat.floor_natCast, Real.rpow_one] at hsw
    exact (mul_le_mul_of_nonneg_left hsw (Real.log_natCast_nonneg q)).trans_eq (by ring)
  have hs1 : ∑ q ∈ Q, (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ≤ 3 * (Real.log y) ^ 2 :=
    sum_primesLE_log_sq_div_le_three_mul_sq hy
  have hs2 : (C₁ * L₂ / Real.log (N : ℝ)) * ∑ q ∈ Q, Real.log (q : ℝ) ≤
      2 * C₁ * (y * L₂ / Real.log (N : ℝ)) := by
    calc (C₁ * L₂ / Real.log (N : ℝ)) * ∑ q ∈ Q, Real.log (q : ℝ)
        ≤ (C₁ * L₂ / Real.log (N : ℝ)) * (2 * y) :=
          mul_le_mul_of_nonneg_left (Nat.sum_primesLE_log_le_two_mul hy_pos.le) (by positivity)
      _ = 2 * C₁ * (y * L₂ / Real.log (N : ℝ)) := by ring
  have hterm_nn : 0 ≤ y * L₂ / Real.log (N : ℝ) := by positivity
  calc |∑ q ∈ Q, Real.log (q : ℝ) *
        ((∑ p ∈ Nat.primesLE N, ((p - 1).factorization q : ℝ) / (p : ℝ)) -
          ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * L₂)|
      ≤ ∑ q ∈ Q, (C₁ * ((Real.log (q : ℝ)) ^ 2 / (q : ℝ)) +
          (C₁ * L₂ / Real.log (N : ℝ)) * Real.log (q : ℝ)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)
    _ = C₁ * (∑ q ∈ Q, (Real.log (q : ℝ)) ^ 2 / (q : ℝ)) +
          (C₁ * L₂ / Real.log (N : ℝ)) * ∑ q ∈ Q, Real.log (q : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ C₁ * (3 * (Real.log y) ^ 2) + 2 * C₁ * (y * L₂ / Real.log (N : ℝ)) :=
        _root_.add_le_add (mul_le_mul_of_nonneg_left hs1 hC₁.le) hs2
    _ ≤ 3 * C₁ * ((Real.log y) ^ 2 + y * L₂ / Real.log (N : ℝ)) := by
        nlinarith [mul_nonneg hC₁.le hterm_nn]

/-- Specialization of `exists_abs_sum_primesLE_carmichael_weight_sub_le` to the cutoff
$y_2 = L_2 L_3$, where $L_2 = \log\log N$ and $L_3 = \log L_2$: for $N > e^{e^e}$ with
$2 L_2^2 L_3 \le \log N$, the mean deviation is bounded by $C L_3^2$. -/
theorem exists_abs_mean_S_sub_le :
    ∃ C > 0, ∀ N : ℕ, Real.exp (Real.exp (Real.exp 1)) < (N : ℝ) →
      let L₂ := Real.log (Real.log (N : ℝ))
      let L₃ := Real.log L₂
      let y₂ := L₂ * L₃
      2 * L₂ ^ 2 * L₃ ≤ Real.log (N : ℝ) →
      |(∑ p ∈ Nat.primesLE N,
          (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
        L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
          (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)| ≤ C * L₃ ^ 2 := by
  obtain ⟨C, hC, hgen⟩ := exists_abs_sum_primesLE_carmichael_weight_sub_le
  refine ⟨5 * C, by positivity, fun N hN hlogN_ge ↦ ?_⟩
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  set y₂ : ℝ := L₂ * L₃
  have hNee : Real.exp (Real.exp 1) < (N : ℝ) := by
    have he1 : Real.exp 1 < Real.exp (Real.exp 1) :=
      Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)])
    exact lt_trans (Real.exp_lt_exp.mpr he1) hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : Real.exp 1 < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee
    linarith [Real.exp_pos 1]
  have hL2_e : Real.exp 1 < L₂ := by
    have h1 : Real.exp (Real.exp 1) < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  have hL3_gt1 : 1 < L₃ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hL2_e
  have hy2_e : Real.exp 1 < y₂ := by
    have : L₂ < L₂ * L₃ := lt_mul_of_one_lt_right (lt_trans (Real.exp_pos 1) hL2_e) hL3_gt1
    exact lt_trans hL2_e this
  have hlog_y2 : Real.log y₂ ≤ 2 * L₃ := by
    dsimp only [y₂]
    rw [Real.log_mul (lt_trans (Real.exp_pos 1) hL2_e).ne' (by linarith)]
    have : Real.log L₃ ≤ L₃ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hsq : (Real.log y₂) ^ 2 ≤ 4 * L₃ ^ 2 := by
    have hlog_nn : 0 ≤ Real.log y₂ :=
      Real.log_nonneg (lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)]) hy2_e).le
    nlinarith [pow_le_pow_left₀ hlog_nn hlog_y2 2]
  have htail : y₂ * L₂ / Real.log (N : ℝ) ≤ L₃ ^ 2 := by
    have hL2_pos : 0 < L₂ := lt_trans (Real.exp_pos 1) hL2_e
    have hnn : 0 ≤ L₂ ^ 2 * L₃ := by positivity
    have hdiv : y₂ * L₂ / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogN_pos, show y₂ * L₂ = L₂ ^ 2 * L₃ by dsimp only [y₂]; ring]
      linarith
    linarith [show (1 : ℝ) ≤ L₃ ^ 2 by nlinarith]
  calc _ ≤ C * ((Real.log y₂) ^ 2 + y₂ * L₂ / Real.log (N : ℝ)) := hgen N y₂ hNee hy2_e
    _ ≤ C * (4 * L₃ ^ 2 + L₃ ^ 2) :=
        mul_le_mul_of_nonneg_left (_root_.add_le_add hsq htail) hC.le
    _ = 5 * C * L₃ ^ 2 := by ring

/-- Second-moment shifted-prime weight bound for general cutoff $y > e$ and $N > e^e$:
$\sum_{p \le N} (\sum_{q \le y} \nu_q(p - 1) \log q)^2 / p \le
122080 (\log\log N) (\log y)^2$. -/
theorem sum_primesLE_carmichael_weight_var_le {N : ℕ} {y : ℝ}
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) (hy : Real.exp 1 < y) :
    ∑ p ∈ Nat.primesLE N,
      (∑ q ∈ Nat.primesLE ⌊y⌋₊,
        ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) ^ 2 / (p : ℝ) ≤
      122080 * Real.log (Real.log (N : ℝ)) * (Real.log y) ^ 2 := by
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  have hL2_gt1 : 1 < L₂ := by
    have h1 : Real.exp 1 < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hy_gt1 : 1 < y := lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)]) hy
  let Q := Nat.primesLE ⌊y⌋₊
  let K : ℕ := Nat.log 2 N + 1
  let I : ℕ → ℕ → ℝ := fun q₁ q₂ ↦ ∑ p ∈ Nat.primesLE N,
    ((p - 1).factorization q₁ : ℝ) * ((p - 1).factorization q₂ : ℝ) / (p : ℝ)
  have hexp : ∑ p ∈ Nat.primesLE N,
      (∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) ^ 2 / (p : ℝ) =
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) * I q₁ q₂ := by
    simp_rw [sq, sum_mul_sum, sum_div]; rw [sum_comm]
    refine sum_congr rfl fun q₁ _ ↦ ?_; rw [sum_comm]
    exact sum_congr rfl fun q₂ _ ↦ by
      dsimp only [I]; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hI_bd : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) * I q₁ q₂ ≤
      1744 * L₂ * (Real.log (q₁ : ℝ) / (q₁ : ℝ)) * (Real.log (q₂ : ℝ) / (q₂ : ℝ)) +
        if q₁ = q₂ then 3488 * L₂ * ((Real.log (q₁ : ℝ)) ^ 2 / (q₁ : ℝ)) else 0 := by
    intro q₁ hq₁ q₂ hq₂
    have hp₁ := (Nat.mem_primesLE.mp hq₁).2; have hp₂ := (Nat.mem_primesLE.mp hq₂).2
    have hI_lcm : I q₁ q₂ ≤ 109 * L₂ * ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
        (1 / (((Nat.lcm (q₁ ^ α) (q₂ ^ β)).totient : ℕ) : ℝ)) := by
      have hrew : I q₁ q₂ = ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
          ∑ p ∈ Nat.primesCongrOne (Nat.lcm (q₁ ^ α) (q₂ ^ β)) (N : ℝ), (1 / (p : ℝ)) := by
        dsimp only [I]
        have hp_rw : ∀ p ∈ Nat.primesLE N,
            ((p - 1).factorization q₁ : ℝ) * ((p - 1).factorization q₂ : ℝ) / (p : ℝ) =
            ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
              if Nat.lcm (q₁ ^ α) (q₂ ^ β) ∣ p - 1 then (1 / (p : ℝ)) else 0 := fun p hp ↦ by
          rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpp⟩
          have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpp.one_lt
          have hleN : p - 1 ≤ N := (Nat.sub_le p 1).trans hpN
          rw [factorization_eq_sum_Icc_dvd hp1 hp₁ (factorization_le_log_two_succ hp1 hleN hp₁),
            factorization_eq_sum_Icc_dvd hp1 hp₂ (factorization_le_log_two_succ hp1 hleN hp₂),
            sum_mul_sum, sum_div]
          refine sum_congr rfl fun α _ ↦ ?_; rw [sum_div]
          refine sum_congr rfl fun β _ ↦ ?_
          by_cases h1 : q₁ ^ α ∣ p - 1 <;> by_cases h2 : q₂ ^ β ∣ p - 1 <;>
            simp [h1, h2, Nat.lcm_dvd_iff, one_div]
        rw [sum_congr rfl hp_rw, sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
        rw [sum_comm]; refine sum_congr rfl fun β _ ↦ ?_
        rw [← sum_filter, primesLE_filter_dvd_sub_one_eq]
      rw [hrew, mul_sum]; refine sum_le_sum fun α _ ↦ ?_; rw [mul_sum]
      refine sum_le_sum fun β _ ↦ (Nat.sum_inv_primesCongrOne_le (Nat.pos_of_ne_zero
        (Nat.lcm_ne_zero (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero))) hNee).trans_eq
        (by ring)
    by_cases heq : q₁ = q₂
    · subst heq; simp only [↓reduceIte]
      have hnn : 0 ≤ 1744 * L₂ * (Real.log (q₁ : ℝ) / (q₁ : ℝ)) *
          (Real.log (q₁ : ℝ) / (q₁ : ℝ)) := by
        have := Real.log_natCast_nonneg q₁; positivity
      have hdiag : ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
          (1 / (((Nat.lcm (q₁ ^ α) (q₁ ^ β)).totient : ℕ) : ℝ)) ≤ 32 / (q₁ : ℝ) := by
        let g : ℕ → ℝ := fun m ↦ 1 / (((q₁ ^ m).totient : ℕ) : ℝ)
        have hhalf : ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K, (if α ≤ β then g β else 0) ≤
            16 / (q₁ : ℝ) := by
          rw [sum_comm, sum_congr rfl fun β hβ ↦ show (∑ α ∈ Icc 1 K, if α ≤ β then g β else 0) =
            (β : ℝ) * g β by rw [← sum_filter, show (Icc 1 K).filter (· ≤ β) = Icc 1 β by
              ext α; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hβ).2; omega,
              sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]]
          simpa only [g, mul_one_div] using sum_Icc_mul_inv_totient_prime_pow_le hp₁ K
        have hsplit : ∀ α ∈ Icc 1 K, ∀ β ∈ Icc 1 K,
            (1 / (((Nat.lcm (q₁ ^ α) (q₁ ^ β)).totient : ℕ) : ℝ)) ≤
              (if α ≤ β then g β else 0) + (if β ≤ α then g α else 0) := fun α _ β _ ↦ by
          have hlcm : Nat.lcm (q₁ ^ α) (q₁ ^ β) = q₁ ^ max α β := Nat.dvd_antisymm
            (Nat.lcm_dvd (Nat.pow_dvd_pow q₁ (le_max_left α β))
              (Nat.pow_dvd_pow q₁ (le_max_right α β)))
            (by rcases max_cases α β with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
              [exact Nat.dvd_lcm_left _ _; exact Nat.dvd_lcm_right _ _])
          rw [hlcm]; dsimp only [g]
          rcases le_total α β with h | h <;> simp only [h, max_eq_right, max_eq_left, ↓reduceIte]
          · exact le_add_of_nonneg_right (by split_ifs <;> positivity)
          · exact le_add_of_nonneg_left (by split_ifs <;> positivity)
        calc _ ≤ 16 / (q₁ : ℝ) + 16 / (q₁ : ℝ) :=
              ((sum_le_sum fun α hα ↦ sum_le_sum fun β hβ ↦ hsplit α hα β hβ).trans_eq
                (by simp_rw [sum_add_distrib]; rw [sum_comm (s := Icc 1 K)])).trans
                (_root_.add_le_add hhalf hhalf)
          _ = 32 / (q₁ : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left
        (hI_lcm.trans (mul_le_mul_of_nonneg_left hdiag (by linarith)))
        (mul_nonneg (Real.log_natCast_nonneg q₁) (Real.log_natCast_nonneg q₁))
      linarith [show Real.log (q₁ : ℝ) * Real.log (q₁ : ℝ) * (109 * L₂ * (32 / (q₁ : ℝ))) =
        3488 * L₂ * ((Real.log (q₁ : ℝ)) ^ 2 / (q₁ : ℝ)) by ring]
    · simp only [heq, ↓reduceIte, add_zero]
      have hoff : ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
          (1 / (((Nat.lcm (q₁ ^ α) (q₂ ^ β)).totient : ℕ) : ℝ)) ≤ 16 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        calc _ = (∑ α ∈ Icc 1 K, 1 / (((q₁ ^ α).totient : ℕ) : ℝ)) *
                (∑ β ∈ Icc 1 K, 1 / (((q₂ ^ β).totient : ℕ) : ℝ)) := by
              rw [sum_mul_sum]; refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
              have hcop := ((Nat.coprime_primes hp₁ hp₂).mpr heq).pow α β
              rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.cast_mul, one_div_mul_one_div]
          _ ≤ (4 / (q₁ : ℝ)) * (4 / (q₂ : ℝ)) := mul_le_mul
              (Nat.sum_Icc_inv_totient_prime_pow_le_four_div hp₁ K)
              (Nat.sum_Icc_inv_totient_prime_pow_le_four_div hp₂ K)
              (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 16 / ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
      exact (mul_le_mul_of_nonneg_left
        (hI_lcm.trans (mul_le_mul_of_nonneg_left hoff (by linarith)))
        (mul_nonneg (Real.log_natCast_nonneg q₁) (Real.log_natCast_nonneg q₂))).trans_eq (by ring)
  have hsq_mert : (∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ)) ^ 2 ≤ 64 * (Real.log y) ^ 2 := by
    have hlogy_gt1 : 1 < Real.log y := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hy
    have hmert : ∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ) ≤ 8 * Real.log y := by
      linarith [(abs_le.mp (abs_sum_primesLE_log_div_sub_log_le_of_one_le hy_gt1.le)).2]
    nlinarith [pow_le_pow_left₀ (sum_nonneg fun q _ ↦ div_nonneg (Real.log_natCast_nonneg q)
      (Nat.cast_nonneg q)) hmert 2]
  rw [hexp]
  calc _ ≤ (1744 * L₂) * (∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ)) ^ 2 +
          (3488 * L₂) * ∑ q ∈ Q, (Real.log (q : ℝ)) ^ 2 / (q : ℝ) := by
        refine (sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hI_bd q₁ hq₁ q₂ hq₂).trans_eq ?_
        simp_rw [sum_add_distrib, sum_ite_eq, sq, sum_mul_sum, mul_sum]; congr 1
        · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        · exact sum_congr rfl fun q hq ↦ by simp [hq, mul_assoc]
    _ ≤ (1744 * L₂) * (64 * (Real.log y) ^ 2) + (3488 * L₂) * (3 * (Real.log y) ^ 2) :=
        _root_.add_le_add (mul_le_mul_of_nonneg_left hsq_mert (by linarith))
          (mul_le_mul_of_nonneg_left (sum_primesLE_log_sq_div_le_three_mul_sq hy) (by linarith))
    _ = 122080 * L₂ * (Real.log y) ^ 2 := by ring

/-- Compatibility alias for `sum_primesLE_carmichael_weight_var_le`. -/
theorem sum_primesLE_carmichael_weight_var_y2_le {N : ℕ} {y₂ : ℝ}
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) (hy₂ : Real.exp 1 < y₂) :
    ∑ p ∈ Nat.primesLE N,
      (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
        ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) ^ 2 / (p : ℝ) ≤
      122080 * Real.log (Real.log (N : ℝ)) * (Real.log y₂) ^ 2 :=
  sum_primesLE_carmichael_weight_var_le hNee hy₂

/-- Large-prime $L^1$ bound above a general cutoff $y > 2$ for $N > e^e$:
$\sum_{n = 1}^N \sum_{y < q \le N} (\nu_q(\varphi(n)) - \nu_q(\lambda(n))) \log q
\le 384000 N (\log\log N)^2 / y$. -/
theorem sum_Icc_large_primes_totient_div_carmichael_le {N : ℕ} {y : ℝ}
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) (hy : 2 < y) :
    ∑ n ∈ Icc 1 N,
      ∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊y⌋₊ < q),
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) ≤
      384000 * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 / y := by
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  have hL2_gt1 : 1 < L₂ := by
    have h1 : Real.exp 1 < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hNee
  let Q_gt := (Nat.primesLE N).filter (fun q ↦ ⌊y⌋₊ < q)
  have hq_avg : ∀ q ∈ Q_gt,
      ∑ n ∈ Icc 1 N, ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) ≤
        48000 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq_gt⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp hqP).2
    have hq_ne2 : q ≠ 2 := by have : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy.le; omega
    have hpt : ∀ n ∈ Icc 1 N,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) ≤
          ((n.factorization q - 1 : ℕ) : ℝ) +
            (∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) +
            (((n.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) := fun n hn ↦ by
      have hle := factorization_totient_sub_carmichael_le
        (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1) hqp
      simp only [hq_ne2, ↓reduceIte, zero_add] at hle; exact_mod_cast hle
    have ht1 : ∑ n ∈ Icc 1 N, ((n.factorization q - 1 : ℕ) : ℝ) ≤
        2 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 :=
      (Nat.sum_Icc_factorization_sub_one_le N q hqp).trans
        (div_le_div_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ L₂ ^ 2 by nlinarith])
          (sq_nonneg _))
    have ht2 : ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ) ≤
        436 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 :=
      (sum_Icc_sub_one_factorization_sub_one_le hqp hNee).trans
        (div_le_div_of_nonneg_right
          (by change 436 * (N : ℝ) * L₂ ≤ _; nlinarith [show L₂ ≤ L₂ ^ 2 by nlinarith])
          (sq_nonneg _))
    calc _ ≤ 2 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 + 436 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 +
            47524 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 :=
          ((sum_le_sum hpt).trans_eq (by simp only [sum_add_distrib])).trans
            (_root_.add_le_add (_root_.add_le_add ht1 ht2)
              (sum_Icc_card_primeFactors_congrOne_sub_one_le hqp hNee))
      _ ≤ 48000 * (N : ℝ) * L₂ ^ 2 / (q : ℝ) ^ 2 := by
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg L₂]) (sq_nonneg _)
  have htail_q : ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 8 / y := by
    have heq : ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2 =
        ∑ q ∈ Q_gt, if q.Prime ∧ y < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0 :=
      sum_congr rfl fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, hgt⟩
        have hyq : y < (q : ℝ) := (Nat.lt_floor_add_one y).trans_le
          (by exact_mod_cast Nat.succ_le_of_lt hgt)
        simp [(Nat.mem_primesLE.mp hqP).2, hyq]
    calc _ ≤ 4 * Real.log 4 / y := (heq ▸ (summable_prime_gt_log_div_sq y).sum_le_tsum Q_gt
            fun _ _ ↦ by split_ifs <;> positivity).trans
            (tsum_prime_gt_log_div_sq_le (by linarith))
      _ ≤ 8 / y := div_le_div_of_nonneg_right (by linarith [log_four_le_two]) (by linarith)
  calc _ = ∑ q ∈ Q_gt, Real.log (q : ℝ) * ∑ n ∈ Icc 1 N,
          ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) := by
        rw [sum_comm]; exact sum_congr rfl fun q _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun n _ ↦ mul_comm _ _
    _ ≤ (48000 * (N : ℝ) * L₂ ^ 2) * (8 / y) := ((by
        rw [mul_sum]; exact sum_le_sum fun q hq ↦ (mul_le_mul_of_nonneg_left (hq_avg q hq)
          (Real.log_natCast_nonneg q)).trans_eq (by ring) :
        _ ≤ (48000 * (N : ℝ) * L₂ ^ 2) * ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2)).trans
        (mul_le_mul_of_nonneg_left htail_q (by positivity))
    _ = 384000 * (N : ℝ) * L₂ ^ 2 / y := by ring

/-- Compatibility alias for `sum_Icc_large_primes_totient_div_carmichael_le`. -/
theorem sum_Icc_large_primes_totient_div_carmichael_y2_le {N : ℕ} {y₂ : ℝ}
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) (hy₂ : 2 < y₂) :
    ∑ n ∈ Icc 1 N,
      ∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊y₂⌋₊ < q),
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) ≤
      384000 * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 / y₂ :=
  sum_Icc_large_primes_totient_div_carmichael_le hNee hy₂

/-- Weighted average of $(\nu_q(n) - 1)_+ \log q$: bounded uniformly by $8 N$. -/
theorem sum_Icc_factorization_sub_one_weighted_le (N M : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE M, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      8 * (N : ℝ) := by
  have hq_sq : ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 4 := by
    have hpt : ∀ q ∈ Nat.primesLE M,
        Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 2 * (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) := fun q hq ↦ by
      have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hq).2.pos
      have hsp := Real.sqrt_pos.mpr hqp
      calc Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) / (q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (log_le_two_mul_sqrt hqp) (sq_nonneg _)
        _ = 2 * (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) := by
            field_simp [hqp.ne', hsp.ne']; nlinarith [Real.mul_self_sqrt hqp.le]
    exact (((sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_primesLE_inv_mul_sqrt_le M) zero_le_two)).trans_eq
      (by norm_num)
  calc _ = ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) *
          ∑ n ∈ Icc 1 N, ((n.factorization q - 1 : ℕ) : ℝ) := by
        rw [sum_comm]; exact sum_congr rfl fun q _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun n _ ↦ mul_comm _ _
    _ ≤ 2 * (N : ℝ) * 4 := ((by
        rw [mul_sum]; exact sum_le_sum fun q hq ↦ (mul_le_mul_of_nonneg_left
          (Nat.sum_Icc_factorization_sub_one_le N q (Nat.mem_primesLE.mp hq).2)
          (Real.log_natCast_nonneg q)).trans_eq (by ring) :
        _ ≤ 2 * (N : ℝ) * ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) / (q : ℝ) ^ 2)).trans
        (mul_le_mul_of_nonneg_left hq_sq (by positivity))
    _ = 8 * (N : ℝ) := by ring

/-- Higher prime-power valuation excess in $\lambda(n)$: for $N > e^e$ with
$L_2 = \log\log N \ge 4$ (and $L_3 = \log L_2$) and any $M$,
$\sum_{n = 1}^N \sum_{q \le M} (\nu_q(\lambda(n)) - 1)_+ \log q \le
(L_3 + 4400) \sqrt{L_2}\, N$.
See also `sum_Icc_higher_pow_carmichael_le_of_four_le_log_log`, which drops the redundant
$N > e^e$ hypothesis. -/
theorem sum_Icc_higher_pow_carmichael_le {N M : ℕ}
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) (hL2_4 : 4 ≤ Real.log (Real.log (N : ℝ))) :
    ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE M,
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      (Real.log (Real.log (Real.log (N : ℝ))) + 4400) *
        Real.sqrt (Real.log (Real.log (N : ℝ))) * (N : ℝ) := by
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  have hL2_pos : 0 < L₂ := by linarith
  have hsq_pos : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr hL2_pos
  have hsq_ge2 : 2 ≤ Real.sqrt L₂ := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    linarith [Real.sqrt_le_sqrt hL2_4]
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hNee
  let K : ℕ := Nat.log 2 N + 1
  have hrew : ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE M,
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) =
      ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) *
        ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) := by
    calc _ = ∑ q ∈ Nat.primesLE M, ∑ n ∈ Icc 1 N, Real.log (q : ℝ) *
            ∑ α ∈ Icc 2 K, if q ^ α ∣ carmichael n then (1 : ℝ) else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun q hq ↦ sum_congr rfl fun n hn ↦ ?_
          have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          have hc0 : carmichael n ≠ 0 := (carmichael_pos hn0).ne'
          have hcle : carmichael n ≤ N :=
            (carmichael_le_totient n).trans ((Nat.totient_le n).trans (mem_Icc.mp hn).2)
          rw [factorization_sub_one_eq_sum_Icc_dvd hc0 (Nat.mem_primesLE.mp hq).2
            (factorization_le_log_two_succ hc0 hcle (Nat.mem_primesLE.mp hq).2), mul_comm]
      _ = _ := sum_congr rfl fun q _ ↦ by
          rw [← mul_sum, sum_comm]; congr 1; refine sum_congr rfl fun α _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hrew, ← sum_filter_add_sum_filter_not (Nat.primesLE M) (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂)]
  -- Part A: primes q ≤ √L₂
  have hpartA : ∑ q ∈ (Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂),
      Real.log (q : ℝ) *
        ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
      (L₃ + 880) * Real.sqrt L₂ * (N : ℝ) := by
    have hq_le : ∀ q ∈ (Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂),
        Real.log (q : ℝ) *
          ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
        L₃ * (N : ℝ) + 440 * (N : ℝ) * Real.log (q : ℝ) := by
      intro q hq
      have hpr : q.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      rw [← sum_filter_add_sum_filter_not (Icc 2 K) (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂), mul_add]
      have hsmall : Real.log (q : ℝ) *
          ∑ α ∈ (Icc 2 K).filter (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂),
            (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤ L₃ * (N : ℝ) := by
        have hcard_le : ((Icc 2 K).filter (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂)).card ≤
            Nat.log q ⌊L₂⌋₊ := by
          have hsub : (Icc 2 K).filter (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂) ⊆
              Icc 1 (Nat.log q ⌊L₂⌋₊) := by
            intro α hα
            rcases mem_filter.mp hα with ⟨hαIcc, hqα⟩
            have hle_fl : q ^ α ≤ ⌊L₂⌋₊ := (Nat.le_floor_iff hL2_pos.le).mpr hqα
            have h1 : 1 ≤ α := by have := (mem_Icc.mp hαIcc).1; omega
            exact mem_Icc.mpr ⟨h1, Nat.le_log_of_pow_le hpr.one_lt hle_fl⟩
          exact (card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        have hlog_card : (Nat.log q ⌊L₂⌋₊ : ℝ) * Real.log (q : ℝ) ≤ L₃ := by
          have hpow_le : ((q ^ Nat.log q ⌊L₂⌋₊ : ℕ) : ℝ) ≤ L₂ := by
            have hfl_pos : 0 < ⌊L₂⌋₊ := Nat.floor_pos.mpr (by linarith)
            have hle : ((q ^ Nat.log q ⌊L₂⌋₊ : ℕ) : ℝ) ≤ (⌊L₂⌋₊ : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self q hfl_pos.ne'
            exact hle.trans (Nat.floor_le hL2_pos.le)
          have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hpr.pos _)) hpow_le
          rwa [Nat.cast_pow, Real.log_pow] at hlog
        calc Real.log (q : ℝ) *
              ∑ α ∈ (Icc 2 K).filter (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂),
                (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ)
            ≤ Real.log (q : ℝ) *
              ∑ _α ∈ (Icc 2 K).filter (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂), (N : ℝ) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ ?_) (Real.log_natCast_nonneg q)
              exact_mod_cast (card_filter_le _ _).trans (by simp)
          _ = (((Icc 2 K).filter (fun (α : ℕ) ↦ ((q ^ α : ℕ) : ℝ) ≤ L₂)).card : ℝ) *
                Real.log (q : ℝ) * (N : ℝ) := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ((Nat.log q ⌊L₂⌋₊ : ℝ) * Real.log (q : ℝ)) * (N : ℝ) := by
              gcongr
          _ ≤ L₃ * (N : ℝ) := mul_le_mul_of_nonneg_right hlog_card hNR_pos.le
      have hlarge : Real.log (q : ℝ) *
          ∑ α ∈ (Icc 2 K).filter (fun (α : ℕ) ↦ ¬ ((q ^ α : ℕ) : ℝ) ≤ L₂),
            (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
          440 * (N : ℝ) * Real.log (q : ℝ) := by
        have hsum_α : ∑ α ∈ (Icc 2 K).filter (fun (α : ℕ) ↦ ¬ ((q ^ α : ℕ) : ℝ) ≤ L₂),
            (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤ 440 * (N : ℝ) := by
          have hsub : (Icc 2 K).filter (fun (α : ℕ) ↦ ¬ ((q ^ α : ℕ) : ℝ) ≤ L₂) ⊆
              (Icc 1 K).filter (fun (α : ℕ) ↦ L₂ < ((q ^ α : ℕ) : ℝ)) := fun α hα ↦ by
            rcases mem_filter.mp hα with ⟨hI, hgt⟩
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hI).1; omega,
              (mem_Icc.mp hI).2⟩, lt_of_not_ge hgt⟩
          calc _ ≤ ∑ α ∈ (Icc 2 K).filter (fun (α : ℕ) ↦ ¬ ((q ^ α : ℕ) : ℝ) ≤ L₂),
                220 * L₂ * (N : ℝ) * (1 / ((q ^ α : ℕ) : ℝ)) :=
              sum_le_sum fun α hα ↦
                card_filter_pow_dvd_carmichael_le hpr
                  (by have := (mem_Icc.mp (mem_filter.mp hα).1).1; omega) hNee
            _ ≤ (220 * L₂ * (N : ℝ)) *
                ∑ α ∈ (Icc 1 K).filter (fun (α : ℕ) ↦ L₂ < ((q ^ α : ℕ) : ℝ)),
                  (1 / ((q ^ α : ℕ) : ℝ)) := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left
                (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
            _ ≤ (220 * L₂ * (N : ℝ)) * (2 / L₂) :=
              mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_prime_pow_gt_le hpr (by linarith) K)
                (by positivity)
            _ = 440 * (N : ℝ) := by field_simp [hL2_pos.ne']; ring
        exact (mul_le_mul_of_nonneg_left hsum_α (Real.log_natCast_nonneg q)).trans_eq (by ring)
      exact _root_.add_le_add hsmall hlarge
    have hsub_sq : (Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂) ⊆
        Nat.primesLE ⌊Real.sqrt L₂⌋₊ := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqM, hqle⟩
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff hsq_pos.le).mpr hqle, (Nat.mem_primesLE.mp hqM).2⟩
    have hcard_sq : (((Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂)).card : ℝ) ≤
        Real.sqrt L₂ := by
      have hsub2 : Nat.primesLE ⌊Real.sqrt L₂⌋₊ ⊆ Icc 1 ⌊Real.sqrt L₂⌋₊ := fun q hq ↦
        mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.pos, (Nat.mem_primesLE.mp hq).1⟩
      have hc : ((Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂)).card ≤
          ⌊Real.sqrt L₂⌋₊ :=
        (card_le_card (hsub_sq.trans hsub2)).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (by exact_mod_cast hc : _ ≤ (⌊Real.sqrt L₂⌋₊ : ℝ)).trans (Nat.floor_le hsq_pos.le)
    have htheta_sq : ∑ q ∈ (Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂),
        Real.log (q : ℝ) ≤ 2 * Real.sqrt L₂ :=
      (sum_le_sum_of_subset_of_nonneg hsub_sq fun p _ _ ↦ Real.log_natCast_nonneg p).trans
        (Nat.sum_primesLE_log_le_two_mul hsq_pos.le)
    have hL3_nn : 0 ≤ L₃ := Real.log_nonneg (by linarith)
    calc _ ≤ ∑ q ∈ (Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂),
            (L₃ * (N : ℝ) + 440 * (N : ℝ) * Real.log (q : ℝ)) := sum_le_sum hq_le
      _ = (((Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂)).card : ℝ) *
            (L₃ * (N : ℝ)) +
          440 * (N : ℝ) *
            ∑ q ∈ (Nat.primesLE M).filter (fun (q : ℕ) ↦ (q : ℝ) ≤ Real.sqrt L₂),
              Real.log (q : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      _ ≤ Real.sqrt L₂ * (L₃ * (N : ℝ)) + 440 * (N : ℝ) * (2 * Real.sqrt L₂) :=
          _root_.add_le_add (mul_le_mul_of_nonneg_right hcard_sq (by positivity))
            (mul_le_mul_of_nonneg_left htheta_sq (by positivity))
      _ = (L₃ + 880) * Real.sqrt L₂ * (N : ℝ) := by ring
  -- Part B: primes q > √L₂
  have hpartB : ∑ q ∈ (Nat.primesLE M).filter (fun (q : ℕ) ↦ ¬ (q : ℝ) ≤ Real.sqrt L₂),
      Real.log (q : ℝ) *
        ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
      3520 * Real.sqrt L₂ * (N : ℝ) := by
    let Q_big := (Nat.primesLE M).filter (fun (q : ℕ) ↦ ¬ (q : ℝ) ≤ Real.sqrt L₂)
    have hq_big : ∀ q ∈ Q_big,
        Real.log (q : ℝ) *
          ∑ α ∈ Icc 2 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
        (440 * L₂ * (N : ℝ)) * (Real.log (q : ℝ) / (q : ℝ) ^ 2) := fun q hq ↦ by
      have hpr : q.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      have hsum_α : ∑ α ∈ Icc 2 K,
          (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
          440 * L₂ * (N : ℝ) / (q : ℝ) ^ 2 := by
        calc _ ≤ (220 * L₂ * (N : ℝ)) * ∑ α ∈ Icc 2 K, (1 / (q : ℝ)) ^ α := by
              rw [mul_sum]
              refine sum_le_sum fun α hα ↦ ?_
              have h := card_filter_pow_dvd_carmichael_le (α := α) hpr
                (by have := (mem_Icc.mp hα).1; omega) hNee
              simpa [one_div_pow] using h
          _ ≤ (220 * L₂ * (N : ℝ)) * (2 / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hpr 2 K) (by positivity)
          _ = 440 * L₂ * (N : ℝ) / (q : ℝ) ^ 2 := by ring
      exact (mul_le_mul_of_nonneg_left hsum_α (Real.log_natCast_nonneg q)).trans_eq (by ring)
    have htail_sq : ∑ q ∈ Q_big, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 8 / Real.sqrt L₂ := by
      have heq : ∑ q ∈ Q_big, Real.log (q : ℝ) / (q : ℝ) ^ 2 =
          ∑ q ∈ Q_big, if q.Prime ∧ Real.sqrt L₂ < (q : ℝ) then
            Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0 :=
        sum_congr rfl fun q hq ↦ by
          rcases mem_filter.mp hq with ⟨hqM, hgt⟩
          simp [(Nat.mem_primesLE.mp hqM).2, lt_of_not_ge hgt]
      calc _ ≤ 4 * Real.log 4 / Real.sqrt L₂ :=
            (heq ▸ (summable_prime_gt_log_div_sq (Real.sqrt L₂)).sum_le_tsum Q_big
              fun _ _ ↦ by split_ifs <;> positivity).trans
              (tsum_prime_gt_log_div_sq_le (by linarith))
        _ ≤ 8 / Real.sqrt L₂ :=
            div_le_div_of_nonneg_right (by linarith [log_four_le_two]) hsq_pos.le
    calc _ ≤ (440 * L₂ * (N : ℝ)) * ∑ q ∈ Q_big, Real.log (q : ℝ) / (q : ℝ) ^ 2 :=
          (sum_le_sum hq_big).trans_eq (mul_sum _ _ _).symm
      _ ≤ (440 * L₂ * (N : ℝ)) * (8 / Real.sqrt L₂) :=
          mul_le_mul_of_nonneg_left htail_sq (by positivity)
      _ = 3520 * Real.sqrt L₂ * (N : ℝ) := by
          field_simp [hsq_pos.ne']
          have hsq : Real.sqrt L₂ * Real.sqrt L₂ = L₂ := Real.mul_self_sqrt hL2_pos.le
          nlinarith [hsq]
  linarith

/-- Higher prime-power valuation excess in $\lambda(n)$: for $N, M \in \mathbb{N}$ with
$\log\log N \ge 4$,
$\sum_{n = 1}^N \sum_{q \le M} (\nu_q(\lambda(n)) - 1)_+ \log q \le
(\log\log\log N + 4400) \sqrt{\log\log N}\, N$. -/
theorem sum_Icc_higher_pow_carmichael_le_of_four_le_log_log {N M : ℕ}
    (hL2_4 : 4 ≤ Real.log (Real.log (N : ℝ))) :
    ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE M,
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      (Real.log (Real.log (Real.log (N : ℝ))) + 4400) *
        Real.sqrt (Real.log (Real.log (N : ℝ))) * (N : ℝ) :=
  sum_Icc_higher_pow_carmichael_le (exp_exp_one_lt_of_four_le_log_log hL2_4) hL2_4

end PaperLib.ArithmeticFunction
