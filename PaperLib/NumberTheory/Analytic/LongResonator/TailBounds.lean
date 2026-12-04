/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.LongResonator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Analytic.LongResonator.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bondarenko–Seip Long Resonators: Truncation and Divisor Tail Estimates

This module establishes Rankin-type polylogarithmic decay estimates for both the non-truncated
support tail `resFullSupport δ N \ resTruncPrimes a δ N` and the small-divisor tail
`l ≤ n / N ^ c`, and combines them with the cardinality and Euler-product quotient lower bounds
into the truncated large-divisor lower bound on `resTruncPrimes a δ N`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.AnalyticNumberTheory.resQuotient_non_resTruncPrimes_tail_le`: the contribution of
  `n ∈ resFullSupport δ N \ resTruncPrimes a δ N` to the resonator numerator is at most
  `(Real.log N) ^ (-C)` times the full numerator for all sufficiently large `N`.
- `PaperLib.AnalyticNumberTheory.resQuotient_small_divisor_tail_le`: the contribution of
  divisors `l ≤ n / N ^ c` to the resonator numerator is at most `(Real.log N) ^ (-C)` times the
  full numerator for all sufficiently large `N`.
- `PaperLib.AnalyticNumberTheory.resTruncPrimes_resonator_lower_bound`: simultaneous cardinality
  bound `|(resTruncPrimes a δ N)| ≤ N`, strict positivity of truncated `ℓ²` mass, and
  large-divisor ratio lower bound `≥ exp ((δ - η) * √(log N * log₃ N / log₂ N))`.

## References

- A. Bondarenko and K. Seip, "Large greatest common divisor sums and extreme values of the
  Riemann zeta function", *Duke Mathematical Journal* **166** (2017), no. 9, 1685–1701.
- A. Bondarenko and K. Seip, "Extreme values of the Riemann zeta function and its argument",
  *Mathematische Annalen* **372** (2018), no. 3–4, 999–1015,
  `doi:10.1007/s00208-017-1556-7` (Lemmas 2–3).
- C. Aistleitner, "Lower bounds for the maximum of the Riemann zeta function along vertical
  lines", *Mathematische Annalen* **363** (2015), no. 1–2, 471–482,
  `doi:10.1007/s00208-015-1290-0`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. **163**, American Mathematical Society, Providence, RI, 2015,
  `doi:10.1090/gsm/163`, ISBN `978-0-8218-9854-3`.

## Tags

analytic number theory, long resonator, Rankin trick, divisor sum, tail estimate
-/

public section

open Filter Finset
open scoped Topology

open AnalyticNumberTheory

namespace PaperLib.AnalyticNumberTheory

/-! ### Support Tail, Small-Divisor Tail, and Combined Lower Bound -/

section MainAsymptotics

private lemma resNumerTerm_nonneg {δ N : ℝ} (hN : Real.exp (Real.exp 1) < N) (n : ℕ) :
    0 ≤ resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) :=
  mul_nonneg (resPsi_nonneg hN n)
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (resPsi_nonneg hN l) (Real.sqrt_nonneg _))

private lemma sum_resFullSupport_numerator_eq_prod' (δ N : ℝ) :
    ∑ n ∈ resFullSupport δ N,
      resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) =
      ∏ p ∈ resPrimes δ N,
        (1 + (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) := by
  have hterm :
      ∑ n ∈ resFullSupport δ N,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) =
        ∑ n ∈ resFullSupport δ N,
          (resPsi δ N n / Real.sqrt (n : ℝ)) * ∑ l ∈ n.divisors,
            resPsi δ N l * Real.sqrt (l : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Real.sqrt_div (Nat.cast_nonneg l) (n : ℝ)]
    ring
  exact hterm.trans (sum_resFullSupport_numerator_eq_prod δ N)

private lemma sum_resFullSupport_numerator_weighted_eq_prod (δ N : ℝ) (w : ℕ → ℝ) :
    ∑ n ∈ resFullSupport δ N, sqfreeMultR w n *
      (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) =
      ∏ p ∈ resPrimes δ N,
        (1 + w p * ((resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ))) := by
  let Q := resPrimes δ N
  let u : ℕ → ℝ := fun p ↦ if p ∈ Q then w p * (resPrimeWeight N p / Real.sqrt (p : ℝ)) else 0
  let v : ℕ → ℝ := fun p ↦ if p ∈ Q then resPrimeWeight N p * Real.sqrt (p : ℝ) else 0
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp ↦ prime_of_mem_resPrimes hp
  have heq := sum_sqfreeNumbersOfPrimes_mul_sum_divisors hQ u v
  have hL : ∑ n ∈ resFullSupport δ N, sqfreeMultR w n *
      (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) =
      ∑ n ∈ sqfreeNumbersOfPrimes Q, sqfreeMultR u n * ∑ l ∈ n.divisors, sqfreeMultR v l := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 0 < n := pos_of_mem_resFullSupport hn
    have hn_sq := squarefree_of_mem_resFullSupport hn
    have hu : sqfreeMultR u n = sqfreeMultR w n * (resPsi δ N n / Real.sqrt (n : ℝ)) := by
      have hu_eq : sqfreeMultR u n =
          sqfreeMultR (fun p ↦ w p * (if p ∈ Q then resPrimeWeight N p / Real.sqrt (p : ℝ) else 0))
            n := by
        rw [sqfreeMultR_def, ite_eq_left hn_sq, sqfreeMultR_def, ite_eq_left hn_sq]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        dsimp only [u]; split_ifs <;> simp
      rw [hu_eq, sqfreeMultR_mul_func hQ _ _ hn, resPsi_div_sqrt_eq_sqfreeMultR δ N hn]
    rw [hu]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_dvd : l ∣ n := (Nat.mem_divisors.mp hl).1
    have hl_mem : l ∈ resFullSupport δ N := dvd_mem_resFullSupport hl_dvd hn
    dsimp only [v]
    rw [← resPsi_mul_sqrt_eq_sqfreeMultR δ N hl_mem,
      Real.sqrt_div (Nat.cast_nonneg l) (n : ℝ)]
    have hsq_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)).ne'
    field_simp
  rw [hL, heq]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
  have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  dsimp only [u, v]
  rw [ite_eq_left (by exact hp : p ∈ Q), ite_eq_left (by exact hp : p ∈ Q)]
  field_simp; ring

private lemma sum_resFullSupport_numerator_ratio_rpow_eq_prod (δ N α : ℝ) :
    ∑ n ∈ resFullSupport δ N, resPsi δ N n *
      ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) *
        ((n : ℝ) / (l : ℝ)) ^ α =
      ∏ p ∈ resPrimes δ N,
        (1 + (resPrimeWeight N p) ^ 2 +
          (p : ℝ) ^ α * resPrimeWeight N p / Real.sqrt (p : ℝ)) := by
  let Q := resPrimes δ N
  let u : ℕ → ℝ :=
    fun p ↦ if p ∈ Q then (p : ℝ) ^ α * (resPrimeWeight N p / Real.sqrt (p : ℝ)) else 0
  let v : ℕ → ℝ :=
    fun p ↦ if p ∈ Q then (p : ℝ) ^ (-α) * (resPrimeWeight N p * Real.sqrt (p : ℝ)) else 0
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp ↦ prime_of_mem_resPrimes hp
  have heq := sum_sqfreeNumbersOfPrimes_mul_sum_divisors hQ u v
  have hL : ∑ n ∈ resFullSupport δ N, resPsi δ N n *
      ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) *
        ((n : ℝ) / (l : ℝ)) ^ α =
      ∑ n ∈ sqfreeNumbersOfPrimes Q, sqfreeMultR u n * ∑ l ∈ n.divisors, sqfreeMultR v l := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_sq := squarefree_of_mem_resFullSupport hn
    have hu : sqfreeMultR u n = (n : ℝ) ^ α * (resPsi δ N n / Real.sqrt (n : ℝ)) := by
      have hu_eq : sqfreeMultR u n =
          sqfreeMultR (fun p ↦ (p : ℝ) ^ α *
            (if p ∈ Q then resPrimeWeight N p / Real.sqrt (p : ℝ) else 0)) n := by
        rw [sqfreeMultR_def, sqfreeMultR_def]
        split_ifs
        refine Finset.prod_congr rfl fun p _ ↦ ?_; dsimp only [u]; split_ifs <;> simp
      have hnr : sqfreeMultR (fun p ↦ (p : ℝ) ^ α) n = (n : ℝ) ^ α := by
        rw [sqfreeMultR_def, ite_eq_left hn_sq, ← prod_natCast_rpow']
        exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ) ^ α)
          (Nat.prod_primeFactors_of_squarefree hn_sq)
      rw [hu_eq, sqfreeMultR_mul_func hQ _ _ hn, hnr, resPsi_div_sqrt_eq_sqfreeMultR δ N hn]
    rw [hu]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_dvd : l ∣ n := (Nat.mem_divisors.mp hl).1
    have hl_mem : l ∈ resFullSupport δ N := dvd_mem_resFullSupport hl_dvd hn
    have hl_sq := squarefree_of_mem_resFullSupport hl_mem
    have hv : sqfreeMultR v l = (l : ℝ) ^ (-α) * (resPsi δ N l * Real.sqrt (l : ℝ)) := by
      have hv_eq : sqfreeMultR v l =
          sqfreeMultR (fun p ↦ (p : ℝ) ^ (-α) *
            (if p ∈ Q then resPrimeWeight N p * Real.sqrt (p : ℝ) else 0)) l := by
        rw [sqfreeMultR_def, sqfreeMultR_def]
        split_ifs
        refine Finset.prod_congr rfl fun p _ ↦ ?_; dsimp only [v]; split_ifs <;> simp
      have hlr : sqfreeMultR (fun p ↦ (p : ℝ) ^ (-α)) l = (l : ℝ) ^ (-α) := by
        rw [sqfreeMultR_def, ite_eq_left hl_sq, ← prod_natCast_rpow']
        exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ) ^ (-α))
          (Nat.prod_primeFactors_of_squarefree hl_sq)
      rw [hv_eq, sqfreeMultR_mul_func hQ _ _ hl_mem, hlr, resPsi_mul_sqrt_eq_sqfreeMultR δ N hl_mem]
    have hrpow : (n : ℝ) ^ α * (l : ℝ) ^ (-α) = ((n : ℝ) / (l : ℝ)) ^ α := by
      rw [Real.div_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg l), Real.rpow_neg (Nat.cast_nonneg l),
        div_eq_mul_inv]
    rw [hv, Real.sqrt_div (Nat.cast_nonneg l) (n : ℝ)]
    calc resPsi δ N n * (resPsi δ N l * (Real.sqrt (l : ℝ) / Real.sqrt (n : ℝ)) *
          ((n : ℝ) / (l : ℝ)) ^ α)
        = ((n : ℝ) / (l : ℝ)) ^ α * (resPsi δ N n / Real.sqrt (n : ℝ)) *
            (resPsi δ N l * Real.sqrt (l : ℝ)) := by ring
      _ = ((n : ℝ) ^ α * (l : ℝ) ^ (-α)) * (resPsi δ N n / Real.sqrt (n : ℝ)) *
            (resPsi δ N l * Real.sqrt (l : ℝ)) := by rw [hrpow]
      _ = _ := by ring
  rw [hL, heq]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
  have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hrp : (p : ℝ) ^ α * (p : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
  dsimp only [u, v]
  rw [ite_eq_left (by exact hp : p ∈ Q), ite_eq_left (by exact hp : p ∈ Q)]
  calc 1 + (p : ℝ) ^ α * (resPrimeWeight N p / Real.sqrt (p : ℝ)) *
        ((p : ℝ) ^ (-α) * (resPrimeWeight N p * Real.sqrt (p : ℝ))) +
      (p : ℝ) ^ α * (resPrimeWeight N p / Real.sqrt (p : ℝ))
      = 1 + ((p : ℝ) ^ α * (p : ℝ) ^ (-α)) * (resPrimeWeight N p) ^ 2 *
          (Real.sqrt (p : ℝ) / Real.sqrt (p : ℝ)) +
        (p : ℝ) ^ α * resPrimeWeight N p / Real.sqrt (p : ℝ) := by ring
    _ = 1 + (resPrimeWeight N p) ^ 2 +
        (p : ℝ) ^ α * resPrimeWeight N p / Real.sqrt (p : ℝ) := by
        rw [hrp, div_self hsq_ne]; ring

private lemma sum_resPrimeBlock_psi_sq_and_div_sqrt_le {N ε : ℝ}
    (hN : Real.exp (Real.exp 1) < N) {k : ℕ} (hk : 1 ≤ k)
    (hblk_inv : ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ ≤ (1 + 3 * ε) / log₂ N) :
    ∑ p ∈ resPrimeBlock N k, (resPrimeWeight N p) ^ 2 ≤
        (1 + 3 * ε) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ∧
      ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
        (1 + 3 * ε) * Real.sqrt (Real.log N / (log₂ N * log₃ N)) / (k : ℝ) := by
  have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN)
  have hlog2 : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN)
  have hlog3 : 0 < log₃ N := log₃_pos_of_lt hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : ∑ p ∈ resPrimeBlock N k, (resPrimeWeight N p) ^ 2 ≤
      (1 + 3 * ε) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
    have hpt : ∑ p ∈ resPrimeBlock N k, (resPrimeWeight N p) ^ 2 ≤
        (Real.log N * log₂ N / ((k : ℝ) ^ 2 * log₃ N)) * ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimeBlock hp).pos
      have hsub := (log_sub_log_of_mem_resPrimeBlock hN hk hp).1
      have hw_sq : (resPrimeWeight N p) ^ 2 =
          (Real.log N * log₂ N / log₃ N) * (p : ℝ)⁻¹ *
            ((Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)) ^ 2)⁻¹ := by
        rw [resPrimeWeight_def, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ Real.log N * log₂ N / log₃ N),
          ← Real.rpow_two ((p : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hp_pos.le]
        have heq : (-(1 / 2 : ℝ)) * 2 = -1 := by norm_num
        rw [heq, Real.rpow_neg_one, inv_pow]
      have hinv2 : ((Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)) ^ 2)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hk_pos) (pow_le_pow_left₀ hk_pos.le hsub.le 2)
      calc (resPrimeWeight N p) ^ 2
          = (Real.log N * log₂ N / log₃ N) * (p : ℝ)⁻¹ *
              ((Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)) ^ 2)⁻¹ := hw_sq
        _ ≤ (Real.log N * log₂ N / log₃ N) * (p : ℝ)⁻¹ * ((k : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (Real.log N * log₂ N / ((k : ℝ) ^ 2 * log₃ N)) * (p : ℝ)⁻¹ := by ring
    calc ∑ p ∈ resPrimeBlock N k, (resPrimeWeight N p) ^ 2
        ≤ (Real.log N * log₂ N / ((k : ℝ) ^ 2 * log₃ N)) * ((1 + 3 * ε) / log₂ N) :=
          hpt.trans (mul_le_mul_of_nonneg_left hblk_inv (by positivity))
      _ = (1 + 3 * ε) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
          field_simp [hlog2.ne', hk_pos.ne', hlog3.ne']
  have h2 : ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
      (1 + 3 * ε) * Real.sqrt (Real.log N / (log₂ N * log₃ N)) / (k : ℝ) := by
    have hpt : ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
        (Real.sqrt (Real.log N * log₂ N / log₃ N) / (k : ℝ)) *
          ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimeBlock hp).pos
      have hsub := (log_sub_log_of_mem_resPrimeBlock hN hk hp).1
      have hinv1 : (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹ ≤ (k : ℝ)⁻¹ :=
        inv_anti₀ hk_pos hsub.le
      have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have hpsi : resPrimeWeight N p / Real.sqrt (p : ℝ) =
          Real.sqrt (Real.log N * log₂ N / log₃ N) * (p : ℝ)⁻¹ *
            (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹ := by
        rw [resPrimeWeight_def, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]
        field_simp
        rw [Real.sq_sqrt hp_pos.le]
      calc resPrimeWeight N p / Real.sqrt (p : ℝ)
          = Real.sqrt (Real.log N * log₂ N / log₃ N) * (p : ℝ)⁻¹ *
              (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹ := hpsi
        _ ≤ Real.sqrt (Real.log N * log₂ N / log₃ N) * (p : ℝ)⁻¹ * (k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv1 (by positivity)
        _ = (Real.sqrt (Real.log N * log₂ N / log₃ N) / (k : ℝ)) * (p : ℝ)⁻¹ := by ring
    have hsq_eq : Real.sqrt (Real.log N * log₂ N / log₃ N) / log₂ N =
        Real.sqrt (Real.log N / (log₂ N * log₃ N)) := by
      calc Real.sqrt (Real.log N * log₂ N / log₃ N) / log₂ N
          = Real.sqrt (Real.log N * log₂ N / log₃ N) / Real.sqrt ((log₂ N) ^ 2) := by
            rw [Real.sqrt_sq hlog2.le]
        _ = Real.sqrt ((Real.log N * log₂ N / log₃ N) / (log₂ N) ^ 2) :=
            (Real.sqrt_div (by positivity) ((log₂ N) ^ 2)).symm
        _ = Real.sqrt (Real.log N / (log₂ N * log₃ N)) := by
            congr 1; field_simp [hlog2.ne']
    calc ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ)
        ≤ (Real.sqrt (Real.log N * log₂ N / log₃ N) / (k : ℝ)) * ((1 + 3 * ε) / log₂ N) :=
          hpt.trans (mul_le_mul_of_nonneg_left hblk_inv (by positivity))
      _ = (1 + 3 * ε) * (Real.sqrt (Real.log N * log₂ N / log₃ N) / log₂ N) / (k : ℝ) := by ring
      _ = (1 + 3 * ε) * Real.sqrt (Real.log N / (log₂ N * log₃ N)) / (k : ℝ) := by rw [hsq_eq]
  exact ⟨h1, h2⟩

private lemma sum_biUnion_le_sum_of_nonneg {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (t : ι → Finset κ) (g : κ → ℝ) (hg : ∀ x : κ, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hks]
    have hui := Finset.sum_union_inter (s₁ := t k) (s₂ := s.biUnion t) (f := g)
    have hinter : 0 ≤ ∑ x ∈ t k ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ ↦ hg x
    linarith

/-- **Truncated-support tail bound**: for $0 < \delta < 1 < a$ and every $C \in \mathbb{R}$,
the contribution to the resonator numerator from $n \in \mathcal{M} \setminus \mathcal{R}$ is at
most $(\log N)^{-C}$ times the full numerator for all sufficiently large $N$. -/
theorem resQuotient_non_resTruncPrimes_tail_le {a δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : 1 < a) (C : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ n ∈ resFullSupport δ N \ resTruncPrimes a δ N,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
        (Real.log N) ^ (-C) * ∑ n ∈ resFullSupport δ N,
          resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) := by
  classical
  -- Step 1: Choose `b = (a + 1) / 2 > 1` and verify the strict concavity gap `a log b - (b - 1)`.
  let b : ℝ := (a + 1) / 2
  have hb1 : 1 < b := by dsimp only [b]; linarith
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hlogb : (a - 1) / (a + 1) ≤ Real.log b := by
    have h := Real.one_sub_inv_le_log_of_pos hb0
    have heq : 1 - b⁻¹ = (a - 1) / (a + 1) := by dsimp only [b]; field_simp; ring
    linarith
  let c_gap : ℝ := (a - 1) ^ 2 / (2 * (a + 1))
  have hc_gap : 0 < c_gap := by positivity
  have hgap_main : c_gap ≤ a * Real.log b - (b - 1) := by
    have h1 : a * ((a - 1) / (a + 1)) ≤ a * Real.log b :=
      mul_le_mul_of_nonneg_left hlogb (by linarith : 0 ≤ a)
    have heq : a * ((a - 1) / (a + 1)) - (b - 1) = c_gap := by
      dsimp only [b, c_gap]; field_simp; ring
    linarith
  let ε : ℝ := c_gap / (12 * (b - 1))
  have hε : 0 < ε := by dsimp only [ε]; exact div_pos hc_gap (by linarith)
  have hε_bound : (b - 1) * (3 * ε) = c_gap / 4 := by
    dsimp only [ε]; field_simp [(by linarith : b - 1 ≠ 0)]; ring
  -- Step 2: Gather prime-reciprocal and iterated-logarithm asymptotic thresholds for `N`.
  obtain ⟨N_inv, hN_inv_eee, hN_inv⟩ := sum_resPrimes_inv_le_of_theta hε
  have hlim_sqrt : Tendsto (fun N : ℝ ↦
      (b - 1) * (1 + 3 * ε) * (log₂ N) ^ 2 * Real.sqrt (log₃ N / (Real.log N * log₂ N)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℝ ↦
        (b - 1) * (1 + 3 * ε) * ((log₂ N) ^ 4 / Real.sqrt (Real.log N))) atTop (𝓝 0) := by
      simpa using (tendsto_log2_pow_div_sqrt_log 4).const_mul ((b - 1) * (1 + 3 * ε))
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
      have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN)
      have hlog2 : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN)
      have hlog3 : 0 < log₃ N := log₃_pos_of_lt hN
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))] with N hN
      have hN' := exp_exp_one_lt_of_le hN
      have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
      have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN'
      have hlog3 : 0 < log₃ N := log₃_pos_of_lt hN'
      have h3_le : log₃ N ≤ log₂ N := (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog2)).trans
        (by linarith)
      have hsq_le : Real.sqrt (log₃ N / (Real.log N * log₂ N)) ≤
          (log₂ N) ^ 2 / Real.sqrt (Real.log N) := by
        rw [Real.sqrt_div (by linarith), Real.sqrt_mul hlogN.le]
        have hnum : Real.sqrt (log₃ N) ≤ (log₂ N) ^ 2 * Real.sqrt (log₂ N) := by
          calc Real.sqrt (log₃ N) ≤ Real.sqrt (log₂ N) := Real.sqrt_le_sqrt h3_le
            _ = 1 * Real.sqrt (log₂ N) := (one_mul _).symm
            _ ≤ (log₂ N) ^ 2 * Real.sqrt (log₂ N) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
        rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hlogN)
          (Real.sqrt_pos.mpr (zero_lt_one.trans hlog2))) (Real.sqrt_pos.mpr hlogN)]
        calc Real.sqrt (log₃ N) * Real.sqrt (Real.log N)
            ≤ ((log₂ N) ^ 2 * Real.sqrt (log₂ N)) * Real.sqrt (Real.log N) :=
              mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
          _ = (log₂ N) ^ 2 * (Real.sqrt (Real.log N) * Real.sqrt (log₂ N)) := by ring
      calc (b - 1) * (1 + 3 * ε) * (log₂ N) ^ 2 * Real.sqrt (log₃ N / (Real.log N * log₂ N))
          ≤ (b - 1) * (1 + 3 * ε) * (log₂ N) ^ 2 * ((log₂ N) ^ 2 / Real.sqrt (Real.log N)) := by
            gcongr
        _ = (b - 1) * (1 + 3 * ε) * ((log₂ N) ^ 4 / Real.sqrt (Real.log N)) := by ring
  have hlim_exp : Tendsto (fun N : ℝ ↦ (|C| + 1) * (log₂ N) ^ 4 / Real.log N) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_log2_pow_div_log 4).const_mul (|C| + 1)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hlim_sqrt.eventually_le_const (by positivity : 0 < c_gap / 4))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hlim_exp.eventually_le_const (by positivity : 0 < c_gap / 2))
  refine ⟨max N_inv (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_inv' : N_inv ≤ N := (le_max_left _ _).trans hN
  have hN_eee : Real.exp (Real.exp (Real.exp 1)) ≤ N := hN_inv_eee.trans hN_inv'
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN_eee
  have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN'
  have hlog2_pos : 0 < log₂ N := zero_lt_one.trans hlog2
  have hlog3 : 1 ≤ log₃ N := one_le_log₃_of_le hN_eee
  let K : ℕ := resMaxBlock δ N
  let S_full : ℝ := ∑ n ∈ resFullSupport δ N,
    resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))
  have hS_full_nn : 0 ≤ S_full := Finset.sum_nonneg fun n _ ↦ resNumerTerm_nonneg hN' n
  have hK_le : (K : ℝ) ≤ log₂ N := by
    have h1 : (K : ℝ) ≤ (log₂ N) ^ δ := by
      rw [show K = resMaxBlock δ N from rfl, resMaxBlock_def]
      exact Nat.floor_le (Real.rpow_nonneg hlog2_pos.le δ)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hlog2.le hδ1.le |>.trans_eq (Real.rpow_one _))
  -- Step 3: Bound each exceptional slice `resRk a δ N k` (`1 ≤ k ≤ K`) via Rankin weighting.
  have hblk_tail : ∀ k ∈ Finset.Icc 1 K,
      ∑ n ∈ resRk a δ N k,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
      Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) * S_full := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    let M_k : ℝ := a * Real.log N / ((k : ℝ) ^ 2 * log₃ N)
    let w : ℕ → ℝ := fun p ↦ if p ∈ resPrimeBlock N k then b else 1
    have hrankin : b ^ M_k * ∑ n ∈ resRk a δ N k,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ resFullSupport δ N, sqfreeMultR w n *
          (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) := by
      have hsub : resRk a δ N k ⊆ resFullSupport δ N := fun n hn ↦
        (mem_resRk_iff.mp hn).1
      calc b ^ M_k * ∑ n ∈ resRk a δ N k,
            resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))
          = ∑ n ∈ resRk a δ N k, b ^ M_k *
              (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ resRk a δ N k, sqfreeMultR w n *
              (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (resNumerTerm_nonneg hN' n)
            have hcard := (mem_resRk_iff.mp hn).2
            have hw_eq : sqfreeMultR w n = b ^ (n.primeFactors ∩ resPrimeBlock N k).card := by
              rw [sqfreeMultR_def, ite_eq_left (squarefree_of_mem_resFullSupport (hsub hn))]
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
                Finset.filter_mem_eq_inter]
            rw [hw_eq, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hb1.le hcard
        _ ≤ ∑ n ∈ resFullSupport δ N, sqfreeMultR w n *
              (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ ?_
            have hw_nn : 0 ≤ sqfreeMultR w n := by
              rw [sqfreeMultR_def]; split_ifs
              · exact Finset.prod_nonneg fun p _ ↦ by dsimp only [w]; split_ifs <;> linarith
              · exact le_rfl
            exact mul_nonneg hw_nn (resNumerTerm_nonneg hN' n)
    have hprod_le : ∑ n ∈ resFullSupport δ N, sqfreeMultR w n *
        (resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) ≤
        Real.exp ((b - 1) * ∑ p ∈ resPrimeBlock N k,
          ((resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ))) * S_full := by
      rw [sum_resFullSupport_numerator_weighted_eq_prod]
      have hS_prod : S_full = ∏ p ∈ resPrimes δ N,
          (1 + (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) :=
        sum_resFullSupport_numerator_eq_prod' δ N
      rw [hS_prod]
      have hblk_sub : resPrimeBlock N k ⊆ resPrimes δ N := fun p hp ↦
        mem_resPrimes.mpr ⟨k, hk, hp⟩
      have hexp_eq : Real.exp ((b - 1) * ∑ p ∈ resPrimeBlock N k,
          ((resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ))) =
          ∏ p ∈ resPrimes δ N, (if p ∈ resPrimeBlock N k then
            Real.exp ((b - 1) * ((resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)))
            else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hblk_sub, Finset.mul_sum,
          Real.exp_sum]
      rw [hexp_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hw_nn : 0 ≤ resPrimeWeight N p := (resPrimeWeight_pos_of_mem hN' hp).le
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
        by_cases hmem : p ∈ resPrimeBlock N k
        · dsimp only [w]; rw [ite_eq_left hmem]; positivity
        · dsimp only [w]; rw [ite_eq_right hmem]; positivity
      · by_cases hmem : p ∈ resPrimeBlock N k
        · dsimp only [w]; rw [ite_eq_left hmem, ite_eq_left hmem]
          have hw_pos := resPrimeWeight_pos_of_mem hN' hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
          let A : ℝ := (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)
          have hA : 0 ≤ A := by dsimp only [A]; positivity
          have hexp := Real.add_one_le_exp ((b - 1) * A)
          calc 1 + b * A = (1 + A) + (b - 1) * A := by ring
            _ ≤ (1 + A) + (b - 1) * A * (1 + A) := by nlinarith [show 0 ≤ (b - 1) * A by positivity]
            _ = (1 + ((b - 1) * A)) * (1 + A) := by ring
            _ ≤ Real.exp ((b - 1) * A) * (1 + A) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = Real.exp ((b - 1) * ((resPrimeWeight N p) ^ 2 +
                  resPrimeWeight N p / Real.sqrt (p : ℝ))) *
                  (1 + (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) := by
                dsimp only [A]; ring
        · dsimp only [w]; rw [ite_eq_right hmem, ite_eq_right hmem]
          linarith [sq_nonneg (resPrimeWeight N p)]
    have hpsi_bd := sum_resPrimeBlock_psi_sq_and_div_sqrt_le hN' hk1
      ((hN_inv δ N hδ0 hN_inv').1 k hk)
    have herr_2 : (b - 1) * ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
        (c_gap / 4) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
      have h1 := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      have h2 := mul_le_mul_of_nonneg_left hpsi_bd.2 (by linarith : 0 ≤ b - 1)
      have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      have hden_k : (k : ℝ) ≤ (log₂ N) ^ 2 :=
        hk_le_K.trans (hK_le.trans (by nlinarith : log₂ N ≤ (log₂ N) ^ 2))
      calc (b - 1) * ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ)
          ≤ (b - 1) * ((1 + 3 * ε) * Real.sqrt (Real.log N / (log₂ N * log₃ N)) / (k : ℝ)) := h2
        _ = ((b - 1) * (1 + 3 * ε) * (k : ℝ) * Real.sqrt (log₃ N / (Real.log N * log₂ N))) *
              (Real.log N / ((k : ℝ) ^ 2 * log₃ N)) := by
            rw [Real.sqrt_div hlogN.le, Real.sqrt_div (by linarith : 0 ≤ log₃ N),
              Real.sqrt_mul hlog2_pos.le, Real.sqrt_mul hlogN.le]
            have hsqN : Real.sqrt (Real.log N) ≠ 0 := (Real.sqrt_pos.mpr hlogN).ne'
            have hsq2 : Real.sqrt (log₂ N) ≠ 0 := (Real.sqrt_pos.mpr hlog2_pos).ne'
            have hsq3 : Real.sqrt (log₃ N) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            field_simp
            rw [Real.sq_sqrt hlogN.le, Real.sq_sqrt (by linarith : 0 ≤ log₃ N)]
            ring
        _ ≤ ((b - 1) * (1 + 3 * ε) * (log₂ N) ^ 2 * Real.sqrt (log₃ N / (Real.log N * log₂ N))) *
              (Real.log N / ((k : ℝ) ^ 2 * log₃ N)) := by
            gcongr
        _ ≤ (c_gap / 4) * (Real.log N / ((k : ℝ) ^ 2 * log₃ N)) := by
            gcongr
        _ = (c_gap / 4) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by ring
    have herr_1 : (b - 1) * ∑ p ∈ resPrimeBlock N k, (resPrimeWeight N p) ^ 2 ≤
        ((b - 1) + c_gap / 4) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
      calc (b - 1) * ∑ p ∈ resPrimeBlock N k, (resPrimeWeight N p) ^ 2
          ≤ (b - 1) * ((1 + 3 * ε) * Real.log N / ((k : ℝ) ^ 2 * log₃ N)) :=
            mul_le_mul_of_nonneg_left hpsi_bd.1 (by linarith)
        _ = ((b - 1) + (b - 1) * (3 * ε)) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by ring
        _ = ((b - 1) + c_gap / 4) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by rw [hε_bound]
    have hpow_b : b ^ M_k = Real.exp (a * Real.log b * Real.log N / ((k : ℝ) ^ 2 * log₃ N)) := by
      rw [Real.rpow_def_of_pos hb0]; congr 1; dsimp only [M_k]; ring
    have hexp_diff :
        (b - 1) * ∑ p ∈ resPrimeBlock N k,
            ((resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) -
          a * Real.log b * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤
        -(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) := by
      have h1 : (b - 1) * ∑ p ∈ resPrimeBlock N k,
            ((resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) ≤
          ((b - 1) + c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
        rw [Finset.sum_add_distrib, mul_add]
        calc _ ≤ ((b - 1) + c_gap / 4) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) +
              (c_gap / 4) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := add_le_add herr_1 herr_2
          _ = ((b - 1) + c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by ring
      have h2 : ((b - 1) + c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) -
          a * Real.log b * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤
          -(c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
        have hcoeff : (b - 1) + c_gap / 2 - a * Real.log b ≤ -(c_gap / 2) := by linarith
        calc _ = ((b - 1) + c_gap / 2 - a * Real.log b) *
              (Real.log N / ((k : ℝ) ^ 2 * log₃ N)) := by ring
          _ ≤ -(c_gap / 2) * (Real.log N / ((k : ℝ) ^ 2 * log₃ N)) :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = -(c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by ring
      have h3 : (c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) ≤
          (c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
        have hk_le : (k : ℝ) ≤ log₂ N := (by exact_mod_cast hkK : (k : ℝ) ≤ (K : ℝ)).trans hK_le
        gcongr
      have h3' : -(c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤
          -(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) := by
        calc -(c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N)
            = -((c_gap / 2) * Real.log N / ((k : ℝ) ^ 2 * log₃ N)) := by ring
          _ ≤ -((c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) := neg_le_neg h3
          _ = -(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) := by ring
      exact (sub_le_sub_right h1 _).trans (h2.trans h3')
    have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos hb0 M_k)).mpr (hrankin.trans hprod_le)
    refine hdiv.trans ?_
    rw [div_eq_mul_inv, mul_right_comm, hpow_b, ← Real.exp_neg, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hS_full_nn
    linarith
  -- Step 4: Sum the slice bounds over `1 ≤ k ≤ K` and compare with `(log N) ^ (-C)`.
  have hdiff_sub : resFullSupport δ N \ resTruncPrimes a δ N ⊆
      (Finset.Icc 1 K).biUnion (resRk a δ N) := by
    intro n hn
    rw [Finset.mem_sdiff, resTruncPrimes_eq_sdiff_biUnion_resRk] at hn
    by_contra hnot
    exact hn.2 (Finset.mem_sdiff.mpr ⟨hn.1, hnot⟩)
  have hbi_le : ∑ n ∈ (Finset.Icc 1 K).biUnion (resRk a δ N),
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ resRk a δ N k,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) :=
    sum_biUnion_le_sum_of_nonneg (Finset.Icc 1 K) (resRk a δ N)
      (fun n ↦ resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)))
      (resNumerTerm_nonneg hN')
  have hsum_tail : ∑ n ∈ resFullSupport δ N \ resTruncPrimes a δ N,
      resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
      (log₂ N) * Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) * S_full := by
    calc ∑ n ∈ resFullSupport δ N \ resTruncPrimes a δ N,
          resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))
        ≤ ∑ n ∈ (Finset.Icc 1 K).biUnion (resRk a δ N),
            resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun n _ _ ↦ resNumerTerm_nonneg hN' n
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ resRk a δ N k,
            resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) := hbi_le
      _ ≤ ∑ _k ∈ Finset.Icc 1 K,
            Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) * S_full :=
          Finset.sum_le_sum hblk_tail
      _ = ((Finset.Icc 1 K).card : ℝ) *
            (Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) * S_full) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (log₂ N) * Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) * S_full := by
          have hc : ((Finset.Icc 1 K).card : ℝ) ≤ (K : ℝ) := by rw [Nat.card_Icc]; simp
          calc ((Finset.Icc 1 K).card : ℝ) *
                (Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) * S_full)
              ≤ (log₂ N) * (Real.exp (-(c_gap / 2) * Real.log N /
                  ((log₂ N) ^ 2 * log₃ N)) * S_full) :=
                mul_le_mul_of_nonneg_right (hc.trans hK_le) (by positivity)
            _ = _ := by ring
  have hlog_pow : (log₂ N) * Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) ≤
      (Real.log N) ^ (-C) := by
    have hlog2_exp : log₂ N ≤ Real.exp (log₂ N) := by linarith [Real.add_one_le_exp (log₂ N)]
    have hpow_eq : (Real.log N) ^ (-C) = Real.exp (-C * log₂ N) := by
      rw [Real.rpow_def_of_pos hlogN, log₂_def]; ring_nf
    rw [hpow_eq]
    have hexp_le : log₂ N - (c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) ≤ -C * log₂ N := by
      have h2 := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      have h3_le : log₃ N ≤ log₂ N := (Real.log_le_sub_one_of_pos hlog2_pos).trans (by linarith)
      have hneg : C ≤ |C| := le_abs_self C
      have hbound1 : (|C| + 1) * log₂ N ≤ (c_gap / 2) * Real.log N / ((log₂ N) ^ 3) := by
        have h2' : (|C| + 1) * (log₂ N) ^ 4 ≤ (c_gap / 2) * Real.log N :=
          (div_le_iff₀ hlogN).mp h2
        rw [le_div_iff₀ (pow_pos hlog2_pos 3)]
        calc (|C| + 1) * log₂ N * (log₂ N) ^ 3 = (|C| + 1) * (log₂ N) ^ 4 := by ring
          _ ≤ (c_gap / 2) * Real.log N := h2'
      have hbound2 : (c_gap / 2) * Real.log N / ((log₂ N) ^ 3) ≤
          (c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) := by
        have hmul : (log₂ N) ^ 2 * log₃ N ≤ (log₂ N) ^ 3 := by
          calc (log₂ N) ^ 2 * log₃ N ≤ (log₂ N) ^ 2 * log₂ N := by gcongr
            _ = (log₂ N) ^ 3 := by ring
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
      have hmulC : (C + 1) * log₂ N ≤ (|C| + 1) * log₂ N :=
        mul_le_mul_of_nonneg_right (by linarith) hlog2_pos.le
      have hsub : (C + 1) * log₂ N ≤ (c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N) :=
        hmulC.trans (hbound1.trans hbound2)
      linarith [hsub]
    calc (log₂ N) * Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N))
        ≤ Real.exp (log₂ N) * Real.exp (-(c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) :=
          mul_le_mul_of_nonneg_right hlog2_exp (Real.exp_pos _).le
      _ = Real.exp (log₂ N - (c_gap / 2) * Real.log N / ((log₂ N) ^ 2 * log₃ N)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-C * log₂ N) := Real.exp_le_exp.mpr hexp_le
  exact hsum_tail.trans (mul_le_mul_of_nonneg_right hlog_pow hS_full_nn)

private lemma exp_sub_one_le_two_mul_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have hu_exp : u * Real.exp 1 ≤ 3 * u := by
    calc u * Real.exp 1 ≤ u * 3 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) hu0
      _ = 3 * u := by ring
  linarith

/-- **Small-divisor tail bound**: for $0 < \delta < 1$, $c > 0$, and every
$C \in \mathbb{R}$, the contribution to the resonator numerator from divisors $l \le n / N^c$ is
at most $(\log N)^{-C}$ times the full numerator for all sufficiently large $N$. -/
theorem resQuotient_small_divisor_tail_le {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c) (C : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ n ∈ resFullSupport δ N,
        resPsi δ N n * ∑ l ∈ n.divisors with (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c,
          resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
        (Real.log N) ^ (-C) * ∑ n ∈ resFullSupport δ N,
          resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) := by
  classical
  -- Step 1: Set up prime-reciprocal and iterated-logarithm thresholds for `α = (2 log₂ N)⁻¹`.
  obtain ⟨N_inv, hN_inv_eee, hN_inv⟩ :=
    sum_resPrimes_inv_le_of_theta (by norm_num : (0 : ℝ) < 1 / 3)
  have hlim1 : Tendsto (fun N : ℝ ↦
      ((log₂ N) ^ δ + 1 + log₂ N + log₃ N) / (2 * log₂ N)) atTop (𝓝 (1 / 2)) := by
    have hk : Tendsto (fun N : ℝ ↦ (log₂ N) ^ δ / log₂ N) atTop (𝓝 0) :=
      tendsto_log2_rpow_div_log2 hδ1
    have h1 : Tendsto (fun N : ℝ ↦ 1 / log₂ N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log₂_atTop
    have h3 : Tendsto (fun N : ℝ ↦ log₃ N / log₂ N) atTop (𝓝 0) :=
      (tendsto_log_div_self_atTop.comp tendsto_log₂_atTop).congr fun _ ↦ rfl
    have hsum : Tendsto (fun N : ℝ ↦
        ((log₂ N) ^ δ / log₂ N + 1 / log₂ N + 1 + log₃ N / log₂ N) / 2) atTop (𝓝 (1 / 2)) := by
      simpa using (((hk.add h1).add (tendsto_const_nhds (x := (1 : ℝ)))).add h3).div_const 2
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
    have h2_ne : log₂ N ≠ 0 := (zero_lt_one.trans (one_lt_log₂_of_lt hN)).ne'
    field_simp
  have hlim2 : Tendsto (fun N : ℝ ↦
      (2 * |C| * (log₂ N) ^ 2 / Real.log N) +
        (16 * Real.sqrt (log₂ N * log₃ N / Real.log N))) atTop (𝓝 0) := by
    have ha : Tendsto (fun N : ℝ ↦ 2 * |C| * ((log₂ N) ^ 2 / Real.log N)) atTop (𝓝 0) := by
      simpa using (tendsto_log2_pow_div_log 2).const_mul (2 * |C|)
    have hb : Tendsto (fun N : ℝ ↦ 16 * Real.sqrt (log₂ N * log₃ N / Real.log N)) atTop (𝓝 0) := by
      have h_in : Tendsto (fun N : ℝ ↦ log₂ N * log₃ N / Real.log N) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_log2_pow_div_log 2)
        · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))] with N hN
          have hN' := exp_exp_one_lt_of_le hN
          have hlogN := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
          have hlog2 := zero_lt_one.trans (one_lt_log₂_of_lt hN')
          have hlog3 := one_le_log₃_of_le hN
          positivity
        · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))] with N hN
          have hN' := exp_exp_one_lt_of_le hN
          have hlogN := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
          have hlog2 := zero_lt_one.trans (one_lt_log₂_of_lt hN')
          have h3_le : log₃ N ≤ log₂ N := (Real.log_le_sub_one_of_pos hlog2).trans (by linarith)
          refine div_le_div_of_nonneg_right ?_ hlogN.le
          rw [sq]
          exact mul_le_mul_of_nonneg_left h3_le hlog2.le
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h_in).const_mul 16
    simpa [mul_div_assoc] using ha.add hb
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hlim1.eventually_le_const (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim2.eventually_le_const hc)
  refine ⟨max N_inv (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_inv' : N_inv ≤ N := (le_max_left _ _).trans hN
  have hN_eee : Real.exp (Real.exp (Real.exp 1)) ≤ N := hN_inv_eee.trans hN_inv'
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN_eee
  have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN'
  have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN'
  have hlog2_pos : 0 < log₂ N := zero_lt_one.trans hlog2
  have hlog3 : 1 ≤ log₃ N := one_le_log₃_of_le hN_eee
  let α : ℝ := (2 * log₂ N)⁻¹
  have hα_pos : 0 < α := by positivity
  let S_full : ℝ := ∑ n ∈ resFullSupport δ N,
    resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))
  have hS_full_nn : 0 ≤ S_full := Finset.sum_nonneg fun n _ ↦ resNumerTerm_nonneg hN' n
  -- Step 2: Apply Rankin's trick `(N ^ c) ^ α ≤ (n / l) ^ α` and factor the Euler product.
  have hrankin : (N ^ c) ^ α * ∑ n ∈ resFullSupport δ N,
      resPsi δ N n * ∑ l ∈ n.divisors with (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c,
        resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) ≤
      ∑ n ∈ resFullSupport δ N, resPsi δ N n *
        ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) *
          ((n : ℝ) / (l : ℝ)) ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (resPsi_nonneg hN' n)
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_pos : 0 < l := Nat.pos_of_mem_divisors hl
    have hl_real : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
    have hterm_nn : 0 ≤ resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) :=
      mul_nonneg (resPsi_nonneg hN' l) (Real.sqrt_nonneg _)
    split_ifs with hle
    · have hNc_le : N ^ c ≤ (n : ℝ) / (l : ℝ) := (le_div_iff₀ hl_real).mpr
        (by linarith [(le_div_iff₀ (Real.rpow_pos_of_pos hN_pos c)).mp hle])
      have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos c).le hNc_le hα_pos.le
      calc (N ^ c) ^ α * (resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)))
          = (resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) * (N ^ c) ^ α := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hrpow hterm_nn
    · positivity
  have hprod_le : ∑ n ∈ resFullSupport δ N, resPsi δ N n *
      ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) *
        ((n : ℝ) / (l : ℝ)) ^ α ≤
      Real.exp (2 * ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ)) * S_full := by
    rw [sum_resFullSupport_numerator_ratio_rpow_eq_prod]
    have hS_prod : S_full = ∏ p ∈ resPrimes δ N,
        (1 + (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) :=
      sum_resFullSupport_numerator_eq_prod' δ N
    rw [hS_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hw := resPrimeWeight_pos_of_mem hN' hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      positivity
    · have hw := resPrimeWeight_pos_of_mem hN' hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      obtain ⟨k, hk, hp_blk⟩ := mem_resPrimes.mp hp
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ resMaxBlock δ N := (Finset.mem_Icc.mp hk).2
      have hlog_p : Real.log (p : ℝ) ≤ (log₂ N) ^ δ + 1 + log₂ N + log₃ N := by
        have hsub := (log_sub_log_of_mem_resPrimeBlock hN' hk1 hp_blk).2
        have hlog_eq : Real.log (Real.log N * log₂ N) = log₂ N + log₃ N := by
          rw [Real.log_mul hlogN.ne' hlog2_pos.ne', ← log₂_def, ← log₃_eq_log_log₂]
        have hk_le : (k : ℝ) ≤ (log₂ N) ^ δ :=
          (by exact_mod_cast hkK : (k : ℝ) ≤ (resMaxBlock δ N : ℝ)).trans
            (by rw [resMaxBlock_def]; exact Nat.floor_le (Real.rpow_nonneg hlog2_pos.le δ))
        linarith
      have hα_logp : α * Real.log (p : ℝ) ≤ 1 := by
        have h1 := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
        calc α * Real.log (p : ℝ) ≤ α * ((log₂ N) ^ δ + 1 + log₂ N + log₃ N) :=
              mul_le_mul_of_nonneg_left hlog_p hα_pos.le
          _ = ((log₂ N) ^ δ + 1 + log₂ N + log₃ N) / (2 * log₂ N) := by dsimp only [α]; ring
          _ ≤ 1 := h1
      have hα_nn : 0 ≤ α * Real.log (p : ℝ) := mul_nonneg hα_pos.le
        (Real.log_nonneg (by exact_mod_cast (prime_of_mem_resPrimes hp).one_le))
      have hpα_le : (p : ℝ) ^ α - 1 ≤ 2 := by
        rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) α]
        exact (exp_sub_one_le_two_mul_of_mem_Icc hα_nn hα_logp).trans (by linarith)
      let B : ℝ := 1 + (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)
      have hB1 : 1 ≤ B := by
        dsimp only [B]
        linarith [sq_nonneg (resPrimeWeight N p), div_nonneg hw.le (Real.sqrt_nonneg (p : ℝ))]
      have hadd : ((p : ℝ) ^ α - 1) * (resPrimeWeight N p / Real.sqrt (p : ℝ)) ≤
          (2 * (resPrimeWeight N p / Real.sqrt (p : ℝ))) * B := by
        calc ((p : ℝ) ^ α - 1) * (resPrimeWeight N p / Real.sqrt (p : ℝ))
            ≤ 2 * (resPrimeWeight N p / Real.sqrt (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hpα_le (by positivity)
          _ ≤ (2 * (resPrimeWeight N p / Real.sqrt (p : ℝ))) * B :=
              le_mul_of_one_le_right (by positivity) hB1
      calc 1 + (resPrimeWeight N p) ^ 2 + (p : ℝ) ^ α * resPrimeWeight N p / Real.sqrt (p : ℝ)
          = B + ((p : ℝ) ^ α - 1) * (resPrimeWeight N p / Real.sqrt (p : ℝ)) := by
            dsimp only [B]; ring
        _ ≤ B + (2 * (resPrimeWeight N p / Real.sqrt (p : ℝ))) * B := by linarith
        _ = B * (1 + 2 * (resPrimeWeight N p / Real.sqrt (p : ℝ))) := by ring
        _ ≤ B * Real.exp (2 * (resPrimeWeight N p / Real.sqrt (p : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (2 * (resPrimeWeight N p / Real.sqrt (p : ℝ)))])
              (by linarith)
        _ = Real.exp (2 * (resPrimeWeight N p / Real.sqrt (p : ℝ))) * B := mul_comm _ _
  -- Step 3: Bound `∑ p ∈ resPrimes δ N, resPrimeWeight N p / √p` over blocks `1 ≤ k ≤ K`.
  have hsum_psi : ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
      4 * Real.sqrt (Real.log N * log₃ N / log₂ N) := by
    let K : ℕ := resMaxBlock δ N
    have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hlog2.le hδ0.le)
    have hbi : ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) =
        ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ) :=
      Finset.sum_biUnion fun i _ j _ hij ↦ disjoint_resPrimeBlock N hij
    have hblk_sum : ∀ k ∈ Finset.Icc 1 K,
        ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
          2 * Real.sqrt (Real.log N / (log₂ N * log₃ N)) * (k : ℝ)⁻¹ := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hinv_k := (hN_inv δ N hδ0 hN_inv').1 k hk
      have hbd := (sum_resPrimeBlock_psi_sq_and_div_sqrt_le hN' hk1 hinv_k).2
      have hconst : (1 : ℝ) + 3 * (1 / 3 : ℝ) = 2 := by norm_num
      rw [hconst] at hbd
      calc ∑ p ∈ resPrimeBlock N k, resPrimeWeight N p / Real.sqrt (p : ℝ)
          ≤ 2 * Real.sqrt (Real.log N / (log₂ N * log₃ N)) / (k : ℝ) := hbd
        _ = 2 * Real.sqrt (Real.log N / (log₂ N * log₃ N)) * (k : ℝ)⁻¹ := by ring
    have hinv_sum : ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ 2 * log₃ N := by
      have hlogK : Real.log (K : ℝ) ≤ δ * log₃ N := by
        calc Real.log (K : ℝ) ≤ Real.log ((log₂ N) ^ δ) := Real.log_le_log (by exact_mod_cast hK1)
              (Nat.floor_le (Real.rpow_nonneg hlog2_pos.le δ))
          _ = δ * log₃ N := by rw [Real.log_rpow hlog2_pos, log₃_eq_log_log₂]
      calc ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ 1 + Real.log (K : ℝ) := sum_Icc_one_inv_le hK1
        _ ≤ 1 + δ * log₃ N := by linarith
        _ ≤ 2 * log₃ N := by nlinarith
    have hsq_eq : Real.sqrt (Real.log N / (log₂ N * log₃ N)) * log₃ N =
        Real.sqrt (Real.log N * log₃ N / log₂ N) := by
      calc Real.sqrt (Real.log N / (log₂ N * log₃ N)) * log₃ N
          = Real.sqrt (Real.log N / (log₂ N * log₃ N)) * Real.sqrt ((log₃ N) ^ 2) := by
            rw [Real.sqrt_sq (by linarith : 0 ≤ log₃ N)]
        _ = Real.sqrt ((Real.log N / (log₂ N * log₃ N)) * (log₃ N) ^ 2) :=
            (Real.sqrt_mul (by positivity) ((log₃ N) ^ 2)).symm
        _ = Real.sqrt (Real.log N * log₃ N / log₂ N) := by
            congr 1; field_simp [(by linarith : log₃ N ≠ 0)]
    calc ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 K, 2 * Real.sqrt (Real.log N / (log₂ N * log₃ N)) * (k : ℝ)⁻¹ :=
          hbi.symm ▸ Finset.sum_le_sum hblk_sum
      _ = 2 * Real.sqrt (Real.log N / (log₂ N * log₃ N)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * Real.sqrt (Real.log N / (log₂ N * log₃ N)) * (2 * log₃ N) :=
          mul_le_mul_of_nonneg_left hinv_sum (by positivity)
      _ = 4 * Real.sqrt (Real.log N * log₃ N / log₂ N) := by rw [← hsq_eq]; ring
  -- Step 4: Divide by `(N ^ c) ^ α` and compare exponents to obtain `(log N) ^ (-C)`.
  have hNc_eq : (N ^ c) ^ α = Real.exp (c * Real.log N / (2 * log₂ N)) := by
    rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hN_pos c),
      Real.log_rpow hN_pos]; dsimp only [α]; congr 1
  have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN_pos c) α)).mpr
    (hrankin.trans hprod_le)
  refine hdiv.trans ?_
  rw [div_eq_mul_inv, mul_right_comm, hNc_eq, ← Real.exp_neg, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ hS_full_nn
  have hexp_le : 2 * ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) +
      -(c * Real.log N / (2 * log₂ N)) ≤ -C * log₂ N := by
    have h2 := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hmul : 2 * |C| * (log₂ N) ^ 2 +
        16 * Real.sqrt (log₂ N * log₃ N / Real.log N) * Real.log N ≤ c * Real.log N := by
      have h2' := mul_le_mul_of_nonneg_right h2 hlogN.le
      calc 2 * |C| * (log₂ N) ^ 2 +
            16 * Real.sqrt (log₂ N * log₃ N / Real.log N) * Real.log N
          = (2 * |C| * (log₂ N) ^ 2 / Real.log N +
              16 * Real.sqrt (log₂ N * log₃ N / Real.log N)) * Real.log N := by
            field_simp [hlogN.ne']
        _ ≤ c * Real.log N := h2'
    have hsq_rel : Real.sqrt (Real.log N * log₃ N / log₂ N) * (2 * log₂ N) =
        2 * Real.sqrt (log₂ N * log₃ N / Real.log N) * Real.log N := by
      calc Real.sqrt (Real.log N * log₃ N / log₂ N) * (2 * log₂ N)
          = Real.sqrt (Real.log N * log₃ N / log₂ N) *
              (2 * Real.sqrt ((log₂ N) ^ 2)) := by rw [Real.sqrt_sq hlog2_pos.le]
        _ = 2 * (Real.sqrt (Real.log N * log₃ N / log₂ N) * Real.sqrt ((log₂ N) ^ 2)) := by ring
        _ = 2 * Real.sqrt ((Real.log N * log₃ N / log₂ N) * (log₂ N) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt ((log₂ N * log₃ N / Real.log N) * (Real.log N) ^ 2) := by
            congr 2; field_simp [hlog2_pos.ne', hlogN.ne']
        _ = 2 * (Real.sqrt (log₂ N * log₃ N / Real.log N) * Real.sqrt ((Real.log N) ^ 2)) := by
            rw [Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (log₂ N * log₃ N / Real.log N) * Real.log N := by
            rw [Real.sqrt_sq hlogN.le]; ring
    have hnegC : C ≤ |C| := le_abs_self C
    have hstep2 : 2 * C * (log₂ N) ^ 2 + 16 * Real.sqrt (Real.log N * log₃ N / log₂ N) * log₂ N ≤
        c * Real.log N := by
      have hC_le : 2 * C * (log₂ N) ^ 2 ≤ 2 * |C| * (log₂ N) ^ 2 := by
        nlinarith [sq_nonneg (log₂ N)]
      calc 2 * C * (log₂ N) ^ 2 + 16 * Real.sqrt (Real.log N * log₃ N / log₂ N) * log₂ N
          ≤ 2 * |C| * (log₂ N) ^ 2 +
              8 * (Real.sqrt (Real.log N * log₃ N / log₂ N) * (2 * log₂ N)) := by linarith
        _ = 2 * |C| * (log₂ N) ^ 2 +
              16 * Real.sqrt (log₂ N * log₃ N / Real.log N) * Real.log N := by
            rw [hsq_rel]; ring
        _ ≤ c * Real.log N := hmul
    have hdiv2 : C * log₂ N + 8 * Real.sqrt (Real.log N * log₃ N / log₂ N) ≤
        c * Real.log N / (2 * log₂ N) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * log₂ N)]
      calc (C * log₂ N + 8 * Real.sqrt (Real.log N * log₃ N / log₂ N)) * (2 * log₂ N)
          = 2 * C * (log₂ N) ^ 2 + 16 * Real.sqrt (Real.log N * log₃ N / log₂ N) * log₂ N := by
            ring
        _ ≤ c * Real.log N := hstep2
    linarith
  have hexp_le' : Real.exp (2 * ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) +
      -(c * Real.log N / (2 * log₂ N))) ≤ Real.exp (-C * log₂ N) :=
    Real.exp_le_exp.mpr hexp_le
  exact hexp_le'.trans_eq (by rw [Real.rpow_def_of_pos hlogN, log₂_def]; ring_nf)

/-- **Combined long-resonator lower bound**: for $0 < \delta < 1 < a < 1/\delta$, $c > 0$, and
$\eta > 0$, for all sufficiently large $N$ the truncated resonator $\mathcal{R}$ satisfies
$|\mathcal{R}| \le N$, positive truncated $\ell^2$ mass, and the truncated divisor ratio lower bound
$\ge \exp\bigl((\delta - \eta)\sqrt{\frac{\log N \log_3 N}{\log_2 N}}\bigr)$. -/
theorem resTruncPrimes_resonator_lower_bound {a δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : 1 < a) (haδ : a < 1 / δ) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ((resTruncPrimes a δ N).card : ℝ) ≤ N ∧
      0 < ∑ n ∈ resTruncPrimes a δ N, (resPsi δ N n) ^ 2 ∧
      Real.exp ((δ - η) * Real.sqrt (Real.log N * log₃ N / log₂ N)) ≤
        (∑ n ∈ resTruncPrimes a δ N,
          resPsi δ N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ c < (Nat.cast l : ℝ),
            resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) /
        (∑ n ∈ resTruncPrimes a δ N, (resPsi δ N n) ^ 2) := by
  -- Step 1: Collect asymptotic thresholds from cardinality, quotient lower bound, and both tails.
  obtain ⟨N₁, hN₁⟩ := resTruncPrimes_card_le hδ0 hδ1 ha haδ
  obtain ⟨N₂, hN₂⟩ := resQuotient_ge_exp a hδ0 hδ1 (η / 2) (half_pos hη)
  obtain ⟨N₃, hN₃⟩ := resQuotient_non_resTruncPrimes_tail_le hδ0 hδ1 ha 1
  obtain ⟨N₄, hN₄⟩ := resQuotient_small_divisor_tail_le hδ0 hδ1 hc 1
  have hlim : Tendsto (fun N : ℝ ↦
      (η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hη) tendsto_sqrt_log_mul_log₃_div_log₂
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (Real.log 2))
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop 4)
  refine ⟨max (Real.exp (Real.exp (Real.exp 1)))
    (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆))))), fun N hN ↦ ?_⟩
  have hN_eee : Real.exp (Real.exp (Real.exp 1)) ≤ N := (le_max_left _ _).trans hN
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN_eee
  have h1 : ((resTruncPrimes a δ N).card : ℝ) ≤ N :=
    hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have h2_ge := hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN)))
  have h3_le := hN₃ N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have h4_le := hN₄ N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))
  have h5_ge : Real.log 2 ≤ (η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N) :=
    hN₅ N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))
  have h6_ge : 4 ≤ Real.log N :=
    hN₆ N ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))
  -- Step 2: Verify denominator positivity (`1 ∈ resTruncPrimes`) and upper comparison to `M`.
  have hden_pos : 0 < ∑ n ∈ resTruncPrimes a δ N, (resPsi δ N n) ^ 2 := by
    have h1_mem : 1 ∈ resTruncPrimes a δ N := one_mem_resTruncPrimes (zero_lt_one.trans ha) hN'
    have h1_le := Finset.single_le_sum (f := fun n ↦ (resPsi δ N n) ^ 2)
      (fun _ _ ↦ sq_nonneg _) h1_mem
    rw [resPsi_one] at h1_le
    linarith
  have hden_le : ∑ n ∈ resTruncPrimes a δ N, (resPsi δ N n) ^ 2 ≤
      ∑ n ∈ resFullSupport δ N, (resPsi δ N n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (resTruncPrimes_subset_resFullSupport a δ N)
      fun _ _ _ ↦ sq_nonneg _
  -- Step 3: Subtract both `(log N)⁻¹ ≤ 1/4` tails to retain `(1/2) * S_full` on large divisors.
  let S_full : ℝ := ∑ n ∈ resFullSupport δ N,
    resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))
  have hS_full_nn : 0 ≤ S_full := Finset.sum_nonneg fun n _ ↦ resNumerTerm_nonneg hN' n
  have hlog_inv : (Real.log N) ^ (-(1 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one]
    exact (inv_anti₀ (by norm_num) h6_ge).trans (by norm_num)
  have hnum_split :
      (∑ n ∈ resFullSupport δ N \ resTruncPrimes a δ N,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) +
      (∑ n ∈ resTruncPrimes a δ N,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) = S_full :=
    Finset.sum_sdiff (resTruncPrimes_subset_resFullSupport a δ N)
  have hdiv_split :
      (∑ n ∈ resTruncPrimes a δ N,
        resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) ≤
      (∑ n ∈ resTruncPrimes a δ N,
        resPsi δ N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ c < (Nat.cast l : ℝ),
          resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) +
      (∑ n ∈ resFullSupport δ N,
        resPsi δ N n * ∑ l ∈ n.divisors with (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c,
          resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) := by
    have hsplit_R : ∑ n ∈ resTruncPrimes a δ N,
          resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) =
        (∑ n ∈ resTruncPrimes a δ N,
          resPsi δ N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ c < (Nat.cast l : ℝ),
            resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) +
        (∑ n ∈ resTruncPrimes a δ N,
          resPsi δ N n * ∑ l ∈ n.divisors with (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c,
            resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_add]
      congr 1
      have hfn := Finset.sum_filter_add_sum_filter_not n.divisors
        (fun l : ℕ ↦ (n : ℝ) / N ^ c < (Nat.cast l : ℝ))
        (fun l : ℕ ↦ resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)))
      have hnot : (n.divisors.filter fun l ↦ ¬ ((n : ℝ) / N ^ c < (Nat.cast l : ℝ))) =
          (n.divisors.filter fun l ↦ (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c) := by
        ext l; simp [not_lt]
      rw [hnot] at hfn
      exact hfn.symm
    have hsub_le : (∑ n ∈ resTruncPrimes a δ N,
          resPsi δ N n * ∑ l ∈ n.divisors with (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c,
            resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) ≤
        (∑ n ∈ resFullSupport δ N,
          resPsi δ N n * ∑ l ∈ n.divisors with (Nat.cast l : ℝ) ≤ (n : ℝ) / N ^ c,
            resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (resTruncPrimes_subset_resFullSupport a δ N)
        fun n _ _ ↦ mul_nonneg (resPsi_nonneg hN' n)
          (Finset.sum_nonneg fun l _ ↦ mul_nonneg (resPsi_nonneg hN' l) (Real.sqrt_nonneg _))
    linarith
  have hnum_ge : (1 / 2 : ℝ) * S_full ≤ ∑ n ∈ resTruncPrimes a δ N,
      resPsi δ N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ c < (Nat.cast l : ℝ),
        resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ)) := by
    have ht3 : (Real.log N) ^ (-(1 : ℝ)) * S_full ≤ (1 / 4 : ℝ) * S_full :=
      mul_le_mul_of_nonneg_right hlog_inv hS_full_nn
    linarith
  -- Step 4: Divide by the truncated denominator and absorb `1/2` into `η / 2`.
  have hquot_ge : (1 / 2 : ℝ) * resQuotient a δ N ≤
      (∑ n ∈ resTruncPrimes a δ N,
        resPsi δ N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ c < (Nat.cast l : ℝ),
          resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) /
      (∑ n ∈ resTruncPrimes a δ N, (resPsi δ N n) ^ 2) := by
    have hfull_den_pos := sum_resFullSupport_resPsi_sq_pos δ N
    have hS_full_eq : S_full = ∑ n ∈ resFullSupport δ N,
        resPsi δ N n / Real.sqrt (n : ℝ) * ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.sqrt_div (Nat.cast_nonneg l) (n : ℝ)]
      ring
    calc (1 / 2 : ℝ) * resQuotient a δ N
        = ((1 / 2 : ℝ) * S_full) / (∑ n ∈ resFullSupport δ N, (resPsi δ N n) ^ 2) := by
          rw [resQuotient_def, ← hS_full_eq]; ring
      _ ≤ (∑ n ∈ resTruncPrimes a δ N,
            resPsi δ N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ c < (Nat.cast l : ℝ),
              resPsi δ N l * Real.sqrt ((l : ℝ) / (n : ℝ))) /
            (∑ n ∈ resFullSupport δ N, (resPsi δ N n) ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge hfull_den_pos.le
      _ ≤ _ :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  have hexp_half : Real.exp ((δ - η) * Real.sqrt (Real.log N * log₃ N / log₂ N)) ≤
      (1 / 2 : ℝ) * resQuotient a δ N := by
    have hlog2_exp : Real.exp (-(η / 2 * Real.sqrt (Real.log N * log₃ N / log₂ N))) ≤ 1 / 2 := by
      have hneg : -(η / 2 * Real.sqrt (Real.log N * log₃ N / log₂ N)) ≤ -Real.log 2 := by linarith
      calc Real.exp (-(η / 2 * Real.sqrt (Real.log N * log₃ N / log₂ N)))
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hneg
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    calc Real.exp ((δ - η) * Real.sqrt (Real.log N * log₃ N / log₂ N))
        = Real.exp (-(η / 2 * Real.sqrt (Real.log N * log₃ N / log₂ N))) *
            Real.exp ((δ - η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * resQuotient a δ N :=
          mul_le_mul hlog2_exp h2_ge (Real.exp_pos _).le (by norm_num)
  exact ⟨h1, hden_pos, hexp_half.trans hquot_ge⟩

-- Non-vacuity check at `(a, δ, c, η) = (3/2, 1/2, 1/4, 1/8)` (with exponent `δ - η = 3/8`).
example :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ((resTruncPrimes (3 / 2) (1 / 2) N).card : ℝ) ≤ N ∧
      0 < ∑ n ∈ resTruncPrimes (3 / 2) (1 / 2) N, (resPsi (1 / 2) N n) ^ 2 ∧
      Real.exp ((3 / 8 : ℝ) * Real.sqrt (Real.log N * log₃ N / log₂ N)) ≤
        (∑ n ∈ resTruncPrimes (3 / 2) (1 / 2) N,
          resPsi (1 / 2) N n * ∑ l ∈ n.divisors with (n : ℝ) / N ^ (1 / 4 : ℝ) < (Nat.cast l : ℝ),
            resPsi (1 / 2) N l * Real.sqrt ((l : ℝ) / (n : ℝ))) /
        (∑ n ∈ resTruncPrimes (3 / 2) (1 / 2) N, (resPsi (1 / 2) N n) ^ 2) := by
  have h := resTruncPrimes_resonator_lower_bound (a := 3 / 2) (δ := 1 / 2) (c := 1 / 4) (η := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) - 1 / 8 = 3 / 8 by norm_num] at h
  exact h

end MainAsymptotics

end PaperLib.AnalyticNumberTheory
