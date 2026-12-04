/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.ArithmeticFunction.IteratedTotient
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.MultiplicativeUpperBound
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.Sieve.TypeIIPerron

/-!
# EGPS Prime-Divisibility Tail Bounds for Iterated Euler Totients

This module proves the upper- and lower-tail prime-divisibility estimates for iterated Euler
totients $\varphi^{[k]}(n)$ (`Nat.totient^[k] n`) from Erdős–Granville–Pomerance–Spiro (1990),
unconditionally under standard Lean axioms:

1. **Upper tail for large prime divisors**: via Brun–Titchmarsh progression reciprocal sums and
   induction on $k$, bounds $\sum_{n=1}^{N} \sum_{p \mid \varphi^{[k]}(n),\, p > y} 1 / p$.
2. **Lower tail for missing small prime divisors**: via Siegel–Walfisz (base case $j = 1$),
   dyadic Bombieri–Vinogradov + Brun–Titchmarsh + Cauchy–Schwarz (inductive step $j \to j + 1$),
   and the Halberstam–Richert multiplicative upper bound, shows that for every $k \ge 1$,
   $0 < \delta < 1$, and prime $q \le (\log \log N)^{k - \delta}$,
   $\#\{1 \le n \le N : q \nmid \varphi^{[k]}(n)\} / N
   \le N^{-1/2} + C_1 \exp(-c (\log \log N)^\delta)$.

## Main results

- `PaperLib.Nat.sum_inv_prime_gt_dvd_totient_iterate_le`: Brun–Titchmarsh upper-tail bound on
  reciprocals of large prime divisors of $\varphi^{[k]}(n)$.
- `PaperLib.Nat.exists_card_not_prime_dvd_totient_iterate_le`: Bombieri–Vinogradov and
  Halberstam–Richert lower-tail bound on integers $n \le N$ with $q \nmid \varphi^{[k]}(n)$.

## Implementation notes

Corresponds 1-to-1
(`\label{subsec:af-iterated-totient-tail-bounds}`).

## References

* P. Erdős, A. Granville, C. Pomerance, and C. Spiro, *On the normal behavior of the iterates of
  some arithmetic functions*, in *Analytic Number Theory* (Allerton Park, IL, 1989),
  *Progr. Math.* **85**, Birkhäuser Boston, 1990, pp. 165–204, `doi:10.1007/978-1-4612-3464-7_13`
  (`MR1084181`).
* H. Halberstam and H.-E. Richert, *Sieve Methods*, London Math. Soc. Monogr. **4**, Academic
  Press, 1974.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  *Grad. Stud. Math.* **163**, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.

## Tags

Euler totient, iterated totient, Brun-Titchmarsh, Bombieri-Vinogradov, Halberstam-Richert
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.Nat

section PrimeDivisibilityBounds

private lemma egps_iterate_totient_dvd_of_dvd {a b : ℕ} (hab : a ∣ b) (m : ℕ) :
    Nat.totient^[m] a ∣ Nat.totient^[m] b := by
  induction m with
  | zero => exact hab
  | succ m ih =>
    simpa only [Function.iterate_succ_apply'] using Nat.totient_dvd_of_dvd ih

private lemma egps_prime_dvd_iterate_totient_succ_of_dvd_sub_one {j q r p : ℕ}
    (hp : p.Prime) (hrp : r ∣ p - 1) (hqr : q ∣ Nat.totient^[j] r) :
    q ∣ Nat.totient^[j + 1] p := by
  rw [Function.iterate_succ_apply, Nat.totient_prime hp]
  exact hqr.trans (egps_iterate_totient_dvd_of_dvd hrp j)

private lemma egps_one_le_log_log {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    1 ≤ Real.log (Real.log x) := by
  have h1 : Real.exp 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1

private lemma egps_card_prime_dvd_iterate_totient_le {N : ℕ}
    (hNee : Real.exp (Real.exp 1) ≤ (N : ℝ)) :
    ∀ (k q : ℕ), q.Prime →
      (((Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k] n)).card : ℝ) ≤
        (N : ℝ) / (q : ℝ) * (220 * Real.log (Real.log (N : ℝ))) ^ k := by
  have hll : 1 ≤ Real.log (Real.log (N : ℝ)) := egps_one_le_log_log hNee
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := (Real.exp_pos _).le.trans hNee
  intro k
  induction k with
  | zero =>
    intro q hq
    simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    have hcard : ((Icc 1 N).filter (fun n ↦ q ∣ n)).card ≤ N / q := by
      have hsub : (Icc 1 N).filter (fun n ↦ q ∣ n) ⊆ (Icc 1 (N / q)).image (q * ·) := by
        intro n hn
        rcases mem_filter.mp hn with ⟨hnI, ⟨m, rfl⟩⟩
        rcases mem_Icc.mp hnI with ⟨hm1, hmN⟩
        exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨by nlinarith [hq.pos],
          (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)⟩, rfl⟩
      exact (card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    exact (Nat.cast_le.mpr hcard).trans (Nat.cast_div_le)
  | succ k ih =>
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    have hsub : (Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k + 1] n) ⊆
        (Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k] n) ∪
          (Nat.primesCongrOne q (N : ℝ)).biUnion
            (fun p ↦ (Icc 1 N).filter (fun n ↦ p ∣ Nat.totient^[k] n)) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hdvd⟩
      have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
      have hnN : n ≤ N := (mem_Icc.mp hnI).2
      have hm_ne : Nat.totient^[k] n ≠ 0 := (Nat.totient_iterate_pos hn1 k).ne'
      rw [Function.iterate_succ_apply'] at hdvd
      rcases (Nat.prime_dvd_totient_iff hm_ne hq).mp hdvd with hq2m | ⟨p, hp_mem, hqp⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hnI, (dvd_pow_self q two_ne_zero).trans hq2m⟩)
      · have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd : p ∣ Nat.totient^[k] n := Nat.dvd_of_mem_primeFactors hp_mem
        have hp_le : p ≤ N :=
          (Nat.le_of_dvd (Nat.totient_iterate_pos hn1 k) hp_dvd).trans
            ((Nat.totient_iterate_le_self k n).trans hnN)
        have hmod : p ≡ 1 [MOD q] :=
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_pr, hqp⟩).modEq
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, Nat.mem_primesCongrOne_iff.mpr ⟨hp_pr, by exact_mod_cast hp_le, hmod⟩,
            mem_filter.mpr ⟨hnI, hp_dvd⟩⟩)
    have hcard_le :
        (((Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k + 1] n)).card : ℝ) ≤
          (((Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k] n)).card : ℝ) +
            ∑ p ∈ Nat.primesCongrOne q (N : ℝ),
              (((Icc 1 N).filter (fun n ↦ p ∣ Nat.totient^[k] n)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    have hbt : ∑ p ∈ Nat.primesCongrOne q (N : ℝ), (1 / (p : ℝ)) ≤
        109 * (Real.log (Real.log (N : ℝ)) / (q.totient : ℝ)) := by
      have h := Nat.sum_inv_primesMod_gt_le hq.one_le 1 hNee
      rwa [Nat.primesMod_one_right, Nat.primesCongrOne_filter_gt] at h
    have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]; linarith
    have hbt2 : ∑ p ∈ Nat.primesCongrOne q (N : ℝ), (1 / (p : ℝ)) ≤
        218 * Real.log (Real.log (N : ℝ)) / (q : ℝ) := by
      refine hbt.trans ?_
      rw [show 218 * Real.log (Real.log (N : ℝ)) / (q : ℝ) =
        109 * (Real.log (Real.log (N : ℝ)) / ((q : ℝ) / 2)) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by linarith) (by linarith) htot_ge) (by norm_num)
    set M : ℝ := (220 * Real.log (Real.log (N : ℝ))) ^ k
    have hM_nn : 0 ≤ M := by positivity
    calc (((Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k + 1] n)).card : ℝ)
        ≤ (N : ℝ) / (q : ℝ) * M +
            ∑ p ∈ Nat.primesCongrOne q (N : ℝ), ((N : ℝ) / (p : ℝ) * M) :=
          hcard_le.trans (_root_.add_le_add (ih q hq)
            (sum_le_sum fun p hp ↦ ih p (Nat.mem_primesCongrOne_iff.mp hp).1))
      _ = (N : ℝ) * M * (1 / (q : ℝ) + ∑ p ∈ Nat.primesCongrOne q (N : ℝ), (1 / (p : ℝ))) := by
          rw [mul_add, mul_sum]; congr 1
          · ring
          · exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (N : ℝ) * M * (1 / (q : ℝ) + 218 * Real.log (Real.log (N : ℝ)) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (_root_.add_le_add le_rfl hbt2) (mul_nonneg hNpos hM_nn)
      _ ≤ (N : ℝ) * M * (220 * Real.log (Real.log (N : ℝ)) / (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hNpos hM_nn)
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = (N : ℝ) / (q : ℝ) * (220 * Real.log (Real.log (N : ℝ))) ^ (k + 1) := by
          dsimp [M]; rw [pow_succ]; ring

/-- **EGPS upper-tail prime divisibility bound for iterated totients**:
for every $k \in \mathbb{N}$, $N \ge e^e$, and $y > e$,
$$\sum_{n = 1}^{N} \sum_{\substack{q \mid \varphi^{[k]}(n) \\ q > y}} \frac{1}{q}
  \le N (220 \log \log N)^k \cdot \frac{4 \log 4}{y \log y}.$$ -/
theorem sum_inv_prime_gt_dvd_totient_iterate_le {k N : ℕ}
    (hNee : Real.exp (Real.exp 1) ≤ (N : ℝ)) {y : ℝ} (hy : Real.exp 1 < y) :
    (∑ n ∈ Icc 1 N, ∑ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y < (q : ℝ)),
        (1 / (q : ℝ))) ≤
      (N : ℝ) * (220 * Real.log (Real.log (N : ℝ))) ^ k *
        (4 * Real.log 4 / (y * Real.log y)) := by
  let Q := (Nat.primesLE N).filter (fun q : ℕ ↦ y < (q : ℝ))
  have hswap :
      (∑ n ∈ Icc 1 N, ∑ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y < (q : ℝ)),
          (1 / (q : ℝ))) =
        ∑ q ∈ Q, (1 / (q : ℝ)) *
          (((Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k] n)).card : ℝ) := by
    have hinner : ∀ n ∈ Icc 1 N,
        (∑ q ∈ (Nat.totient^[k] n).primeFactors.filter (fun q : ℕ ↦ y < (q : ℝ)), (1 / (q : ℝ))) =
          ∑ q ∈ Q, if q ∣ Nat.totient^[k] n then (1 / (q : ℝ)) else 0 := fun n hn ↦ by
      rw [← sum_filter]; congr 1; ext q
      simp only [Q, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      have hm_pos := Nat.totient_iterate_pos (mem_Icc.mp hn).1 k
      have hm_le := (Nat.totient_iterate_le_self k n).trans (mem_Icc.mp hn).2
      exact ⟨fun ⟨⟨hq, hdvd, _⟩, hgt⟩ ↦
          ⟨⟨⟨(Nat.le_of_dvd hm_pos hdvd).trans hm_le, hq⟩, hgt⟩, hdvd⟩,
        fun ⟨⟨⟨_, hq⟩, hgt⟩, hdvd⟩ ↦ ⟨⟨hq, hdvd, hm_pos.ne'⟩, hgt⟩⟩
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hQ_sq : ∑ q ∈ Q, (1 / (q : ℝ) ^ 2) ≤ 4 * Real.log 4 / (y * Real.log y) := by
    have heq : ∑ q ∈ Q, (1 / (q : ℝ) ^ 2) =
        ∑ q ∈ Q, if q.Prime ∧ y < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 :=
      sum_congr rfl fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, hgt⟩
        simp [(Nat.mem_primesLE.mp hqP).2, hgt]
    exact (heq ▸ (EulerProduct.summable_prime_gt_one_div_sq y).sum_le_tsum Q
      fun _ _ ↦ by split_ifs <;> positivity).trans (EulerProduct.tsum_prime_gt_one_div_sq_le hy)
  rw [hswap]
  have hcoeff_nn : 0 ≤ (N : ℝ) * (220 * Real.log (Real.log (N : ℝ))) ^ k := by
    have := egps_one_le_log_log hNee; positivity
  calc ∑ q ∈ Q, (1 / (q : ℝ)) * (((Icc 1 N).filter (fun n ↦ q ∣ Nat.totient^[k] n)).card : ℝ)
      ≤ ∑ q ∈ Q, (1 / (q : ℝ)) *
          ((N : ℝ) / (q : ℝ) * (220 * Real.log (Real.log (N : ℝ))) ^ k) :=
        sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (egps_card_prime_dvd_iterate_totient_le hNee k q
            (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2) (by positivity)
    _ = (N : ℝ) * (220 * Real.log (Real.log (N : ℝ))) ^ k * ∑ q ∈ Q, (1 / (q : ℝ) ^ 2) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ_sq hcoeff_nn

private lemma egps_sum_Icc_inv_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ m ∈ Icc a b, (1 / (m : ℝ)) := by
  have htele : ∑ m ∈ Icc a b, Real.log ((m + 1 : ℝ) / (m : ℝ)) =
      Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Nat.cast_add, Nat.cast_one]
    | succ b hle ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hb0 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hb2 : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp [ha0.ne', hb0.ne']
  have hstep : ∀ m ∈ Icc a b, Real.log ((m + 1 : ℝ) / (m : ℝ)) ≤ 1 / (m : ℝ) := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha.trans (mem_Icc.mp hm).1
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1 : ℝ) / (m : ℝ) by positivity)
    rwa [show (m + 1 : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) by
      field_simp [(by linarith : (m : ℝ) ≠ 0)]; ring] at this
  exact htele ▸ sum_le_sum hstep

private lemma egps_sum_Icc_inv_pow_five_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ m ∈ Icc a b, (1 / ((m + 1 : ℝ) ^ 5))) ≤ 1 / ((a - 1 : ℕ) : ℝ) ^ 4 := by
  have ha1 : (1 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
  have htele : ∑ m ∈ Icc a b, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
    by_cases hab : a ≤ b
    · have hsum : ∑ m ∈ Icc a b, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          1 / (a : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hle ih => rw [sum_Icc_succ_top (by omega), ih]; ring
      rw [hsum]
      have : 1 / (a : ℝ) ≤ 1 / ((a - 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (by omega : a - 1 ≤ a))
      linarith [show (0 : ℝ) ≤ 1 / ((b + 1 : ℕ) : ℝ) by positivity]
    · rw [Icc_eq_empty hab, sum_empty]; positivity
  have hstep : ∀ m ∈ Icc a b,
      1 / ((m + 1 : ℝ) ^ 5) ≤
        (1 / ((a - 1 : ℕ) : ℝ) ^ 3) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    have hma : a ≤ m := (mem_Icc.mp hm).1
    have hma_r : ((a - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : a - 1 ≤ m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := ha1.trans hma_r
    rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * (m + 1 : ℝ)) by
      push_cast; field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 1 ≠ 0)]; ring]
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : ((a - 1 : ℕ) : ℝ) ^ 3 ≤ (m + 1 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (m : ℝ) * (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by nlinarith
    calc ((a - 1 : ℕ) : ℝ) ^ 3 * ((m : ℝ) * (m + 1 : ℝ))
        ≤ (m + 1 : ℝ) ^ 3 * (m + 1 : ℝ) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (m + 1 : ℝ) ^ 5 := by ring
  calc ∑ m ∈ Icc a b, (1 / ((m + 1 : ℝ) ^ 5))
      ≤ ∑ m ∈ Icc a b, (1 / ((a - 1 : ℕ) : ℝ) ^ 3) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
        sum_le_sum hstep
    _ = (1 / ((a - 1 : ℕ) : ℝ) ^ 3) * ∑ m ∈ Icc a b, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
        (mul_sum _ _ _).symm
    _ ≤ (1 / ((a - 1 : ℕ) : ℝ) ^ 3) * (1 / ((a - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left htele (by positivity)
    _ = 1 / ((a - 1 : ℕ) : ℝ) ^ 4 := by ring

private lemma egps_dyadic_union_sum_le {M₁ M₂ : ℕ} {T₀ X : ℝ} {S : Finset ℕ}
    (hT₀_lt_pow : ∀ m ∈ Icc M₁ M₂, T₀ < (2 : ℝ) ^ m)
    (hpow_le_X : ∀ m ∈ Icc M₁ M₂, (2 : ℝ) ^ (m + 1) ≤ X) :
    (∑ m ∈ Icc M₁ M₂, ∑ r ∈ S,
        ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (r : ℤ)]), (1 / (p : ℝ))) ≤
      ∑ r ∈ S, ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ T₀ < (p : ℝ) ∧ r ∣ p - 1),
        (1 / (p : ℝ)) := by
  rw [sum_comm]; refine sum_le_sum fun r _ ↦ ?_
  have hdisj : Set.PairwiseDisjoint (Icc M₁ M₂ : Set ℕ) fun m ↦
      (Ioc (2 ^ m) (2 ^ (m + 1))).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (r : ℤ)]) := by
    intro m₁ _ m₂ _ hne; refine disjoint_left.mpr fun p h1 h2 ↦ ?_
    have hi1 := mem_Ioc.mp (mem_filter.mp h1).1; have hi2 := mem_Ioc.mp (mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt); omega
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt); omega
  rw [← sum_biUnion hdisj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p)
  intro p hp; rcases mem_biUnion.mp hp with ⟨m, hm, hp_f⟩
  rcases mem_filter.mp hp_f with ⟨hp_ioc, hp_pr, hp_mod⟩; rcases mem_Ioc.mp hp_ioc with ⟨hgt, hle⟩
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
    ((Nat.cast_le.mpr hle).trans (by exact_mod_cast hpow_le_X m hm)), hp_pr⟩,
    (hT₀_lt_pow m hm).trans (by exact_mod_cast hgt), ?_⟩
  have h1 : (r : ℤ) ∣ (p : ℤ) - 1 := Int.modEq_iff_dvd.mp hp_mod.symm
  have h2 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← h2] at h1; exact Int.natCast_dvd_natCast.mp h1

private lemma egps_dyadic_bv_lower_bound :
    ∃ C_err > 0, ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ S : Finset ℕ,
        (∀ r ∈ S, r.Prime ∧ (r : ℝ) ≤ Real.exp (Real.sqrt (Real.log X))) →
        (1 / 6 : ℝ) * Real.log (Real.log X) * (∑ r ∈ S, (1 / (r : ℝ))) -
            C_err / (Real.log X) ^ 2 ≤
          ∑ r ∈ S, ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter
              (fun p : ℕ ↦ Real.exp (4 * Real.sqrt (Real.log X)) < (p : ℝ) ∧ r ∣ p - 1),
            (1 / (p : ℝ)) := by
  obtain ⟨B, hB, C_bv, hC_bv, hBV⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod 4 (by norm_num)
  obtain ⟨T_bv, _, hlog_bv⟩ := Real.exists_threshold_rpow_log_le B (1 / 4 : ℝ) (by norm_num)
  obtain ⟨T_pp, _, hlog_pp⟩ := Real.exists_threshold_rpow_log_le 5 (1 / 4 : ℝ) (by norm_num)
  let T_min : ℝ := max T_bv (max T_pp (Real.exp 20))
  let L_thr : ℝ := max (Real.log T_min) 100
  let X₀ : ℝ := max (Real.exp (Real.exp 1)) (Real.exp (L_thr ^ 2))
  let C_err : ℝ := (2 * C_bv + 2) / (Real.log 2) ^ 5
  refine ⟨C_err, by dsimp [C_err]; positivity, X₀, le_max_left _ _, fun X hX S hS ↦ ?_⟩
  have hX_ee : Real.exp (Real.exp 1) ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX_ee
  have hlogX_ge : L_thr ^ 2 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
  have hL_thr_ge100 : (100 : ℝ) ≤ L_thr := le_max_right _ _
  have hsqrt_ge : L_thr ≤ Real.sqrt (Real.log X) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ L_thr)]
    exact Real.sqrt_le_sqrt hlogX_ge
  have hlogX_ge10000 : (10000 : ℝ) ≤ Real.log X := by nlinarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX_pos
  set X' : ℝ := Real.exp (Real.sqrt (Real.log X))
  set T₀ : ℝ := Real.exp (4 * Real.sqrt (Real.log X))
  have hT₀_ge_Tmin : T_min ≤ T₀ := by
    have hTmin_pos : 0 < T_min :=
      (Real.exp_pos 20).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    rw [← Real.exp_log hTmin_pos]
    exact Real.exp_le_exp.mpr (by linarith [le_max_left (Real.log T_min) 100])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 7 / 10 := (Real.log_two_lt_d9.trans (by norm_num)).le
  let M₁ : ℕ := ⌊4 * Real.sqrt (Real.log X) / Real.log 2⌋₊ + 1
  let M₂ : ℕ := ⌊Real.log X / Real.log 2⌋₊ - 1
  have hM₁_gt : 4 * Real.sqrt (Real.log X) / Real.log 2 < (M₁ : ℝ) := by
    dsimp [M₁]; push_cast; exact Nat.lt_floor_add_one _
  have hM₁_le : (M₁ : ℝ) ≤ 4 * Real.sqrt (Real.log X) / Real.log 2 + 1 := by
    dsimp [M₁]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 4 * Real.sqrt (Real.log X) / Real.log 2)]
  have hM₁_ge10 : 10 ≤ M₁ := by
    have h1 : 4 * 100 / (7 / 10 : ℝ) ≤ 4 * Real.sqrt (Real.log X) / Real.log 2 :=
      div_le_div₀ (by positivity) (by linarith) hlog2_pos hlog2_le
    exact_mod_cast (show (10 : ℝ) ≤ (M₁ : ℝ) by linarith)
  have hfl_ge2 : 2 ≤ ⌊Real.log X / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have := div_le_div₀ (by positivity) hlogX_ge10000 hlog2_pos hlog2_le; linarith
  have hM₂_ge : Real.log X / Real.log 2 - 2 < (M₂ : ℝ) := by
    dsimp [M₂]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [Nat.lt_floor_add_one (Real.log X / Real.log 2)]
  have hM₂_le : ((M₂ + 1 : ℕ) : ℝ) ≤ Real.log X / Real.log 2 := by
    dsimp [M₂]; rw [Nat.sub_add_cancel (by omega)]; exact Nat.floor_le (by positivity)
  have hM₁M₂ : M₁ ≤ M₂ := by
    have h1 : 4 * Real.sqrt (Real.log X) + 3 * Real.log 2 ≤ Real.log X := by
      have hsq : Real.sqrt (Real.log X) ^ 2 = Real.log X := Real.sq_sqrt hlogX_pos.le; nlinarith
    have h2 : (4 * Real.sqrt (Real.log X) + 3 * Real.log 2) / Real.log 2 ≤
        Real.log X / Real.log 2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne'] at h2
    exact_mod_cast (show (M₁ : ℝ) ≤ (M₂ : ℝ) by linarith)
  have hT₀_lt_pow : ∀ m ∈ Icc M₁ M₂, T₀ < (2 : ℝ) ^ m := fun m hm ↦ by
    have hm1 : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hexp : 4 * Real.sqrt (Real.log X) < (m : ℝ) * Real.log 2 := by
      linarith [(div_lt_iff₀ hlog2_pos).mp (hM₁_gt.trans_le hm1)]
    rw [show (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; ring_nf]
    exact Real.exp_lt_exp.mpr hexp
  have hpow_le_X : ∀ m ∈ Icc M₁ M₂, (2 : ℝ) ^ (m + 1) ≤ X := fun m hm ↦ by
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ Real.log X / Real.log 2 :=
      (Nat.cast_le.mpr (Nat.add_le_add_right (mem_Icc.mp hm).2 1)).trans hM₂_le
    rw [show (2 : ℝ) ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; ring_nf]
    exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hm2)).trans_eq (Real.exp_log hX_pos)
  have hdyadic_step : ∀ m ∈ Icc M₁ M₂,
      (1 / (2 * ((m + 1 : ℝ) * Real.log 2))) * (∑ r ∈ S, (1 / (r : ℝ))) -
          (2 * C_bv + 2) / (((m + 1 : ℝ) * Real.log 2) ^ 5) ≤
        ∑ r ∈ S, ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (r : ℤ)]), (1 / (p : ℝ)) := by
    intro m hm
    set T : ℝ := (2 : ℝ) ^ m; set T2 : ℝ := (2 : ℝ) ^ (m + 1)
    have hT2_eq : T2 = 2 * T := by dsimp [T, T2]; rw [pow_succ]; ring
    have hT_gt_T₀ : T₀ < T := hT₀_lt_pow m hm
    have hT2_ge_Tmin : T_min ≤ T2 :=
      hT₀_ge_Tmin.trans (hT_gt_T₀.le.trans (by
        rw [hT2_eq]; linarith [show (0 : ℝ) ≤ T by positivity]))
    have hT2_ge20 : Real.exp 20 ≤ T2 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hT2_ge_Tmin
    have hT2_ge2 : (2 : ℝ) ≤ T2 :=
      (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20))).trans
        hT2_ge20
    have hT_ge2 : (2 : ℝ) ≤ T := by
      have hm1 : 1 ≤ m := by have := (mem_Icc.mp hm).1; omega
      dsimp [T]
      exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm1 : 2 ≤ 2 ^ m)
    have hlogT2 : Real.log T2 = (m + 1 : ℝ) * Real.log 2 := by
      dsimp [T2]; rw [Real.log_pow]; push_cast; ring
    have hlogT2_pos : 0 < Real.log T2 := Real.log_pos (by linarith)
    have hT2_pos : 0 < T2 := by linarith
    have hX'_le_rpow : X' ≤ T2 ^ (1 / 4 : ℝ) := by
      have hX'4 : X' ^ (4 : ℝ) = T₀ := by
        dsimp [X', T₀]; rw [← Real.exp_mul]; congr 1; ring
      have hle : X' ^ (4 : ℝ) ≤ T2 := hX'4.symm ▸ hT_gt_T₀.le.trans (by linarith)
      have := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (Real.exp_pos _).le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at this
    have hX'_bv : X' ≤ Real.sqrt T2 / (Real.log T2) ^ B := by
      have h1 := hlog_bv T2 ((le_max_left _ _).trans hT2_ge_Tmin)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogT2_pos B)]
      calc X' * (Real.log T2) ^ B ≤ T2 ^ (1 / 4 : ℝ) * T2 ^ (1 / 4 : ℝ) :=
            mul_le_mul hX'_le_rpow h1 (by positivity) (by positivity)
        _ = Real.sqrt T2 := by rw [← Real.rpow_add hT2_pos, Real.sqrt_eq_rpow]; norm_num
    have hS_sub : S ⊆ Icc 1 ⌊X'⌋₊ := fun r hr ↦ mem_Icc.mpr
      ⟨(hS r hr).1.one_le, Nat.le_floor (hS r hr).2⟩
    have hbv_sum : (∑ r ∈ S, Chebyshev.maxPsiModErrorInterval T2 r) ≤
        C_bv * T2 / (Real.log T2) ^ 4 :=
      (sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦
        Chebyshev.maxPsiModErrorInterval_nonneg _ _).trans
          (by simpa [Real.rpow_natCast] using hBV T2 hT2_ge2 X' hX'_bv)
    have hper_r : ∀ r ∈ S,
        (1 / (2 * Real.log T2)) * (1 / (r : ℝ)) -
          (2 * Chebyshev.maxPsiModErrorInterval T2 r) / (T2 * Real.log T2) -
          (2 * Real.sqrt T2 * Real.log T2) / (T2 * Real.log T2) ≤
        ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (r : ℤ)]), (1 / (p : ℝ)) := by
      intro r hr
      have hr_pr : r.Prime := (hS r hr).1
      have htheta_diff : Chebyshev.thetaIntMod T2 r 1 - Chebyshev.thetaIntMod T r 1 =
          ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (r : ℤ)]), Real.log (p : ℝ) := by
        rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def]
        have hfl1 : ⌊T⌋₊ = 2 ^ m := by dsimp [T]; exact_mod_cast Nat.floor_natCast (2 ^ m)
        have hfl2 : ⌊T2⌋₊ = 2 ^ (m + 1) := by
          dsimp [T2]; exact_mod_cast Nat.floor_natCast (2 ^ (m + 1))
        rw [hfl1, hfl2]
        have hpart : Ioc 0 (2 ^ (m + 1)) = Ioc 0 (2 ^ m) ∪ Ioc (2 ^ m) (2 ^ (m + 1)) := by
          ext p; simp only [mem_Ioc, mem_union]
          have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m); omega
        have hdisj : Disjoint (Ioc 0 (2 ^ m)) (Ioc (2 ^ m) (2 ^ (m + 1))) :=
          disjoint_left.mpr fun p h1 h2 ↦ by rw [mem_Ioc] at h1 h2; omega
        rw [hpart, filter_union, sum_union (disjoint_filter_filter hdisj)]; ring
      have hinv_ge : (Chebyshev.thetaIntMod T2 r 1 - Chebyshev.thetaIntMod T r 1) /
          (T2 * Real.log T2) ≤ ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (r : ℤ)]), (1 / (p : ℝ)) := by
        rw [htheta_diff, sum_div]; refine sum_le_sum fun p hp ↦ ?_
        have hp_le : (p : ℝ) ≤ T2 := by
          dsimp [T2]; exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos
        rw [div_le_div_iff₀ (mul_pos hT2_pos hlogT2_pos) hp_pos, one_mul, mul_comm T2]
        exact mul_le_mul (Real.log_le_log hp_pos hp_le) hp_le hp_pos.le hlogT2_pos.le
      have hpsi1 := Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval hT2_ge2 le_rfl
        hr_pr.one_le (isCoprime_one_left (x := (r : ℤ)))
      have hpsi2 := Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval hT_ge2
        (by linarith : T ≤ T2) hr_pr.one_le (isCoprime_one_left (x := (r : ℤ)))
      have hpp1 := (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta T2 r 1).trans
        (Chebyshev.psi_sub_theta_le (by linarith))
      have hpp2 := Chebyshev.thetaIntMod_le_psiIntMod T r 1
      have hnum : T / (r.totient : ℝ) - 2 * Chebyshev.maxPsiModErrorInterval T2 r -
          2 * Real.sqrt T2 * Real.log T2 ≤
          Chebyshev.thetaIntMod T2 r 1 - Chebyshev.thetaIntMod T r 1 := by
        rw [abs_le] at hpsi1 hpsi2
        have : T2 / (r.totient : ℝ) - T / (r.totient : ℝ) = T / (r.totient : ℝ) := by
          rw [hT2_eq]; ring
        linarith
      have hmain_ge : T / (r : ℝ) ≤ T / (r.totient : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr_pr.pos))
          (by exact_mod_cast Nat.totient_le r)
      have hstep1 := div_le_div_of_nonneg_right (by linarith : T / (r : ℝ) -
          2 * Chebyshev.maxPsiModErrorInterval T2 r - 2 * Real.sqrt T2 * Real.log T2 ≤
          Chebyshev.thetaIntMod T2 r 1 - Chebyshev.thetaIntMod T r 1)
          (mul_pos hT2_pos hlogT2_pos).le
      refine (le_of_eq ?_).trans (hstep1.trans hinv_ge)
      rw [sub_div, sub_div, hT2_eq]; congr 2
      field_simp [(by linarith : T ≠ 0), hlogT2_pos.ne', (Nat.cast_pos.mpr hr_pr.pos).ne']
    have hcard_S : (S.card : ℝ) ≤ X' :=
      (Nat.cast_le.mpr (card_le_card hS_sub)).trans
        (by simpa using Nat.floor_le (Real.exp_pos _).le)
    have hpp_err : (S.card : ℝ) * ((2 * Real.sqrt T2 * Real.log T2) / (T2 * Real.log T2)) ≤
        2 / (Real.log T2) ^ 5 := by
      rw [show (2 * Real.sqrt T2 * Real.log T2) / (T2 * Real.log T2) = 2 / Real.sqrt T2 by
        have hs := Real.sqrt_pos.mpr hT2_pos
        field_simp [hlogT2_pos.ne', hT2_pos.ne', hs.ne']; nlinarith [Real.mul_self_sqrt hT2_pos.le]]
      have hlog5 : (Real.log T2) ^ 5 ≤ T2 ^ (1 / 4 : ℝ) := by
        simpa [Real.rpow_natCast] using hlog_pp T2
          ((le_max_left _ _).trans ((le_max_right _ _).trans hT2_ge_Tmin))
      calc (S.card : ℝ) * (2 / Real.sqrt T2)
          ≤ T2 ^ (1 / 4 : ℝ) * (2 / Real.sqrt T2) :=
            mul_le_mul_of_nonneg_right (hcard_S.trans hX'_le_rpow) (by positivity)
        _ = 2 / T2 ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
            rw [mul_comm (T2 ^ (1 / 4 : ℝ)) 2, mul_assoc, ← Real.rpow_add hT2_pos]; norm_num
        _ ≤ 2 / (Real.log T2) ^ 5 :=
            div_le_div_of_nonneg_left zero_le_two (pow_pos hlogT2_pos 5) hlog5
    have hbv_err : (∑ r ∈ S, (2 * Chebyshev.maxPsiModErrorInterval T2 r) / (T2 * Real.log T2)) ≤
        2 * C_bv / (Real.log T2) ^ 5 := by
      rw [← sum_div, ← mul_sum]
      calc (2 * ∑ r ∈ S, Chebyshev.maxPsiModErrorInterval T2 r) / (T2 * Real.log T2)
          ≤ (2 * (C_bv * T2 / (Real.log T2) ^ 4)) / (T2 * Real.log T2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbv_sum zero_le_two)
              (mul_pos hT2_pos hlogT2_pos).le
        _ = 2 * C_bv / (Real.log T2) ^ 5 := by field_simp [hT2_pos.ne', hlogT2_pos.ne']
    have hsum_all := sum_le_sum hper_r
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum_all
    rw [← hlogT2]; linarith [show (2 * C_bv + 2) / (Real.log T2) ^ 5 =
      2 * C_bv / (Real.log T2) ^ 5 + 2 / (Real.log T2) ^ 5 by ring]
  have hsum_dyadic := sum_le_sum hdyadic_step
  simp only [sum_sub_distrib, ← sum_mul] at hsum_dyadic
  have hmain_coeff : (1 / 6 : ℝ) * Real.log (Real.log X) ≤
      ∑ m ∈ Icc M₁ M₂, 1 / (2 * ((m + 1 : ℝ) * Real.log 2)) := by
    have hrw : (∑ m ∈ Icc M₁ M₂, 1 / (2 * ((m + 1 : ℝ) * Real.log 2))) =
        (1 / (2 * Real.log 2)) * ∑ k ∈ Icc (M₁ + 1) (M₂ + 1), (1 / (k : ℝ)) := by
      rw [mul_sum]
      refine sum_nbij (· + 1) (fun m hm ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega,
        by have := (mem_Icc.mp hm).2; omega⟩) (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ ⟨k - 1, mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega,
          by have := (mem_Icc.mp hk).2; omega⟩, by dsimp; have := (mem_Icc.mp hk).1; omega⟩)
        (fun m _ ↦ by
          push_cast
          field_simp [hlog2_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)])
    rw [hrw]
    have hlog_lb := egps_sum_Icc_inv_ge_log (by omega : 1 ≤ M₁ + 1) (by omega : M₁ + 1 ≤ M₂ + 1)
    have hratio : Real.sqrt (Real.log X) / 5 ≤ ((M₂ + 1 + 1 : ℕ) : ℝ) / ((M₁ + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hnum : Real.log X / Real.log 2 ≤ ((M₂ + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hden : ((M₁ + 1 : ℕ) : ℝ) ≤ 5 * Real.sqrt (Real.log X) / Real.log 2 := by
        push_cast
        have h1 : 2 ≤ Real.sqrt (Real.log X) / Real.log 2 :=
          (le_div_iff₀ hlog2_pos).mpr (by linarith)
        have h2 : 5 * Real.sqrt (Real.log X) / Real.log 2 =
            4 * Real.sqrt (Real.log X) / Real.log 2 + Real.sqrt (Real.log X) / Real.log 2 := by
          ring
        linarith
      calc Real.sqrt (Real.log X) * ((M₁ + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (Real.log X) * (5 * Real.sqrt (Real.log X) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hden hsqrt_pos.le
        _ = 5 * (Real.log X / Real.log 2) := by
            rw [← mul_div_assoc, show Real.sqrt (Real.log X) * (5 * Real.sqrt (Real.log X)) =
              5 * Real.sqrt (Real.log X) ^ 2 by ring, Real.sq_sqrt hlogX_pos.le]; ring
        _ ≤ 5 * ((M₂ + 1 + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hnum (by norm_num)
        _ = ((M₂ + 1 + 1 : ℕ) : ℝ) * 5 := by ring
    have hlog_r : (1 / 4 : ℝ) * Real.log (Real.log X) ≤
        Real.log (((M₂ + 1 + 1 : ℕ) : ℝ) / ((M₁ + 1 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hratio
      rw [Real.log_div hsqrt_pos.ne' (by norm_num), Real.log_sqrt hlogX_pos.le] at h1
      have hlog5_le : 4 * Real.log 5 ≤ Real.log (Real.log X) := by
        rw [show 4 * Real.log 5 = Real.log ((5 : ℝ) ^ 4) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by norm_num) (by linarith : (5 : ℝ) ^ 4 ≤ Real.log X)
      linarith
    have hcoeff : (1 / 6 : ℝ) ≤ (1 / (2 * Real.log 2)) * (1 / 4 : ℝ) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (1 / 6 : ℝ) * Real.log (Real.log X)
        ≤ ((1 / (2 * Real.log 2)) * (1 / 4 : ℝ)) * Real.log (Real.log X) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.log_nonneg (by linarith))
      _ = (1 / (2 * Real.log 2)) * ((1 / 4 : ℝ) * Real.log (Real.log X)) := by ring
      _ ≤ (1 / (2 * Real.log 2)) * ∑ k ∈ Icc (M₁ + 1) (M₂ + 1), (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlog_r.trans hlog_lb) (by positivity)
  have herr_sum : (∑ m ∈ Icc M₁ M₂, (2 * C_bv + 2) / (((m + 1 : ℝ) * Real.log 2) ^ 5)) ≤
      C_err / (Real.log X) ^ 2 := by
    have hrw : (∑ m ∈ Icc M₁ M₂, (2 * C_bv + 2) / (((m + 1 : ℝ) * Real.log 2) ^ 5)) =
        C_err * ∑ m ∈ Icc M₁ M₂, (1 / ((m + 1 : ℝ) ^ 5)) := by
      dsimp [C_err]; rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow]; field_simp [hlog2_pos.ne']
    rw [hrw]
    have hM₁_sub : Real.sqrt (Real.log X) ≤ ((M₁ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M₁), Nat.cast_one]
      have : 5 * Real.sqrt (Real.log X) ≤ 4 * Real.sqrt (Real.log X) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
      linarith
    have hpow4 : (Real.log X) ^ 2 ≤ ((M₁ - 1 : ℕ) : ℝ) ^ 4 := by
      calc (Real.log X) ^ 2 = (Real.sqrt (Real.log X) ^ 2) ^ 2 := by rw [Real.sq_sqrt hlogX_pos.le]
        _ = Real.sqrt (Real.log X) ^ 4 := by ring
        _ ≤ ((M₁ - 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ hsqrt_pos.le hM₁_sub 4
    calc C_err * ∑ m ∈ Icc M₁ M₂, (1 / ((m + 1 : ℝ) ^ 5))
        ≤ C_err * (1 / ((M₁ - 1 : ℕ) : ℝ) ^ 4) := mul_le_mul_of_nonneg_left
          (egps_sum_Icc_inv_pow_five_le (by omega)) (by dsimp [C_err]; positivity)
      _ ≤ C_err * (1 / (Real.log X) ^ 2) := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (sq_pos_of_pos hlogX_pos) hpow4) (by dsimp [C_err]; positivity)
      _ = C_err / (Real.log X) ^ 2 := by ring
  have hdisj_sum := egps_dyadic_union_sum_le (S := S) hT₀_lt_pow hpow_le_X
  have hS_nn : 0 ≤ ∑ r ∈ S, (1 / (r : ℝ)) :=
    sum_nonneg fun r _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg r)
  calc (1 / 6 : ℝ) * Real.log (Real.log X) * (∑ r ∈ S, (1 / (r : ℝ))) - C_err / (Real.log X) ^ 2
      ≤ (∑ m ∈ Icc M₁ M₂, 1 / (2 * ((m + 1 : ℝ) * Real.log 2))) * (∑ r ∈ S, (1 / (r : ℝ))) -
          ∑ m ∈ Icc M₁ M₂, (2 * C_bv + 2) / (((m + 1 : ℝ) * Real.log 2) ^ 5) :=
        sub_le_sub (mul_le_mul_of_nonneg_right hmain_coeff hS_nn) herr_sum
    _ ≤ _ := hsum_dyadic.trans hdisj_sum

private lemma egps_inductive_step_algebra {c_j L M q S : ℝ} {j : ℕ}
    (hc_pos : 0 < c_j) (hc_le1 : c_j ≤ 1) (hL_ge2 : 2 ≤ L) (hM_pos : 0 < M)
    (hM_ge : c_j * min (((1 / 2 : ℝ) * L) ^ j / q) ((1 / 2 : ℝ) * L) ≤ M)
    (hS_ge : (1 / 144 : ℝ) * L * M / (436 * (1 + M)) ≤ S) :
    (c_j / (2 ^ j * 200000)) * min (L ^ (j + 1) / q) L ≤ S := by
  have hL_pos : 0 < L := by linarith
  have hM_ratio : (1 / 2 : ℝ) * min M 1 ≤ M / (1 + M) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + M)]
    rcases le_or_gt M 1 with hM1 | hM1
    · rw [min_eq_left hM1]; nlinarith
    · rw [min_eq_right hM1.le]; nlinarith
  have hmin_M : (c_j / 2 ^ j) * min (L ^ j / q) 1 ≤ min M 1 := by
    refine le_min ?_ ?_
    · refine le_trans ?_ hM_ge
      rw [mul_pow, mul_div_assoc,
        mul_min_of_nonneg _ _ (div_nonneg hc_pos.le (pow_nonneg (by norm_num) j)),
        mul_min_of_nonneg _ _ hc_pos.le]
      refine min_le_min (le_of_eq (by rw [one_div_pow]; ring)) ?_
      rw [mul_one]
      have : c_j / 2 ^ j ≤ c_j := div_le_self hc_pos.le (one_le_pow₀ (by norm_num))
      nlinarith
    · exact (mul_le_of_le_one_right (div_nonneg hc_pos.le (pow_nonneg (by norm_num) j))
        (min_le_right _ _)).trans
        ((div_le_self hc_pos.le (one_le_pow₀ (by norm_num))).trans hc_le1)
  refine le_trans ?_ hS_ge
  rw [show (1 / 144 : ℝ) * L * M / (436 * (1 + M)) = (1 / 62784 : ℝ) * L * (M / (1 + M)) by
    field_simp [(by linarith : 1 + M ≠ 0)]; ring]
  rw [show (c_j / (2 ^ j * 200000)) * min (L ^ (j + 1) / q) L =
      (c_j / (2 ^ j * 200000)) * L * min (L ^ j / q) 1 by
    rw [mul_assoc, mul_min_of_nonneg _ _ hL_pos.le, mul_one, ← mul_div_assoc, ← pow_succ']]
  have h4 : (c_j / (2 ^ j * 200000)) * min (L ^ j / q) 1 ≤ (1 / 125568 : ℝ) * min M 1 := by
    calc _ = (1 / 200000 : ℝ) * ((c_j / 2 ^ j) * min (L ^ j / q) 1) := by ring
      _ ≤ (1 / 200000 : ℝ) * min M 1 := mul_le_mul_of_nonneg_left hmin_M (by norm_num)
      _ ≤ (1 / 125568 : ℝ) * min M 1 :=
          mul_le_mul_of_nonneg_right (by norm_num) (le_min hM_pos.le zero_le_one)
  have h3 : (c_j / (2 ^ j * 200000)) * L * min (L ^ j / q) 1 ≤
      (1 / 62784 : ℝ) * L * ((1 / 2 : ℝ) * min M 1) := by
    have h5 := mul_le_mul_of_nonneg_right h4 hL_pos.le; linarith
  exact h3.trans (mul_le_mul_of_nonneg_left hM_ratio (mul_nonneg (by norm_num) hL_pos.le))

private lemma egps_exists_chain_recip_sum_ge :
    ∀ (j : ℕ), 1 ≤ j → ∀ (K : ℕ), 1 ≤ K →
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, q.Prime → (q : ℝ) ≤ (Real.log (Real.log X)) ^ K →
          c * min ((Real.log (Real.log X)) ^ j / (q : ℝ)) (Real.log (Real.log X)) ≤
            ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ q ∣ Nat.totient^[j] p), (1 / (p : ℝ)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro K hK
    obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le 1 zero_lt_one
    obtain ⟨U₁, _, hU₁⟩ := Real.exists_threshold_rpow_log_le (K : ℝ) 1 zero_lt_one
    obtain ⟨U₂, _, hU₂⟩ := Real.exists_threshold_rpow_log_le 1 (1 / 2 : ℝ) (by norm_num)
    let U : ℝ := max U₁ (max (Real.exp U₂)
      (max (Real.exp ((2 * C_sw * ((K : ℝ) + 1)) ^ 2)) (Real.exp 1)))
    let X₀ : ℝ := max (Real.exp (Real.exp 1)) (Real.exp U)
    refine ⟨1 / 2, by norm_num, by norm_num, X₀, le_max_left _ _, fun X hX q hq hq_le ↦ ?_⟩
    have hX_ee : Real.exp (Real.exp 1) ≤ X := (le_max_left _ _).trans hX
    have hU_le : U ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
    have hlogX_pos : 0 < Real.log X :=
      (Real.exp_pos 1).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hU_le)))
    have hll_ge1 : 1 ≤ Real.log (Real.log X) := egps_one_le_log_log hX_ee
    have hll_pos : 0 < Real.log (Real.log X) := lt_of_lt_of_le zero_lt_one hll_ge1
    have hq_logX : (q : ℝ) ≤ (Real.log X) ^ (1 : ℝ) := by
      have h1 := hU₁ (Real.log X) ((le_max_left _ _).trans hU_le)
      rw [Real.rpow_natCast] at h1; exact hq_le.trans h1
    have hsw_q := hSW q hq.one_le X hX_ee hq_logX
    have hlogq : Real.log (q : ℝ) ≤ (K : ℝ) * Real.log (Real.log (Real.log X)) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hq.pos) hq_le
      rwa [Real.log_pow] at h1
    have hll_big : 2 * C_sw * (1 + Real.log (q : ℝ)) ≤ Real.log (Real.log X) := by
      have hU2_le : U₂ ≤ Real.log (Real.log X) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
          ((le_max_left _ _).trans ((le_max_right _ _).trans hU_le))
      have hsq_le : (2 * C_sw * ((K : ℝ) + 1)) ^ 2 ≤ Real.log (Real.log X) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU_le)))
      have hlog3_le : Real.log (Real.log (Real.log X)) ≤ Real.sqrt (Real.log (Real.log X)) := by
        have h1 := hU₂ (Real.log (Real.log X)) hU2_le
        rwa [Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
      have hcoef_le : 2 * C_sw * ((K : ℝ) + 1) ≤ Real.sqrt (Real.log (Real.log X)) := by
        have := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity)] at this
      have h1_le_sqrt : 1 ≤ Real.sqrt (Real.log (Real.log X)) := by
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hll_ge1
      have hsum_le : 1 + Real.log (q : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt (Real.log (Real.log X)) := by
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
      calc 2 * C_sw * (1 + Real.log (q : ℝ))
          ≤ 2 * C_sw * (((K : ℝ) + 1) * Real.sqrt (Real.log (Real.log X))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * C_sw * ((K : ℝ) + 1)) * Real.sqrt (Real.log (Real.log X)) := by ring
        _ ≤ Real.sqrt (Real.log (Real.log X)) * Real.sqrt (Real.log (Real.log X)) :=
            mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg _)
        _ = Real.log (Real.log X) := Real.mul_self_sqrt hll_pos.le
    have hset_eq : (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ q ∣ Nat.totient^[1] p) =
        Nat.primesCongrOne q X := by
      ext p; simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor,
        Function.iterate_one]
      constructor
      · rintro ⟨⟨hle, hpr⟩, hdvd⟩
        rw [Nat.totient_prime hpr] at hdvd
        exact ⟨hpr, hle, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hdvd⟩).modEq⟩
      · rintro ⟨hpr, hle, hmod⟩
        exact ⟨⟨hle, hpr⟩, by rw [Nat.totient_prime hpr]; exact
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
            (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2⟩
    rw [hset_eq, pow_one]
    have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq.pos)
    have hlb : (1 / 2 : ℝ) * (Real.log (Real.log X) / (q : ℝ)) ≤
        (Real.log (Real.log X) - C_sw * (1 + Real.log (q : ℝ))) / (q.totient : ℝ) := by
      calc (1 / 2 : ℝ) * (Real.log (Real.log X) / (q : ℝ))
          ≤ (1 / 2 : ℝ) * (Real.log (Real.log X) / (q.totient : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hll_pos.le htot_pos htot_le)
              (by norm_num)
        _ = ((1 / 2 : ℝ) * Real.log (Real.log X)) / (q.totient : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) htot_pos.le
    rw [abs_le] at hsw_q
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
      (hlb.trans (by rw [sub_div]; linarith))
  | succ j hj ih =>
    intro K hK
    obtain ⟨c_j, hc_pos, hc_le1, X_ih, hX_ih_ee, hIH⟩ := ih (K + 1) (by omega)
    obtain ⟨C_err, hC_err, X_bv, hX_bv_ee, hBV⟩ := egps_dyadic_bv_lower_bound
    obtain ⟨L_thr, _, hL_thr⟩ := Real.exists_threshold_rpow_log_le (K : ℝ) 1 zero_lt_one
    let c_next : ℝ := c_j / (2 ^ j * 200000)
    have hc_next_pos : 0 < c_next := by dsimp [c_next]; positivity
    have hc_next_le1 : c_next ≤ 1 := by
      dsimp [c_next]
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [div_le_one (by positivity)]; nlinarith
    let U_min : ℝ := max (Real.log X_ih) (max (Real.exp (2 ^ K))
      (max L_thr (max (12 * C_err * 2 ^ j / c_j + 10) (Real.exp 2))))
    let X₀ : ℝ := max X_bv (Real.exp (U_min ^ 2))
    refine ⟨c_next, hc_next_pos, hc_next_le1, X₀, hX_bv_ee.trans (le_max_left _ _),
      fun X hX q hq hq_le ↦ ?_⟩
    have hX_bv : X_bv ≤ X := (le_max_left _ _).trans hX
    have hX_ee : Real.exp (Real.exp 1) ≤ X := hX_bv_ee.trans hX_bv
    have hlogX_ge : U_min ^ 2 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
    have hU_ge2 : Real.exp 2 ≤ U_min :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hsqrt_ge : U_min ≤ Real.sqrt (Real.log X) := by
      rw [← Real.sqrt_sq ((Real.exp_pos 2).le.trans hU_ge2)]
      exact Real.sqrt_le_sqrt hlogX_ge
    have hlogX_pos : 0 < Real.log X := by nlinarith [Real.exp_pos 2]
    set X' : ℝ := Real.exp (Real.sqrt (Real.log X))
    have hX'_ge_ih : X_ih ≤ X' := by
      have hX_ih_pos : 0 < X_ih := (Real.exp_pos _).trans_le hX_ih_ee
      rw [← Real.exp_log hX_ih_pos]
      exact Real.exp_le_exp.mpr ((le_max_left _ _).trans hsqrt_ge)
    have hll_X' : Real.log (Real.log X') = (1 / 2 : ℝ) * Real.log (Real.log X) := by
      dsimp [X']; rw [Real.log_exp, Real.log_sqrt hlogX_pos.le]; ring
    have hll_X'_ge : (2 : ℝ) ^ K ≤ Real.log (Real.log X') := by
      dsimp [X']; rw [Real.log_exp]
      have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans
        ((le_max_right _ _).trans hsqrt_ge))
      rwa [Real.log_exp] at h1
    have hll_X'_ge1 : 1 ≤ Real.log (Real.log X') :=
      (one_le_pow₀ (by norm_num)).trans hll_X'_ge
    have hll_ge2 : 2 ≤ Real.log (Real.log X) := by linarith
    have hq_le' : (q : ℝ) ≤ (Real.log (Real.log X')) ^ (K + 1) := by
      calc (q : ℝ) ≤ (Real.log (Real.log X)) ^ K := hq_le
        _ = (2 : ℝ) ^ K * (Real.log (Real.log X')) ^ K := by rw [hll_X', ← mul_pow]; ring_nf
        _ ≤ Real.log (Real.log X') * (Real.log (Real.log X')) ^ K :=
            mul_le_mul_of_nonneg_right hll_X'_ge (by positivity)
        _ = (Real.log (Real.log X')) ^ (K + 1) := by ring
    let A : Finset ℕ := (Nat.primesLE ⌊X'⌋₊).filter (fun r ↦ q ∣ Nat.totient^[j] r)
    set M : ℝ := ∑ r ∈ A, (1 / (r : ℝ))
    have hM_ge : c_j * min ((Real.log (Real.log X')) ^ j / (q : ℝ)) (Real.log (Real.log X')) ≤ M :=
      hIH X' hX'_ge_ih q hq hq_le'
    have hll_pos : 0 < Real.log (Real.log X) := by linarith
    have hM_ge_small : c_j / (2 ^ j * (Real.log (Real.log X)) ^ K) ≤ M := by
      have hmin1 : 1 / (2 ^ j * (Real.log (Real.log X)) ^ K) ≤
          min ((Real.log (Real.log X')) ^ j / (q : ℝ)) (Real.log (Real.log X')) := by
        refine le_min ?_ ?_
        · have hnum : (1 : ℝ) ≤ (Real.log (Real.log X')) ^ j := one_le_pow₀ hll_X'_ge1
          have hden : (q : ℝ) ≤ 2 ^ j * (Real.log (Real.log X)) ^ K :=
            hq_le.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
          exact div_le_div₀ (by positivity) hnum (Nat.cast_pos.mpr hq.pos) hden
        · have hden1 : (1 : ℝ) ≤ 2 ^ j * (Real.log (Real.log X)) ^ K :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
          exact ((div_le_one (by positivity)).mpr hden1).trans hll_X'_ge1
      exact (by rw [div_eq_mul_one_div] : c_j / (2 ^ j * (Real.log (Real.log X)) ^ K) =
        c_j * (1 / (2 ^ j * (Real.log (Real.log X)) ^ K))).trans_le
        ((mul_le_mul_of_nonneg_left hmin1 hc_pos.le).trans hM_ge)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge_small
    let T₀ : ℝ := Real.exp (4 * Real.sqrt (Real.log X))
    let P_hi : Finset ℕ := (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ T₀ < (p : ℝ))
    let w : ℕ → ℕ := fun p ↦ (A.filter (fun r ↦ r ∣ p - 1)).card
    have hA_cond : ∀ r ∈ A, r.Prime ∧ (r : ℝ) ≤ X' := fun r hr ↦ by
      rcases Nat.mem_primesLE.mp (mem_filter.mp hr).1 with ⟨hle, hpr⟩
      exact ⟨hpr, (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos _).le)⟩
    have hfirst_eq : (∑ p ∈ P_hi, (w p : ℝ) / (p : ℝ)) =
        ∑ r ∈ A, ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ T₀ < (p : ℝ) ∧ r ∣ p - 1),
          (1 / (p : ℝ)) := by
      have h1 : ∀ p ∈ P_hi, (w p : ℝ) / (p : ℝ) =
          ∑ r ∈ A, if r ∣ p - 1 then (1 / (p : ℝ)) else 0 := fun p _ ↦ by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← sum_filter]; congr 1; ext p; simp only [P_hi, mem_filter, and_assoc]
    have herr_small : C_err / (Real.log X) ^ 2 ≤ (1 / 12 : ℝ) * Real.log (Real.log X) * M := by
      have hU_ge1 : (1 : ℝ) ≤ U_min := (Real.one_le_exp (by norm_num)).trans hU_ge2
      have hsq : U_min ≤ Real.log X := by nlinarith
      have h1 : (Real.log (Real.log X)) ^ K ≤ Real.log X := by
        have h := hL_thr (Real.log X)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hsq)))
        rwa [Real.rpow_natCast, Real.rpow_one] at h
      have h2 : 12 * C_err * 2 ^ j / c_j ≤ Real.log X := by
        have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hsq)))
        linarith
      have h3 : C_err / (Real.log X) ^ 2 ≤
          (1 / 12 : ℝ) * (c_j / (2 ^ j * (Real.log (Real.log X)) ^ K)) := by
        have hmul : (12 * C_err * 2 ^ j / c_j) * (Real.log (Real.log X)) ^ K ≤
            Real.log X * Real.log X :=
          mul_le_mul h2 h1 (by positivity) hlogX_pos.le
        rw [← sq] at hmul
        rw [div_le_iff₀ (sq_pos_of_pos hlogX_pos)]
        have : (1 / 12 : ℝ) * (c_j / (2 ^ j * (Real.log (Real.log X)) ^ K)) * (Real.log X) ^ 2 =
            (c_j / (12 * 2 ^ j * (Real.log (Real.log X)) ^ K)) * (Real.log X) ^ 2 := by ring
        rw [this]
        have hpos_d : (0 : ℝ) < 12 * 2 ^ j * (Real.log (Real.log X)) ^ K := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos_d]
        have hmul' := mul_le_mul_of_nonneg_left hmul hc_pos.le
        have hlhs : c_j * (12 * C_err * 2 ^ j / c_j * (Real.log (Real.log X)) ^ K) =
            C_err * (12 * 2 ^ j * (Real.log (Real.log X)) ^ K) := by
          field_simp [hc_pos.ne']
        linarith
      calc C_err / (Real.log X) ^ 2
          ≤ (1 / 12 : ℝ) * (c_j / (2 ^ j * (Real.log (Real.log X)) ^ K)) := h3
        _ ≤ (1 / 12 : ℝ) * M := mul_le_mul_of_nonneg_left hM_ge_small (by norm_num)
        _ ≤ (1 / 12 : ℝ) * Real.log (Real.log X) * M := by nlinarith
    have hfirst_lb : (1 / 12 : ℝ) * Real.log (Real.log X) * M ≤
        ∑ p ∈ P_hi, (w p : ℝ) / (p : ℝ) := by
      have hbv := hBV X hX_bv A hA_cond
      rw [← hfirst_eq] at hbv; linarith
    have hsecond_ub : (∑ p ∈ P_hi, (w p : ℝ) ^ 2 / (p : ℝ)) ≤
        436 * Real.log (Real.log X) * M * (1 + M) := by
      have hexp : (∑ p ∈ P_hi, (w p : ℝ) ^ 2 / (p : ℝ)) =
          ∑ r ∈ A, ∑ r' ∈ A,
            ∑ p ∈ P_hi.filter (fun p ↦ r ∣ p - 1 ∧ r' ∣ p - 1), (1 / (p : ℝ)) := by
        have h1 : ∀ p ∈ P_hi, (w p : ℝ) ^ 2 / (p : ℝ) =
            ∑ r ∈ A, ∑ r' ∈ A, if r ∣ p - 1 ∧ r' ∣ p - 1 then (1 / (p : ℝ)) else 0 := fun p _ ↦ by
          have hcard : (w p : ℝ) = ∑ r ∈ A, if r ∣ p - 1 then (1 : ℝ) else 0 := by
            simp [w, sum_boole]
          rw [sq, hcard, sum_mul, sum_div]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun r' _ ↦ ?_
          by_cases hr1 : r ∣ p - 1 <;> by_cases hr2 : r' ∣ p - 1 <;> simp [hr1, hr2]
        rw [sum_congr rfl h1, sum_comm]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [sum_comm]; refine sum_congr rfl fun r' _ ↦ ?_
        rw [← sum_filter]
      rw [hexp]
      have hpair : ∀ r ∈ A, ∀ r' ∈ A,
          (∑ p ∈ P_hi.filter (fun p ↦ r ∣ p - 1 ∧ r' ∣ p - 1), (1 / (p : ℝ))) ≤
            if r = r' then 218 * Real.log (Real.log X) / (r : ℝ)
            else 436 * Real.log (Real.log X) / ((r : ℝ) * (r' : ℝ)) := by
        intro r hr r' hr'
        have hr_pr := (hA_cond r hr).1; have hr'_pr := (hA_cond r' hr').1
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.two_le
        have hr'2 : (2 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_pr.two_le
        split_ifs with heq
        · subst heq
          have hsub : P_hi.filter (fun p ↦ r ∣ p - 1 ∧ r ∣ p - 1) ⊆ Nat.primesCongrOne r X := by
            intro p hp
            rcases mem_filter.mp hp with ⟨hp_hi, hdvd, _⟩
            rcases Nat.mem_primesLE.mp (mem_filter.mp hp_hi).1 with ⟨hle, hpr⟩
            exact Nat.mem_primesCongrOne_iff_le_floor.mpr ⟨hpr, hle,
              (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hdvd⟩).modEq⟩
          have hbt := Nat.sum_inv_primesMod_gt_le hr_pr.one_le 1 hX_ee
          rw [Nat.primesMod_one_right, Nat.primesCongrOne_filter_gt] at hbt
          have htot : (r : ℝ) / 2 ≤ (r.totient : ℝ) := by
            rw [Nat.totient_prime hr_pr, Nat.cast_sub hr_pr.one_le, Nat.cast_one]; linarith
          refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (hbt.trans ?_)
          rw [show 218 * Real.log (Real.log X) / (r : ℝ) =
            109 * (Real.log (Real.log X) / ((r : ℝ) / 2)) by ring]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by linarith) (by linarith) htot) (by norm_num)
        · have hcop : Nat.Coprime r r' := (Nat.coprime_primes hr_pr hr'_pr).mpr heq
          have hsub : P_hi.filter (fun p ↦ r ∣ p - 1 ∧ r' ∣ p - 1) ⊆
              Nat.primesCongrOne (r * r') X := by
            intro p hp
            rcases mem_filter.mp hp with ⟨hp_hi, hd1, hd2⟩
            rcases Nat.mem_primesLE.mp (mem_filter.mp hp_hi).1 with ⟨hle, hpr⟩
            exact Nat.mem_primesCongrOne_iff_le_floor.mpr ⟨hpr, hle,
              (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr
                ⟨hpr, hcop.mul_dvd_of_dvd_of_dvd hd1 hd2⟩).modEq⟩
          have hbt := Nat.sum_inv_primesMod_gt_le (Nat.mul_pos hr_pr.pos hr'_pr.pos) 1 hX_ee
          rw [Nat.primesMod_one_right, Nat.primesCongrOne_filter_gt] at hbt
          have htot : ((r : ℝ) * (r' : ℝ)) / 4 ≤ ((r * r').totient : ℝ) := by
            rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.totient_prime hr_pr,
              Nat.totient_prime hr'_pr, Nat.cast_sub hr_pr.one_le,
              Nat.cast_sub hr'_pr.one_le, Nat.cast_one]
            nlinarith
          refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (hbt.trans ?_)
          rw [show 436 * Real.log (Real.log X) / ((r : ℝ) * (r' : ℝ)) =
            109 * (Real.log (Real.log X) / (((r : ℝ) * (r' : ℝ)) / 4)) by ring]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by linarith) (by positivity) htot) (by norm_num)
      calc _ ≤ ∑ r ∈ A, ∑ r' ∈ A,
            (if r = r' then 218 * Real.log (Real.log X) / (r : ℝ)
              else 436 * Real.log (Real.log X) / ((r : ℝ) * (r' : ℝ))) :=
          sum_le_sum fun r hr ↦ sum_le_sum fun r' hr' ↦ hpair r hr r' hr'
        _ ≤ ∑ r ∈ A, ∑ r' ∈ A,
            ((if r = r' then 218 * Real.log (Real.log X) / (r : ℝ) else 0) +
              436 * Real.log (Real.log X) / ((r : ℝ) * (r' : ℝ))) :=
          sum_le_sum fun r _ ↦ sum_le_sum fun r' _ ↦ by
            have hnn : (0 : ℝ) ≤ 436 * Real.log (Real.log X) / ((r : ℝ) * (r' : ℝ)) := by positivity
            split_ifs <;> linarith
        _ = 218 * Real.log (Real.log X) * M + 436 * Real.log (Real.log X) * M ^ 2 := by
            simp_rw [sum_add_distrib, sum_ite_eq]
            congr 1
            · rw [mul_sum]; refine sum_congr rfl fun r hr ↦ by simp [hr]; ring
            · dsimp only [M]; rw [sq, ← mul_assoc, mul_sum]
              refine sum_congr rfl fun r _ ↦ ?_
              rw [mul_sum, sum_mul]; refine sum_congr rfl fun r' _ ↦ by ring
        _ ≤ 436 * Real.log (Real.log X) * M * (1 + M) := by nlinarith
    let P_pos : Finset ℕ := P_hi.filter (fun p ↦ 1 ≤ w p)
    have hP_pos_sub : P_pos ⊆ (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ q ∣ Nat.totient^[j + 1] p) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_hi, hw1⟩
      have hp_le := (mem_filter.mp hp_hi).1
      have hp_pr := (Nat.mem_primesLE.mp hp_le).2
      dsimp only [w] at hw1
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (fun r ↦ r ∣ p - 1)).card)
      rcases mem_filter.mp hr with ⟨hrA, hrp⟩
      exact mem_filter.mpr ⟨hp_le,
        egps_prime_dvd_iterate_totient_succ_of_dvd_sub_one hp_pr hrp (mem_filter.mp hrA).2⟩
    have hfirst_pos : (∑ p ∈ P_pos, (w p : ℝ) / (p : ℝ)) = ∑ p ∈ P_hi, (w p : ℝ) / (p : ℝ) := by
      refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
      simp only [P_pos, mem_filter, hp, true_and, not_le] at hnot
      have : w p = 0 := by omega
      simp [this]
    have hcs : (∑ p ∈ P_pos, (w p : ℝ) / (p : ℝ)) ^ 2 ≤
        (∑ p ∈ P_pos, (1 / (p : ℝ))) * (∑ p ∈ P_pos, (w p : ℝ) ^ 2 / (p : ℝ)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq P_pos
        (fun p ↦ (1 : ℝ) / Real.sqrt (p : ℝ)) (fun p ↦ (w p : ℝ) / Real.sqrt (p : ℝ))
      have h1 : ∀ p ∈ P_pos, ((1 : ℝ) / Real.sqrt (p : ℝ)) * ((w p : ℝ) / Real.sqrt (p : ℝ)) =
          (w p : ℝ) / (p : ℝ) := fun p _ ↦ by
        calc (1 : ℝ) / Real.sqrt (p : ℝ) * ((w p : ℝ) / Real.sqrt (p : ℝ))
            = (w p : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          _ = (w p : ℝ) / (p : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]
      have h2 : ∀ p ∈ P_pos, ((1 : ℝ) / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := fun p _ ↦ by
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      have h3 : ∀ p ∈ P_pos, ((w p : ℝ) / Real.sqrt (p : ℝ)) ^ 2 = (w p : ℝ) ^ 2 / (p : ℝ) :=
        fun p _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      rwa [sum_congr rfl h1, sum_congr rfl h2, sum_congr rfl h3] at h
    have hS_ge : (1 / 144 : ℝ) * Real.log (Real.log X) * M / (436 * (1 + M)) ≤
        ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ q ∣ Nat.totient^[j + 1] p), (1 / (p : ℝ)) := by
      have hsub_sum : (∑ p ∈ P_pos, (1 / (p : ℝ))) ≤
          ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ q ∣ Nat.totient^[j + 1] p), (1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hP_pos_sub fun p _ _ ↦
          one_div_nonneg.mpr (Nat.cast_nonneg p)
      have h2_le : (∑ p ∈ P_pos, (w p : ℝ) ^ 2 / (p : ℝ)) ≤
          436 * Real.log (Real.log X) * M * (1 + M) :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦
          div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)).trans hsecond_ub
      have hsq_lb : ((1 / 12 : ℝ) * Real.log (Real.log X) * M) ^ 2 ≤
          (∑ p ∈ P_pos, (1 / (p : ℝ))) * (436 * Real.log (Real.log X) * M * (1 + M)) := by
        have hnn_lhs : 0 ≤ (1 / 12 : ℝ) * Real.log (Real.log X) * M :=
          mul_nonneg (mul_nonneg (by norm_num) hll_pos.le) hM_pos.le
        have hnn_sum : 0 ≤ ∑ p ∈ P_pos, (1 / (p : ℝ)) :=
          sum_nonneg fun p _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg p)
        exact (pow_le_pow_left₀ hnn_lhs (hfirst_pos.symm ▸ hfirst_lb) 2).trans
          (hcs.trans (mul_le_mul_of_nonneg_left h2_le hnn_sum))
      have hden_pos : 0 < 436 * Real.log (Real.log X) * M * (1 + M) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hll_pos) hM_pos) (by linarith)
      have hdiv := (div_le_iff₀ hden_pos).mpr hsq_lb
      refine (le_of_eq ?_).trans (hdiv.trans hsub_sum)
      field_simp [hll_pos.ne', hM_pos.ne', (by linarith : 1 + M ≠ 0)]
      ring
    exact egps_inductive_step_algebra hc_pos hc_le1 hll_ge2 hM_pos (hll_X' ▸ hM_ge) hS_ge

/-- **EGPS lower-tail non-divisibility bound for iterated totients**: for every $k \ge 1$ and
$0 < \delta < 1$, there exist $c > 0$, $C_1 > 0$, and $N_0 \in \mathbb{N}$ such that for all
$N \ge N_0$ and all primes $q \le (\log \log N)^{k - \delta}$,
$$\frac{\#\{1 \le n \le N : q \nmid \varphi^{[k]}(n)\}}{N}
  \le \frac{1}{\sqrt{N}} + C_1 \exp\bigl(-c (\log \log N)^\delta\bigr).$$ -/
theorem exists_card_not_prime_dvd_totient_iterate_le {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c > 0, ∃ C₁ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
      (q : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) - δ) →
      (((Icc 1 N).filter (fun n ↦ ¬ (q ∣ Nat.totient^[k] n))).card : ℝ) / (N : ℝ) ≤
        1 / Real.sqrt (N : ℝ) + C₁ * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) := by
  obtain ⟨c, hc_pos, _, X₀, hX₀_ee, hchain⟩ := egps_exists_chain_recip_sum_ge k hk k hk
  obtain ⟨X_m, hX_m⟩ := Filter.eventually_atTop.mp
    (EulerProduct.tendsto_prod_prime_div_sub_one_div_log.eventually
      (Iio_mem_nhds (lt_add_one (Real.exp Real.eulerMascheroniConstant))))
  let C_m : ℝ := Real.exp Real.eulerMascheroniConstant + 1
  let C₁ : ℝ := 2 * (Real.log 4 + 4) * C_m
  let N₀ : ℕ := max ⌈max X₀ (max X_m (Real.exp (Real.exp 1)))⌉₊ 10
  refine ⟨c, hc_pos, C₁, by dsimp [C₁, C_m]; positivity, N₀, fun N hN q hq hq_le ↦ ?_⟩
  have hN_ge_X0 : X₀ ≤ (N : ℝ) := (le_max_left _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  have hN_ge_Xm : X_m ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN))
  have hN_ee : Real.exp (Real.exp 1) ≤ (N : ℝ) := hX₀_ee.trans hN_ge_X0
  have hN_pos : (0 : ℝ) < (N : ℝ) := (Real.exp_pos _).trans_le hN_ee
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hll_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := egps_one_le_log_log hN_ee
  have hq_le_K : (q : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ k := by
    refine hq_le.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hll_ge1 (by linarith)
  have hSk := hchain (N : ℝ) hN_ge_X0 q hq hq_le_K
  have hSk_lb : c * (Real.log (Real.log (N : ℝ))) ^ δ ≤
      ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ q ∣ Nat.totient^[k] p), (1 / (p : ℝ)) := by
    rw [Nat.floor_natCast] at hSk
    refine (mul_le_mul_of_nonneg_left ?_ hc_pos.le).trans hSk
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (Nat.cast_pos.mpr hq.pos)]
      calc (Real.log (Real.log (N : ℝ))) ^ δ * (q : ℝ)
          ≤ (Real.log (Real.log (N : ℝ))) ^ δ * (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) - δ) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = (Real.log (Real.log (N : ℝ))) ^ (k : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
        _ = (Real.log (Real.log (N : ℝ))) ^ k := Real.rpow_natCast _ k
    · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hll_ge1 hδ1.le
  let f : ℕ → ℝ := fun n ↦ if ∀ p ∈ n.primeFactors, ¬ (q ∣ Nat.totient^[k] p) then 1 else 0
  have hf1 : f 1 = 1 := by simp [f]
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_le : ∀ n, f n ≤ 1 := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
  have hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n := fun m n hm hn ↦ by
    dsimp [f]
    by_cases hmn : ∀ p ∈ (m * n).primeFactors, ¬ (q ∣ Nat.totient^[k] p)
    · have hm' : ∀ p ∈ m.primeFactors, ¬ (q ∣ Nat.totient^[k] p) := fun p hp ↦
        hmn p (Nat.primeFactors_mul (Nat.pos_iff_ne_zero.mp hm) (Nat.pos_iff_ne_zero.mp hn) ▸
          mem_union_left _ hp)
      have hn' : ∀ p ∈ n.primeFactors, ¬ (q ∣ Nat.totient^[k] p) := fun p hp ↦
        hmn p (Nat.primeFactors_mul (Nat.pos_iff_ne_zero.mp hm) (Nat.pos_iff_ne_zero.mp hn) ▸
          mem_union_right _ hp)
      rw [ite_eq_left hmn, ite_eq_left hm', ite_eq_left hn']; norm_num
    · rw [ite_eq_right hmn]
      exact mul_nonneg (hf0 m) (hf0 n)
  have hcard_le_sum : (((Icc 1 N).filter (fun n ↦ ¬ (q ∣ Nat.totient^[k] n))).card : ℝ) ≤
      ∑ n ∈ Icc 1 N, f n := by
    rw [← sum_boole]
    refine sum_le_sum fun n _ ↦ ?_
    by_cases h1 : q ∣ Nat.totient^[k] n
    · simp only [h1, not_true_eq_false, ↓reduceIte]; exact hf0 n
    · have h2 : ∀ p ∈ n.primeFactors, ¬ (q ∣ Nat.totient^[k] p) := fun p hp hqp ↦
        h1 (hqp.trans (egps_iterate_totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) k))
      dsimp [f]; rw [ite_eq_left h1, ite_eq_left h2]
  have hHR := Nat.sum_Icc_le_sqrt_add_mul_prod_inv_sub hf1 hf0 hf_le hsub hN_ge3
  rw [Nat.floor_natCast] at hHR
  have hprod_le : (∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹) ≤
      (C_m * Real.log (N : ℝ)) * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) := by
    let P_hit := (Nat.primesLE N).filter (fun p ↦ q ∣ Nat.totient^[k] p)
    let P_miss := (Nat.primesLE N).filter (fun p ↦ ¬ (q ∣ Nat.totient^[k] p))
    have hsplit : ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹ =
        ∏ p ∈ P_miss, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE N)
        (fun p ↦ ¬ (q ∣ Nat.totient^[k] p))]
      have hhit1 : ∏ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ ¬ (q ∣ Nat.totient^[k] p)),
          (1 - f p / (p : ℝ))⁻¹ = 1 := Finset.prod_eq_one fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpP, hqp⟩
        have hpr := (Nat.mem_primesLE.mp hpP).2
        have hfp : f p = 0 := by
          dsimp [f]; rw [ite_eq_right]; push Not
          exact ⟨p, hpr.primeFactors.symm ▸ mem_singleton_self p, not_not.mp hqp⟩
        simp [hfp]
      rw [hhit1, mul_one]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rcases mem_filter.mp hp with ⟨hpP, hnot⟩
      have hpr := (Nat.mem_primesLE.mp hpP).2
      have hfp : f p = 1 := by
        dsimp [f]; rw [ite_eq_left]; intro r hr
        rw [hpr.primeFactors, mem_singleton] at hr; exact hr ▸ hnot
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      rw [hfp]; field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    have hfull_eq : (∏ p ∈ P_miss, ((p : ℝ) / ((p : ℝ) - 1))) =
        (∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))) *
          ∏ p ∈ P_hit, (1 - 1 / (p : ℝ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE N) (fun p ↦ q ∣ Nat.totient^[k] p),
        mul_comm (∏ p ∈ P_hit, _), mul_assoc]
      have hinv1 : (∏ p ∈ P_hit, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ P_hit, (1 - 1 / (p : ℝ))) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
      rw [hinv1, mul_one]
    have hmertens : (∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))) ≤ C_m * Real.log (N : ℝ) := by
      have hm := hX_m (N : ℝ) hN_ge_Xm
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      have heq_set : (Icc 1 ⌊(N : ℝ)⌋₊).filter Nat.Prime = Nat.primesLE N := by
        ext p; simp only [mem_filter, mem_Icc, Nat.mem_primesLE, Nat.floor_natCast]
        exact ⟨fun ⟨⟨_, hle⟩, hpr⟩ ↦ ⟨hle, hpr⟩, fun ⟨hle, hpr⟩ ↦ ⟨⟨hpr.one_le, hle⟩, hpr⟩⟩
      rw [heq_set] at hm
      exact ((div_lt_iff₀ hlogN_pos).mp hm).le
    have hexp_hit : (∏ p ∈ P_hit, (1 - 1 / (p : ℝ))) ≤
        Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) := by
      calc (∏ p ∈ P_hit, (1 - 1 / (p : ℝ)))
          ≤ ∏ p ∈ P_hit, Real.exp (-(1 / (p : ℝ))) :=
            Finset.prod_le_prod₀ (fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
              have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith)
              (fun p _ ↦ by linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))])
        _ = Real.exp (-∑ p ∈ P_hit, (1 / (p : ℝ))) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) :=
            Real.exp_le_exp.mpr (by linarith)
    rw [hsplit, hfull_eq]
    exact mul_le_mul hmertens hexp_hit
      (Finset.prod_nonneg fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
        have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith)
      (mul_nonneg (by dsimp [C_m]; positivity) (Real.log_nonneg (by linarith)))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have htot_bd : (((Icc 1 N).filter (fun n ↦ ¬ (q ∣ Nat.totient^[k] n))).card : ℝ) ≤
      Real.sqrt (N : ℝ) + C₁ * (N : ℝ) * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) := by
    calc _ ≤ Real.sqrt (N : ℝ) + (2 * (Real.log 4 + 4) * (N : ℝ) / Real.log (N : ℝ)) *
          ((C_m * Real.log (N : ℝ)) * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ)) :=
        (hcard_le_sum.trans hHR).trans (_root_.add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod_le (by positivity)))
      _ = Real.sqrt (N : ℝ) + C₁ * (N : ℝ) * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) := by
          dsimp [C₁]; field_simp [hlogN_pos.ne']
  have hsqrt_div : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    rw [div_eq_div_iff hN_pos.ne' (Real.sqrt_pos.mpr hN_pos).ne', one_mul,
      Real.mul_self_sqrt hN_pos.le]
  have hdiv_exp : C₁ * (N : ℝ) * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) / (N : ℝ) =
      C₁ * Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ δ) := by
    field_simp [hN_pos.ne']
  exact (div_le_div_of_nonneg_right htot_bd hN_pos.le).trans_eq
    (by rw [add_div, hsqrt_div, hdiv_exp])

end PrimeDivisibilityBounds

end PaperLib.Nat
