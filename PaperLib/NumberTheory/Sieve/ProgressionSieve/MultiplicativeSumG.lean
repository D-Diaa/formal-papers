/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Multiplicative Totient Summatory Bounds for the Selberg Sieve

This module establishes the prime-peeling totient scaling inequality and explicit constructive
logarithmic lower bounds for `totientSumG q z = ∑_{d ∈ coprimeSqfreeSupport q z} (φ(d) : ℝ)⁻¹`
(Ward 1927; van Lint–Richert 1965; Montgomery–Vaughan 1973, *Mathematika* 20, Lemma 4;
Friedlander–Iwaniec, *Opera de Cribro*, Ch. 7).

## Main declarations

* **Basic properties and small-`m` rational evaluations**: `ProgressionSieve.totientSumG_eq_sum`,
  `coprimeSqfreeSupport_eq_empty_of_lt_one`, `one_mem_coprimeSqfreeSupport`,
  `coprimeSqfreeSupport_mono`, `totientSumG_eq_zero_of_lt_one`, `totientSumG_nonneg`,
  `one_le_totientSumG`, `totientSumG_mono`, `totientSumG_eq_totientSumG_natFloor`,
  `totientSumG_one_one` .. `totientSumG_one_six`, `totientSumG_one_eval`,
  `totientSumG_one_eval_seven_to_thirteen`, `totientSumG_one_eval_fourteen_to_twenty`, and
  `totientSumG_one_ge_log_add_const_small`.
* **Prime-peeling identity and global totient scaling (Montgomery–Vaughan Lemma 4)**:
  `ProgressionSieve.coprimeSqfreeSupport_mul_of_dvd`, `totientSumG_mul_of_dvd`,
  `totientSumG_mul_prime_of_not_dvd`, `totientSumG_prime_peel_le`, and
  `totient_div_mul_totientSumG_one_le`.
* **Constructive global logarithmic bounds**: `ProgressionSieve.totientSumG_one_nat_eq_six_decomp`,
  `coprimeSixHarmonic`, `coprimeSixHarmonic_zero`, `coprimeSixHarmonic_mono`,
  `coprimeSixHarmonic_le_totientSumG_six`, `totientSumG_mod_six_pair_gt_third_log`,
  `coprimeSixHarmonic_ge_third_log_add`, `log_add_985_le_totientSumG_one`,
  `log_le_totientSumG_one`, `totientSumG_ge_totient_div_mul_log_add`, and
  `totientSumG_ge_totient_div_mul_log`.
* **Sharpness of the `φ(q) / q` modulus factor**: `ProgressionSieve.totientSumG_six_four`,
  `totientSumG_six_six`, `totientSumG_thirty_six`, `totientSumG_six_six_lt_totientSumG_one_six`,
  and `totientSumG_modulus_scaling_sharp`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### 1. Basic Structural Properties and Monotonicity of `totientSumG` -/

/-- Explicit summatory formula for `totientSumG q z` over `coprimeSqfreeSupport q z`. -/
theorem totientSumG_eq_sum (q : ℕ) (z : ℝ) :
    totientSumG q z = ∑ d ∈ coprimeSqfreeSupport q z, (Nat.totient d : ℝ)⁻¹ :=
  rfl

/-- Below truncation level `1`, `coprimeSqfreeSupport q z` is empty. -/
theorem coprimeSqfreeSupport_eq_empty_of_lt_one (q : ℕ) {z : ℝ} (hz : z < 1) :
    coprimeSqfreeSupport q z = ∅ := by
  ext d
  simp only [mem_coprimeSqfreeSupport_iff, Finset.notMem_empty, iff_false, not_and]
  intro hd_range _ _
  have hfloor : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr hz
  omega

/-- For every modulus `q` and truncation level `z ≥ 1`, `1 ∈ coprimeSqfreeSupport q z`. -/
theorem one_mem_coprimeSqfreeSupport (q : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    1 ∈ coprimeSqfreeSupport q z := by
  rw [mem_coprimeSqfreeSupport_iff]
  exact ⟨⟨le_rfl, Nat.le_floor (by exact_mod_cast hz)⟩, squarefree_one, Nat.coprime_one_left q⟩

/-- Monotonicity of `coprimeSqfreeSupport q z` with respect to the truncation level `z`. -/
theorem coprimeSqfreeSupport_mono (q : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    coprimeSqfreeSupport q z₁ ⊆ coprimeSqfreeSupport q z₂ := by
  intro d hd
  rw [mem_coprimeSqfreeSupport_iff] at hd ⊢
  exact ⟨⟨hd.1.1, hd.1.2.trans (Nat.floor_le_floor hz)⟩, hd.2.1, hd.2.2⟩

/-- Below truncation level `1`, `totientSumG q z = 0`. -/
theorem totientSumG_eq_zero_of_lt_one (q : ℕ) {z : ℝ} (hz : z < 1) :
    totientSumG q z = 0 := by
  rw [totientSumG_eq_sum, coprimeSqfreeSupport_eq_empty_of_lt_one q hz, Finset.sum_empty]

/-- Nonnegativity `0 ≤ totientSumG q z` for all `q : ℕ` and `z : ℝ`. -/
theorem totientSumG_nonneg (q : ℕ) (z : ℝ) : 0 ≤ totientSumG q z := by
  rw [totientSumG_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Unit lower bound `1 ≤ totientSumG q z` whenever `1 ≤ z`, isolated from the `d = 1` summand. -/
theorem one_le_totientSumG (q : ℕ) {z : ℝ} (hz : 1 ≤ z) : 1 ≤ totientSumG q z := by
  rw [totientSumG_eq_sum]
  have hle : (Nat.totient 1 : ℝ)⁻¹ ≤ ∑ d ∈ coprimeSqfreeSupport q z, (Nat.totient d : ℝ)⁻¹ :=
    Finset.single_le_sum (f := fun d : ℕ ↦ (Nat.totient d : ℝ)⁻¹) (fun _ _ ↦ by positivity)
      (one_mem_coprimeSqfreeSupport q hz)
  simpa [Nat.totient_one] using hle

/-- Monotonicity of `totientSumG q` in the truncation variable `z`. -/
theorem totientSumG_mono (q : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    totientSumG q z₁ ≤ totientSumG q z₂ := by
  rw [totientSumG_eq_sum, totientSumG_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (coprimeSqfreeSupport_mono q hz)
    fun _ _ _ ↦ by positivity

/-- Floor reduction `totientSumG q z = totientSumG q (⌊z⌋₊ : ℝ)` for every `z ≥ 0`. -/
theorem totientSumG_eq_totientSumG_natFloor (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    totientSumG q z = totientSumG q (⌊z⌋₊ : ℝ) := by
  have hz_floor : 0 ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast Nat.zero_le ⌊z⌋₊
  have _hsum_nonneg : 0 ≤ z + (⌊z⌋₊ : ℝ) := add_nonneg hz hz_floor
  have hsupp : coprimeSqfreeSupport q z = coprimeSqfreeSupport q (⌊z⌋₊ : ℝ) := by
    ext d
    simp only [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
  rw [totientSumG_eq_sum, totientSumG_eq_sum, hsupp]

/-! ### 2. Step Recurrences, Small-`m` Rational Evaluations, and Bounded-Range Log Bounds -/

private lemma msg_totientSumG_one_succ_sqfree {m t : ℕ} {prev next : ℝ}
    (hprev : totientSumG 1 (m : ℝ) = prev) (hsq : Squarefree (m + 1))
    (htot : (m + 1).totient = t) (hnext : prev + (t : ℝ)⁻¹ = next) :
    totientSumG 1 (((m + 1 : ℕ) : ℝ)) = next := by
  have hsupp : coprimeSqfreeSupport 1 (((m + 1 : ℕ) : ℝ)) =
      insert (m + 1) (coprimeSqfreeSupport 1 (m : ℝ)) := by
    ext d
    simp only [mem_coprimeSqfreeSupport_iff, Finset.mem_insert, Nat.floor_natCast]
    refine ⟨fun ⟨⟨hd1, hdm⟩, hd_sq, hd_cop⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hdm with rfl | _
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd1, by omega⟩, hd_sq, hd_cop⟩
    · rcases h with rfl | ⟨⟨hd1, hdm⟩, hd_sq, hd_cop⟩
      · exact ⟨⟨by omega, le_rfl⟩, hsq, Nat.coprime_one_right (m + 1)⟩
      · exact ⟨⟨hd1, by omega⟩, hd_sq, hd_cop⟩
  have hnot_mem : m + 1 ∉ coprimeSqfreeSupport 1 (m : ℝ) := by
    rw [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    omega
  rw [totientSumG_eq_sum 1 (((m + 1 : ℕ) : ℝ)), hsupp, Finset.sum_insert hnot_mem,
    ← totientSumG_eq_sum, hprev, htot, ← hnext]
  ring

private lemma msg_totientSumG_one_succ_not_sqfree {m : ℕ} {prev : ℝ}
    (hprev : totientSumG 1 (m : ℝ) = prev) (hnsq : ¬ Squarefree (m + 1)) :
    totientSumG 1 (((m + 1 : ℕ) : ℝ)) = prev := by
  have hsupp : coprimeSqfreeSupport 1 (((m + 1 : ℕ) : ℝ)) = coprimeSqfreeSupport 1 (m : ℝ) := by
    ext d
    simp only [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    refine ⟨fun ⟨⟨hd1, hdm⟩, hd_sq, hd_cop⟩ ↦ ?_,
      fun ⟨⟨hd1, hdm⟩, hd_sq, hd_cop⟩ ↦ ⟨⟨hd1, by omega⟩, hd_sq, hd_cop⟩⟩
    rcases eq_or_lt_of_le hdm with rfl | _
    · exact False.elim (hnsq hd_sq)
    · exact ⟨⟨hd1, by omega⟩, hd_sq, hd_cop⟩
  rw [totientSumG_eq_sum 1 (((m + 1 : ℕ) : ℝ)), hsupp, ← totientSumG_eq_sum, hprev]

private lemma msg_step_prime {m : ℕ} {prev next : ℝ}
    (hprev : totientSumG 1 (m : ℝ) = prev) (hp : (m + 1).Prime)
    (hnext : prev + (m : ℝ)⁻¹ = next) : totientSumG 1 (((m + 1 : ℕ) : ℝ)) = next :=
  msg_totientSumG_one_succ_sqfree hprev hp.squarefree (Nat.totient_prime hp) (by simpa using hnext)

private lemma msg_sqfree_totient_pq {p q d t : ℕ}
    (hd : p * q = d) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ht : (p - 1) * (q - 1) = t) : Squarefree d ∧ d.totient = t := by
  subst hd
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hq.squarefree⟩, ?_⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq, ht]

private lemma msg_step_pq {m p q t : ℕ} {prev next : ℝ}
    (hprev : totientSumG 1 (m : ℝ) = prev) (hd : p * q = m + 1)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ht : (p - 1) * (q - 1) = t) (hnext : prev + (t : ℝ)⁻¹ = next) :
    totientSumG 1 (((m + 1 : ℕ) : ℝ)) = next :=
  msg_totientSumG_one_succ_sqfree hprev (msg_sqfree_totient_pq hd hp hq hne ht).1
    (msg_sqfree_totient_pq hd hp hq hne ht).2 hnext

private lemma msg_step_sq_dvd {m p k : ℕ} {prev : ℝ}
    (hprev : totientSumG 1 (m : ℝ) = prev) (hp : 2 ≤ p) (hdvd : p * p * k = m + 1) :
    totientSumG 1 (((m + 1 : ℕ) : ℝ)) = prev := by
  refine msg_totientSumG_one_succ_not_sqfree hprev fun hsq ↦ ?_
  have hunit : IsUnit p := hsq p ⟨k, hdvd.symm⟩
  rw [Nat.isUnit_iff] at hunit
  omega

/-- Exact evaluation `totientSumG 1 1 = 1`. -/
@[scoped simp]
theorem totientSumG_one_one : totientSumG 1 1 = 1 := by
  have hsupp : coprimeSqfreeSupport 1 (1 : ℝ) = {1} := by
    ext d
    simp only [mem_coprimeSqfreeSupport_iff, Finset.mem_singleton]
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hfl]
    constructor
    · intro h
      omega
    · intro hd1
      subst hd1
      exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, rfl⟩
  rw [totientSumG_eq_sum, hsupp, Finset.sum_singleton, Nat.totient_one]
  norm_num

/-- Exact evaluation `totientSumG 1 2 = 2`. -/
@[scoped simp]
theorem totientSumG_one_two : totientSumG 1 2 = 2 := by
  have h1 : totientSumG 1 ((1 : ℕ) : ℝ) = 1 := by exact_mod_cast totientSumG_one_one
  have h2 := msg_step_prime (m := 1) (next := 2) h1 (by norm_num) (by norm_num)
  exact_mod_cast h2

/-- Exact evaluation `totientSumG 1 3 = 5 / 2`. -/
theorem totientSumG_one_three : totientSumG 1 3 = 5 / 2 := by
  have h2 : totientSumG 1 ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h3 := msg_step_prime (m := 2) (next := 5 / 2) h2 (by norm_num) (by norm_num)
  norm_num at h3
  exact h3

/-- Exact evaluation `totientSumG 1 4 = 5 / 2` (since `4` is not squarefree). -/
theorem totientSumG_one_four : totientSumG 1 4 = 5 / 2 := by
  simpa using msg_step_sq_dvd (m := 3) (p := 2) (k := 1)
    (by simpa using totientSumG_one_three) (by decide) (by norm_num)

/-- Exact evaluation `totientSumG 1 5 = 11 / 4`. -/
theorem totientSumG_one_five : totientSumG 1 5 = 11 / 4 := by
  simpa using msg_step_prime (m := 4) (by simpa using totientSumG_one_four)
    (by norm_num) (by norm_num)

/-- Exact evaluation `totientSumG 1 6 = 13 / 4`. -/
theorem totientSumG_one_six : totientSumG 1 6 = 13 / 4 := by
  simpa using msg_step_pq (m := 5) (p := 2) (q := 3) (t := 2)
    (by simpa using totientSumG_one_five)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)

/-- Exact closed-form rational values of `totientSumG 1 m` for `1 ≤ m ≤ 6`. -/
theorem totientSumG_one_eval :
    totientSumG 1 1 = 1 ∧ totientSumG 1 2 = 2 ∧ totientSumG 1 3 = 5 / 2 ∧
      totientSumG 1 4 = 5 / 2 ∧ totientSumG 1 5 = 11 / 4 ∧ totientSumG 1 6 = 13 / 4 :=
  ⟨totientSumG_one_one, totientSumG_one_two, totientSumG_one_three,
    totientSumG_one_four, totientSumG_one_five, totientSumG_one_six⟩

/-- Exact closed-form rational values of `totientSumG 1 m` for `7 ≤ m ≤ 13`. -/
theorem totientSumG_one_eval_seven_to_thirteen :
    totientSumG 1 7 = 41 / 12 ∧ totientSumG 1 8 = 41 / 12 ∧ totientSumG 1 9 = 41 / 12 ∧
      totientSumG 1 10 = 11 / 3 ∧ totientSumG 1 11 = 113 / 30 ∧
      totientSumG 1 12 = 113 / 30 ∧ totientSumG 1 13 = 77 / 20 := by
  have h7 : totientSumG 1 7 = 41 / 12 := by
    simpa using msg_step_prime (m := 6) (by simpa using totientSumG_one_six)
      (by norm_num) (by norm_num)
  have h8 : totientSumG 1 8 = 41 / 12 := by
    simpa using msg_step_sq_dvd (m := 7) (p := 2) (k := 2) (by simpa using h7)
      (by decide) (by norm_num)
  have h9 : totientSumG 1 9 = 41 / 12 := by
    simpa using msg_step_sq_dvd (m := 8) (p := 3) (k := 1) (by simpa using h8)
      (by decide) (by norm_num)
  have h10 : totientSumG 1 10 = 11 / 3 := by
    simpa using msg_step_pq (m := 9) (p := 2) (q := 5) (t := 4) (by simpa using h9)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h11 : totientSumG 1 11 = 113 / 30 := by
    simpa using msg_step_prime (m := 10) (by simpa using h10) (by norm_num) (by norm_num)
  have h12 : totientSumG 1 12 = 113 / 30 := by
    simpa using msg_step_sq_dvd (m := 11) (p := 2) (k := 3) (by simpa using h11)
      (by decide) (by norm_num)
  have h13 : totientSumG 1 13 = 77 / 20 := by
    simpa using msg_step_prime (m := 12) (by simpa using h12) (by norm_num) (by norm_num)
  exact ⟨h7, h8, h9, h10, h11, h12, h13⟩

/-- Exact closed-form rational values of `totientSumG 1 m` for `14 ≤ m ≤ 20`. -/
theorem totientSumG_one_eval_fourteen_to_twenty :
    totientSumG 1 14 = 241 / 60 ∧ totientSumG 1 15 = 497 / 120 ∧
      totientSumG 1 16 = 497 / 120 ∧ totientSumG 1 17 = 1009 / 240 ∧
      totientSumG 1 18 = 1009 / 240 ∧ totientSumG 1 19 = 3067 / 720 ∧
      totientSumG 1 20 = 3067 / 720 := by
  have h13 : totientSumG 1 13 = 77 / 20 := totientSumG_one_eval_seven_to_thirteen.2.2.2.2.2.2
  have h14 : totientSumG 1 14 = 241 / 60 := by
    simpa using msg_step_pq (m := 13) (p := 2) (q := 7) (t := 6) (by simpa using h13)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h15 : totientSumG 1 15 = 497 / 120 := by
    simpa using msg_step_pq (m := 14) (p := 3) (q := 5) (t := 8) (by simpa using h14)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h16 : totientSumG 1 16 = 497 / 120 := by
    simpa using msg_step_sq_dvd (m := 15) (p := 2) (k := 4) (by simpa using h15)
      (by decide) (by norm_num)
  have h17 : totientSumG 1 17 = 1009 / 240 := by
    simpa using msg_step_prime (m := 16) (by simpa using h16) (by norm_num) (by norm_num)
  have h18 : totientSumG 1 18 = 1009 / 240 := by
    simpa using msg_step_sq_dvd (m := 17) (p := 3) (k := 2) (by simpa using h17)
      (by decide) (by norm_num)
  have h19 : totientSumG 1 19 = 3067 / 720 := by
    simpa using msg_step_prime (m := 18) (by simpa using h18) (by norm_num) (by norm_num)
  have h20 : totientSumG 1 20 = 3067 / 720 := by
    simpa using msg_step_sq_dvd (m := 19) (p := 2) (k := 5) (by simpa using h19)
      (by decide) (by norm_num)
  exact ⟨h14, h15, h16, h17, h18, h19, h20⟩

private lemma msg_jump_add {m d t : ℕ} {prev next : ℝ}
    (hprev : prev ≤ totientSumG 1 (m : ℝ)) (hmd : m < d)
    (hsq_tot : Squarefree d ∧ d.totient = t) (hnext : next ≤ prev + (t : ℝ)⁻¹) :
    next ≤ totientSumG 1 (d : ℝ) := by
  have hd_mem : d ∈ coprimeSqfreeSupport 1 (d : ℝ) := by
    rw [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    exact ⟨⟨by omega, le_rfl⟩, hsq_tot.1, Nat.coprime_one_right d⟩
  have hd_not_mem : d ∉ coprimeSqfreeSupport 1 (m : ℝ) := by
    rw [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    omega
  have hsub : insert d (coprimeSqfreeSupport 1 (m : ℝ)) ⊆ coprimeSqfreeSupport 1 (d : ℝ) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · exact hd_mem
    · exact coprimeSqfreeSupport_mono 1 (by exact_mod_cast hmd.le) hxm
  have hins := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x : ℕ ↦ (Nat.totient x : ℝ)⁻¹) (fun _ _ _ ↦ by positivity)
  rw [Finset.sum_insert hd_not_mem, ← totientSumG_eq_sum, ← totientSumG_eq_sum, hsq_tot.2] at hins
  linarith

private lemma msg_jump_prime {m d : ℕ} {prev next : ℝ}
    (hprev : prev ≤ totientSumG 1 (m : ℝ)) (hmd : m < d) (hp : d.Prime)
    (hnext : next ≤ prev + ((d - 1 : ℕ) : ℝ)⁻¹) : next ≤ totientSumG 1 (d : ℝ) :=
  msg_jump_add hprev hmd ⟨hp.squarefree, Nat.totient_prime hp⟩ hnext

private lemma msg_jump_pq {m d p q t : ℕ} {prev next : ℝ}
    (hprev : prev ≤ totientSumG 1 (m : ℝ)) (hmd : m < d)
    (hd : p * q = d) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ht : (p - 1) * (q - 1) = t) (hnext : next ≤ prev + (t : ℝ)⁻¹) :
    next ≤ totientSumG 1 (d : ℝ) :=
  msg_jump_add hprev hmd (msg_sqfree_totient_pq hd hp hq hne ht) hnext

private lemma msg_jump_six_mul_prime {m d r t : ℕ} {prev next : ℝ}
    (hprev : prev ≤ totientSumG 1 (m : ℝ)) (hmd : m < d)
    (hd : 6 * r = d) (hr : r.Prime) (hr5 : 5 ≤ r)
    (ht : 2 * (r - 1) = t) (hnext : next ≤ prev + (t : ℝ)⁻¹) :
    next ≤ totientSumG 1 (d : ℝ) := by
  have hsq6 : Squarefree 6 ∧ (6 : ℕ).totient = 2 :=
    msg_sqfree_totient_pq (p := 2) (q := 3) rfl Nat.prime_two Nat.prime_three (by decide) rfl
  have hndvd : ¬ r ∣ 6 := by
    intro hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne5 : r ≠ 5 := by
      intro h5
      rw [h5] at hdvd
      exact absurd hdvd (by decide)
    have hne6 : r ≠ 6 := fun h6 ↦ absurd (h6 ▸ hr) (by norm_num)
    omega
  have hcop : Nat.Coprime 6 r := Nat.coprime_comm.mp (hr.coprime_iff_not_dvd.mpr hndvd)
  have hsq_d : Squarefree d ∧ d.totient = t := by
    subst hd
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hsq6.1, hr.squarefree⟩, ?_⟩
    rw [Nat.totient_mul hcop, hsq6.2, Nat.totient_prime hr, ht]
  exact msg_jump_add hprev hmd hsq_d hnext

private lemma msg_totientSumG_anchor_bounds :
    (35549 / 7920 : ℝ) ≤ totientSumG 1 (23 : ℝ) ∧
      (266993 / 55440 : ℝ) ≤ totientSumG 1 (33 : ℝ) ∧
      (36193 / 6930 : ℝ) ≤ totientSumG 1 (46 : ℝ) ∧
      (175541627 / 33153120 : ℝ) ≤ totientSumG 1 (53 : ℝ) := by
  have h20 : (3067 / 720 : ℝ) ≤ totientSumG 1 (20 : ℝ) := by
    have heq := totientSumG_one_eval_fourteen_to_twenty.2.2.2.2.2.2
    norm_num at heq ⊢
    exact heq.ge
  have h21 := msg_jump_pq h20 (d := 21) (p := 3) (q := 7) (t := 12) (next := 3127 / 720)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h22 := msg_jump_pq h21 (d := 22) (p := 2) (q := 11) (t := 10) (next := 3199 / 720)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h23 := msg_jump_prime h22 (d := 23) (next := 35549 / 7920)
    (by decide) (by norm_num) (by norm_num)
  have h26 := msg_jump_pq h23 (d := 26) (p := 2) (q := 13) (t := 12) (next := 36209 / 7920)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h29 := msg_jump_prime h26 (d := 29) (next := 255443 / 55440)
    (by decide) (by norm_num) (by norm_num)
  have h30 := msg_jump_six_mul_prime h29 (d := 30) (r := 5) (t := 8) (next := 262373 / 55440)
    (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h31 := msg_jump_prime h30 (d := 31) (next := 264221 / 55440)
    (by decide) (by norm_num) (by norm_num)
  have h33 := msg_jump_pq h31 (d := 33) (p := 3) (q := 11) (t := 20) (next := 266993 / 55440)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h34 := msg_jump_pq h33 (d := 34) (p := 2) (q := 17) (t := 16) (next := 135229 / 27720)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h35 := msg_jump_pq h34 (d := 35) (p := 5) (q := 7) (t := 24) (next := 17048 / 3465)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h37 := msg_jump_prime h35 (d := 37) (next := 22859 / 4620)
    (by decide) (by norm_num) (by norm_num)
  have h38 := msg_jump_pq h37 (d := 38) (p := 2) (q := 19) (t := 18) (next := 69347 / 13860)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h39 := msg_jump_pq h38 (d := 39) (p := 3) (q := 13) (t := 24) (next := 139849 / 27720)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h41 := msg_jump_prime h39 (d := 41) (next := 70271 / 13860)
    (by decide) (by norm_num) (by norm_num)
  have h42 := msg_jump_six_mul_prime h41 (d := 42) (r := 7) (t := 12) (next := 35713 / 6930)
    (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h43 := msg_jump_prime h42 (d := 43) (next := 17939 / 3465)
    (by decide) (by norm_num) (by norm_num)
  have h46 := msg_jump_pq h43 (d := 46) (p := 2) (q := 23) (t := 22) (next := 36193 / 6930)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h47 := msg_jump_prime h46 (d := 47) (next := 417952 / 79695)
    (by decide) (by norm_num) (by norm_num)
  have h51 := msg_jump_pq h47 (d := 51) (p := 3) (q := 17) (t := 32) (next := 13454159 / 2550240)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h53 := msg_jump_prime h51 (d := 53) (next := 175541627 / 33153120)
    (by decide) (by norm_num) (by norm_num)
  exact ⟨h23, h33, h46, h53⟩

private lemma msg_poly_six_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 ≤ Real.exp u := by
  have hsum := Real.sum_le_exp_of_nonneg hu 7
  have hexpand : (∑ i ∈ Finset.range 7, u ^ i / (Nat.factorial i : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma msg_log_le_of_pow_four {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (hpow : x ≤ (1 + (r / 4) + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 +
      (r / 4) ^ 4 / 24 + (r / 4) ^ 5 / 120 + (r / 4) ^ 6 / 720) ^ 4) :
    Real.log x ≤ r := by
  rw [Real.log_le_iff_le_exp hx]
  have hu : 0 ≤ r / 4 := by linarith
  have hpoly_exp := pow_le_pow_left₀ (by positivity) (msg_poly_six_le_exp hu) 4
  have hexp_four : (Real.exp (r / 4)) ^ 4 = Real.exp r := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

private lemma msg_log_two_le : Real.log 2 ≤ 6932 / 10000 :=
  msg_log_le_of_pow_four (by norm_num) (by norm_num) (by norm_num)

private lemma msg_log_three_le : Real.log 3 ≤ 10987 / 10000 :=
  msg_log_le_of_pow_four (by norm_num) (by norm_num) (by norm_num)

private lemma msg_log_thirteen_le : Real.log 13 ≤ 2565 / 1000 :=
  msg_log_le_of_pow_four (by norm_num) (by norm_num) (by norm_num)

private lemma msg_log_seventeen_le : Real.log 17 ≤ 28333 / 10000 :=
  msg_log_le_of_pow_four (by norm_num) (by norm_num) (by norm_num)

private lemma msg_step_interval_bound {m a b : ℕ} {g_anchor r : ℝ}
    (ha_le_m : a ≤ m) (hm_le_b : m ≤ b) (h_anchor : g_anchor ≤ totientSumG 1 (a : ℝ))
    (hr_nonneg : 0 ≤ r) (hr_anchor : r + 985 / 1000 ≤ g_anchor)
    (hb_pow : ((b : ℝ) + 1) ≤ (1 + (r / 4) + (r / 4) ^ 2 / 2 + (r / 4) ^ 3 / 6 +
      (r / 4) ^ 4 / 24 + (r / 4) ^ 5 / 120 + (r / 4) ^ 6 / 720) ^ 4) :
    Real.log ((m : ℝ) + 1) + 985 / 1000 ≤ totientSumG 1 (m : ℝ) := by
  have hmb : (m : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm_le_b 1
  have hlog_b := msg_log_le_of_pow_four (by positivity) hr_nonneg hb_pow
  have hlog_m := Real.log_le_log (by positivity) hmb
  have hmono := totientSumG_mono 1 (z₁ := (a : ℝ)) (z₂ := (m : ℝ)) (by exact_mod_cast ha_le_m)
  linarith

/-- Explicit logarithmic + constant lower bound `Real.log (m + 1) + 985 / 1000 ≤ totientSumG 1 m`
for all small integers `6 ≤ m ≤ 72`, established across eight monotonicity step intervals. -/
theorem totientSumG_one_ge_log_add_const_small {m : ℕ} (hm₁ : 6 ≤ m) (hm₂ : m ≤ 72) :
    Real.log ((m : ℝ) + 1) + 985 / 1000 ≤ totientSumG 1 (m : ℝ) := by
  obtain ⟨h23, h33, h46, h53⟩ := msg_totientSumG_anchor_bounds
  by_cases h8 : m ≤ 8
  · exact msg_step_interval_bound (a := 6) (b := 8) (g_anchor := 13 / 4) (r := 226 / 100)
      hm₁ h8 (by norm_num [totientSumG_one_six]) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h10 : m ≤ 10
    · exact msg_step_interval_bound (a := 7) (b := 10) (g_anchor := 41 / 12) (r := 243 / 100)
        (by omega) h10 (by norm_num [totientSumG_one_eval_seven_to_thirteen.1])
        (by norm_num) (by norm_num) (by norm_num)
    · by_cases h15 : m ≤ 15
      · exact msg_step_interval_bound (a := 11) (b := 15) (g_anchor := 113 / 30) (r := 278 / 100)
          (by omega) h15 (by norm_num [totientSumG_one_eval_seven_to_thirteen.2.2.2.2.1])
          (by norm_num) (by norm_num) (by norm_num)
      · by_cases h22 : m ≤ 22
        · exact msg_step_interval_bound (a := 15) (b := 22) (g_anchor := 497 / 120)
            (r := 315 / 100) (by omega) h22
            (by norm_num [totientSumG_one_eval_fourteen_to_twenty.2.1])
            (by norm_num) (by norm_num) (by norm_num)
        · by_cases h32 : m ≤ 32
          · exact msg_step_interval_bound (a := 23) (b := 32) (r := 350 / 100)
              (by omega) h32 h23 (by norm_num) (by norm_num) (by norm_num)
          · by_cases h45 : m ≤ 45
            · exact msg_step_interval_bound (a := 33) (b := 45) (r := 383 / 100)
                (by omega) h45 h33 (by norm_num) (by norm_num) (by norm_num)
            · by_cases h67 : m ≤ 67
              · exact msg_step_interval_bound (a := 46) (b := 67) (r := 423 / 100)
                  (by omega) h67 h46 (by norm_num) (by norm_num) (by norm_num)
              · exact msg_step_interval_bound (a := 53) (b := 72) (r := 430 / 100)
                  (by omega) hm₂ h53 (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Prime-Peeling Decomposition and Exact Totient-Scaling Inequality (MV Lemma 4) -/

/-- Multiplying the modulus `q` by any divisor `p ∣ q` leaves `coprimeSqfreeSupport` unchanged,
since `gcd(d, p * q) = 1 ↔ gcd(d, q) = 1` whenever `p ∣ q`. -/
theorem coprimeSqfreeSupport_mul_of_dvd {p q : ℕ} (hpq : p ∣ q) (z : ℝ) :
    coprimeSqfreeSupport (p * q) z = coprimeSqfreeSupport q z := by
  ext d
  simp only [mem_coprimeSqfreeSupport_iff, Nat.coprime_mul_iff_right]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.coprime_dvd_right hpq, h.2.2⟩⟩

/-- Multiplying the modulus `q` by any divisor `p ∣ q` leaves `totientSumG` invariant. -/
theorem totientSumG_mul_of_dvd {p q : ℕ} (hpq : p ∣ q) (z : ℝ) :
    totientSumG (p * q) z = totientSumG q z := by
  rw [totientSumG_eq_sum, totientSumG_eq_sum, coprimeSqfreeSupport_mul_of_dvd hpq z]

private lemma msg_filter_not_dvd_eq_coprimeSqfreeSupport {p q : ℕ} (hp : p.Prime) (z : ℝ) :
    (coprimeSqfreeSupport q z).filter (fun d ↦ ¬ p ∣ d) = coprimeSqfreeSupport (p * q) z := by
  ext d
  simp only [Finset.mem_filter, mem_coprimeSqfreeSupport_iff, Nat.coprime_mul_iff_right]
  have hp_iff : ¬ p ∣ d ↔ Nat.Coprime d p := by rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [hp_iff]
  tauto

private lemma msg_filter_dvd_eq_image_mul {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    {z : ℝ} (hz : 0 ≤ z) :
    (coprimeSqfreeSupport q z).filter (fun d ↦ p ∣ d) =
      (coprimeSqfreeSupport (p * q) (z / (p : ℝ))).image (fun r ↦ p * r) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpq_cop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpq
  ext d
  simp only [Finset.mem_filter, Finset.mem_image, mem_coprimeSqfreeSupport_iff,
    Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨⟨hd1, hdz⟩, hsq, hcop_dq⟩, ⟨r, rfl⟩⟩
    refine ⟨r, ⟨⟨?_, ?_⟩, (Nat.squarefree_mul_iff.mp hsq).2.2,
      Nat.coprime_comm.mp (Nat.squarefree_mul_iff.mp hsq).1,
      (Nat.coprime_mul_iff_left.mp hcop_dq).2⟩, rfl⟩
    · rcases eq_or_ne r 0 with rfl | _
      · simp at hd1
      · omega
    · have hpr_le : ((p * r : ℕ) : ℝ) ≤ z := (Nat.le_floor_iff hz).mp hdz
      exact Nat.le_floor ((le_div_iff₀' hp_pos).mpr (by exact_mod_cast hpr_le))
  · rintro ⟨r, ⟨⟨hr1, hrz⟩, hsq_r, hcop_rp, hcop_rq⟩, rfl⟩
    have hr_real : (r : ℝ) ≤ z / (p : ℝ) := (Nat.le_floor_iff (div_nonneg hz hp_pos.le)).mp hrz
    have hpr_real : ((p * r : ℕ) : ℝ) ≤ z := by
      push_cast
      exact (le_div_iff₀' hp_pos).mp hr_real
    exact ⟨⟨⟨Nat.mul_le_mul hp.pos hr1, Nat.le_floor hpr_real⟩,
      Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_comm.mp hcop_rp, hp.squarefree, hsq_r⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hpq_cop, hcop_rq⟩⟩, dvd_mul_right p r⟩

/-- Exact prime-peeling identity: for every prime `p` with `¬ p ∣ q` and every `z : ℝ`,
partitioning `coprimeSqfreeSupport q z` into multiples and non-multiples of `p` yields
`totientSumG q z = totientSumG (p * q) z + ((p : ℝ) - 1)⁻¹ * totientSumG (p * q) (z / p)`. -/
theorem totientSumG_mul_prime_of_not_dvd {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (z : ℝ) :
    totientSumG q z =
      totientSumG (p * q) z + ((p : ℝ) - 1)⁻¹ * totientSumG (p * q) (z / (p : ℝ)) := by
  rcases lt_or_ge z 0 with hz_neg | hz
  · have hdiv_neg : z / (p : ℝ) < 0 := div_neg_of_neg_of_pos hz_neg (Nat.cast_pos.mpr hp.pos)
    rw [totientSumG_eq_zero_of_lt_one q (hz_neg.trans (by norm_num)),
      totientSumG_eq_zero_of_lt_one (p * q) (hz_neg.trans (by norm_num)),
      totientSumG_eq_zero_of_lt_one (p * q) (hdiv_neg.trans (by norm_num))]
    ring
  · rw [totientSumG_eq_sum q z]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (coprimeSqfreeSupport q z) (fun d ↦ p ∣ d)
      (fun d ↦ (Nat.totient d : ℝ)⁻¹)).symm
    rw [hsplit, msg_filter_not_dvd_eq_coprimeSqfreeSupport hp z,
      msg_filter_dvd_eq_image_mul hp hpq hz]
    have hinj : Set.InjOn (fun r : ℕ ↦ p * r)
        (coprimeSqfreeSupport (p * q) (z / (p : ℝ)) : Set ℕ) :=
      fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hp.pos heq
    rw [Finset.sum_image hinj]
    have hsum_eq :
        (∑ r ∈ coprimeSqfreeSupport (p * q) (z / (p : ℝ)), (Nat.totient (p * r) : ℝ)⁻¹) =
          ((p : ℝ) - 1)⁻¹ *
            ∑ r ∈ coprimeSqfreeSupport (p * q) (z / (p : ℝ)), (Nat.totient r : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [mem_coprimeSqfreeSupport_iff, Nat.coprime_mul_iff_right] at hr
      rw [Nat.totient_mul (Nat.coprime_comm.mp hr.2.2.1), Nat.totient_prime hp]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      push_cast
      rw [hp1, mul_inv]
    rw [hsum_eq, ← totientSumG_eq_sum, ← totientSumG_eq_sum]
    ring

/-- Prime-peeling lower bound (Montgomery–Vaughan Lemma 4, single-prime step): for any prime `p`
with `¬ p ∣ q` and any `z : ℝ`,
`(((p : ℝ) - 1) / (p : ℝ)) * totientSumG q z ≤ totientSumG (p * q) z`. -/
theorem totientSumG_prime_peel_le {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (z : ℝ) :
    (((p : ℝ) - 1) / (p : ℝ)) * totientSumG q z ≤ totientSumG (p * q) z := by
  rcases lt_or_ge z 0 with hz_neg | hz
  · rw [totientSumG_eq_zero_of_lt_one q (hz_neg.trans (by norm_num)),
      totientSumG_eq_zero_of_lt_one (p * q) (hz_neg.trans (by norm_num)), mul_zero]
  · have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hmono := totientSumG_mono (p * q) (div_le_self hz hp_gt1.le)
    have hpeel := totientSumG_mul_prime_of_not_dvd hp hpq z
    have hmul_le := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hp_sub_pos.le)
    have hupper : totientSumG q z ≤ (1 + ((p : ℝ) - 1)⁻¹) * totientSumG (p * q) z := by linarith
    have hprod_one : (((p : ℝ) - 1) / (p : ℝ)) * (1 + ((p : ℝ) - 1)⁻¹) = 1 := by
      field_simp [hp_pos.ne', hp_sub_pos.ne']
      ring
    calc (((p : ℝ) - 1) / (p : ℝ)) * totientSumG q z
        ≤ (((p : ℝ) - 1) / (p : ℝ)) * ((1 + ((p : ℝ) - 1)⁻¹) * totientSumG (p * q) z) :=
          mul_le_mul_of_nonneg_left hupper (div_nonneg hp_sub_pos.le hp_pos.le)
      _ = ((((p : ℝ) - 1) / (p : ℝ)) * (1 + ((p : ℝ) - 1)⁻¹)) * totientSumG (p * q) z := by ring
      _ = totientSumG (p * q) z := by rw [hprod_one, one_mul]

/-- Global totient-scaling inequality (Montgomery–Vaughan 1973, Lemma 4): for every modulus `q ≥ 1`
and every real truncation `z : ℝ`,
`((Nat.totient q : ℝ) / (q : ℝ)) * totientSumG 1 z ≤ totientSumG q z`. -/
theorem totient_div_mul_totientSumG_one_le {q : ℕ} (hq : 1 ≤ q) (z : ℝ) :
    ((Nat.totient q : ℝ) / (q : ℝ)) * totientSumG 1 z ≤ totientSumG q z := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases eq_or_lt_of_le hq with rfl | hq_gt1
    · simp [Nat.totient_one]
    · set p : ℕ := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨q₀, hq_eq⟩ := Nat.minFac_dvd q
      have hq₀_pos : 1 ≤ q₀ := by
        rcases eq_or_ne q₀ 0 with rfl | _
        · simp at hq_eq
          omega
        · omega
      have hq₀_lt : q₀ < q := by
        calc q₀ = 1 * q₀ := (one_mul q₀).symm
          _ < p * q₀ := Nat.mul_lt_mul_of_pos_right hp.one_lt hq₀_pos
          _ = q := hq_eq.symm
      have h_ih := ih q₀ hq₀_lt hq₀_pos
      have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hq₀_real_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
      rw [hq_eq]
      by_cases hp_dvd_q₀ : p ∣ q₀
      · rw [totientSumG_mul_of_dvd hp_dvd_q₀ z, Nat.totient_mul_of_dvd hp_dvd_q₀]
        have h_ratio : (((p * q₀.totient : ℕ) : ℝ) / ((p * q₀ : ℕ) : ℝ)) =
            (Nat.totient q₀ : ℝ) / (q₀ : ℝ) := by
          push_cast
          exact mul_div_mul_left (Nat.totient q₀ : ℝ) (q₀ : ℝ) hp_real_pos.ne'
        rwa [h_ratio]
      · have hpeel := totientSumG_prime_peel_le hp hp_dvd_q₀ z
        rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hp_dvd_q₀), Nat.totient_prime hp]
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hp_sub_nonneg : (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
          exact div_nonneg (by linarith) hp_real_pos.le
        have h_ratio : ((((p - 1) * q₀.totient : ℕ) : ℝ) / ((p * q₀ : ℕ) : ℝ)) =
            (((p : ℝ) - 1) / (p : ℝ)) * ((Nat.totient q₀ : ℝ) / (q₀ : ℝ)) := by
          push_cast
          rw [hp1]
          field_simp [hp_real_pos.ne', hq₀_real_pos.ne']
        rw [h_ratio, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h_ih hp_sub_nonneg).trans hpeel

/-! ### 4. Divisor-of-`6` Decomposition and Radical-Kernel Comparison for `totientSumG 6` -/

private lemma msg_totientSumG_div_nat_eq (q m e : ℕ) (he : 1 ≤ e) :
    totientSumG q ((m : ℝ) / (e : ℝ)) = totientSumG q ((m / e : ℕ) : ℝ) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hfloor : ⌊(m : ℝ) / (e : ℝ)⌋₊ = m / e := by
    apply le_antisymm
    · have hle := Nat.floor_le (div_nonneg (Nat.cast_nonneg m) he_pos.le)
      have hmul : ⌊(m : ℝ) / (e : ℝ)⌋₊ * e ≤ m := by exact_mod_cast (le_div_iff₀ he_pos).mp hle
      exact (Nat.le_div_iff_mul_le he).mpr hmul
    · exact Nat.le_floor ((le_div_iff₀ he_pos).mpr (by exact_mod_cast Nat.div_mul_le_self m e))
  have hsupp : coprimeSqfreeSupport q ((m : ℝ) / (e : ℝ)) =
      coprimeSqfreeSupport q ((m / e : ℕ) : ℝ) := by
    ext d
    simp only [mem_coprimeSqfreeSupport_iff, hfloor, Nat.floor_natCast]
  rw [totientSumG_eq_sum, totientSumG_eq_sum, hsupp]

/-- Exact divisor-of-`6` decomposition: classifying `d ∈ coprimeSqfreeSupport 1 m` by
`gcd(d, 6) ∈ {1, 2, 3, 6}` expresses `totientSumG 1 m` in terms of four values of
`totientSumG 6`. -/
theorem totientSumG_one_nat_eq_six_decomp (m : ℕ) :
    totientSumG 1 (m : ℝ) =
      totientSumG 6 (m : ℝ) + totientSumG 6 ((m / 2 : ℕ) : ℝ) +
        (1 / 2 : ℝ) * totientSumG 6 ((m / 3 : ℕ) : ℝ) +
        (1 / 2 : ℝ) * totientSumG 6 ((m / 6 : ℕ) : ℝ) := by
  have hpeel2 := totientSumG_mul_prime_of_not_dvd (q := 1) Nat.prime_two (by decide) (m : ℝ)
  have hpeel3_a := totientSumG_mul_prime_of_not_dvd (q := 2) Nat.prime_three (by decide) (m : ℝ)
  have hpeel3_b :=
    totientSumG_mul_prime_of_not_dvd (q := 2) Nat.prime_three (by decide) ((m : ℝ) / (2 : ℝ))
  have hdiv6_eq : ((m : ℝ) / (2 : ℝ)) / (3 : ℝ) = (m : ℝ) / (6 : ℝ) := by ring
  have hm2 := msg_totientSumG_div_nat_eq 6 m 2 (by decide)
  have hm3 := msg_totientSumG_div_nat_eq 6 m 3 (by decide)
  have hm6 := msg_totientSumG_div_nat_eq 6 m 6 (by decide)
  norm_num at hpeel2 hpeel3_a hpeel3_b hm2 hm3 hm6
  rw [hdiv6_eq] at hpeel3_b
  rw [hpeel2, hpeel3_a, hpeel3_b, hm2, hm3, hm6]
  ring

/-- Partial harmonic sum over positive integers `1 ≤ n ≤ X` coprime to `6`:
`coprimeSixHarmonic X = ∑_{1 ≤ n ≤ X, gcd(n, 6) = 1} n⁻¹`. -/
@[expose]
def coprimeSixHarmonic (X : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ Nat.Coprime n 6), (n : ℝ)⁻¹

/-- Evaluation `coprimeSixHarmonic 0 = 0`. -/
@[scoped simp]
theorem coprimeSixHarmonic_zero : coprimeSixHarmonic 0 = 0 := by
  simp [coprimeSixHarmonic]

/-- Monotonicity of `coprimeSixHarmonic X` in `X : ℕ`. -/
theorem coprimeSixHarmonic_mono {X₁ X₂ : ℕ} (hX : X₁ ≤ X₂) :
    coprimeSixHarmonic X₁ ≤ coprimeSixHarmonic X₂ := by
  rw [coprimeSixHarmonic, coprimeSixHarmonic]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hX)) fun _ _ _ ↦ by positivity

private def msg_radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma msg_radical_pos (n : ℕ) : 1 ≤ msg_radical n :=
  Finset.prod_pos fun _ hp ↦ Nat.pos_of_mem_primeFactors hp

private lemma msg_prime_dvd_prod {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  | @insert a t ha_not_mem ih =>
    rw [Finset.prod_insert ha_not_mem] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · obtain ⟨q, hqt, hpq⟩ := ih hpt
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

private lemma msg_not_dvd_prod_primes {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hp_not_mem : p ∉ s) (hs : ∀ q ∈ s, q.Prime) : ¬ p ∣ ∏ q ∈ s, q := by
  intro hdvd
  obtain ⟨q, hq_mem, hpq_dvd⟩ := msg_prime_dvd_prod hp hdvd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hq_mem)).mp hpq_dvd
  exact hp_not_mem (heq ▸ hq_mem)

private lemma msg_squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop := hp.coprime_iff_not_dvd.mpr (msg_not_dvd_prod_primes hp hp_not_mem hs)
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ih hs⟩

private lemma msg_squarefree_radical (n : ℕ) : Squarefree (msg_radical n) :=
  msg_squarefree_prod_primes fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma msg_prod_subset_primeFactors_dvd {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) : (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp_mem : p ∈ n.primeFactors := hS (Finset.mem_insert_self p s)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hs_sub : s ⊆ n.primeFactors := fun q hq ↦ hS (Finset.mem_insert_of_mem hq)
    have hs_primes : ∀ q ∈ s, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hs_sub hq)
    have hcop := hp.coprime_iff_not_dvd.mpr (msg_not_dvd_prod_primes hp hp_not_mem hs_primes)
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem) (ih hs_sub)

private lemma msg_radical_dvd {n : ℕ} : msg_radical n ∣ n :=
  msg_prod_subset_primeFactors_dvd Finset.Subset.rfl

private lemma msg_radical_le {n : ℕ} (hn : 1 ≤ n) : msg_radical n ≤ n :=
  Nat.le_of_dvd hn msg_radical_dvd

private lemma msg_exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, n = p ^ k * m ∧ 1 ≤ m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdiv : p ∣ n
    · obtain ⟨n₁, hn_eq⟩ := hdiv
      have hn₁_pos : 1 ≤ n₁ := by
        rcases eq_or_ne n₁ 0 with rfl | _
        · simp at hn_eq
          omega
        · omega
      have hn₁_lt : n₁ < n := by
        calc n₁ = 1 * n₁ := (one_mul n₁).symm
          _ < p * n₁ := Nat.mul_lt_mul_of_pos_right hp.one_lt hn₁_pos
          _ = n := hn_eq.symm
      obtain ⟨k₁, m, hn₁_decomp, hm_pos, hm_ndvd⟩ := ih n₁ hn₁_lt hn₁_pos
      refine ⟨k₁ + 1, m, ?_, hm_pos, hm_ndvd⟩
      rw [hn_eq, hn₁_decomp, pow_succ']
      ring
    · exact ⟨0, n, by simp, hn, hdiv⟩

private lemma msg_primeFactors_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hq_dvd, _⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)
  · intro hqp
    subst hqp
    exact ⟨hp, dvd_pow_self q hk, pow_ne_zero k hp.ne_zero⟩

private lemma msg_radical_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm_ndvd : ¬ p ∣ m) : msg_radical (p ^ k * m) = p * msg_radical m := by
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hm_ndvd).pow_left k
  rw [msg_radical, Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors,
    msg_primeFactors_prime_pow hp (by omega), Finset.prod_singleton, msg_radical]

private lemma msg_geom_prime_inv_sum_le {p : ℕ} (hp : p.Prime) (X : ℕ) :
    (∑ k ∈ Finset.Icc 1 X, ((p : ℝ) ^ k)⁻¹) ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have htele : ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 X, ((p : ℝ) ^ k)⁻¹) =
      1 - ((p : ℝ) ^ X)⁻¹ := by
    induction X with
    | zero => simp
    | succ j ihj =>
      have hinsert : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hinsert, Finset.sum_insert (by simp), mul_add, ihj]
      have hstep : ((p : ℝ) - 1) * ((p : ℝ) ^ (j + 1))⁻¹ =
          ((p : ℝ) ^ j)⁻¹ - ((p : ℝ) ^ (j + 1))⁻¹ := by
        rw [pow_succ (p : ℝ) j, mul_inv]
        field_simp [hp_ne]
      linarith
  have hpow_nonneg : (0 : ℝ) ≤ ((p : ℝ) ^ X)⁻¹ := by positivity
  have hdiv := (le_div_iff₀' hp_sub_pos).mpr (by linarith :
    ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 X, ((p : ℝ) ^ k)⁻¹) ≤ 1)
  simpa only [one_div] using hdiv

private lemma msg_fiber_radical_sum_le_totient_inv :
    ∀ d : ℕ, 1 ≤ d → Squarefree d → ∀ X : ℕ,
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ msg_radical n = d), (n : ℝ)⁻¹) ≤
        (Nat.totient d : ℝ)⁻¹ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hsq X
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · have hsub : (Finset.Icc 1 X).filter (fun n ↦ msg_radical n = 1) ⊆ ({1} : Finset ℕ) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hn ⊢
        rcases eq_or_lt_of_le hn.1.1 with rfl | hn_gt1
        · rfl
        · have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hq_mem : n.minFac ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, Nat.minFac_dvd n, by omega⟩
          have hq_dvd_rad : n.minFac ∣ msg_radical n := Finset.dvd_prod_of_mem _ hq_mem
          rw [hn.2] at hq_dvd_rad
          exact False.elim (hq_prime.not_dvd_one hq_dvd_rad)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (fun _ _ _ ↦ by positivity)
      simpa [Nat.totient_one] using hle
    · set p : ℕ := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨d', hd_eq⟩ := Nat.minFac_dvd d
      have hd'_pos : 1 ≤ d' := by
        rcases eq_or_ne d' 0 with rfl | _
        · simp at hd_eq
          omega
        · omega
      have hd'_lt : d' < d := by
        calc d' = 1 * d' := (one_mul d').symm
          _ < p * d' := Nat.mul_lt_mul_of_pos_right hp.one_lt hd'_pos
          _ = d := hd_eq.symm
      have hsq_mul := Nat.squarefree_mul_iff.mp (hd_eq ▸ hsq)
      set F_sub : Finset ℕ := (Finset.Icc 1 X).filter (fun m ↦ msg_radical m = d')
      have hsub_img : (Finset.Icc 1 X).filter (fun n ↦ msg_radical n = d) ⊆
          ((Finset.Icc 1 X) ×ˢ F_sub).image (fun km : ℕ × ℕ ↦ p ^ km.1 * km.2) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨k, m, hn_eq, hm_pos, hm_ndvd⟩ := msg_exists_prime_pow_mul_not_dvd hp n hn.1.1
        have hk_pos : 1 ≤ k := by
          rcases eq_or_ne k 0 with rfl | _
          · simp only [pow_zero, one_mul] at hn_eq
            subst hn_eq
            have hrad_dvd : msg_radical n ∣ n := msg_radical_dvd
            rw [hn.2, hd_eq] at hrad_dvd
            exact False.elim (hm_ndvd ((dvd_mul_right p d').trans hrad_dvd))
          · omega
        have hk_le_X : k ≤ X := by
          have hk_lt_pow : k < p ^ k := Nat.lt_pow_self hp.one_lt
          have hpow_le_n : p ^ k ≤ n := hn_eq ▸ Nat.le_mul_of_pos_right (p ^ k) hm_pos
          omega
        have hm_le_X : m ≤ X := by
          have hm_le_n : m ≤ n := hn_eq ▸ Nat.le_mul_of_pos_left m (Nat.one_le_pow k p hp.pos)
          omega
        have hrad_m : msg_radical m = d' := by
          have hrad_eq := msg_radical_prime_pow_mul hp hk_pos hm_ndvd
          rw [← hn_eq, hn.2, hd_eq] at hrad_eq
          exact Nat.eq_of_mul_eq_mul_left hp.pos hrad_eq.symm
        rw [Finset.mem_image]
        refine ⟨(k, m), ?_, hn_eq.symm⟩
        simp only [Finset.mem_product, Finset.mem_Icc, F_sub, Finset.mem_filter]
        exact ⟨⟨hk_pos, hk_le_X⟩, ⟨hm_pos, hm_le_X⟩, hrad_m⟩
      have hle_img := (Finset.sum_le_sum_of_subset_of_nonneg hsub_img
        (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (fun _ _ _ ↦ by positivity)).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
      have hprod_factor : (∑ km ∈ (Finset.Icc 1 X) ×ˢ F_sub, ((p ^ km.1 * km.2 : ℕ) : ℝ)⁻¹) =
          (∑ k ∈ Finset.Icc 1 X, ((p : ℝ) ^ k)⁻¹) * (∑ m ∈ F_sub, (m : ℝ)⁻¹) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        push_cast
        rw [mul_inv]
      have htot_eq : (Nat.totient d : ℝ)⁻¹ = ((p : ℝ) - 1)⁻¹ * (Nat.totient d' : ℝ)⁻¹ := by
        rw [hd_eq, Nat.totient_mul hsq_mul.1, Nat.totient_prime hp]
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        push_cast
        rw [hp1, mul_inv]
      rw [htot_eq]
      rw [hprod_factor] at hle_img
      refine hle_img.trans (mul_le_mul (msg_geom_prime_inv_sum_le hp X)
        (ih d' hd'_lt hd'_pos hsq_mul.2.2 X) (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_)
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      exact inv_nonneg.mpr (by linarith)

/-- Radical-kernel Euler comparison (Ward 1927; van Lint–Richert 1965): grouping integers
`1 ≤ n ≤ X` coprime to `6` according to their squarefree radical `rad(n) = ∏_{p ∣ n} p` yields
`coprimeSixHarmonic X ≤ totientSumG 6 (X : ℝ)` for every `X : ℕ`. -/
theorem coprimeSixHarmonic_le_totientSumG_six (X : ℕ) :
    coprimeSixHarmonic X ≤ totientSumG 6 (X : ℝ) := by
  rw [coprimeSixHarmonic, totientSumG_eq_sum]
  set S : Finset ℕ := (Finset.Icc 1 X).filter (fun n ↦ Nat.Coprime n 6)
  have hmaps : ∀ n ∈ S, msg_radical n ∈ coprimeSqfreeSupport 6 (X : ℝ) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    exact ⟨⟨msg_radical_pos n, (msg_radical_le hn.1.1).trans hn.1.2⟩,
      msg_squarefree_radical n, hn.2.coprime_dvd_left msg_radical_dvd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [mem_coprimeSqfreeSupport_iff] at hd
  have hsub : S.filter (fun n ↦ msg_radical n = d) ⊆
      (Finset.Icc 1 X).filter (fun n ↦ msg_radical n = d) := by
    intro n hn
    simp only [S, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1, hn.2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (msg_fiber_radical_sum_le_totient_inv d hd.1.1 hd.2.1 X)

/-! ### 5. Telescoping Modulo-`6` Harmonic Lower Bound and Constructive Global Bounds -/

/-- Strict modulo-`6` harmonic block inequality: for every integer `k ≥ 1`,
`(1 / 3) * log((k + 1) / k) < 1 / (6 k + 1) + 1 / (6 k + 5)`. -/
theorem totientSumG_mod_six_pair_gt_third_log {k : ℕ} (hk : 1 ≤ k) :
    (1 / 3 : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) <
      (1 / (6 * (k : ℝ) + 1)) + (1 / (6 * (k : ℝ) + 5)) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set s : ℝ := 3 * ((1 / (6 * (k : ℝ) + 1)) + (1 / (6 * (k : ℝ) + 5)))
  have hs_pos : 0 < s := by positivity
  suffices hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) < s by
    have hmul : (1 / 3 : ℝ) * s = (1 / (6 * (k : ℝ) + 1)) + (1 / (6 * (k : ℝ) + 5)) := by
      dsimp [s]
      ring
    linarith
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have hexp_lb : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg hs_pos.le 4
    have hexp4 : (∑ i ∈ Finset.range 4, s ^ i / (Nat.factorial i : ℝ)) =
        1 + s + s ^ 2 / 2 + s ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have halg : ((k : ℝ) + 1) / (k : ℝ) < 1 + s + s ^ 2 / 2 + s ^ 3 / 6 := by
    set u : ℝ := (k : ℝ) - 1
    have hu_nonneg : 0 ≤ u := by linarith
    have hd1_pos : (0 : ℝ) < 6 * (k : ℝ) + 1 := by positivity
    have hd5_pos : (0 : ℝ) < 6 * (k : ℝ) + 5 := by positivity
    have hdiff_eq : (1 + s + s ^ 2 / 2 + s ^ 3 / 6) - (((k : ℝ) + 1) / (k : ℝ)) =
        (12858 + 53352 * u + 70848 * u ^ 2 + 38880 * u ^ 3 + 7776 * u ^ 4) /
          (6 * (k : ℝ) * ((6 * (k : ℝ) + 1) * (6 * (k : ℝ) + 5)) ^ 3) := by
      dsimp [s, u]
      field_simp [hk_pos.ne', hd1_pos.ne', hd5_pos.ne']
      ring
    have hdiff_pos : 0 < (12858 + 53352 * u + 70848 * u ^ 2 + 38880 * u ^ 3 + 7776 * u ^ 4) /
        (6 * (k : ℝ) * ((6 * (k : ℝ) + 1) * (6 * (k : ℝ) + 5)) ^ 3) := by positivity
    linarith
  exact halg.trans_le hexp_lb

private lemma msg_coprimeSixHarmonic_eleven : coprimeSixHarmonic 11 = 552 / 385 := by
  have hsupp : (Finset.Icc 1 11).filter (fun n ↦ Nat.Coprime n 6) = ({1, 5, 7, 11} : Finset ℕ) :=
    by decide
  rw [coprimeSixHarmonic, hsupp]
  simp
  norm_num

private lemma msg_coprimeSixHarmonic_twelve : coprimeSixHarmonic 12 = 552 / 385 := by
  have hsupp : (Finset.Icc 1 12).filter (fun n ↦ Nat.Coprime n 6) = ({1, 5, 7, 11} : Finset ℕ) :=
    by decide
  rw [coprimeSixHarmonic, hsupp]
  simp
  norm_num

private lemma msg_coprimeSixHarmonic_thirteen : coprimeSixHarmonic 13 = 7561 / 5005 := by
  have hsupp :
      (Finset.Icc 1 13).filter (fun n ↦ Nat.Coprime n 6) = ({1, 5, 7, 11, 13} : Finset ℕ) :=
    by decide
  rw [coprimeSixHarmonic, hsupp]
  simp
  norm_num

private lemma msg_coprime_six_six_mul_add_one (k : ℕ) : Nat.Coprime (6 * k + 1) 6 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 6 (6 * k + 1)]
  have hmod : (6 * k + 1) % 6 = 1 := by omega
  rw [hmod]
  decide

private lemma msg_coprime_six_six_mul_add_five (k : ℕ) : Nat.Coprime (6 * k + 5) 6 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 6 (6 * k + 5)]
  have hmod : (6 * k + 5) % 6 = 5 := by omega
  rw [hmod]
  decide

private lemma msg_not_coprime_six_six_mul (k : ℕ) : ¬ Nat.Coprime (6 * (k + 1)) 6 := by
  rw [Nat.Coprime, Nat.mul_comm 6 (k + 1)]
  have hg : Nat.gcd ((k + 1) * 6) 6 = 6 := Nat.gcd_mul_left_left (k + 1) 6
  omega

private lemma msg_coprimeSixHarmonic_six_mul_pred {M : ℕ} (hM : 1 ≤ M) :
    coprimeSixHarmonic (6 * M - 1) = coprimeSixHarmonic (6 * M) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hpred : 6 * (j + 1) - 1 = 6 * j + 5 := by omega
  have hmul : 6 * (j + 1) = (6 * j + 5) + 1 := by omega
  rw [hpred, hmul, coprimeSixHarmonic, coprimeSixHarmonic]
  have hnot_cop : ¬ Nat.Coprime (6 * j + 5 + 1) 6 := by
    simpa [hmul] using msg_not_coprime_six_six_mul j
  have hfilt : (Finset.Icc 1 (6 * j + 5 + 1)).filter (fun n ↦ Nat.Coprime n 6) =
      (Finset.Icc 1 (6 * j + 5)).filter (fun n ↦ Nat.Coprime n 6) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hx1, hxm⟩, hcop⟩ ↦ ?_, fun ⟨⟨hx1, hxm⟩, hcop⟩ ↦ ⟨⟨hx1, by omega⟩, hcop⟩⟩
    rcases eq_or_lt_of_le hxm with rfl | _
    · exact False.elim (hnot_cop hcop)
    · exact ⟨⟨hx1, by omega⟩, hcop⟩
  rw [hfilt]

private lemma msg_coprimeSixHarmonic_six_mul_step (k : ℕ) :
    coprimeSixHarmonic (6 * k) + ((1 / (6 * (k : ℝ) + 1)) + (1 / (6 * (k : ℝ) + 5))) ≤
      coprimeSixHarmonic (6 * (k + 1)) := by
  rw [coprimeSixHarmonic, coprimeSixHarmonic]
  set S₀ : Finset ℕ := (Finset.Icc 1 (6 * k)).filter (fun n ↦ Nat.Coprime n 6)
  set P : Finset ℕ := {6 * k + 1, 6 * k + 5}
  have hdisj : Disjoint S₀ P := by
    rw [Finset.disjoint_left]
    intro n hn hp
    simp only [S₀, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hn hp
    omega
  have hsub : S₀ ∪ P ⊆ (Finset.Icc 1 (6 * (k + 1))).filter (fun n ↦ Nat.Coprime n 6) := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn0 | hnp
    · simp only [S₀, Finset.mem_filter, Finset.mem_Icc] at hn0 ⊢
      exact ⟨⟨hn0.1.1, by omega⟩, hn0.2⟩
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hnp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases hnp with rfl | rfl
      · exact ⟨⟨by omega, by omega⟩, msg_coprime_six_six_mul_add_one k⟩
      · exact ⟨⟨by omega, by omega⟩, msg_coprime_six_six_mul_add_five k⟩
  have hpair_sum : (∑ n ∈ P, (n : ℝ)⁻¹) = (1 / (6 * (k : ℝ) + 1)) + (1 / (6 * (k : ℝ) + 5)) := by
    dsimp [P]
    rw [Finset.sum_pair (by omega)]
    push_cast
    ring
  rw [← hpair_sum, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma msg_coprimeSixHarmonic_six_mul_ge {M : ℕ} (hM : 2 ≤ M) :
    552 / 385 + (1 / 3 : ℝ) * Real.log ((M : ℝ) / 2) ≤ coprimeSixHarmonic (6 * M) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction t with
  | zero => norm_num [msg_coprimeSixHarmonic_twelve]
  | succ j ih =>
    have hj_pos : 1 ≤ 2 + j := by omega
    have hj_real_pos : (0 : ℝ) < ((2 + j : ℕ) : ℝ) := by positivity
    have hstep := msg_coprimeSixHarmonic_six_mul_step (2 + j)
    have hpair := (totientSumG_mod_six_pair_gt_third_log hj_pos).le
    have h_ih := ih (by omega)
    have hlog_split : Real.log (((2 + (j + 1) : ℕ) : ℝ) / 2) =
        Real.log (((2 + j : ℕ) : ℝ) / 2) +
          Real.log ((((2 + j : ℕ) : ℝ) + 1) / ((2 + j : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp [hj_real_pos.ne']
      push_cast
      ring
    have hmul_eq : 6 * (2 + (j + 1)) = 6 * ((2 + j) + 1) := by omega
    rw [hmul_eq, hlog_split]
    linarith

private lemma msg_coprimeSixHarmonic_six_mul_add_one_step {M X : ℕ} (h1 : 6 * M + 1 ≤ X) :
    coprimeSixHarmonic (6 * M) + 1 / (6 * (M : ℝ) + 1) ≤ coprimeSixHarmonic X := by
  have hle_X : coprimeSixHarmonic (6 * M + 1) ≤ coprimeSixHarmonic X := coprimeSixHarmonic_mono h1
  suffices hsucc :
      coprimeSixHarmonic (6 * M) + 1 / (6 * (M : ℝ) + 1) = coprimeSixHarmonic (6 * M + 1) by
    linarith
  rw [coprimeSixHarmonic, coprimeSixHarmonic]
  have hfilt : (Finset.Icc 1 (6 * M + 1)).filter (fun n ↦ Nat.Coprime n 6) =
      insert (6 * M + 1) ((Finset.Icc 1 (6 * M)).filter (fun n ↦ Nat.Coprime n 6)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    refine ⟨fun ⟨⟨hx1, hxm⟩, hcop⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hxm with rfl | _
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hx1, by omega⟩, hcop⟩
    · rcases h with rfl | ⟨⟨hx1, hxm⟩, hcop⟩
      · exact ⟨⟨by omega, le_rfl⟩, msg_coprime_six_six_mul_add_one M⟩
      · exact ⟨⟨hx1, by omega⟩, hcop⟩
  rw [hfilt, Finset.sum_insert (by simp)]
  push_cast
  ring

/-- Telescoping modulo-`6` harmonic lower bound: for every integer `X ≥ 11`,
`(1 / 3) * Real.log (X + 1) + 566 / 1000 ≤ coprimeSixHarmonic X`. -/
theorem coprimeSixHarmonic_ge_third_log_add {X : ℕ} (hX : 11 ≤ X) :
    (1 / 3 : ℝ) * Real.log ((X : ℝ) + 1) + 566 / 1000 ≤ coprimeSixHarmonic X := by
  by_cases h12 : X ≤ 12
  · have hmono : coprimeSixHarmonic 11 ≤ coprimeSixHarmonic X := coprimeSixHarmonic_mono hX
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast (by omega : X + 1 ≤ 13) : (X : ℝ) + 1 ≤ 13)
    rw [msg_coprimeSixHarmonic_eleven] at hmono
    linarith [msg_log_thirteen_le]
  · by_cases h16 : X ≤ 16
    · have hmono : coprimeSixHarmonic 13 ≤ coprimeSixHarmonic X :=
        coprimeSixHarmonic_mono (by omega)
      have hlog := Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : X + 1 ≤ 17) : (X : ℝ) + 1 ≤ 17)
      rw [msg_coprimeSixHarmonic_thirteen] at hmono
      linarith [msg_log_seventeen_le]
    · set M : ℕ := (X + 1) / 6
      set s : ℕ := (X + 1) % 6
      have hM_ge3 : 3 ≤ M := by omega
      have hs_lt6 : s < 6 := Nat.mod_lt (X + 1) (by decide)
      have hXp1_nat : X + 1 = 6 * M + s := (Nat.div_add_mod (X + 1) 6).symm
      have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hlog12_le : Real.log 12 ≤ 24851 / 10000 := by
        have h12_split : (12 : ℝ) = 2 * 2 * 3 := by norm_num
        rw [h12_split, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
        linarith [msg_log_two_le, msg_log_three_le]
      have hH6M := msg_coprimeSixHarmonic_six_mul_ge (M := M) (by omega)
      have hlog_M_div2 : Real.log ((M : ℝ) / 2) = Real.log (6 * (M : ℝ)) - Real.log 12 := by
        have h_eq : (M : ℝ) / 2 = (6 * (M : ℝ)) / 12 := by ring
        rw [h_eq, Real.log_div (by positivity) (by norm_num)]
      rw [hlog_M_div2] at hH6M
      rcases eq_or_ne s 0 with hs0 | hs_ne0
      · have hX_eq : X = 6 * M - 1 := by omega
        have hH_eq : coprimeSixHarmonic X = coprimeSixHarmonic (6 * M) := by
          rw [hX_eq]
          exact msg_coprimeSixHarmonic_six_mul_pred (by omega)
        have hXp1_eq : (X : ℝ) + 1 = 6 * (M : ℝ) := by
          have hnat : X + 1 = 6 * M := by omega
          exact_mod_cast hnat
        rw [hXp1_eq]
        linarith
      · rcases eq_or_ne s 1 with hs1 | hs_ge2_ne
        · have hX_eq : X = 6 * M := by omega
          have hH_eq : coprimeSixHarmonic X = coprimeSixHarmonic (6 * M) := by rw [hX_eq]
          have hsub1 := Real.log_le_sub_one_of_pos
            (by positivity : 0 < (6 * (M : ℝ) + 1) / (6 * (M : ℝ)))
          rw [Real.log_div (by positivity) (by positivity)] at hsub1
          have hrhs : (6 * (M : ℝ) + 1) / (6 * (M : ℝ)) - 1 = 1 / (6 * (M : ℝ)) := by
            field_simp [hM_pos.ne']
            ring
          have hrem_le : (1 : ℝ) / (6 * (M : ℝ)) ≤ 1 / 18 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hXp1_eq : (X : ℝ) + 1 = 6 * (M : ℝ) + 1 := by
            exact_mod_cast (by omega : X + 1 = 6 * M + 1)
          rw [hXp1_eq]
          linarith
        · have hstep1 := msg_coprimeSixHarmonic_six_mul_add_one_step (M := M) (X := X) (by omega)
          have hXp1_le : (X : ℝ) + 1 ≤ 6 * (M : ℝ) + 5 := by
            exact_mod_cast (by omega : X + 1 ≤ 6 * M + 5)
          have hlog_le5 := Real.log_le_log (by positivity) hXp1_le
          have hsub_a := Real.log_le_sub_one_of_pos
            (by positivity : 0 < (6 * (M : ℝ) + 5) / (6 * (M : ℝ) + 2))
          have hsub_b := Real.log_le_sub_one_of_pos
            (by positivity : 0 < (6 * (M : ℝ) + 2) / (6 * (M : ℝ)))
          rw [Real.log_div (by positivity) (by positivity)] at hsub_a hsub_b
          have hd2_pos : (0 : ℝ) < 6 * (M : ℝ) + 2 := by positivity
          have hrhs_a : (6 * (M : ℝ) + 5) / (6 * (M : ℝ) + 2) - 1 = 3 / (6 * (M : ℝ) + 2) := by
            field_simp [hd2_pos.ne']
            ring
          have hrhs_b : (6 * (M : ℝ) + 2) / (6 * (M : ℝ)) - 1 = 2 / (6 * (M : ℝ)) := by
            field_simp [hM_pos.ne']
            ring
          have h1_le : (1 / 3 : ℝ) * (3 / (6 * (M : ℝ) + 2)) ≤ 1 / (6 * (M : ℝ) + 1) := by
            rw [show (1 / 3 : ℝ) * (3 / (6 * (M : ℝ) + 2)) = 1 / (6 * (M : ℝ) + 2) by ring]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          have h2_le : (1 / 3 : ℝ) * (2 / (6 * (M : ℝ))) ≤ 1 / 27 := by
            rw [show (1 / 3 : ℝ) * (2 / (6 * (M : ℝ))) = 1 / (9 * (M : ℝ)) by ring]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith

private lemma msg_div_add_one_ge_div (m e : ℕ) (he : 1 ≤ e) :
    ((m : ℝ) + 1) / (e : ℝ) ≤ ((m / e : ℕ) : ℝ) + 1 := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  rw [div_le_iff₀ he_pos]
  have hmod_lt : m % e < e := Nat.mod_lt m he
  have hdiv_mod : e * (m / e) + m % e = m := Nat.div_add_mod m e
  have hnat : m + 1 ≤ (m / e + 1) * e := by
    calc m + 1 = e * (m / e) + m % e + 1 := by rw [hdiv_mod]
      _ ≤ e * (m / e) + e := by omega
      _ = (m / e + 1) * e := by ring
  exact_mod_cast hnat

/-- Constructive explicit lower bound `Real.log (m + 1) + 985 / 1000 ≤ totientSumG 1 m` for every
integer `m ≥ 6`, combining `totientSumG_one_ge_log_add_const_small` on `6 ≤ m ≤ 65` with the
divisor-of-`6` decomposition, radical-kernel Euler comparison, and modulo-`6` harmonic bound on
`m ≥ 66`. -/
theorem log_add_985_le_totientSumG_one {m : ℕ} (hm : 6 ≤ m) :
    Real.log ((m : ℝ) + 1) + 985 / 1000 ≤ totientSumG 1 (m : ℝ) := by
  by_cases hm_small : m ≤ 65
  · exact totientSumG_one_ge_log_add_const_small hm (by omega)
  · have hm_ge66 : 66 ≤ m := by omega
    have hdecomp := totientSumG_one_nat_eq_six_decomp m
    have hrad1 := coprimeSixHarmonic_le_totientSumG_six m
    have hrad2 := coprimeSixHarmonic_le_totientSumG_six (m / 2)
    have hrad3 := coprimeSixHarmonic_le_totientSumG_six (m / 3)
    have hrad6 := coprimeSixHarmonic_le_totientSumG_six (m / 6)
    have hH1 := coprimeSixHarmonic_ge_third_log_add (X := m) (by omega)
    have hH2 := coprimeSixHarmonic_ge_third_log_add (X := m / 2) (by omega)
    have hH3 := coprimeSixHarmonic_ge_third_log_add (X := m / 3) (by omega)
    have hH6 := coprimeSixHarmonic_ge_third_log_add (X := m / 6) (by omega)
    have hlog2_sub : Real.log ((m : ℝ) + 1) - Real.log 2 ≤ Real.log (((m / 2 : ℕ) : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (msg_div_add_one_ge_div m 2 (by decide))
    have hlog3_sub : Real.log ((m : ℝ) + 1) - Real.log 3 ≤ Real.log (((m / 3 : ℕ) : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (msg_div_add_one_ge_div m 3 (by decide))
    have hlog6_sub : Real.log ((m : ℝ) + 1) - (Real.log 2 + Real.log 3) ≤
        Real.log (((m / 6 : ℕ) : ℝ) + 1) := by
      have hlog6_eq : Real.log 2 + Real.log 3 = Real.log 6 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      rw [hlog6_eq, ← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (msg_div_add_one_ge_div m 6 (by decide))
    linarith [msg_log_two_le, msg_log_three_le]

/-- Clean global logarithmic lower bound `Real.log z ≤ totientSumG 1 z` for every real `z ≥ 1`. -/
theorem log_le_totientSumG_one {z : ℝ} (hz : 1 ≤ z) : Real.log z ≤ totientSumG 1 z := by
  rw [totientSumG_eq_totientSumG_natFloor 1 (by linarith)]
  set m : ℕ := ⌊z⌋₊
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hz)
  have hlog_z : Real.log z ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (by linarith) (Nat.lt_floor_add_one z).le
  by_cases hm6 : 6 ≤ m
  · linarith [log_add_985_le_totientSumG_one hm6]
  · by_cases hm1 : m = 1
    · rw [hm1] at hlog_z ⊢
      norm_num at hlog_z ⊢
      linarith [msg_log_two_le]
    · by_cases hm2 : m = 2
      · rw [hm2] at hlog_z ⊢
        norm_num at hlog_z ⊢
        linarith [msg_log_three_le]
      · have hm_ge3 : 3 ≤ m := by omega
        have hmp1_le6 : (m : ℝ) + 1 ≤ 6 := by exact_mod_cast (by omega : m + 1 ≤ 6)
        have hlog6 : Real.log ((m : ℝ) + 1) ≤ Real.log 6 :=
          Real.log_le_log (by positivity) hmp1_le6
        have hlog6_split : Real.log 6 = Real.log 2 + Real.log 3 := by
          have h6 : (6 : ℝ) = 2 * 3 := by norm_num
          rw [h6, Real.log_mul (by norm_num) (by norm_num)]
        have hmono : totientSumG 1 3 ≤ totientSumG 1 (m : ℝ) :=
          totientSumG_mono 1 (by exact_mod_cast hm_ge3)
        rw [totientSumG_one_three] at hmono
        linarith [msg_log_two_le, msg_log_three_le]

/-- Constructive modulus-scaled logarithmic + constant lower bound: for all `q ≥ 1` and `m ≥ 6`,
`((Nat.totient q : ℝ) / (q : ℝ)) * (Real.log (m + 1) + 985 / 1000) ≤ totientSumG q m`. -/
theorem totientSumG_ge_totient_div_mul_log_add {q m : ℕ} (hq : 1 ≤ q) (hm : 6 ≤ m) :
    ((Nat.totient q : ℝ) / (q : ℝ)) * (Real.log ((m : ℝ) + 1) + 985 / 1000) ≤
      totientSumG q (m : ℝ) :=
  (mul_le_mul_of_nonneg_left (log_add_985_le_totientSumG_one hm) (by positivity)).trans
    (totient_div_mul_totientSumG_one_le hq (m : ℝ))

/-- Global modulus-scaled logarithmic lower bound: for every modulus `q ≥ 1` and real `z ≥ 1`,
`((Nat.totient q : ℝ) / (q : ℝ)) * Real.log z ≤ totientSumG q z`. -/
theorem totientSumG_ge_totient_div_mul_log {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 1 ≤ z) :
    ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log z ≤ totientSumG q z :=
  (mul_le_mul_of_nonneg_left (log_le_totientSumG_one hz) (by positivity)).trans
    (totient_div_mul_totientSumG_one_le hq z)

/-! ### 6. Sharpness of the `φ(q) / q` Modulus Factor -/

private lemma msg_totientSumG_six_small :
    totientSumG 6 1 = 1 ∧ totientSumG 6 2 = 1 ∧ totientSumG 6 3 = 1 := by
  have hz0 : totientSumG 6 0 = 0 := totientSumG_eq_zero_of_lt_one 6 (by norm_num)
  have hd1 := totientSumG_one_nat_eq_six_decomp 1
  have hd2 := totientSumG_one_nat_eq_six_decomp 2
  have hd3 := totientSumG_one_nat_eq_six_decomp 3
  norm_num [totientSumG_one_one, totientSumG_one_two, totientSumG_one_three, hz0] at hd1 hd2 hd3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Exact evaluation `totientSumG 6 4 = 1` (`coprimeSqfreeSupport 6 4 = {1}`). -/
theorem totientSumG_six_four : totientSumG 6 4 = 1 := by
  obtain ⟨h1, h2, _⟩ := msg_totientSumG_six_small
  have hz0 : totientSumG 6 0 = 0 := totientSumG_eq_zero_of_lt_one 6 (by norm_num)
  have hd4 := totientSumG_one_nat_eq_six_decomp 4
  norm_num [totientSumG_one_four, h1, h2, hz0] at hd4
  linarith

/-- Exact evaluation `totientSumG 6 6 = 5 / 4` (`coprimeSqfreeSupport 6 6 = {1, 5}`). -/
theorem totientSumG_six_six : totientSumG 6 6 = 5 / 4 := by
  obtain ⟨h1, h2, h3⟩ := msg_totientSumG_six_small
  have hd6 := totientSumG_one_nat_eq_six_decomp 6
  norm_num [totientSumG_one_six, h1, h2, h3] at hd6
  linarith

/-- Exact evaluation `totientSumG 30 6 = 1` (`coprimeSqfreeSupport 30 6 = {1}`), where every
prime `p ≤ 6` divides `30 = 2 * 3 * 5`. -/
theorem totientSumG_thirty_six : totientSumG 30 6 = 1 := by
  have hpeel := totientSumG_mul_prime_of_not_dvd (p := 5) (q := 6) (by norm_num) (by decide) 6
  norm_num [totientSumG_six_six] at hpeel
  have hge6 : 1 ≤ totientSumG 30 6 := one_le_totientSumG 30 (by norm_num)
  have hge_div : 1 ≤ totientSumG 30 (6 / 5) := one_le_totientSumG 30 (by norm_num)
  linarith

/-- Strict modulus-dependence witness `totientSumG 6 6 = 5 / 4 < 13 / 4 = totientSumG 1 6`, proving
that the Euler factor `φ(q) / q` in `totient_div_mul_totientSumG_one_le` cannot be replaced by
`1`. -/
theorem totientSumG_six_six_lt_totientSumG_one_six :
    totientSumG 6 6 < totientSumG 1 6 := by
  rw [totientSumG_six_six, totientSumG_one_six]
  norm_num

/-- Existential sharpness of modulus scaling: there exist `q ≥ 1` and `z ≥ 1` for which
`totientSumG q z < totientSumG 1 z`. -/
theorem totientSumG_modulus_scaling_sharp :
    ∃ q : ℕ, ∃ z : ℝ, 1 ≤ q ∧ 1 ≤ z ∧ totientSumG q z < totientSumG 1 z :=
  ⟨6, 6, by decide, by norm_num, totientSumG_six_six_lt_totientSumG_one_six⟩

end PaperLib.NumberTheory.Sieve.ProgressionSieve
