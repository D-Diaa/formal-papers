/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Prime Counts in Dyadic Intervals

This module defines `PaperLib.NumberTheory.dyadicPrimes P`, the finite set of prime numbers in the
dyadic interval $(P / 2, P]$, relates its cardinality to the prime-counting difference
$\pi(\lfloor P \rfloor) - \pi(\lfloor P / 2 \rfloor)$, and proves Bertrand nonemptiness for
$P \ge 4$, the explicit upper bound
$\#\{p \text{ prime} : P / 2 < p \le P\} \le \frac{76}{100} \frac{P}{\log P}$ for $P > 2$,
and the explicit strict lower bound
$\#\{p \text{ prime} : P / 2 < p \le P\} > \frac{2 P}{5 \log(P / 2)}$ for $P \ge 250$.

## Main declarations

- `PaperLib.NumberTheory.dyadicPrimes`, `PaperLib.NumberTheory.dyadicPrimes_def`,
  `PaperLib.NumberTheory.mem_dyadicPrimes_iff`,
  `PaperLib.NumberTheory.dyadicPrimes_eq_empty_of_lt_two`,
  `PaperLib.NumberTheory.dyadicPrimes_eq_filter_Ioc`,
  `PaperLib.NumberTheory.dyadicPrimes_eq_of_mem_Ico`,
  `PaperLib.NumberTheory.card_dyadicPrimes_eq_primeCounting_sub`.
- `PaperLib.NumberTheory.dyadicPrimes_nonempty`, `PaperLib.NumberTheory.exists_prime_Ioc_half`.
- `PaperLib.NumberTheory.card_dyadicPrimes_le`,
  `PaperLib.NumberTheory.primeCounting_floor_sub_half_le`.
- `PaperLib.NumberTheory.card_dyadicPrimes_gt`,
  `PaperLib.NumberTheory.primeCounting_floor_sub_half_gt`.
-/

namespace PaperLib.NumberTheory

/-! ### 1. Dyadic prime set, membership, and Bertrand nonemptiness -/

/-- The finite set of prime numbers $p$ in the dyadic interval $(P / 2, P]$. -/
@[expose]
public noncomputable def dyadicPrimes (P : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P⌋₊).filter fun p ↦ p.Prime ∧ P / 2 < (p : ℝ)

/-- Definitional unfolding of `PaperLib.NumberTheory.dyadicPrimes`. -/
public lemma dyadicPrimes_def (P : ℝ) :
    dyadicPrimes P = (Finset.Icc 1 ⌊P⌋₊).filter fun (p : ℕ) ↦ p.Prime ∧ P / 2 < (p : ℝ) := rfl

/-- Membership characterization for `PaperLib.NumberTheory.dyadicPrimes`. -/
public lemma mem_dyadicPrimes_iff {P : ℝ} {p : ℕ} :
    p ∈ dyadicPrimes P ↔ p.Prime ∧ P / 2 < (p : ℝ) ∧ (p : ℝ) ≤ P := by
  rw [dyadicPrimes_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_, hp_le⟩, hp_prime, hp_gt⟩ ↦ ⟨hp_prime, hp_gt, ?_⟩,
    fun ⟨hp_prime, hp_gt, hp_le⟩ ↦ ?_⟩
  · have hp2 : 2 ≤ p := hp_prime.two_le
    have hfloor_pos : 0 < ⌊P⌋₊ := by omega
    have hP_pos : 0 < P := by
      by_contra hle
      have hz : ⌊P⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    exact (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hP_pos.le)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hP_nn : 0 ≤ P := by linarith
    exact ⟨⟨hp_prime.one_lt.le, (Nat.le_floor_iff hP_nn).mpr hp_le⟩, hp_prime, hp_gt⟩

/-- For $P < 2$, the dyadic interval $(P / 2, P]$ contains no primes. -/
public lemma dyadicPrimes_eq_empty_of_lt_two {P : ℝ} (hP : P < 2) : dyadicPrimes P = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases mem_dyadicPrimes_iff.mp hp with ⟨hp_prime, _, hp_le⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  linarith

/-- For $P \ge 0$, `dyadicPrimes P` coincides with the primes in `Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊`. -/
public lemma dyadicPrimes_eq_filter_Ioc {P : ℝ} (hP : 0 ≤ P) :
    dyadicPrimes P = (Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊).filter Nat.Prime := by
  ext p
  rw [mem_dyadicPrimes_iff, Finset.mem_filter, Finset.mem_Ioc,
    Nat.floor_lt (by linarith : 0 ≤ P / 2), Nat.le_floor_iff hP]
  tauto

/-- On every integer unit interval $[n, n + 1)$, `dyadicPrimes P` equals the primes in
`Finset.Ioc (n / 2) n`. -/
public lemma dyadicPrimes_eq_of_mem_Ico {n : ℕ} {P : ℝ} (hlo : (n : ℝ) ≤ P)
    (hhi : P < (n : ℝ) + 1) :
    dyadicPrimes P = (Finset.Ioc (n / 2) n).filter Nat.Prime := by
  have hP0 : 0 ≤ P := (Nat.cast_nonneg n).trans hlo
  rw [dyadicPrimes_eq_filter_Ioc hP0]
  have hf1 : ⌊P⌋₊ = n := (Nat.floor_eq_iff hP0).mpr ⟨hlo, hhi⟩
  have hf2 : ⌊P / 2⌋₊ = n / 2 := by
    refine (Nat.floor_eq_iff (by linarith : 0 ≤ P / 2)).mpr ⟨?_, ?_⟩
    · have h2 : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
      have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    · have h2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      have h2R : (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
      linarith
  rw [hf1, hf2]

/-- For $P \ge 0$, `(dyadicPrimes P).card` equals `⌊P⌋₊.primeCounting - ⌊P / 2⌋₊.primeCounting`. -/
public lemma card_dyadicPrimes_eq_primeCounting_sub {P : ℝ} (hP : 0 ≤ P) :
    (dyadicPrimes P).card = ⌊P⌋₊.primeCounting - ⌊P / 2⌋₊.primeCounting := by
  rw [dyadicPrimes_eq_filter_Ioc hP]
  have hle : ⌊P / 2⌋₊ ≤ ⌊P⌋₊ := Nat.floor_mono (by linarith)
  have hpc : ∀ m : ℕ, m.primeCounting = ((Finset.Ioc 0 m).filter Nat.Prime).card := fun m ↦ by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun ⟨hk, hp⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp⟩, fun ⟨⟨_, hk⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩
  rw [hpc ⌊P⌋₊, hpc ⌊P / 2⌋₊]
  have hunion : Finset.Ioc 0 ⌊P / 2⌋₊ ∪ Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊ = Finset.Ioc 0 ⌊P⌋₊ :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊P / 2⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊).filter Nat.Prime) :=
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hflt : ((Finset.Ioc 0 ⌊P⌋₊).filter Nat.Prime).card =
      ((Finset.Ioc 0 ⌊P / 2⌋₊).filter Nat.Prime).card +
        ((Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊).filter Nat.Prime).card := by
    rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  omega

/-- Bertrand nonemptiness: for every $P \ge 4$, the dyadic interval $(P / 2, P]$ contains at least
one prime. -/
public theorem dyadicPrimes_nonempty {P : ℝ} (hP : 4 ≤ P) : (dyadicPrimes P).Nonempty := by
  set m := ⌊P / 2⌋₊
  have hm_ge : 2 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  obtain ⟨p, hp_prime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, mem_dyadicPrimes_iff.mpr ⟨hp_prime, ?_, ?_⟩⟩
  · have hlt : P / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (P / 2)
    have hle : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmp
    linarith
  · have hle1 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp2m
    have hle2 : (m : ℝ) ≤ P / 2 := Nat.floor_le (by linarith)
    linarith

/-- Bertrand's postulate on real dyadic intervals: for every $P \ge 4$, there exists a prime $p$
with $P / 2 < p \le P$. -/
public theorem exists_prime_Ioc_half {P : ℝ} (hP : 4 ≤ P) :
    ∃ p : ℕ, p.Prime ∧ P / 2 < (p : ℝ) ∧ (p : ℝ) ≤ P := by
  obtain ⟨p, hp⟩ := dyadicPrimes_nonempty hP
  exact ⟨p, mem_dyadicPrimes_iff.mp hp⟩

/-! ### 2. Fast fuel-bounded logarithm bounds and unrolled trial-division sieve -/

private lemma divCeil_ge (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (show a ≤ (a + b - 1) / b * b by rw [mul_comm] at h1; omega)

private lemma divFloor_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private def withVal {α : Type*} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

@[simp]
private lemma withVal_eq {α : Type*} (x : ℕ) (f : ℕ → α) : withVal x f = f x := by
  cases x <;> rfl

private def fastLog2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + fastLog2 fuel (n / 2)

private lemma fastLog2_eq_log :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → fastLog2 fuel n = Nat.log 2 n
  | 0, n, hn => by
      have hn0 : n = 0 := by simpa using hn
      subst hn0; simp [fastLog2]
  | fuel + 1, n, hn => by
      simp only [fastLog2]
      split_ifs with hn2
      · exact (Nat.log_of_lt hn2).symm
      · have hdiv : n / 2 < 2 ^ fuel := by
          have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        conv_rhs => rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n)]
        rw [fastLog2_eq_log fuel (n / 2) hdiv, add_comm]

private def logUb100k (n : ℕ) : ℕ :=
  withVal (fastLog2 20 n) fun k ↦
  withVal (2 ^ k) fun pw ↦
  withVal (n - pw) fun d ↦
  withVal (n + pw) fun s ↦
  withVal (s * s * s) fun s3 ↦
  withVal (d * d * d) fun d3 ↦
  k * 69315 + (200000 * d + s - 1) / s + (100000 * d3 + s3 - 1) / s3

private def logLb100k (n : ℕ) : ℕ :=
  withVal (fastLog2 20 n) fun k ↦
  withVal (2 ^ k) fun pw ↦
  withVal (n - pw) fun d ↦
  withVal (n + pw) fun s ↦
  withVal (s * s * s) fun s3 ↦
  withVal (d * d * d) fun d3 ↦
  k * 69314 + (200000 * d) / s + (200000 * d3) / (3 * s3)

private lemma log_le_logUb100k {n : ℕ} (hn : 1 ≤ n) (hn_hi : n < 2 ^ 20) :
    Real.log (n : ℝ) ≤ (logUb100k n : ℝ) / 100000 := by
  have hk_eq : fastLog2 20 n = Nat.log 2 n := fastLog2_eq_log 20 n hn_hi
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have hpw_le : pw ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * pw := by
    simpa [pw, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hpwR_pos : (0 : ℝ) < pw := by exact_mod_cast hpw_pos
  have hsR_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hd_cast : (d : ℝ) = (n : ℝ) - pw := Nat.cast_sub hpw_le
  have hs_cast : (s : ℝ) = (n : ℝ) + pw := Nat.cast_add n pw
  set t : ℝ := (d : ℝ) / s
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 1 / 3 := by
    simp only [t, hd_cast, hs_cast]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (n : ℝ) < 2 * pw := by exact_mod_cast hlt
    linarith
  have hrat : (n : ℝ) / pw = (1 + t) / (1 - t) := by
    simp only [t, hd_cast, hs_cast]; field_simp [hpwR_pos.ne', hsR_pos.ne']; ring
  have hlog_split : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ k * ((n : ℝ) / pw) := by
      rw [show (2 : ℝ) ^ k = (pw : ℝ) by exact_mod_cast rfl, mul_div_cancel₀ _ hpwR_pos.ne']
    rw [hn_eq, Real.log_mul (by positivity) (div_pos (by exact_mod_cast hn) hpwR_pos).ne',
      Real.log_pow, hrat]
  have hatanh : Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
    have hhi := Real.log_div_le_sum_range_add ht0 (by linarith : t < 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hhi; norm_num at hhi
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
    have hrem : t ^ 5 / (1 - t ^ 2) ≤ (1 / 8 : ℝ) * t ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show t ^ 5 = t ^ 3 * t ^ 2 by ring, pow_nonneg ht0 3]
    linarith [pow_nonneg ht0 3]
  have hc1 : 2 * t ≤ (((200000 * d + s - 1) / s : ℕ) : ℝ) / 100000 := by
    rw [show 2 * t = ((200000 * d : ℕ) : ℝ) / s / 100000 by simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divCeil_ge (200000 * d) hs_pos) (by norm_num)
  have hc3 : t ^ 3 ≤ (((100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3 : ℕ) : ℝ) / 100000 := by
    rw [show t ^ 3 = ((100000 * d ^ 3 : ℕ) : ℝ) / ((s ^ 3 : ℕ) : ℝ) / 100000 by
      simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (pow_pos hs_pos 3)) (by norm_num)
  have hk2 : (k : ℝ) * Real.log 2 ≤ ((k * 69315 : ℕ) : ℝ) / 100000 := by
    push_cast; nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]
  have hrhs : (logUb100k n : ℝ) / 100000 = ((k * 69315 : ℕ) : ℝ) / 100000 +
      (((200000 * d + s - 1) / s : ℕ) : ℝ) / 100000 +
      (((100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3 : ℕ) / 100000 : ℝ) := by
    have hd3 : d * d * d = d ^ 3 := by ring
    have hs3 : s * s * s = s ^ 3 := by ring
    simp only [logUb100k, withVal_eq, hk_eq, k, pw, d, s, hd3, hs3, Nat.cast_add]; ring
  linarith

private lemma logLb100k_le_log {n : ℕ} (hn : 1 ≤ n) (hn_hi : n < 2 ^ 20) :
    (logLb100k n : ℝ) / 100000 ≤ Real.log (n : ℝ) := by
  have hk_eq : fastLog2 20 n = Nat.log 2 n := fastLog2_eq_log 20 n hn_hi
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have hpw_le : pw ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * pw := by
    simpa [pw, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hpwR_pos : (0 : ℝ) < pw := by exact_mod_cast hpw_pos
  have hsR_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hd_cast : (d : ℝ) = (n : ℝ) - pw := Nat.cast_sub hpw_le
  have hs_cast : (s : ℝ) = (n : ℝ) + pw := Nat.cast_add n pw
  set t : ℝ := (d : ℝ) / s
  have ht0 : 0 ≤ t := by positivity
  have ht_lt1 : t < 1 := by
    simp only [t, hd_cast, hs_cast]
    rw [div_lt_one (by linarith)]
    linarith
  have hrat : (n : ℝ) / pw = (1 + t) / (1 - t) := by
    simp only [t, hd_cast, hs_cast]; field_simp [hpwR_pos.ne', hsR_pos.ne']; ring
  have hlog_split : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ k * ((n : ℝ) / pw) := by
      rw [show (2 : ℝ) ^ k = (pw : ℝ) by exact_mod_cast rfl, mul_div_cancel₀ _ hpwR_pos.ne']
    rw [hn_eq, Real.log_mul (by positivity) (div_pos (by exact_mod_cast hn) hpwR_pos).ne',
      Real.log_pow, hrat]
  have hatanh : 2 * t + 2 * t ^ 3 / 3 ≤ Real.log ((1 + t) / (1 - t)) := by
    have hlo := Real.sum_range_le_log_div ht0 ht_lt1 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo
    norm_num at hlo
    linarith
  have hc1 : (((200000 * d) / s : ℕ) : ℝ) / 100000 ≤ 2 * t := by
    rw [show 2 * t = ((200000 * d : ℕ) : ℝ) / s / 100000 by simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divFloor_le (200000 * d) hs_pos) (by norm_num)
  have hc3 : (((200000 * d ^ 3) / (3 * s ^ 3) : ℕ) : ℝ) / 100000 ≤ 2 * t ^ 3 / 3 := by
    rw [show 2 * t ^ 3 / 3 = ((200000 * d ^ 3 : ℕ) : ℝ) / ((3 * s ^ 3 : ℕ) : ℝ) / 100000 by
      simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divFloor_le _ (by positivity)) (by norm_num)
  have hk2 : ((k * 69314 : ℕ) : ℝ) / 100000 ≤ (k : ℝ) * Real.log 2 := by
    push_cast; nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]
  have hlhs : (logLb100k n : ℝ) / 100000 = ((k * 69314 : ℕ) : ℝ) / 100000 +
      (((200000 * d) / s : ℕ) : ℝ) / 100000 +
      (((200000 * d ^ 3) / (3 * s ^ 3) : ℕ) : ℝ) / 100000 := by
    have hd3 : d * d * d = d ^ 3 := by ring
    have hs3 : s * s * s = s ^ 3 := by ring
    simp only [logLb100k, withVal_eq, hk_eq, k, pw, d, s, hd3, hs3, Nat.cast_add]; ring
  linarith

private def primesTo353 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353]

private def noSmallFactor353 (n : ℕ) : Bool :=
  n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 &&
  n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 && n % 31 != 0 && n % 37 != 0 &&
  n % 41 != 0 && n % 43 != 0 && n % 47 != 0 && n % 53 != 0 && n % 59 != 0 && n % 61 != 0 &&
  n % 67 != 0 && n % 71 != 0 && n % 73 != 0 && n % 79 != 0 && n % 83 != 0 && n % 89 != 0 &&
  n % 97 != 0 && n % 101 != 0 && n % 103 != 0 && n % 107 != 0 && n % 109 != 0 && n % 113 != 0 &&
  n % 127 != 0 && n % 131 != 0 && n % 137 != 0 && n % 139 != 0 && n % 149 != 0 && n % 151 != 0 &&
  n % 157 != 0 && n % 163 != 0 && n % 167 != 0 && n % 173 != 0 && n % 179 != 0 && n % 181 != 0 &&
  n % 191 != 0 && n % 193 != 0 && n % 197 != 0 && n % 199 != 0 && n % 211 != 0 && n % 223 != 0 &&
  n % 227 != 0 && n % 229 != 0 && n % 233 != 0 && n % 239 != 0 && n % 241 != 0 && n % 251 != 0 &&
  n % 257 != 0 && n % 263 != 0 && n % 269 != 0 && n % 271 != 0 && n % 277 != 0 && n % 281 != 0 &&
  n % 283 != 0 && n % 293 != 0 && n % 307 != 0 && n % 311 != 0 && n % 313 != 0 && n % 317 != 0 &&
  n % 331 != 0 && n % 337 != 0 && n % 347 != 0 && n % 349 != 0 && n % 353 != 0

private lemma noSmallFactor353_eq_all (n : ℕ) :
    noSmallFactor353 n = primesTo353.all (fun p ↦ n % p != 0) := by
  simp only [noSmallFactor353, primesTo353, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_assoc]

private def smallFilter17 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n == 2 || n % 2 != 0) && (n == 3 || n % 3 != 0) &&
  (n == 5 || n % 5 != 0) && (n == 7 || n % 7 != 0) && (n == 11 || n % 11 != 0) &&
  (n == 13 || n % 13 != 0) && (n == 17 || n % 17 != 0)

private def isCand353 (n : ℕ) : Bool :=
  if n ≤ 353 then smallFilter17 n else noSmallFactor353 n

private lemma smallFilter17_of_prime {p : ℕ} (hp : p.Prime) : smallFilter17 p = true := by
  have hne : ∀ d : ℕ, 1 < d → p = d ∨ p % d ≠ 0 := fun d hd ↦ by
    by_cases hpd : p = d
    · exact Or.inl hpd
    · exact Or.inr fun h0 ↦ by
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
  have h2 : p = 2 ∨ p % 2 = 1 := by rcases hne 2 (by decide) with h | h <;> omega
  unfold smallFilter17
  simp [hp.two_le, h2, hne 3 (by decide), hne 5 (by decide), hne 7 (by decide),
    hne 11 (by decide), hne 13 (by decide), hne 17 (by decide)]

private lemma isCand353_of_prime {p : ℕ} (hp : p.Prime) : isCand353 p = true := by
  unfold isCand353
  split_ifs with hle
  · exact smallFilter17_of_prime hp
  · rw [noSmallFactor353_eq_all, List.all_eq_true]
    intro q hq
    have hq_bd : 1 < q ∧ q ≤ 353 :=
      (by decide : ∀ r ∈ primesTo353, 1 < r ∧ r ≤ 353) q hq
    rw [bne_iff_ne, ne_eq]
    intro h0
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega

private lemma mem_primesTo353_of_prime_lt {q : ℕ} (hq : q < 359) (hpr : q.Prime) :
    q ∈ primesTo353 := by
  by_cases h180 : q < 180
  · have h1 : (List.range 180).all (fun r ↦ !smallFilter17 r || primesTo353.contains r) = true :=
      by decide
    have hq1 := List.all_eq_true.mp h1 q (List.mem_range.mpr h180)
    rwa [smallFilter17_of_prime hpr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hq1
  · have h2 : (List.range 179).all (fun i ↦ !smallFilter17 (180 + i) ||
        primesTo353.contains (180 + i)) = true := by decide
    have hq2 := List.all_eq_true.mp h2 (q - 180) (List.mem_range.mpr (by omega))
    rwa [show 180 + (q - 180) = q by omega, smallFilter17_of_prime hpr, Bool.not_true,
      Bool.false_or, List.contains_iff_mem] at hq2

private lemma prime_of_isCand353 {n : ℕ} (hn : n < 359 * 359) (hc : isCand353 n = true) :
    n.Prime := by
  by_cases hle : n ≤ 353
  · unfold isCand353 at hc
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hc
    have hc' := hc
    unfold smallFilter17 at hc'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc'
    have hn2 : 2 ≤ n := hc'.1.1.1.1.1.1.1
    by_contra hnot
    set q := n.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_mod : n % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
    have hq_ne : n ≠ q := fun heq ↦ hnot (heq ▸ hq_pr)
    have hq_sq : q * q ≤ n := by simpa [sq, q] using Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hq_lt19 : q < 19 := by nlinarith
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 :=
      (by decide : ∀ r < 19, smallFilter17 r = true →
        r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17)
        q hq_lt19 (smallFilter17_of_prime hq_pr)
    rcases hq_cases with hq | hq | hq | hq | hq | hq | hq <;>
      { rw [hq] at hq_mod hq_ne; omega }
  · unfold isCand353 at hc
    rw [ite_eq_right_iff.mpr (by omega), noSmallFactor353_eq_all, List.all_eq_true] at hc
    by_contra hnot
    set q := n.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_sq : q * q ≤ n := by simpa [sq, q] using Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hq_lt359 : q < 359 := by nlinarith
    have hq_mem : q ∈ primesTo353 := mem_primesTo353_of_prime_lt hq_lt359 hq_pr
    have hmod := hc q hq_mem
    rw [bne_iff_ne] at hmod
    exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)

private def candBit (n : ℕ) : ℕ := if isCand353 n then 1 else 0

private lemma primeCounting_eq_sum_candBit {n : ℕ} (hn : n < 359 * 359) :
    n.primeCounting = ∑ m ∈ Finset.Icc 1 n, candBit m := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  have hrng : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrng, Finset.sum_insert (by simp),
    ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.not_prime_zero), zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < 359 * 359 := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hn
  simp only [candBit]
  by_cases hp : m.Prime
  · simp [hp, isCand353_of_prime hp]
  · have hf : isCand353 m = false := by
      cases hc : isCand353 m
      · rfl
      · exact absurd (prime_of_isCand353 hm_lt hc) hp
    simp [hp, hf]

/-! ### 3. Two-counter exact checker on `[1, 20640]` and `120`-block checker to `750000` -/

private def pairOk (n accF accH : ℕ) : Bool :=
  withVal (accF - accH) fun cnt ↦
  let okLe := if 3 ≤ n ∧ n ≤ 5000 then decide (cnt * logUb100k n ≤ 76000 * n) else true
  let okGt := if 250 ≤ n then decide (40000 * (n + 1) < cnt * (logLb100k n - 69315)) else true
  okLe && okGt

private def candHalfBit (n : ℕ) : ℕ := if n % 2 == 0 then candBit (n / 2) else 0

private def chkPair : ℕ → ℕ → ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, s, _, acc => if s == 0 then some acc else none
  | _ + 1, 0, _, acc => some acc
  | _ + 1, 1, n, acc =>
      withVal (acc.1 + candBit n) fun f' ↦
      withVal (acc.2 + candHalfBit n) fun h' ↦
      if pairOk n f' h' then some (f', h') else none
  | fuel + 1, s, n, acc =>
      let half := s / 2
      match chkPair fuel half n acc with
      | none => none
      | some mid => chkPair fuel (s - half) (n + half) mid

private lemma sum_candHalfBit :
    ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, candHalfBit j = ∑ i ∈ Finset.Icc 1 (m / 2), candBit i
  | 0 => by simp
  | m + 1 => by
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), sum_candHalfBit m]
      unfold candHalfBit
      by_cases hev : (m + 1) % 2 = 0
      · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        have h2 : Finset.Icc 1 (m / 2 + 1) = insert (m / 2 + 1) (Finset.Icc 1 (m / 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hdiv, h2, Finset.sum_insert (by simp)]
        simp [hev, add_comm]
      · have hdiv : (m + 1) / 2 = m / 2 := by omega
        rw [hdiv]
        simp [hev]

private def PairSpec (s lo : ℕ) (acc endAcc : ℕ × ℕ) : Prop :=
  endAcc.1 = acc.1 + ∑ j ∈ Finset.range s, candBit (lo + j) ∧
  endAcc.2 = acc.2 + ∑ j ∈ Finset.range s, candHalfBit (lo + j) ∧
  ∀ k < s, pairOk (lo + k)
    (acc.1 + ∑ j ∈ Finset.range (k + 1), candBit (lo + j))
    (acc.2 + ∑ j ∈ Finset.range (k + 1), candHalfBit (lo + j)) = true

private lemma pairSpec_concat {s1 s2 s12 lo lo2 : ℕ} {acc mid endAcc : ℕ × ℕ}
    (hs : s1 + s2 = s12) (hlo : lo + s1 = lo2)
    (h1 : PairSpec s1 lo acc mid) (h2 : PairSpec s2 lo2 mid endAcc) :
    PairSpec s12 lo acc endAcc := by
  subst hs; subst hlo
  have h1a := h1.1
  have h1b := h1.2.1
  have hsp : ∀ (g : ℕ → ℕ) (b : ℕ), ∑ j ∈ Finset.range (s1 + b), g (lo + j) =
      (∑ j ∈ Finset.range s1, g (lo + j)) + ∑ j ∈ Finset.range b, g (lo + s1 + j) := fun g b ↦ by
    rw [Finset.sum_range_add]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  refine ⟨by rw [hsp candBit, ← add_assoc, ← h1a]; exact h2.1,
    by rw [hsp candHalfBit, ← add_assoc, ← h1b]; exact h2.2.1, fun k hk ↦ ?_⟩
  by_cases hks : k < s1
  · exact h1.2.2 k hks
  · have hm := h2.2.2 (k - s1) (by omega)
    have hs1 := hsp candBit (k - s1 + 1)
    have hs2 := hsp candHalfBit (k - s1 + 1)
    rw [show s1 + (k - s1 + 1) = k + 1 by omega] at hs1 hs2
    rwa [show lo + s1 + (k - s1) = lo + k by omega,
      show mid.1 + ∑ j ∈ Finset.range (k - s1 + 1), candBit (lo + s1 + j) =
        acc.1 + ∑ j ∈ Finset.range (k + 1), candBit (lo + j) by omega,
      show mid.2 + ∑ j ∈ Finset.range (k - s1 + 1), candHalfBit (lo + s1 + j) =
        acc.2 + ∑ j ∈ Finset.range (k + 1), candHalfBit (lo + j) by omega] at hm

private lemma chkPair_sound :
    ∀ (fuel s lo : ℕ) (acc endAcc : ℕ × ℕ), chkPair fuel s lo acc = some endAcc →
      PairSpec s lo acc endAcc
  | 0, s, _, acc, endAcc, h => by
      simp only [chkPair] at h; split_ifs at h with hs
      · have hs0 : s = 0 := by simpa using hs
        subst hs0; simp only [Option.some.injEq] at h
        exact ⟨by simp [← h], by simp [← h], fun _ hk ↦ by omega⟩
  | _ + 1, 0, _, acc, endAcc, h => by
      simp only [chkPair, Option.some.injEq] at h
      exact ⟨by simp [← h], by simp [← h], fun _ hk ↦ by omega⟩
  | _ + 1, 1, lo, acc, endAcc, h => by
      simp only [chkPair, withVal_eq] at h; split_ifs at h with hok
      · simp only [Option.some.injEq] at h
        refine ⟨by simp [← h], by simp [← h], fun k hk ↦ ?_⟩
        rcases Nat.lt_one_iff.mp hk with rfl
        simpa using hok
  | fuel + 1, s + 2, lo, acc, endAcc, h => by
      simp only [chkPair] at h; set half := (s + 2) / 2
      cases h1 : chkPair fuel half lo acc with
      | none => simp [h1] at h
      | some mid =>
        rw [h1] at h
        exact pairSpec_concat (by omega) rfl (chkPair_sound fuel half lo acc mid h1)
          (chkPair_sound fuel (s + 2 - half) (lo + half) mid endAcc h)

private lemma pairChunk0 : chkPair 12 1500 1 (0, 0) = some (239, 132) := by decide

private lemma pairChunk1 : chkPair 12 1500 1501 (239, 132) = some (430, 239) := by decide

private lemma pairChunk2 : chkPair 12 1500 3001 (430, 239) = some (610, 334) := by decide

private lemma pairChunk3 : chkPair 12 1500 4501 (610, 334) = some (783, 430) := by decide

private lemma pairChunk4 : chkPair 12 1500 6001 (783, 430) = some (950, 522) := by decide

private lemma pairChunk5 : chkPair 12 1500 7501 (950, 522) = some (1117, 610) := by decide

private lemma pairChunk6 : chkPair 12 1500 9001 (1117, 610) = some (1284, 697) := by decide

private lemma pairChunk7 : chkPair 12 1500 10501 (1284, 697) = some (1438, 783) := by decide

private lemma pairChunk8 : chkPair 12 1500 12001 (1438, 783) = some (1600, 869) := by decide

private lemma pairChunk9 : chkPair 12 1500 13501 (1600, 869) = some (1754, 950) := by decide

private lemma pairChunk10 : chkPair 12 1500 15001 (1754, 950) = some (1912, 1035) := by decide

private lemma pairChunk11 : chkPair 12 1500 16501 (1912, 1035) = some (2064, 1117) := by decide

private lemma pairChunk12 : chkPair 12 1500 18001 (2064, 1117) = some (2212, 1203) := by decide

private lemma pairChunk13 : chkPair 12 1140 19501 (2212, 1203) = some (2326, 1265) := by decide

private lemma pairSpec_all : PairSpec 20640 1 (0, 0) (2326, 1265) := by
  have p0 := chkPair_sound 12 1500 1 (0, 0) (239, 132) pairChunk0
  have p1 := pairSpec_concat (by norm_num : 1500 + 1500 = 3000) (by norm_num) p0
    (chkPair_sound 12 1500 1501 (239, 132) (430, 239) pairChunk1)
  have p2 := pairSpec_concat (by norm_num : 3000 + 1500 = 4500) (by norm_num) p1
    (chkPair_sound 12 1500 3001 (430, 239) (610, 334) pairChunk2)
  have p3 := pairSpec_concat (by norm_num : 4500 + 1500 = 6000) (by norm_num) p2
    (chkPair_sound 12 1500 4501 (610, 334) (783, 430) pairChunk3)
  have p4 := pairSpec_concat (by norm_num : 6000 + 1500 = 7500) (by norm_num) p3
    (chkPair_sound 12 1500 6001 (783, 430) (950, 522) pairChunk4)
  have p5 := pairSpec_concat (by norm_num : 7500 + 1500 = 9000) (by norm_num) p4
    (chkPair_sound 12 1500 7501 (950, 522) (1117, 610) pairChunk5)
  have p6 := pairSpec_concat (by norm_num : 9000 + 1500 = 10500) (by norm_num) p5
    (chkPair_sound 12 1500 9001 (1117, 610) (1284, 697) pairChunk6)
  have p7 := pairSpec_concat (by norm_num : 10500 + 1500 = 12000) (by norm_num) p6
    (chkPair_sound 12 1500 10501 (1284, 697) (1438, 783) pairChunk7)
  have p8 := pairSpec_concat (by norm_num : 12000 + 1500 = 13500) (by norm_num) p7
    (chkPair_sound 12 1500 12001 (1438, 783) (1600, 869) pairChunk8)
  have p9 := pairSpec_concat (by norm_num : 13500 + 1500 = 15000) (by norm_num) p8
    (chkPair_sound 12 1500 13501 (1600, 869) (1754, 950) pairChunk9)
  have p10 := pairSpec_concat (by norm_num : 15000 + 1500 = 16500) (by norm_num) p9
    (chkPair_sound 12 1500 15001 (1754, 950) (1912, 1035) pairChunk10)
  have p11 := pairSpec_concat (by norm_num : 16500 + 1500 = 18000) (by norm_num) p10
    (chkPair_sound 12 1500 16501 (1912, 1035) (2064, 1117) pairChunk11)
  have p12 := pairSpec_concat (by norm_num : 18000 + 1500 = 19500) (by norm_num) p11
    (chkPair_sound 12 1500 18001 (2064, 1117) (2212, 1203) pairChunk12)
  exact pairSpec_concat (by norm_num : 19500 + 1140 = 20640) (by norm_num) p12
    (chkPair_sound 12 1140 19501 (2212, 1203) (2326, 1265) pairChunk13)

private lemma sum_range_one_add (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, f (1 + j) = ∑ m ∈ Finset.Icc 1 n, f m :=
  Finset.sum_bij (fun j _ ↦ 1 + j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun a _ b _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      by have := Finset.mem_Icc.mp hm; omega⟩)
    (fun _ _ ↦ rfl)

private lemma pairOk_all {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 20640) :
    pairOk n n.primeCounting (n / 2).primeCounting = true := by
  have hok := pairSpec_all.2.2 (n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega, show n - 1 + 1 = n by omega, zero_add, zero_add,
    sum_range_one_add candBit n, sum_range_one_add candHalfBit n, sum_candHalfBit,
    ← primeCounting_eq_sum_candBit (by omega), ← primeCounting_eq_sum_candBit (by omega)] at hok
  exact hok

/-! ### 4. Proof of `card_dyadicPrimes_le` (`P > 2`) -/

private lemma div_log_mono {a x : ℝ} (ha : 3 ≤ a) (hax : a ≤ x) :
    a / Real.log a ≤ x / Real.log x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have hloga_gt1 : 1 < Real.log a :=
    (Real.lt_log_iff_exp_lt ha_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogx_pos : 0 < Real.log x :=
    lt_trans zero_lt_one (hloga_gt1.trans_le (Real.log_le_log ha_pos hax))
  rw [div_le_div_iff₀ (by linarith) hlogx_pos]
  have hsub := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub ha_pos.le
  rw [show a * (x / a - 1) = x - a by field_simp [ha_pos.ne']] at hmul
  nlinarith

private lemma dvd_centralBinom_of_prime_mem_Ioc {m p : ℕ} (hp : p.Prime)
    (hmp : m < p) (hp2m : p ≤ 2 * m) : p ∣ (2 * m).choose m := by
  have hfact : p ∣ (2 * m).factorial := Nat.dvd_factorial hp.pos hp2m
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m (by decide : 0 < 2))]
    at hfact
  rcases hp.dvd_mul.mp hfact with h1 | hmf
  · rcases hp.dvd_mul.mp h1 with hcb | hmf
    · exact hcb
    · exact absurd ((Nat.Prime.dvd_factorial hp).mp hmf) (by omega)
  · exact absurd ((Nat.Prime.dvd_factorial hp).mp hmf) (by omega)

private lemma card_dyadicPrimes_le_large {P : ℝ} (hP : 5000 ≤ P) :
    ((dyadicPrimes P).card : ℝ) ≤ (76 / 100 : ℝ) * P / Real.log P := by
  have hP0 : 0 ≤ P := by linarith
  have hP_pos : 0 < P := by linarith
  set m := ⌊P / 2⌋₊
  have hm_ge : 2500 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hfl_le : ⌊P⌋₊ ≤ 2 * m + 1 := by
    have hlt : P / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (P / 2)
    have hlt2 : P < (2 * m + 2 : ℕ) := by push_cast; linarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt hP0).mpr hlt2)
  set S0 := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hsub : dyadicPrimes P ⊆ insert (2 * m + 1) S0 := by
    rw [dyadicPrimes_eq_filter_Ioc hP0]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases eq_or_lt_of_le (hp.1.2.trans hfl_le) with rfl | hlt
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.1.1, by omega⟩, hp.2⟩)
  have hcard_le : (dyadicPrimes P).card ≤ S0.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hprod_dvd : (∏ p ∈ S0, p) ∣ (2 * m).choose m := by
    suffices hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p ∣ (2 * m).choose m ∧ p.Prime) →
        (∏ p ∈ s, p) ∣ (2 * m).choose m by
      refine hgen S0 fun p hp ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨dvd_centralBinom_of_prime_mem_Ioc hp.2 hp.1.1 hp.1.2, hp.2⟩
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons p s hps ih =>
      intro hdvd_mem
      rw [Finset.prod_cons]
      have hp_both := hdvd_mem p (Finset.mem_cons_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_both.2 (hdvd_mem q (Finset.mem_cons_of_mem hq)).2).mpr
          fun hpq ↦ hps (hpq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hp_both.1
        (ih fun q hq ↦ hdvd_mem q (Finset.mem_cons_of_mem hq))
  have hchoose_le : (2 * m).choose m ≤ 2 ^ (2 * m) := by
    rw [← Nat.sum_range_choose (2 * m)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hprod_le : (∏ p ∈ S0, p) ≤ 2 ^ (2 * m) :=
    (Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd).trans hchoose_le
  have hpow_le : (P / 2) ^ S0.card ≤ (2 : ℝ) ^ (2 * m) := by
    have h1 : (P / 2) ^ S0.card ≤ ∏ p ∈ S0, (p : ℝ) := by
      rw [← Finset.prod_const]
      gcongr with p hp
      have hmp : m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hlt : P / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (P / 2)
      have hle : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmp
      linarith
    have h2 : (∏ p ∈ S0, (p : ℝ)) ≤ (2 : ℝ) ^ (2 * m) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod_le
    exact h1.trans h2
  have hlog_S0 : (S0.card : ℝ) * Real.log (P / 2) ≤ P * Real.log 2 := by
    have hlog := Real.log_le_log (pow_pos (by linarith) S0.card) hpow_le
    rw [Real.log_pow, Real.log_pow] at hlog
    have hmR : 2 * (m : ℝ) ≤ P := by
      have := Nat.floor_le (by linarith : 0 ≤ P / 2); linarith
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    push_cast at hlog
    nlinarith
  have hl5000 : (85 / 10 : ℝ) ≤ Real.log P := by
    have hlo := logLb100k_le_log (n := 5000) (by decide) (by decide)
    have hval : 850000 ≤ logLb100k 5000 := by decide
    have hvalR : (850000 : ℝ) ≤ (logLb100k 5000 : ℝ) := by exact_mod_cast hval
    have hmono := Real.log_le_log (by norm_num) hP
    linarith
  have hl2_lt := Real.log_two_lt_d9
  have hl2_gt := Real.log_two_gt_d9
  have hlP2_eq : Real.log (P / 2) = Real.log P - Real.log 2 :=
    Real.log_div hP_pos.ne' (by norm_num)
  have hlP2_pos : 0 < Real.log (P / 2) := by linarith
  have hlP_pos : 0 < Real.log P := by linarith
  have hS0_div : (S0.card : ℝ) ≤ P * Real.log 2 / Real.log (P / 2) :=
    (le_div_iff₀ hlP2_pos).mpr hlog_S0
  have hcardR : ((dyadicPrimes P).card : ℝ) ≤ (S0.card : ℝ) + 1 := by exact_mod_cast hcard_le
  have hrat_P : Real.log P ≤ (86 / 50000 : ℝ) * P := by
    have hm := div_log_mono (a := 5000) (x := P) (by norm_num) hP
    have hu := log_le_logUb100k (n := 5000) (by decide) (by decide)
    have hvu : logUb100k 5000 ≤ 860000 := by decide
    have hvuR : (logUb100k 5000 : ℝ) ≤ 860000 := by exact_mod_cast hvu
    have hl5 : Real.log 5000 ≤ 86 / 10 := by linarith
    have hl5_pos : 0 < Real.log 5000 := Real.log_pos (by norm_num)
    rw [div_le_div_iff₀ hl5_pos hlP_pos] at hm
    nlinarith
  rw [le_div_iff₀ hlP_pos]
  have hstep : ((dyadicPrimes P).card : ℝ) * Real.log P ≤
      (P * Real.log 2 / Real.log (P / 2) + 1) * Real.log P :=
    mul_le_mul_of_nonneg_right (by linarith) hlP_pos.le
  refine hstep.trans ?_
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le, div_le_iff₀ hlP2_pos, hlP2_eq]
  have hsub_ge : ((76 / 100 : ℝ) - 86 / 50000) * P ≤ (76 / 100 : ℝ) * P - Real.log P := by
    linarith
  have hprod_ge : ((76 / 100 : ℝ) - 86 / 50000) * P * (Real.log P - Real.log 2) ≤
      ((76 / 100 : ℝ) * P - Real.log P) * (Real.log P - Real.log 2) :=
    mul_le_mul_of_nonneg_right hsub_ge (by linarith)
  refine le_trans ?_ hprod_ge
  have hlin : Real.log 2 * Real.log P ≤
      ((76 / 100 : ℝ) - 86 / 50000) * (Real.log P - Real.log 2) := by nlinarith
  have hmulP := mul_le_mul_of_nonneg_left hlin hP0
  linarith

/-- Explicit upper bound on the number of primes in $(P / 2, P]$: for all $P > 2$,
$(\mathrm{dyadicPrimes}\ P).\mathrm{card} \le \frac{76}{100} \frac{P}{\log P}$. -/
public theorem card_dyadicPrimes_le {P : ℝ} (hP : 2 < P) :
    ((dyadicPrimes P).card : ℝ) ≤ (76 / 100 : ℝ) * P / Real.log P := by
  by_cases h5000 : 5000 ≤ P
  · exact card_dyadicPrimes_le_large h5000
  · set n := ⌊P⌋₊
    have hP0 : 0 ≤ P := by linarith
    have hP_pos : 0 < P := by linarith
    have hn_le : (n : ℝ) ≤ P := Nat.floor_le hP0
    have hP_lt : P < (n : ℝ) + 1 := Nat.lt_floor_add_one P
    have hn2 : 2 ≤ n := (Nat.le_floor_iff hP0).mpr hP.le
    have hn_lt : n < 5000 := (Nat.floor_lt hP0).mpr (lt_of_not_ge h5000)
    by_cases hn_eq2 : n = 2
    · have hd : dyadicPrimes P = {2} := by
        rw [dyadicPrimes_eq_of_mem_Ico hn_le hP_lt, hn_eq2]
        decide
      rw [hd, Finset.card_singleton, Nat.cast_one]
      have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
      have hlog_le : Real.log P ≤ P / Real.exp 1 := by
        have hd_pos : 0 < P / Real.exp 1 := div_pos hP_pos (Real.exp_pos 1)
        have hs := Real.log_le_sub_one_of_pos hd_pos
        rw [Real.log_div hP_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hs
        linarith
      rw [le_div_iff₀ hlogP_pos]
      have he := Real.exp_one_gt_d9
      have hmul := mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos 1).le
      rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
      nlinarith
    · have hn3 : 3 ≤ n := by omega
      have hok := pairOk_all (by omega) (by omega : n ≤ 20640)
      simp only [pairOk, withVal_eq, Bool.and_eq_true] at hok
      have hok_le := hok.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hn3, by omega⟩ h), decide_eq_true_eq] at hok_le
      have hcnt_eq : (dyadicPrimes P).card = n.primeCounting - (n / 2).primeCounting := by
        rw [card_dyadicPrimes_eq_primeCounting_sub hP0]
        have hf2 : ⌊P / 2⌋₊ = n / 2 := by
          refine (Nat.floor_eq_iff (by linarith : 0 ≤ P / 2)).mpr ⟨?_, ?_⟩
          · have h2 : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
            have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
            linarith
          · have h2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
            have h2R : (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
            linarith
        rw [hf2]
      have hlog_ub := log_le_logUb100k (by omega : 1 ≤ n) (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hineqR : (((n.primeCounting - (n / 2).primeCounting : ℕ) : ℝ)) *
          ((logUb100k n : ℝ) / 100000) ≤ (76 / 100 : ℝ) * (n : ℝ) := by
        have h1 : (((n.primeCounting - (n / 2).primeCounting) * logUb100k n : ℕ) : ℝ) ≤
            ((76000 * n : ℕ) : ℝ) := by exact_mod_cast hok_le
        push_cast at h1
        linarith
      have hstep1 : ((dyadicPrimes P).card : ℝ) ≤ (76 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
        rw [hcnt_eq, le_div_iff₀ hlogn_pos]
        exact (mul_le_mul_of_nonneg_left hlog_ub (Nat.cast_nonneg _)).trans hineqR
      have hstep2 : (76 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
          (76 / 100 : ℝ) * P / Real.log P := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_log_mono (by exact_mod_cast hn3) hn_le) (by norm_num)
      exact hstep1.trans hstep2

/-! ### 5. Proof of `card_dyadicPrimes_gt` (`P ≥ 250`) -/

private def offsets30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

private def blk30 (k : ℕ) : ℕ :=
  withVal (30 * k) fun b ↦
  candBit (b + 1) + candBit (b + 7) + candBit (b + 11) + candBit (b + 13) +
  candBit (b + 17) + candBit (b + 19) + candBit (b + 23) + candBit (b + 29)

private def blk120 (m : ℕ) : ℕ :=
  blk30 (4 * m) + blk30 (4 * m + 1) + blk30 (4 * m + 2) + blk30 (4 * m + 3)

private lemma sum_blk30_single {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range 30, candBit (30 * k + j) ≤ blk30 k := by
  have hzero : ∀ j ∈ Finset.range 30, j ∉ offsets30 → candBit (30 * k + j) = 0 := by
    intro j hj hnot
    have hdiv : j % 2 = 0 ∨ j % 3 = 0 ∨ j % 5 = 0 :=
      (by decide : ∀ r < 30, r ∉ offsets30 → r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0)
        j (Finset.mem_range.mp hj) hnot
    have hf : isCand353 (30 * k + j) = false := by
      unfold isCand353
      split_ifs with hle
      · unfold smallFilter17
        rcases hdiv with h2 | h3 | h5
        · simp [show 30 * k + j ≠ 2 by omega, show (30 * k + j) % 2 = 0 by omega]
        · simp [show 30 * k + j ≠ 3 by omega, show (30 * k + j) % 3 = 0 by omega]
        · simp [show 30 * k + j ≠ 5 by omega, show (30 * k + j) % 5 = 0 by omega]
      · unfold noSmallFactor353
        rcases hdiv with h2 | h3 | h5
        · simp [show (30 * k + j) % 2 = 0 by omega]
        · simp [show (30 * k + j) % 3 = 0 by omega]
        · simp [show (30 * k + j) % 5 = 0 by omega]
    simp [candBit, hf]
  rw [← Finset.sum_subset (by decide : offsets30 ⊆ Finset.range 30) hzero]
  simp only [offsets30, blk30, withVal_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma sum_range_four_mul (f : ℕ → ℕ) (w : ℕ) :
    ∑ j ∈ Finset.range (4 * w), f j =
      (∑ j ∈ Finset.range w, f j) + (∑ j ∈ Finset.range w, f (w + j)) +
      (∑ j ∈ Finset.range w, f (2 * w + j)) + (∑ j ∈ Finset.range w, f (3 * w + j)) := by
  rw [show 4 * w = w + w + w + w by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add]
  have e2 : ∑ x ∈ Finset.range w, f (w + w + x) = ∑ j ∈ Finset.range w, f (2 * w + j) :=
    Finset.sum_congr rfl fun j _ ↦ congr_arg f (by ring)
  have e3 : ∑ x ∈ Finset.range w, f (w + w + w + x) = ∑ j ∈ Finset.range w, f (3 * w + j) :=
    Finset.sum_congr rfl fun j _ ↦ congr_arg f (by ring)
  rw [e2, e3]

private lemma sum_candBit_120 : ∑ n ∈ Finset.range 120, candBit n = 30 := by
  rw [show (120 : ℕ) = 4 * 30 by norm_num, sum_range_four_mul candBit 30]
  have s0 : ∑ x ∈ Finset.range 30, candBit x = 10 := by decide
  have s1 : ∑ x ∈ Finset.range 30, candBit (30 + x) = 7 := by decide
  have s2 : ∑ x ∈ Finset.range 30, candBit (2 * 30 + x) = 7 := by decide
  have s3 : ∑ x ∈ Finset.range 30, candBit (3 * 30 + x) = 6 := by decide
  rw [s0, s1, s2, s3]

private lemma sum_blk120_ge_primeCounting {M : ℕ} (hM : 3 ≤ M) :
    (120 * M).primeCounting ≤ 30 + ∑ m ∈ Finset.Ico 1 M, blk120 m := by
  have hpc : (120 * M).primeCounting ≤ ∑ n ∈ Finset.range (120 * M + 1), candBit n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [candBit]
    by_cases hp : n.Prime
    · simp [hp, isCand353_of_prime hp]
    · split_ifs <;> omega
  have hlast : candBit (120 * M) = 0 := by
    have hf : isCand353 (120 * M) = false := by
      unfold isCand353
      rw [ite_eq_right_iff.mpr (by omega)]
      unfold noSmallFactor353
      simp [show (120 * M) % 2 = 0 by omega]
    simp [candBit, hf]
  rw [Finset.sum_range_succ, hlast, add_zero] at hpc
  have hdecomp : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.range (120 * K), candBit n ≤ 30 + ∑ m ∈ Finset.Ico 1 K, blk120 m := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases eq_or_lt_of_le hK with h1 | hgt
      · have hK0 : K = 0 := by omega
        subst hK0
        simp [sum_candBit_120]
      · have hih := ih (by omega)
        rw [show 120 * (K + 1) = 120 * K + 4 * 30 by ring, Finset.sum_range_add,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ K)]
        suffices h120 : ∑ j ∈ Finset.range (4 * 30), candBit (120 * K + j) ≤ blk120 K by
          exact (Nat.add_le_add hih h120).trans_eq (by ring)
        rw [sum_range_four_mul (fun j ↦ candBit (120 * K + j)) 30, blk120]
        have e0 : ∑ j ∈ Finset.range 30, candBit (120 * K + j) =
            ∑ j ∈ Finset.range 30, candBit (30 * (4 * K) + j) :=
          Finset.sum_congr rfl fun j _ ↦ congr_arg candBit (by ring)
        have e1 : ∑ j ∈ Finset.range 30, candBit (120 * K + (30 + j)) =
            ∑ j ∈ Finset.range 30, candBit (30 * (4 * K + 1) + j) :=
          Finset.sum_congr rfl fun j _ ↦ congr_arg candBit (by ring)
        have e2 : ∑ j ∈ Finset.range 30, candBit (120 * K + (2 * 30 + j)) =
            ∑ j ∈ Finset.range 30, candBit (30 * (4 * K + 2) + j) :=
          Finset.sum_congr rfl fun j _ ↦ congr_arg candBit (by ring)
        have e3 : ∑ j ∈ Finset.range 30, candBit (120 * K + (3 * 30 + j)) =
            ∑ j ∈ Finset.range 30, candBit (30 * (4 * K + 3) + j) :=
          Finset.sum_congr rfl fun j _ ↦ congr_arg candBit (by ring)
        rw [e0, e1, e2, e3]
        exact add_le_add (add_le_add (add_le_add
          (sum_blk30_single (by omega)) (sum_blk30_single (by omega)))
          (sum_blk30_single (by omega))) (sum_blk30_single (by omega))
  exact hpc.trans (hdecomp M (by omega))

private def dyadicBlk120Ok (m acc : ℕ) : Bool :=
  if m < 86 then true
  else
    withVal (240 * m) fun a ↦
    withVal (logUb100k a) fun U ↦
    withVal (U * U) fun U2 ↦
    withVal (100000 * a * (U + 50000)) fun num ↦
    withVal (logLb100k a - 69315) fun Lh ↦
    decide (acc * U2 < num ∧ 9600000 * (m + 1) * U2 < (num - acc * U2) * Lh)

private def chkBlk120 : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, s, _, acc => if s == 0 then some acc else none
  | _ + 1, 0, _, acc => some acc
  | _ + 1, 1, m, acc =>
      withVal (acc + blk120 m) fun acc' ↦
      if dyadicBlk120Ok m acc' then some acc' else none
  | fuel + 1, s, m, acc =>
      let half := s / 2
      match chkBlk120 fuel half m acc with
      | none => none
      | some mid => chkBlk120 fuel (s - half) (m + half) mid

private def Blk120Spec (s lo acc endAcc : ℕ) : Prop :=
  endAcc = acc + ∑ j ∈ Finset.range s, blk120 (lo + j) ∧
  ∀ r < s, dyadicBlk120Ok (lo + r) (acc + ∑ j ∈ Finset.range (r + 1), blk120 (lo + j)) = true

private lemma blk120Spec_concat {s1 s2 s12 lo lo2 acc mid endAcc : ℕ}
    (hs : s1 + s2 = s12) (hlo : lo + s1 = lo2)
    (h1 : Blk120Spec s1 lo acc mid) (h2 : Blk120Spec s2 lo2 mid endAcc) :
    Blk120Spec s12 lo acc endAcc := by
  subst hs; subst hlo
  have h1a := h1.1
  have hsp : ∀ b : ℕ, ∑ j ∈ Finset.range (s1 + b), blk120 (lo + j) =
      (∑ j ∈ Finset.range s1, blk120 (lo + j)) + ∑ j ∈ Finset.range b, blk120 (lo + s1 + j) :=
    fun b ↦ by
      rw [Finset.sum_range_add]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  refine ⟨by rw [hsp, ← add_assoc, ← h1a]; exact h2.1, fun r hr ↦ ?_⟩
  by_cases hrs : r < s1
  · exact h1.2 r hrs
  · have hm := h2.2 (r - s1) (by omega)
    have hsr := hsp (r - s1 + 1); rw [show s1 + (r - s1 + 1) = r + 1 by omega] at hsr
    rwa [show lo + s1 + (r - s1) = lo + r by omega,
      show mid + ∑ j ∈ Finset.range (r - s1 + 1), blk120 (lo + s1 + j) =
        acc + ∑ j ∈ Finset.range (r + 1), blk120 (lo + j) by omega] at hm

private lemma chkBlk120_sound :
    ∀ (fuel s lo acc endAcc : ℕ), chkBlk120 fuel s lo acc = some endAcc →
      Blk120Spec s lo acc endAcc
  | 0, s, _, acc, endAcc, h => by
      simp only [chkBlk120] at h; split_ifs at h with hs
      · have hs0 : s = 0 := by simpa using hs
        subst hs0; simp only [Option.some.injEq] at h
        exact ⟨by simp [← h], fun _ hr ↦ by omega⟩
  | _ + 1, 0, _, acc, endAcc, h => by
      simp only [chkBlk120, Option.some.injEq] at h; exact ⟨by simp [← h], fun _ hr ↦ by omega⟩
  | _ + 1, 1, lo, acc, endAcc, h => by
      simp only [chkBlk120, withVal_eq] at h; split_ifs at h with hok
      · simp only [Option.some.injEq] at h
        refine ⟨by simp [← h], fun r hr ↦ ?_⟩
        rcases Nat.lt_one_iff.mp hr with rfl
        simpa using hok
  | fuel + 1, s + 2, lo, acc, endAcc, h => by
      simp only [chkBlk120] at h; set half := (s + 2) / 2
      cases h1 : chkBlk120 fuel half lo acc with
      | none => simp [h1] at h
      | some mid =>
        rw [h1] at h
        exact blk120Spec_concat (by omega) rfl (chkBlk120_sound fuel half lo acc mid h1)
          (chkBlk120_sound fuel (s + 2 - half) (lo + half) mid endAcc h)

private lemma blk120Chunk0 : chkBlk120 9 200 1 30 = some 2685 := by decide

private lemma blk120Chunk1 : chkBlk120 9 200 201 2685 = some 4955 := by decide

private lemma blk120Chunk2 : chkBlk120 9 200 401 4955 = some 7140 := by decide

private lemma blk120Chunk3 : chkBlk120 9 200 601 7140 = some 9260 := by decide

private lemma blk120Chunk4 : chkBlk120 9 200 801 9260 = some 11312 := by decide

private lemma blk120Chunk5 : chkBlk120 9 200 1001 11312 = some 13367 := by decide

private lemma blk120Chunk6 : chkBlk120 9 200 1201 13367 = some 15434 := by decide

private lemma blk120Chunk7 : chkBlk120 9 200 1401 15434 = some 17538 := by decide

private lemma blk120Chunk8 : chkBlk120 9 200 1601 17538 = some 19640 := by decide

private lemma blk120Chunk9 : chkBlk120 9 200 1801 19640 = some 21755 := by decide

private lemma blk120Chunk10 : chkBlk120 9 200 2001 21755 = some 23891 := by decide

private lemma blk120Chunk11 : chkBlk120 9 200 2201 23891 = some 26031 := by decide

private lemma blk120Chunk12 : chkBlk120 9 200 2401 26031 = some 28169 := by decide

private lemma blk120Chunk13 : chkBlk120 9 200 2601 28169 = some 30359 := by decide

private lemma blk120Chunk14 : chkBlk120 9 200 2801 30359 = some 32523 := by decide

private lemma blk120Chunk15 : chkBlk120 9 124 3001 32523 = some 33851 := by decide

private lemma blk120Spec_all : Blk120Spec 3124 1 30 33851 := by
  have b0 := chkBlk120_sound 9 200 1 30 2685 blk120Chunk0
  have b1 := blk120Spec_concat (by norm_num : 200 + 200 = 400) (by norm_num) b0
    (chkBlk120_sound 9 200 201 2685 4955 blk120Chunk1)
  have b2 := blk120Spec_concat (by norm_num : 400 + 200 = 600) (by norm_num) b1
    (chkBlk120_sound 9 200 401 4955 7140 blk120Chunk2)
  have b3 := blk120Spec_concat (by norm_num : 600 + 200 = 800) (by norm_num) b2
    (chkBlk120_sound 9 200 601 7140 9260 blk120Chunk3)
  have b4 := blk120Spec_concat (by norm_num : 800 + 200 = 1000) (by norm_num) b3
    (chkBlk120_sound 9 200 801 9260 11312 blk120Chunk4)
  have b5 := blk120Spec_concat (by norm_num : 1000 + 200 = 1200) (by norm_num) b4
    (chkBlk120_sound 9 200 1001 11312 13367 blk120Chunk5)
  have b6 := blk120Spec_concat (by norm_num : 1200 + 200 = 1400) (by norm_num) b5
    (chkBlk120_sound 9 200 1201 13367 15434 blk120Chunk6)
  have b7 := blk120Spec_concat (by norm_num : 1400 + 200 = 1600) (by norm_num) b6
    (chkBlk120_sound 9 200 1401 15434 17538 blk120Chunk7)
  have b8 := blk120Spec_concat (by norm_num : 1600 + 200 = 1800) (by norm_num) b7
    (chkBlk120_sound 9 200 1601 17538 19640 blk120Chunk8)
  have b9 := blk120Spec_concat (by norm_num : 1800 + 200 = 2000) (by norm_num) b8
    (chkBlk120_sound 9 200 1801 19640 21755 blk120Chunk9)
  have b10 := blk120Spec_concat (by norm_num : 2000 + 200 = 2200) (by norm_num) b9
    (chkBlk120_sound 9 200 2001 21755 23891 blk120Chunk10)
  have b11 := blk120Spec_concat (by norm_num : 2200 + 200 = 2400) (by norm_num) b10
    (chkBlk120_sound 9 200 2201 23891 26031 blk120Chunk11)
  have b12 := blk120Spec_concat (by norm_num : 2400 + 200 = 2600) (by norm_num) b11
    (chkBlk120_sound 9 200 2401 26031 28169 blk120Chunk12)
  have b13 := blk120Spec_concat (by norm_num : 2600 + 200 = 2800) (by norm_num) b12
    (chkBlk120_sound 9 200 2601 28169 30359 blk120Chunk13)
  have b14 := blk120Spec_concat (by norm_num : 2800 + 200 = 3000) (by norm_num) b13
    (chkBlk120_sound 9 200 2801 30359 32523 blk120Chunk14)
  exact blk120Spec_concat (by norm_num : 3000 + 124 = 3124) (by norm_num) b14
    (chkBlk120_sound 9 124 3001 32523 33851 blk120Chunk15)

private lemma dyadicBlk120Ok_all {m : ℕ} (hm1 : 86 ≤ m) (hm2 : m ≤ 3124) :
    dyadicBlk120Ok m (30 + ∑ j ∈ Finset.Ico 1 (m + 1), blk120 j) = true := by
  have hok := blk120Spec_all.2 (m - 1) (by omega)
  have heq : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by ext j; simp
  rwa [show 1 + (m - 1) = m by omega, show m - 1 + 1 = m by omega,
    sum_range_one_add blk120 m, heq] at hok

private lemma psi_le_106_mul_of_ge_exp10 {x : ℝ} (hx : Real.exp 10 ≤ x) :
    Chebyshev.psi x ≤ (106 / 100 : ℝ) * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hmain := Complex.psi_div_x_sub_one_le hx (η := (1 / 50 : ℝ)) (T1 := (1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hmain
  have hexp_pow : ∀ k : ℕ, (2718281828 / 1000000000 : ℝ) ^ k ≤ Real.exp k := fun k ↦ by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
  have he5 : (148 : ℝ) ≤ Real.exp 5 := by have h := hexp_pow 5; norm_num at h; linarith
  have he7 : (1000 : ℝ) ≤ Real.exp 7 := by have h := hexp_pow 7; norm_num at h; linarith
  have he10 : (22000 : ℝ) ≤ Real.exp 10 := by have h := hexp_pow 10; norm_num at h; linarith
  have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := (Real.log_le_iff_le_exp (by norm_num)).mpr he7
  have hlog100 : Real.log (100 : ℝ) ≤ 5 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hexp5 : Real.exp (-Real.log x / 2) ≤ 1 / 148 := by
    calc Real.exp (-Real.log x / 2) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (148 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he5
      _ = 1 / 148 := (one_div _).symm
  have hexp10 : Real.exp (-Real.log x) ≤ 1 / 22000 := by
    calc Real.exp (-Real.log x) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ (22000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10
      _ = 1 / 22000 := (one_div _).symm
  have hexp20 : Real.exp (-2 * Real.log x) ≤ (1 / 22000) ^ 2 := by
    rw [show Real.exp (-2 * Real.log x) = (Real.exp (-Real.log x)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp10 2
  have hexp_st : Real.exp (-Real.log x / ((97 / 10 : ℝ) * Real.log 1000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hT1 : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) *
      (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤ 7 / (9 * (1000 : ℝ) ^ 3) := by
    have hle100 : (1000 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have harg : Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 7 := by
      linarith [Real.log_le_log (by positivity) hle100]
    have hinv : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) ≤ 1 / (9 * (1000 : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_gt_three])
    calc _ ≤ 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) * 7 :=
          mul_le_mul_of_nonneg_left harg (by positivity)
      _ ≤ 1 / (9 * (1000 : ℝ) ^ 3) * 7 := mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ = 7 / (9 * (1000 : ℝ) ^ 3) := by ring
  have hT2 : (20 * Real.log (1000 : ℝ) + 92) / (1000 : ℝ) ^ 4 ≤ 232 / (1000 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htail : 30 * (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 * Real.exp (-2 * Real.log x) ≤
      30 * 49 * (1 / 22000) ^ 2 := by
    have hsq : (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 ≤ 49 := by
      rw [show (2 / (1 / 50 : ℝ)) = 100 by norm_num]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)]
    linarith [mul_le_mul hsq hexp20 (Real.exp_pos _).le (by norm_num)]
  have hbc :
      ((235 / 10 ^ 11 : ℝ) * Real.exp (-Real.log x / ((97 / 10) * Real.log 1000)) +
        ((1 / (3 * Real.pi * (1000 : ℝ) ^ 3)) *
          (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log 1000 + 92) / (1000 : ℝ) ^ 4)) *
        ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 ≤
      ((235 / 10 ^ 11 : ℝ) + (7 / (9 * (1000 : ℝ) ^ 3) + 232 / (1000 : ℝ) ^ 4)) * 102 ^ 3 := by
    rw [show ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 = 102 ^ 3 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hexp_st (by positivity : (0 : ℝ) ≤ 235 / 10 ^ 11)]
  exact (div_le_iff₀ hx0).mp (by linarith)

private lemma card_dyadicPrimes_gt_large {P : ℝ} (hP : 750000 ≤ P) :
    2 * P / (5 * Real.log (P / 2)) < ((dyadicPrimes P).card : ℝ) := by
  have hP0 : 0 ≤ P := by linarith
  have hP_pos : 0 < P := by linarith
  have hth_add : Chebyshev.theta (P / 2) + ∑ p ∈ dyadicPrimes P, Real.log (p : ℝ) =
      Chebyshev.theta P := by
    rw [Chebyshev.theta, Chebyshev.theta, dyadicPrimes_eq_filter_Ioc hP0]
    have hle : ⌊P / 2⌋₊ ≤ ⌊P⌋₊ := Nat.floor_mono (by linarith)
    have hunion : Finset.Ioc 0 ⌊P / 2⌋₊ ∪ Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊ = Finset.Ioc 0 ⌊P⌋₊ :=
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle
    have hdisj : Disjoint ((Finset.Ioc 0 ⌊P / 2⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊P / 2⌋₊ ⌊P⌋₊).filter Nat.Prime) :=
      (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_union hdisj, ← Finset.filter_union, hunion]
  have hsum_le : (∑ p ∈ dyadicPrimes P, Real.log (p : ℝ)) ≤
      ((dyadicPrimes P).card : ℝ) * Real.log P := by
    calc (∑ p ∈ dyadicPrimes P, Real.log (p : ℝ))
        ≤ ∑ p ∈ dyadicPrimes P, Real.log P := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr := (mem_dyadicPrimes_iff.mp hp).1
          have hp_le := (mem_dyadicPrimes_iff.mp hp).2.2
          exact Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_le
      _ = ((dyadicPrimes P).card : ℝ) * Real.log P := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hth_lo := ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld hP
  have he10_le : Real.exp 10 ≤ P / 2 := by
    have h1 : Real.exp 10 ≤ (2718281829 / 1000000000 : ℝ) ^ 10 := by
      rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
    have h2 : (2718281829 / 1000000000 : ℝ) ^ 10 ≤ 375000 := by norm_num
    linarith
  have hth_hi : Chebyshev.theta (P / 2) ≤ (53 / 100 : ℝ) * P := by
    have hpsi := psi_le_106_mul_of_ge_exp10 he10_le
    linarith [Chebyshev.theta_le_psi (P / 2)]
  have hl750k : (135 / 10 : ℝ) ≤ Real.log P := by
    have hlo := logLb100k_le_log (n := 750000) (by decide) (by decide)
    have hval : 1350000 ≤ logLb100k 750000 := by decide
    have hvalR : (1350000 : ℝ) ≤ (logLb100k 750000 : ℝ) := by exact_mod_cast hval
    have hmono := Real.log_le_log (by norm_num) hP
    linarith
  have hl2_lt := Real.log_two_lt_d9
  have hlP_pos : 0 < Real.log P := by linarith
  have hlP2_eq : Real.log (P / 2) = Real.log P - Real.log 2 :=
    Real.log_div hP_pos.ne' (by norm_num)
  have hlP2_pos : 0 < Real.log (P / 2) := by linarith
  have hdiff : P * (47 / 100 - 1 / (2 * Real.log P)) ≤
      ((dyadicPrimes P).card : ℝ) * Real.log P := by
    have h1 : P * (1 - 1 / (2 * Real.log P)) - (53 / 100 : ℝ) * P =
        P * (47 / 100 - 1 / (2 * Real.log P)) := by ring
    linarith
  have hstrict : (2 * P / (5 * Real.log (P / 2))) * Real.log P <
      P * (47 / 100 - 1 / (2 * Real.log P)) := by
    have hinv : 1 / (2 * Real.log P) ≤ 1 / 27 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hsub : (43 / 100 : ℝ) < 47 / 100 - 1 / (2 * Real.log P) := by linarith
    have hrat : 2 * Real.log P / (5 * Real.log (P / 2)) ≤ 43 / 100 := by
      rw [div_le_iff₀ (by positivity), hlP2_eq]
      linarith
    calc (2 * P / (5 * Real.log (P / 2))) * Real.log P
        = P * (2 * Real.log P / (5 * Real.log (P / 2))) := by ring
      _ ≤ P * (43 / 100) := mul_le_mul_of_nonneg_left hrat hP0
      _ < P * (47 / 100 - 1 / (2 * Real.log P)) :=
          mul_lt_mul_of_pos_left hsub hP_pos
  exact lt_of_mul_lt_mul_right (hstrict.trans_le hdiff) hlP_pos.le

private lemma card_dyadicPrimes_gt_mid {P : ℝ} (hlo : 20640 ≤ P) (hhi : P < 750000) :
    2 * P / (5 * Real.log (P / 2)) < ((dyadicPrimes P).card : ℝ) := by
  have hP0 : 0 ≤ P := by linarith
  set m := ⌊P / 240⌋₊
  have hm_ge : 86 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hm_le : m ≤ 3124 := by
    have hlt : P / 240 < (3125 : ℕ) := by push_cast; linarith
    have hm_lt : m < 3125 := (Nat.floor_lt (by linarith)).mpr hlt
    omega
  have ha_le : ((240 * m : ℕ) : ℝ) ≤ P := by
    have := Nat.floor_le (by linarith : 0 ≤ P / 240)
    push_cast; linarith
  have hP_le : P ≤ ((240 * (m + 1) : ℕ) : ℝ) := by
    have := (Nat.lt_floor_add_one (P / 240)).le
    push_cast; linarith
  have hok := dyadicBlk120Ok_all hm_ge hm_le
  simp only [dyadicBlk120Ok, withVal_eq, show ¬(m < 86) by omega, ↓reduceIte,
    decide_eq_true_eq] at hok
  obtain ⟨a, ha_def⟩ : ∃ a, 240 * m = a := ⟨_, rfl⟩
  obtain ⟨acc, hacc_def⟩ : ∃ acc, (30 + ∑ j ∈ Finset.Ico 1 (m + 1), blk120 j) = acc := ⟨_, rfl⟩
  rw [ha_def, hacc_def] at hok
  obtain ⟨U, hU_def⟩ : ∃ U, logUb100k a = U := ⟨_, rfl⟩
  obtain ⟨Lh, hLh_def⟩ : ∃ Lh, logLb100k a - 69315 = Lh := ⟨_, rfl⟩
  rw [hU_def, hLh_def] at hok
  simp only [← mul_assoc] at hok
  have hfl_ge : a ≤ ⌊P⌋₊ := (Nat.le_floor_iff hP0).mpr (ha_def ▸ ha_le)
  have hfl2_le : ⌊P / 2⌋₊ ≤ 120 * (m + 1) := by
    have hle : P / 2 ≤ ((120 * (m + 1) : ℕ) : ℝ) := by push_cast at hP_le ⊢; linarith
    exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast _)
  have hpi_lo : (a : ℝ) / Real.log (a : ℝ) * (1 + 1 / (2 * Real.log (a : ℝ))) ≤
      (⌊P⌋₊.primeCounting : ℝ) :=
    (Nat.div_log_mul_le_primeCounting (m := a) (by omega)).trans
      (Nat.cast_le.mpr (Nat.monotone_primeCounting hfl_ge))
  have hpi_hi : ⌊P / 2⌋₊.primeCounting ≤ acc :=
    hacc_def ▸ (Nat.monotone_primeCounting hfl2_le).trans (sum_blk120_ge_primeCounting (by omega))
  have ha_hi : a < 2 ^ 20 := by omega
  have hU_ge : Real.log (a : ℝ) ≤ (U : ℝ) / 100000 := hU_def ▸ log_le_logUb100k (by omega) ha_hi
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hU_pos : (0 : ℝ) < (U : ℝ) := by
    have : 0 < (U : ℝ) / 100000 := hloga_pos.trans_le hU_ge; linarith
  have hpi_lo_U : (100000 * (a : ℝ) * ((U : ℝ) + 50000)) / (U : ℝ) ^ 2 ≤
      (⌊P⌋₊.primeCounting : ℝ) := by
    have h1 : (a : ℝ) / ((U : ℝ) / 100000) ≤ (a : ℝ) / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg a) hloga_pos hU_ge
    have h2 : 1 + 1 / (2 * ((U : ℝ) / 100000)) ≤ 1 + 1 / (2 * Real.log (a : ℝ)) :=
      add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)) 1
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have heq : (a : ℝ) / ((U : ℝ) / 100000) * (1 + 1 / (2 * ((U : ℝ) / 100000))) =
        (100000 * (a : ℝ) * ((U : ℝ) + 50000)) / (U : ℝ) ^ 2 := by
      field_simp [hU_pos.ne']; ring
    rw [heq] at hprod
    exact hprod.trans hpi_lo
  have hLh_pos : 0 < Lh := Nat.pos_of_ne_zero fun hz ↦ by
    have h2 := hok.2; rw [hz, mul_zero] at h2; exact Nat.not_lt_zero _ h2
  have hLh_le : (Lh : ℝ) / 100000 ≤ Real.log (P / 2) := by
    have hlb := logLb100k_le_log (n := a) (by omega) ha_hi
    have hge69 : 69315 ≤ logLb100k a := by omega
    have hsub : (Lh : ℝ) / 100000 = (logLb100k a : ℝ) / 100000 - 69315 / 100000 := by
      rw [← hLh_def, Nat.cast_sub hge69]; ring
    have hl2 := Real.log_two_lt_d9
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have haR_le : (a : ℝ) ≤ P := by exact_mod_cast ha_def ▸ ha_le
    have hmono : Real.log ((a : ℝ) / 2) ≤ Real.log (P / 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div haR_pos.ne' (by norm_num)] at hmono
    linarith
  have hlP2_pos : 0 < Real.log (P / 2) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hLh_pos) (by norm_num)) hLh_le
  have htgt_le : 2 * P / (5 * Real.log (P / 2)) ≤
      (9600000 * ((m : ℝ) + 1)) / (Lh : ℝ) := by
    have h1 : 2 * P ≤ 2 * (240 * ((m : ℝ) + 1)) := by push_cast at hP_le; linarith
    have h2 : 5 * ((Lh : ℝ) / 100000) ≤ 5 * Real.log (P / 2) := by linarith
    calc 2 * P / (5 * Real.log (P / 2))
        ≤ (2 * (240 * ((m : ℝ) + 1))) / (5 * ((Lh : ℝ) / 100000)) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
      _ = (9600000 * ((m : ℝ) + 1)) / (Lh : ℝ) := by
          field_simp [(Nat.cast_pos.mpr hLh_pos).ne']; ring
  have hstrictR : (9600000 * ((m : ℝ) + 1)) / (Lh : ℝ) <
      (100000 * (a : ℝ) * ((U : ℝ) + 50000)) / (U : ℝ) ^ 2 - (acc : ℝ) := by
    have hle_sub : acc * U * U ≤ 100000 * a * (U + 50000) := hok.1.le
    have hok2R : 9600000 * ((m : ℝ) + 1) * (U : ℝ) ^ 2 <
        (100000 * (a : ℝ) * ((U : ℝ) + 50000) - (acc : ℝ) * (U : ℝ) ^ 2) * (Lh : ℝ) := by
      have hcast : ((9600000 * (m + 1) * U * U : ℕ) : ℝ) <
          (((100000 * a * (U + 50000) - acc * U * U) * Lh : ℕ) : ℝ) :=
        (Nat.cast_lt (α := ℝ)).mpr hok.2
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub hle_sub] at hcast
      simpa only [sq, mul_assoc] using hcast
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hLh_pos)]
    have hfr : ((100000 * (a : ℝ) * ((U : ℝ) + 50000)) / (U : ℝ) ^ 2 - (acc : ℝ)) * (Lh : ℝ) =
        ((100000 * (a : ℝ) * ((U : ℝ) + 50000) - (acc : ℝ) * (U : ℝ) ^ 2) * (Lh : ℝ)) /
          (U : ℝ) ^ 2 := by
      field_simp [hU_pos.ne']
    rw [hfr, lt_div_iff₀ (pow_pos hU_pos 2)]
    exact hok2R
  have hpi_le_pc : ⌊P / 2⌋₊.primeCounting ≤ ⌊P⌋₊.primeCounting :=
    Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
  have hcard_ge : (100000 * (a : ℝ) * ((U : ℝ) + 50000)) / (U : ℝ) ^ 2 - (acc : ℝ) ≤
      ((dyadicPrimes P).card : ℝ) := by
    rw [card_dyadicPrimes_eq_primeCounting_sub hP0, Nat.cast_sub hpi_le_pc]
    have haccR : (⌊P / 2⌋₊.primeCounting : ℝ) ≤ (acc : ℝ) := by exact_mod_cast hpi_hi
    linarith
  exact (htgt_le.trans_lt hstrictR).trans_le hcard_ge

/-- Explicit lower bound on the number of primes in $(P / 2, P]$: for all $P \ge 250$,
$\frac{2 P}{5 \log(P / 2)} < (\mathrm{dyadicPrimes}\ P).\mathrm{card}$. -/
public theorem card_dyadicPrimes_gt {P : ℝ} (hP : 250 ≤ P) :
    2 * P / (5 * Real.log (P / 2)) < ((dyadicPrimes P).card : ℝ) := by
  by_cases h750k : 750000 ≤ P
  · exact card_dyadicPrimes_gt_large h750k
  · by_cases h20640 : 20640 ≤ P
    · exact card_dyadicPrimes_gt_mid h20640 (lt_of_not_ge h750k)
    · have hP0 : 0 ≤ P := by linarith
      set n := ⌊P⌋₊
      have hn_le : (n : ℝ) ≤ P := Nat.floor_le hP0
      have hP_lt : P < (n : ℝ) + 1 := Nat.lt_floor_add_one P
      have hn250 : 250 ≤ n := (Nat.le_floor_iff hP0).mpr hP
      have hn_lt : n < 20640 := (Nat.floor_lt hP0).mpr (lt_of_not_ge h20640)
      have hok := pairOk_all (by omega) (by omega : n ≤ 20640)
      simp only [pairOk, withVal_eq, Bool.and_eq_true] at hok
      have hok_gt := hok.2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn250 h), decide_eq_true_eq] at hok_gt
      set Lh := logLb100k n - 69315
      have hLh_def : Lh = logLb100k n - 69315 := rfl
      have hLh_pos : 0 < Lh := by
        by_contra h0
        have hz : Lh = 0 := by omega
        rw [hz, mul_zero] at hok_gt
        exact Nat.not_lt_zero _ hok_gt
      have hLh_le : (Lh : ℝ) / 100000 ≤ Real.log (P / 2) := by
        have hlb := logLb100k_le_log (n := n) (by omega) (by omega)
        have hge69 : 69315 ≤ logLb100k n := by omega
        have hsub : (Lh : ℝ) / 100000 = (logLb100k n : ℝ) / 100000 - 69315 / 100000 := by
          rw [hLh_def, Nat.cast_sub hge69]; ring
        have hl2 := Real.log_two_lt_d9
        have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hmono : Real.log ((n : ℝ) / 2) ≤ Real.log (P / 2) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_div hnR_pos.ne' (by norm_num)] at hmono
        linarith
      have hlP2_pos : 0 < Real.log (P / 2) :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hLh_pos) (by norm_num)) hLh_le
      have hcnt_eq : (dyadicPrimes P).card = n.primeCounting - (n / 2).primeCounting := by
        rw [card_dyadicPrimes_eq_primeCounting_sub hP0]
        have hf2 : ⌊P / 2⌋₊ = n / 2 := by
          refine (Nat.floor_eq_iff (by linarith : 0 ≤ P / 2)).mpr ⟨?_, ?_⟩
          · have h2 : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
            have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
            linarith
          · have h2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
            have h2R : (n : ℝ) + 1 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
            linarith
        rw [hf2]
      rw [hcnt_eq, div_lt_iff₀ (by positivity)]
      have h1 : 2 * P ≤ 2 * ((n : ℝ) + 1) := by linarith
      have h2 : 2 * ((n : ℝ) + 1) <
          ((n.primeCounting - (n / 2).primeCounting : ℕ) : ℝ) * (5 * ((Lh : ℝ) / 100000)) := by
        have hR : ((40000 * (n + 1) : ℕ) : ℝ) <
            (((n.primeCounting - (n / 2).primeCounting) * Lh : ℕ) : ℝ) := by
          exact_mod_cast hok_gt
        push_cast at hR
        linarith
      have h3 : ((n.primeCounting - (n / 2).primeCounting : ℕ) : ℝ) * (5 * ((Lh : ℝ) / 100000)) ≤
          ((n.primeCounting - (n / 2).primeCounting : ℕ) : ℝ) * (5 * Real.log (P / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith

private lemma pairWitness250 : chkPair 9 250 1 (0, 0) = some (53, 30) := by decide

/-- Explicit upper bound on the prime-counting difference $\pi(\lfloor P \rfloor) -
\pi(\lfloor P / 2 \rfloor)$: for all $P > 2$,
$\pi(\lfloor P \rfloor) - \pi(\lfloor P / 2 \rfloor) \le \frac{76}{100} \frac{P}{\log P}$. -/
public theorem primeCounting_floor_sub_half_le {P : ℝ} (hP : 2 < P) :
    ((⌊P⌋₊.primeCounting - ⌊P / 2⌋₊.primeCounting : ℕ) : ℝ) ≤
      (76 / 100 : ℝ) * P / Real.log P := by
  rw [← card_dyadicPrimes_eq_primeCounting_sub (by linarith)]
  exact card_dyadicPrimes_le hP

/-- Explicit lower bound on the prime-counting difference $\pi(\lfloor P \rfloor) -
\pi(\lfloor P / 2 \rfloor)$: for all $P \ge 250$,
$\frac{2 P}{5 \log(P / 2)} < \pi(\lfloor P \rfloor) - \pi(\lfloor P / 2 \rfloor)$. -/
public theorem primeCounting_floor_sub_half_gt {P : ℝ} (hP : 250 ≤ P) :
    2 * P / (5 * Real.log (P / 2)) <
      ((⌊P⌋₊.primeCounting - ⌊P / 2⌋₊.primeCounting : ℕ) : ℝ) := by
  rw [← card_dyadicPrimes_eq_primeCounting_sub (by linarith)]
  exact card_dyadicPrimes_gt hP

/- Concrete non-vacuity check at the threshold $P = 250$: $(125, 250]$ contains $23$ primes,
satisfying both explicit dyadic prime-count bounds. -/
example :
    (dyadicPrimes 250).card = 23 ∧
      2 * (250 : ℝ) / (5 * Real.log (250 / 2)) < ((dyadicPrimes 250).card : ℝ) ∧
      ((dyadicPrimes 250).card : ℝ) ≤ (76 / 100 : ℝ) * 250 / Real.log 250 := by
  have hcard : (dyadicPrimes 250).card = 23 := by
    have hw := chkPair_sound 9 250 1 (0, 0) (53, 30) pairWitness250
    have h1 := hw.1; have h2 := hw.2.1
    rw [zero_add, sum_range_one_add candBit 250, ← primeCounting_eq_sum_candBit (by decide)] at h1
    rw [zero_add, sum_range_one_add candHalfBit 250, sum_candHalfBit,
      show 250 / 2 = 125 by norm_num, ← primeCounting_eq_sum_candBit (by decide)] at h2
    rw [card_dyadicPrimes_eq_primeCounting_sub (by norm_num : (0 : ℝ) ≤ 250),
      show ⌊(250 : ℝ)⌋₊ = 250 by norm_num, show ⌊(250 : ℝ) / 2⌋₊ = 125 by norm_num]
    omega
  exact ⟨hcard, card_dyadicPrimes_gt le_rfl, card_dyadicPrimes_le (by norm_num)⟩

end PaperLib.NumberTheory
