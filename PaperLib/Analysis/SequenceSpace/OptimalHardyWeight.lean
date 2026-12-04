module

public import PaperLib.Analysis.SequenceSpace.DiscreteRellich.Rellich

import PaperLib.Analysis.SequenceSpace.DiscreteHardy
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Strict Discrete Hardy Inequalities and the Optimal $L^2$ Hardy Weight

This module proves strictness and the zero-sequence equality characterization for Hardy's discrete
$L^p$ Cesàro inequality (`1 < p`) under standard Lean axioms, evaluates the shifted $p = 2$ Basel
weight series, and develops the API for the Keller–Pinchover–Pogorzelski (2018) optimal discrete
$L^2$ Hardy weight `PaperLib.SequenceSpace.kppWeight` (from
`PaperLib.Analysis.SequenceSpace.DiscreteRellich.Rellich`) together with its strict pointwise
domination over `1 / (4 * n ^ 2)` and its finite-horizon and infinite-series discrete $L^2$ Hardy
inequalities via the ground-state Agmon identity.

## Main declarations

* `PaperLib.SequenceSpace.sum_div_rpow_lt_hardy`,
  `PaperLib.SequenceSpace.tsum_div_rpow_lt_hardy`,
  `PaperLib.SequenceSpace.tsum_div_rpow_eq_hardy_iff`: strict finite-horizon and infinite-series
  discrete $L^p$ Cesàro Hardy inequalities for nonzero nonnegative sequences, and equality
  characterization (`1 < p`).
* `PaperLib.SequenceSpace.tsum_one_div_nat_succ_sq`,
  `PaperLib.SequenceSpace.tsum_one_div_four_mul_nat_succ_sq`: shifted Basel identities evaluating
  $\sum_{n=0}^\infty 1 / (n + 1)^2 = \pi^2 / 6$ and
  $\sum_{n=0}^\infty 1 / (4 (n + 1)^2) = \pi^2 / 24$.
* `PaperLib.SequenceSpace.kppWeight_zero`, `PaperLib.SequenceSpace.kppWeight_sub_comm`,
  `PaperLib.SequenceSpace.kppWeight_one`: evaluation API for `PaperLib.SequenceSpace.kppWeight`.
* `PaperLib.SequenceSpace.one_div_four_mul_sq_lt_kppWeight`, `PaperLib.SequenceSpace.kppWeight_pos`,
  `PaperLib.SequenceSpace.kppWeight_nonneg`,
  `PaperLib.SequenceSpace.kppWeight_one_add_four_tsum_pos`: strict pointwise domination over
  `1 / (4 * n ^ 2)` and positivity properties.
* `PaperLib.SequenceSpace.sum_kppWeight_mul_sq_le_grad`,
  `PaperLib.SequenceSpace.sum_kppWeight_mul_partialSum_sq_le`,
  `PaperLib.SequenceSpace.summable_kppWeight_succ`, `PaperLib.SequenceSpace.summable_kppWeight`,
  `PaperLib.SequenceSpace.tsum_kppWeight_succ_le_one`,
  `PaperLib.SequenceSpace.summable_kppWeight_mul_partialSum_sq`,
  `PaperLib.SequenceSpace.tsum_kppWeight_mul_partialSum_sq_le`,
  `PaperLib.SequenceSpace.tsum_kppWeight_mul_partialSum_sq_lt`,
  `PaperLib.SequenceSpace.tsum_kppWeight_mul_partialSum_sq_eq_iff`: finite-horizon and
  infinite-series discrete $L^2$ Hardy inequalities, summability, strictness, and equality
  characterization.
* `PaperLib.SequenceSpace.kpp_hardy_witness_single_one`: concrete nontrivial witness on
  `Finsupp.single 1 1` demonstrating strict domination over the classical $p = 2$ weight and
  strictness of the KPP discrete $L^2$ Hardy inequality.
-/

public section

open Filter Finset
open scoped BigOperators

namespace PaperLib.SequenceSpace

/-! ### Part 1: Strict Discrete $L^p$ Cesàro Hardy Inequalities -/

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma holderConjugate_conj {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) :=
  Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring⟩

private lemma rpow_sub_one_rpow_conj {x p : ℝ} (hx : 0 ≤ x) (hp : 1 < p) :
    (x ^ (p - 1)) ^ (p / (p - 1)) = x ^ p := by
  rw [← Real.rpow_mul hx]; congr 1; field_simp [show p - 1 ≠ 0 by linarith]

private noncomputable def youngDefect (p c_curr c_prev : ℝ) : ℝ :=
  ((p - 1) / p) * c_curr ^ p + (1 / p) * c_prev ^ p - c_curr ^ (p - 1) * c_prev

private lemma youngDefect_nonneg {p c_curr c_prev : ℝ} (hp : 1 < p)
    (hcurr : 0 ≤ c_curr) (hprev : 0 ≤ c_prev) :
    0 ≤ youngDefect p c_curr c_prev := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hcurr (p - 1)) hprev
    (holderConjugate_conj hp).symm
  rw [rpow_sub_one_rpow_conj hcurr hp] at h
  have h2 : c_curr ^ (p - 1) * c_prev ≤ ((p - 1) / p) * c_curr ^ p + (1 / p) * c_prev ^ p :=
    h.trans_eq (by field_simp [hp0.ne', hp1.ne'])
  rw [youngDefect]; linarith

private lemma youngDefect_eq_zero_iff {p c_curr c_prev : ℝ} (hp : 1 < p)
    (hcurr : 0 ≤ c_curr) (hprev : 0 ≤ c_prev) :
    youngDefect p c_curr c_prev = 0 ↔ c_curr = c_prev := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hrew : ((p - 1) / p) * c_curr ^ p + (1 / p) * c_prev ^ p =
      (c_curr ^ (p - 1)) ^ (p / (p - 1)) / (p / (p - 1)) + c_prev ^ p / p := by
    rw [rpow_sub_one_rpow_conj hcurr hp]
    field_simp [hp0.ne', hp1.ne']
  rw [youngDefect, hrew, sub_eq_zero, eq_comm,
    Real.young_inequality_eq_iff_of_nonneg (Real.rpow_nonneg hcurr (p - 1)) hprev
      (holderConjugate_conj hp).symm,
    rpow_sub_one_rpow_conj hcurr hp]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / p)) h
  simpa only [← Real.rpow_mul hcurr, ← Real.rpow_mul hprev,
    mul_one_div_cancel hp0.ne', Real.rpow_one] using hinv

private lemma elliott_step_eq {p : ℝ} (hp : 1 < p) {c_prev c_curr a : ℝ}
    (hcurr : 0 ≤ c_curr) (n : ℕ)
    (hrel : a = ((n + 1 : ℕ) : ℝ) * c_curr - (n : ℝ) * c_prev) :
    c_curr ^ p + (p * (n : ℝ) / (p - 1)) * youngDefect p c_curr c_prev -
      (p / (p - 1)) * c_curr ^ (p - 1) * a =
      ((n : ℝ) / (p - 1)) * c_prev ^ p - (((n + 1 : ℕ) : ℝ) / (p - 1)) * c_curr ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpow : c_curr ^ (p - 1) * c_curr = c_curr ^ p := by
    rcases hcurr.eq_or_lt with rfl | hpos
    · simp [hp0.ne', hp1.ne']
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  rw [youngDefect, hrel, show (p / (p - 1)) * c_curr ^ (p - 1) *
      (((n + 1 : ℕ) : ℝ) * c_curr - (n : ℝ) * c_prev) =
      (p * ((n + 1 : ℕ) : ℝ) / (p - 1)) * (c_curr ^ (p - 1) * c_curr) -
        (p * (n : ℝ) / (p - 1)) * (c_curr ^ (p - 1) * c_prev) by ring, hpow]
  push_cast; field_simp [hp0.ne', hp1.ne']; ring

private noncomputable def cesaroAvg (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, a k) / (n : ℝ)

private lemma cesaroAvg_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ cesaroAvg a n :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ ha k) (Nat.cast_nonneg n)

private lemma elliott_sum_holder_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    (∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) +
      (∑ n ∈ Finset.range N,
        (p * (n : ℝ) / (p - 1)) * youngDefect p (cesaroAvg a (n + 1)) (cesaroAvg a n)) +
      ((N : ℝ) / (p - 1)) * (cesaroAvg a N) ^ p ≤
      (p / (p - 1)) *
        ((∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) ^ (1 / (p / (p - 1))) *
          (∑ k ∈ Finset.range N, (a k) ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_conj hp
  have hc_mul : ∀ n : ℕ, (n : ℝ) * cesaroAvg a n = ∑ k ∈ Finset.range n, a k := fun n ↦ by
    cases n with
    | zero => simp [cesaroAvg]
    | succ m => exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hrel : ∀ n : ℕ, a n = ((n + 1 : ℕ) : ℝ) * cesaroAvg a (n + 1) - (n : ℝ) * cesaroAvg a n :=
    fun n ↦ by rw [hc_mul (n + 1), hc_mul n, Finset.sum_range_succ]; ring
  have hsum_eq := Finset.sum_congr (s₁ := Finset.range N) rfl fun n _ ↦
    elliott_step_eq hp (cesaroAvg_nonneg ha (n + 1)) n (hrel n)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    show ∑ n ∈ Finset.range N, q * cesaroAvg a (n + 1) ^ (p - 1) * a n =
      q * ∑ n ∈ Finset.range N, cesaroAvg a (n + 1) ^ (p - 1) * a n by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum_eq
  have hteles_eq :
      ∑ n ∈ Finset.range N,
        (((n : ℝ) / (p - 1)) * (cesaroAvg a n) ^ p -
          (((n + 1 : ℕ) : ℝ) / (p - 1)) * (cesaroAvg a (n + 1)) ^ p) =
        -((N : ℝ) / (p - 1)) * (cesaroAvg a N) ^ p := by
    simpa using Finset.sum_range_sub' (fun n ↦ ((n : ℝ) / (p - 1)) * (cesaroAvg a n) ^ p) N
  have hholder :
      ∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ (p - 1) * a n ≤
        (∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) ^ (1 / q) *
          (∑ k ∈ Finset.range N, (a k) ^ p) ^ (1 / p) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range N)
      (f := fun n ↦ (cesaroAvg a (n + 1)) ^ (p - 1)) (g := a) hpq.symm
      (fun n _ ↦ Real.rpow_nonneg (cesaroAvg_nonneg ha (n + 1)) (p - 1)) (fun n _ ↦ ha n)
    have hS_eq : ∑ n ∈ Finset.range N, ((cesaroAvg a (n + 1)) ^ (p - 1)) ^ q =
        ∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p :=
      Finset.sum_congr rfl fun n _ ↦ rpow_sub_one_rpow_conj (cesaroAvg_nonneg ha (n + 1)) hp
    simpa only [hS_eq] using h
  have hmul := mul_le_mul_of_nonneg_left hholder (div_nonneg hp0.le hp1.le : 0 ≤ q)
  dsimp only [q] at hsum_eq hmul
  linarith

/-- **Strict finite-horizon discrete $L^p$ Hardy inequality**: if `p > 1`, `a : ℕ → ℝ` is
nonnegative, and `a k ≠ 0` for some `k < N`, then the finite-horizon Cesàro Hardy inequality is
strict. -/
theorem sum_div_rpow_lt_hardy {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {N : ℕ} (haN : ∃ k < N, a k ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.range n, a k) / (n : ℝ)) ^ p <
      (p / (p - 1)) ^ p * ∑ k ∈ Finset.range N, (a k) ^ p := by
  rw [sum_Icc_one_eq_sum_range_succ]
  obtain ⟨k₀, hk₀_lt, hk₀_ne⟩ := haN
  have hk₀_pos : 0 < a k₀ := lt_of_le_of_ne (ha k₀) hk₀_ne.symm
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := p / (p - 1)
  have hcN_pos : 0 < cesaroAvg a N := div_pos
    (lt_of_lt_of_le hk₀_pos
      (Finset.single_le_sum (fun k _ ↦ ha k) (Finset.mem_range.mpr hk₀_lt)))
    hN_pos
  let S : ℝ := ∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p
  let A : ℝ := ∑ k ∈ Finset.range N, (a k) ^ p
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) p
  have hSpos : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos hcN_pos p) (by
    have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun n ↦ (cesaroAvg a (n + 1)) ^ p)
      (fun n _ ↦ Real.rpow_nonneg (cesaroAvg_nonneg ha (n + 1)) p) hmem
    rwa [show N - 1 + 1 = N by omega] at hle)
  have hd_nonneg : 0 ≤ ∑ n ∈ Finset.range N,
      (p * (n : ℝ) / (p - 1)) * youngDefect p (cesaroAvg a (n + 1)) (cesaroAvg a n) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity)
      (youngDefect_nonneg hp (cesaroAvg_nonneg ha (n + 1)) (cesaroAvg_nonneg ha n))
  have hpos_bd : 0 < ((N : ℝ) / (p - 1)) * (cesaroAvg a N) ^ p :=
    mul_pos (div_pos hN_pos hp1) (Real.rpow_pos_of_pos hcN_pos p)
  have helliott : S +
      (∑ n ∈ Finset.range N,
        (p * (n : ℝ) / (p - 1)) * youngDefect p (cesaroAvg a (n + 1)) (cesaroAvg a n)) +
      ((N : ℝ) / (p - 1)) * (cesaroAvg a N) ^ p ≤ q * (S ^ (1 / q) * A ^ (1 / p)) :=
    elliott_sum_holder_le hp ha N
  have hS_lt : S < q * (S ^ (1 / q) * A ^ (1 / p)) := by linarith
  have hS_split : S = S ^ (1 / p) * S ^ (1 / q) := by
    rw [← Real.rpow_add hSpos, one_div, one_div,
      (holderConjugate_conj hp).inv_add_inv_eq_one, Real.rpow_one]
  have hSp_lt : S ^ (1 / p) < q * A ^ (1 / p) :=
    lt_of_mul_lt_mul_right (by linarith [hS_lt, hS_split])
      (Real.rpow_nonneg hSpos.le (1 / q))
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hSpos.le (1 / p)) hSp_lt hp0
  rw [← Real.rpow_mul hSpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (div_nonneg hp0.le hp1.le) (Real.rpow_nonneg hA_nonneg (1 / p)),
    ← Real.rpow_mul hA_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Strict infinite-series discrete $L^p$ Hardy inequality**: if `p > 1`, `a : ℕ → ℝ` is
nonnegative with `Summable (fun k ↦ a k ^ p)`, and `a k ≠ 0` for some `k`, then
`∑' n, ((∑ k < n + 1, a k) / (n + 1)) ^ p < (p / (p - 1)) ^ p * ∑' k, a k ^ p`. -/
theorem tsum_div_rpow_lt_hardy {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ p)) (ha_ne : ∃ k, a k ≠ 0) :
    ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ)) ^ p <
      (p / (p - 1)) ^ p * ∑' k : ℕ, (a k) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have hcsum : Summable (fun n : ℕ ↦ (cesaroAvg a (n + 1)) ^ p) :=
    _root_.SequenceSpace.summable_div_rpow_of_summable_rpow hp ha hsum
  let S_inf : ℝ := ∑' n : ℕ, (cesaroAvg a (n + 1)) ^ p
  let A_inf : ℝ := ∑' k : ℕ, (a k) ^ p
  obtain ⟨k₀, hk₀_ne⟩ := ha_ne
  have hk₀_pos : 0 < a k₀ := lt_of_le_of_ne (ha k₀) hk₀_ne.symm
  have hA_pos : 0 < A_inf := lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀_pos p)
    (hsum.le_tsum k₀ fun k _ ↦ Real.rpow_nonneg (ha k) p)
  refine lt_of_le_of_ne (_root_.SequenceSpace.tsum_div_rpow_le_hardy hp ha hsum) fun heq ↦ ?_
  let d : ℕ → ℝ := fun m ↦
    (p * (m : ℝ) / (p - 1)) * youngDefect p (cesaroAvg a (m + 1)) (cesaroAvg a m)
  have hd_nonneg : ∀ m, 0 ≤ d m := fun m ↦ mul_nonneg (by positivity)
    (youngDefect_nonneg hp (cesaroAvg_nonneg ha (m + 1)) (cesaroAvg_nonneg ha m))
  have hdefect_le : ∀ m : ℕ, S_inf + d m ≤ q * (S_inf ^ (1 / q) * A_inf ^ (1 / p)) := fun m ↦ by
    have hfin : ∀ N ≥ m + 1, (∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) + d m ≤
        q * (S_inf ^ (1 / q) * A_inf ^ (1 / p)) := fun N hN ↦ by
      have hdm_le : d m ≤ ∑ n ∈ Finset.range N, d n :=
        Finset.single_le_sum (fun n _ ↦ hd_nonneg n) (Finset.mem_range.mpr (by omega))
      have hbd_nonneg : 0 ≤ ((N : ℝ) / (p - 1)) * (cesaroAvg a N) ^ p :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg N) hp1.le)
          (Real.rpow_nonneg (cesaroAvg_nonneg ha N) p)
      have hmono :
          (∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) ^ (1 / q) *
            (∑ k ∈ Finset.range N, (a k) ^ p) ^ (1 / p) ≤
            S_inf ^ (1 / q) * A_inf ^ (1 / p) :=
        mul_le_mul
          (Real.rpow_le_rpow
            (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (cesaroAvg_nonneg ha (n + 1)) p)
            (hcsum.sum_le_tsum (Finset.range N)
              fun n _ ↦ Real.rpow_nonneg (cesaroAvg_nonneg ha (n + 1)) p)
            (by positivity))
          (Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) p)
            (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ Real.rpow_nonneg (ha k) p)
            (by positivity))
          (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) p) (1 / p))
          (Real.rpow_nonneg
            (tsum_nonneg fun n ↦ Real.rpow_nonneg (cesaroAvg_nonneg ha (n + 1)) p) (1 / q))
      have hmul := mul_le_mul_of_nonneg_left hmono hq_pos.le
      have helliott : (∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) +
          (∑ n ∈ Finset.range N, d n) + ((N : ℝ) / (p - 1)) * (cesaroAvg a N) ^ p ≤
          q * ((∑ n ∈ Finset.range N, (cesaroAvg a (n + 1)) ^ p) ^ (1 / q) *
            (∑ k ∈ Finset.range N, (a k) ^ p) ^ (1 / p)) :=
        elliott_sum_holder_le hp ha N
      linarith
    exact le_of_tendsto (hcsum.hasSum.tendsto_sum_nat.add_const (d m))
      (Filter.eventually_atTop.mpr ⟨m + 1, hfin⟩)
  have heq' : S_inf = q ^ p * A_inf := heq
  have hrhs_eq : q * (S_inf ^ (1 / q) * A_inf ^ (1 / p)) = S_inf := by
    rw [heq', Real.mul_rpow (Real.rpow_nonneg hq_pos.le p) hA_pos.le,
      ← Real.rpow_mul hq_pos.le,
      show p * (1 / q) = p - 1 by simp only [q]; field_simp [hp0.ne', hp1.ne'],
      show q * (q ^ (p - 1) * A_inf ^ (1 / q) * A_inf ^ (1 / p)) =
        (q * q ^ (p - 1)) * (A_inf ^ (1 / q) * A_inf ^ (1 / p)) by ring,
      ← Real.rpow_one_add' hq_pos.le (by linarith),
      show 1 + (p - 1) = p by ring, ← Real.rpow_add hA_pos,
      one_div, one_div, (holderConjugate_conj hp).symm.inv_add_inv_eq_one, Real.rpow_one]
  have hc_const : ∀ m : ℕ, cesaroAvg a (m + 1) = cesaroAvg a 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hd0 : d (m + 1) = 0 := le_antisymm (by linarith [hdefect_le (m + 1), hrhs_eq])
        (hd_nonneg (m + 1))
      have hcoef_pos : 0 < p * ((m + 1 : ℕ) : ℝ) / (p - 1) := by positivity
      have hy0 : youngDefect p (cesaroAvg a (m + 2)) (cesaroAvg a (m + 1)) = 0 :=
        (mul_eq_zero.mp hd0).resolve_left hcoef_pos.ne'
      rw [(youngDefect_eq_zero_iff hp
        (cesaroAvg_nonneg ha (m + 2)) (cesaroAvg_nonneg ha (m + 1))).mp hy0, ih]
  have hc1_pow_zero : (cesaroAvg a 1) ^ p = 0 := by
    have hconst_sum : Summable (fun _ : ℕ ↦ (cesaroAvg a 1) ^ p) := by
      simpa only [hc_const] using hcsum
    exact tendsto_nhds_unique tendsto_const_nhds hconst_sum.tendsto_atTop_zero
  have hc1_zero : cesaroAvg a 1 = 0 :=
    ((Real.rpow_eq_zero_iff_of_nonneg (cesaroAvg_nonneg ha 1)).mp hc1_pow_zero).1
  have hck_pos : 0 < cesaroAvg a (k₀ + 1) := div_pos
    (lt_of_lt_of_le hk₀_pos (Finset.single_le_sum (fun k _ ↦ ha k)
      (Finset.mem_range.mpr (Nat.lt_succ_self k₀))))
    (Nat.cast_pos.mpr (Nat.succ_pos k₀))
  linarith [hc_const k₀, hc1_zero, hck_pos]

/-- Equality holds in the infinite-series discrete $L^p$ Cesàro Hardy inequality (`p > 1`,
`0 ≤ a k`, `Summable (fun k ↦ a k ^ p)`) if and only if `a` is identically zero. -/
theorem tsum_div_rpow_eq_hardy_iff {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ p)) :
    ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ)) ^ p =
      (p / (p - 1)) ^ p * ∑' k : ℕ, (a k) ^ p ↔ ∀ k, a k = 0 := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun heq ↦ ?_, fun hzero ↦ by simp [hzero, Real.zero_rpow hp0.ne']⟩
  by_contra hnot
  push Not at hnot
  exact (tsum_div_rpow_lt_hardy hp ha hsum hnot).ne heq

/-! ### Part 2: Basel Identities and the Optimal KPP Discrete $L^2$ Hardy Weight -/

/-- **Basel identity** shifted to `n + 1`: `∑' n : ℕ, 1 / (n + 1) ^ 2 = π ^ 2 / 6`. -/
theorem tsum_one_div_nat_succ_sq :
    (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.summable.tsum_eq_zero_add
  rw [hasSum_zeta_two.tsum_eq, show (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 by norm_num, zero_add] at h
  exact h.symm

/-- **Classical $p = 2$ Hardy weight sum**: `∑' n : ℕ, 1 / (4 * (n + 1) ^ 2) = π ^ 2 / 24`. -/
theorem tsum_one_div_four_mul_nat_succ_sq :
    (∑' n : ℕ, 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) = Real.pi ^ 2 / 24 := by
  have hrew : (fun n : ℕ ↦ 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) =
      fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    funext n; ring
  rw [hrew, tsum_mul_left, tsum_one_div_nat_succ_sq]
  ring

/-- Evaluation of `kppWeight` at `0`. -/
@[simp, grind =]
theorem kppWeight_zero : kppWeight 0 = 0 := by
  norm_num [kppWeight_def]

/-- Formula for `kppWeight n` commuting the two square-root terms for all `n : ℕ`. -/
theorem kppWeight_sub_comm (n : ℕ) :
    kppWeight n = 2 - Real.sqrt (1 + 1 / (n : ℝ)) - Real.sqrt (1 - 1 / (n : ℝ)) := by
  rw [kppWeight_def, sub_right_comm]

/-- Evaluation of `kppWeight` at `1`. -/
@[simp, grind =]
theorem kppWeight_one : kppWeight 1 = 2 - Real.sqrt 2 := by
  rw [kppWeight_sub_comm]
  norm_num

/-- **Strict pointwise domination** of the Keller–Pinchover–Pogorzelski weight over the classical
discrete $L^2$ Hardy weight `1 / (4 * n ^ 2)` for every `n ≥ 1`. -/
theorem one_div_four_mul_sq_lt_kppWeight {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (n : ℝ) ^ 2) < kppWeight n :=
  kppWeight_gt hn

/-- Positivity of `kppWeight n` for `n ≥ 1`. -/
theorem kppWeight_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kppWeight n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_trans (by positivity) (one_div_four_mul_sq_lt_kppWeight hn)

/-- Nonnegativity of `kppWeight n` for all `n : ℕ`. -/
theorem kppWeight_nonneg (n : ℕ) : 0 ≤ kppWeight n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (kppWeight_pos hn).le

private noncomputable def agmonQuot (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else u n / Real.sqrt (n : ℝ)

private noncomputable def agmonBoundary (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) - (n : ℝ)) * (agmonQuot u n) ^ 2

private lemma agmonBoundary_zero (u : ℕ → ℝ) : agmonBoundary u 0 = 0 := by
  simp [agmonBoundary]

private lemma agmonBoundary_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ agmonBoundary u n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hle : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) :=
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn).symm
      _ ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt (by nlinarith)
  exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)

private lemma sqrt_mul_agmonQuot {u : ℕ → ℝ} (hu0 : u 0 = 0) (n : ℕ) :
    Real.sqrt (n : ℝ) * agmonQuot u n = u n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [agmonQuot, hu0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp [agmonQuot, hn.ne', mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']

private lemma agmon_step_kppWeight {u : ℕ → ℝ} (hu0 : u 0 = 0) (m : ℕ) :
    (u (m + 1) - u m) ^ 2 - kppWeight (m + 1) * (u (m + 1)) ^ 2 -
      (agmonBoundary u (m + 1) - agmonBoundary u m) =
      Real.sqrt (((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
        (agmonQuot u (m + 1) - agmonQuot u m) ^ 2 := by
  let r : ℝ := ((m + 1 : ℕ) : ℝ)
  let s : ℝ := (m : ℝ)
  have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hs_nonneg : 0 ≤ s := Nat.cast_nonneg m
  have hrs : s + 1 = r := by simp [r, s]
  have hgrad : (u (m + 1) - u m) ^ 2 =
      r * agmonQuot u (m + 1) ^ 2 -
        2 * Real.sqrt (r * s) * agmonQuot u (m + 1) * agmonQuot u m +
        s * agmonQuot u m ^ 2 := by
    rw [← sqrt_mul_agmonQuot hu0 (m + 1), ← sqrt_mul_agmonQuot hu0 m]
    have h1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
    have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_nonneg
    have h3 : Real.sqrt r * Real.sqrt s = Real.sqrt (r * s) :=
      (Real.sqrt_mul hr_pos.le s).symm
    calc (Real.sqrt r * agmonQuot u (m + 1) - Real.sqrt s * agmonQuot u m) ^ 2
        = Real.sqrt r ^ 2 * agmonQuot u (m + 1) ^ 2 -
            2 * (Real.sqrt r * Real.sqrt s) * agmonQuot u (m + 1) * agmonQuot u m +
            Real.sqrt s ^ 2 * agmonQuot u m ^ 2 := by ring
      _ = r * agmonQuot u (m + 1) ^ 2 -
            2 * Real.sqrt (r * s) * agmonQuot u (m + 1) * agmonQuot u m +
            s * agmonQuot u m ^ 2 := by rw [h1, h2, h3]
  have hu_sq : (u (m + 1)) ^ 2 = r * agmonQuot u (m + 1) ^ 2 := by
    rw [← sqrt_mul_agmonQuot hu0 (m + 1), mul_pow, Real.sq_sqrt hr_pos.le]
  have hsqrt_plus : r * Real.sqrt (1 + 1 / r) = Real.sqrt (r * (r + 1)) :=
    calc r * Real.sqrt (1 + 1 / r)
        = Real.sqrt (r ^ 2) * Real.sqrt (1 + 1 / r) := by rw [Real.sqrt_sq hr_pos.le]
      _ = Real.sqrt (r ^ 2 * (1 + 1 / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (r * (r + 1)) := by congr 1; field_simp [hr_pos.ne']
  have hsqrt_minus : r * Real.sqrt (1 - 1 / r) = Real.sqrt (r * s) :=
    calc r * Real.sqrt (1 - 1 / r)
        = Real.sqrt (r ^ 2) * Real.sqrt (1 - 1 / r) := by rw [Real.sqrt_sq hr_pos.le]
      _ = Real.sqrt (r ^ 2 * (1 - 1 / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (r * s) := by congr 1; rw [← hrs]; field_simp [hr_pos.ne']; ring
  have hkpp_term : kppWeight (m + 1) * (u (m + 1)) ^ 2 =
      (2 * r - Real.sqrt (r * (r + 1)) - Real.sqrt (r * s)) * agmonQuot u (m + 1) ^ 2 := by
    rw [kppWeight_sub_comm, hu_sq]
    change (2 - Real.sqrt (1 + 1 / r) - Real.sqrt (1 - 1 / r)) *
      (r * agmonQuot u (m + 1) ^ 2) = _
    rw [show (2 - Real.sqrt (1 + 1 / r) - Real.sqrt (1 - 1 / r)) *
          (r * agmonQuot u (m + 1) ^ 2) =
        (2 * r - r * Real.sqrt (1 + 1 / r) - r * Real.sqrt (1 - 1 / r)) *
          agmonQuot u (m + 1) ^ 2 by ring,
      hsqrt_plus, hsqrt_minus]
  have hB_curr : agmonBoundary u (m + 1) =
      (Real.sqrt (r * (r + 1)) - r) * agmonQuot u (m + 1) ^ 2 := rfl
  have hB_prev : agmonBoundary u m =
      (Real.sqrt (r * s) - s) * agmonQuot u m ^ 2 := by
    simp only [agmonBoundary, s, hrs, mul_comm s r]
  rw [hgrad, hkpp_term, hB_curr, hB_prev]
  ring

private lemma agmon_sum_kppWeight {u : ℕ → ℝ} (hu0 : u 0 = 0) (N : ℕ) :
    ∑ m ∈ Finset.range N, (u (m + 1) - u m) ^ 2 -
      ∑ n ∈ Finset.Icc 1 N, kppWeight n * (u n) ^ 2 =
      agmonBoundary u N +
        ∑ m ∈ Finset.range N,
          Real.sqrt (((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
            (agmonQuot u (m + 1) - agmonQuot u m) ^ 2 := by
  rw [sum_Icc_one_eq_sum_range_succ]
  have hsum := Finset.sum_congr (s₁ := Finset.range N) rfl fun m _ ↦ agmon_step_kppWeight hu0 m
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub (agmonBoundary u) N, agmonBoundary_zero] at hsum
  linarith

/-- **Finite-horizon Keller–Pinchover–Pogorzelski discrete $L^2$ Hardy inequality** in gradient
form: for any `u : ℕ → ℝ` with `u 0 = 0` and any horizon `N : ℕ`,
`∑ n ∈ Finset.Icc 1 N, kppWeight n * u n ^ 2 ≤ ∑ n < N, (u (n + 1) - u n) ^ 2`. -/
theorem sum_kppWeight_mul_sq_le_grad {u : ℕ → ℝ} (hu0 : u 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, kppWeight n * (u n) ^ 2 ≤
      ∑ n ∈ Finset.range N, (u (n + 1) - u n) ^ 2 := by
  have hB : 0 ≤ agmonBoundary u N := agmonBoundary_nonneg u N
  have hquad : 0 ≤ ∑ m ∈ Finset.range N,
      Real.sqrt (((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
        (agmonQuot u (m + 1) - agmonQuot u m) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  linarith [agmon_sum_kppWeight hu0 N]

/-- **Finite-horizon Keller–Pinchover–Pogorzelski discrete $L^2$ Hardy inequality** for partial sums
of an arbitrary real sequence `a : ℕ → ℝ`. -/
theorem sum_kppWeight_mul_partialSum_sq_le (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, kppWeight n * (∑ k ∈ Finset.range n, a k) ^ 2 ≤
      ∑ k ∈ Finset.range N, (a k) ^ 2 := by
  let u : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, a k
  have hdiff : ∀ n, u (n + 1) - u n = a n := fun n ↦ by
    simp only [u, Finset.sum_range_succ]; ring
  simpa only [u, hdiff] using sum_kppWeight_mul_sq_le_grad (u := u) (by simp [u]) N

private lemma sum_range_kppWeight_succ_le_one (N : ℕ) :
    ∑ n ∈ Finset.range N, kppWeight (n + 1) ≤ 1 := by
  cases N with
  | zero => simp
  | succ M =>
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    have hpart : ∀ n ≥ 1, ∑ k ∈ Finset.range n, a k = 1 := fun n hn ↦ by
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [a, hk])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega : 0 < n)) h0)]
      simp [a]
    have hlhs : ∑ n ∈ Finset.range (M + 1), kppWeight (n + 1) =
        ∑ n ∈ Finset.Icc 1 (M + 1), kppWeight n * (∑ k ∈ Finset.range n, a k) ^ 2 := by
      rw [← sum_Icc_one_eq_sum_range_succ]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [hpart n hn.1, one_pow, mul_one]
    have hrhs : ∑ k ∈ Finset.range (M + 1), (a k) ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [a, hk])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h0)]
      simp [a]
    linarith [sum_kppWeight_mul_partialSum_sq_le a (M + 1)]

/-- Summability of the shifted Keller–Pinchover–Pogorzelski weight `n ↦ kppWeight (n + 1)`. -/
theorem summable_kppWeight_succ : Summable (fun n : ℕ ↦ kppWeight (n + 1)) :=
  summable_of_sum_range_le (fun n ↦ kppWeight_nonneg (n + 1)) sum_range_kppWeight_succ_le_one

/-- Summability of `kppWeight` on `ℕ`. -/
theorem summable_kppWeight : Summable kppWeight :=
  (summable_nat_add_iff 1).mp summable_kppWeight_succ

/-- The total mass of the Keller–Pinchover–Pogorzelski weight satisfies
`∑' n : ℕ, kppWeight (n + 1) ≤ 1`. -/
theorem tsum_kppWeight_succ_le_one : (∑' n : ℕ, kppWeight (n + 1)) ≤ 1 :=
  summable_kppWeight_succ.tsum_le_of_sum_range_le sum_range_kppWeight_succ_le_one

private lemma sum_range_kppWeight_mul_partialSum_sq_le_tsum {a : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ 2)) (N : ℕ) :
    ∑ n ∈ Finset.range N, kppWeight (n + 1) * (∑ k ∈ Finset.range (n + 1), a k) ^ 2 ≤
      ∑' k : ℕ, (a k) ^ 2 := by
  rw [← sum_Icc_one_eq_sum_range_succ
    (fun n ↦ kppWeight n * (∑ k ∈ Finset.range n, a k) ^ 2) N]
  exact (sum_kppWeight_mul_partialSum_sq_le a N).trans
    (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg (a k))

/-- For any square-summable real sequence `a : ℕ → ℝ`, the weighted partial-sum series
`n ↦ kppWeight (n + 1) * (∑ k < n + 1, a k) ^ 2` is summable. -/
theorem summable_kppWeight_mul_partialSum_sq {a : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ 2)) :
    Summable (fun n : ℕ ↦ kppWeight (n + 1) * (∑ k ∈ Finset.range (n + 1), a k) ^ 2) :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (kppWeight_nonneg (n + 1)) (sq_nonneg _))
    (sum_range_kppWeight_mul_partialSum_sq_le_tsum hsum)

/-- **Infinite-series Keller–Pinchover–Pogorzelski discrete $L^2$ Hardy inequality** for
square-summable sequences `a : ℕ → ℝ`. -/
theorem tsum_kppWeight_mul_partialSum_sq_le {a : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ 2)) :
    ∑' n : ℕ, kppWeight (n + 1) * (∑ k ∈ Finset.range (n + 1), a k) ^ 2 ≤
      ∑' k : ℕ, (a k) ^ 2 :=
  (summable_kppWeight_mul_partialSum_sq hsum).tsum_le_of_sum_range_le
    (sum_range_kppWeight_mul_partialSum_sq_le_tsum hsum)

/-- **Strictness of the infinite-series Keller–Pinchover–Pogorzelski discrete $L^2$ Hardy
inequality**: for every nonzero square-summable sequence `a : ℕ → ℝ`,
`∑' n, kppWeight (n + 1) * (∑ k < n + 1, a k) ^ 2 < ∑' k, a k ^ 2`. -/
theorem tsum_kppWeight_mul_partialSum_sq_lt {a : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ 2)) (ha_ne : ∃ k, a k ≠ 0) :
    ∑' n : ℕ, kppWeight (n + 1) * (∑ k ∈ Finset.range (n + 1), a k) ^ 2 <
      ∑' k : ℕ, (a k) ^ 2 := by
  refine lt_of_le_of_ne (tsum_kppWeight_mul_partialSum_sq_le hsum) fun heq ↦ ?_
  let u : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, a k
  have hu0 : u 0 = 0 := by simp [u]
  have hu_diff : ∀ m, u (m + 1) - u m = a m := fun m ↦ by
    simp only [u, Finset.sum_range_succ]; ring
  have hwsum : Summable (fun n : ℕ ↦ kppWeight (n + 1) * (u (n + 1)) ^ 2) :=
    summable_kppWeight_mul_partialSum_sq hsum
  have hdefect_le : ∀ m : ℕ,
      (∑' n : ℕ, kppWeight (n + 1) * (u (n + 1)) ^ 2) +
        Real.sqrt (((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
          (agmonQuot u (m + 1) - agmonQuot u m) ^ 2 ≤
        ∑' k : ℕ, (a k) ^ 2 := fun m ↦ by
    have hfin : ∀ N ≥ m + 1,
        (∑ n ∈ Finset.range N, kppWeight (n + 1) * (u (n + 1)) ^ 2) +
          Real.sqrt (((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
            (agmonQuot u (m + 1) - agmonQuot u m) ^ 2 ≤
          ∑' k : ℕ, (a k) ^ 2 := fun N hN ↦ by
      have hag := agmon_sum_kppWeight hu0 N
      rw [sum_Icc_one_eq_sum_range_succ] at hag
      simp only [hu_diff] at hag
      have hB : 0 ≤ agmonBoundary u N := agmonBoundary_nonneg u N
      have hsingle :
          Real.sqrt (((m + 1 : ℕ) : ℝ) * (m : ℝ)) *
            (agmonQuot u (m + 1) - agmonQuot u m) ^ 2 ≤
            ∑ j ∈ Finset.range N,
              Real.sqrt (((j + 1 : ℕ) : ℝ) * (j : ℝ)) *
                (agmonQuot u (j + 1) - agmonQuot u j) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ Real.sqrt (((j + 1 : ℕ) : ℝ) * (j : ℝ)) *
            (agmonQuot u (j + 1) - agmonQuot u j) ^ 2)
          (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
          (Finset.mem_range.mpr (by omega))
      have hle_A : ∑ j ∈ Finset.range N, (a j) ^ 2 ≤ ∑' k : ℕ, (a k) ^ 2 :=
        hsum.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg (a k)
      linarith
    exact le_of_tendsto (hwsum.hasSum.tendsto_sum_nat.add_const _)
      (Filter.eventually_atTop.mpr ⟨m + 1, hfin⟩)
  have hv_const : ∀ m : ℕ, agmonQuot u (m + 1) = a 0 := by
    intro m
    induction m with
    | zero => simp [agmonQuot, u]
    | succ m ih =>
      have hnonpos :
          Real.sqrt (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
            (agmonQuot u (m + 2) - agmonQuot u (m + 1)) ^ 2 ≤ 0 := by
        linarith [hdefect_le (m + 1), heq]
      have hsqrt_pos : 0 < Real.sqrt (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      have hsq_zero : (agmonQuot u (m + 2) - agmonQuot u (m + 1)) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hnonpos hsqrt_pos) (sq_nonneg _)
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero), ih]
  have hu_eq : ∀ n : ℕ, u n = a 0 * Real.sqrt (n : ℝ) := by
    intro n
    cases n with
    | zero => simp [hu0]
    | succ m =>
      rw [← sqrt_mul_agmonQuot hu0 (m + 1), hv_const m]
      ring
  have ha_eq : ∀ m : ℕ, a m = a 0 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := fun m ↦ by
    rw [← hu_diff m, hu_eq (m + 1), hu_eq m]; ring
  have ha0 : a 0 = 0 := by
    by_contra ha0_ne
    have hcomp : ∀ m : ℕ, ((a 0) ^ 2 / 4) * (1 / ((m + 1 : ℕ) : ℝ)) ≤ (a m) ^ 2 := fun m ↦ by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hconj : a m * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = a 0 := by
        rw [ha_eq m]
        have hdiff_sq :
            (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
          calc (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))
              = Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 := by ring
            _ = ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by
                rw [Real.sq_sqrt hm1_pos.le, Real.sq_sqrt (Nat.cast_nonneg m)]
            _ = 1 := by push_cast; ring
        rw [mul_assoc, hdiff_sq, mul_one]
      have hsum_sqrt_le :
          Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        linarith
      have hsq_le :
          (a 0) ^ 2 ≤ (a m) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ)) := by
        have hsum_sq :
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ^ 2 ≤
              4 * ((m + 1 : ℕ) : ℝ) := by
          calc (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ^ 2
              ≤ (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hsum_sqrt_le 2
            _ = 4 * Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
            _ = 4 * ((m + 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hm1_pos.le]
        calc (a 0) ^ 2
            = (a m * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) ^ 2 := by rw [hconj]
          _ = (a m) ^ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ^ 2 := by ring
          _ ≤ (a m) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      rw [show ((a 0) ^ 2 / 4) * (1 / ((m + 1 : ℕ) : ℝ)) =
          (a 0) ^ 2 / (4 * ((m + 1 : ℕ) : ℝ)) by ring]
      exact (div_le_iff₀ (by positivity)).mpr hsq_le
    have hharm_mul : Summable (fun m : ℕ ↦ ((a 0) ^ 2 / 4) * (1 / ((m + 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun m ↦ by positivity) hcomp hsum
    have hc_pos : (0 : ℝ) < (a 0) ^ 2 / 4 := div_pos (sq_pos_of_ne_zero ha0_ne) (by norm_num)
    have hharm_succ : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) := by
      have hm := hharm_mul.mul_left ((a 0) ^ 2 / 4)⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] using hm
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ)) 1).mp hharm_succ)
  obtain ⟨k, hk⟩ := ha_ne
  exact hk (by rw [ha_eq k, ha0, zero_mul])

/-- Equality holds in the infinite-series Keller–Pinchover–Pogorzelski discrete $L^2$ Hardy
inequality (`Summable (fun k ↦ a k ^ 2)`) if and only if `a` is identically zero. -/
theorem tsum_kppWeight_mul_partialSum_sq_eq_iff {a : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ 2)) :
    ∑' n : ℕ, kppWeight (n + 1) * (∑ k ∈ Finset.range (n + 1), a k) ^ 2 =
      ∑' k : ℕ, (a k) ^ 2 ↔ ∀ k, a k = 0 := by
  refine ⟨fun heq ↦ ?_, fun hzero ↦ by simp [hzero]⟩
  by_contra hnot
  push Not at hnot
  exact (tsum_kppWeight_mul_partialSum_sq_lt hsum hnot).ne heq

/-- Positivity of `kppWeight 1 + 4 * ∑' n : ℕ, kppWeight (n + 2)`. -/
theorem kppWeight_one_add_four_tsum_pos :
    0 < kppWeight 1 + 4 * ∑' n : ℕ, kppWeight (n + 2) := by
  have hw1 : 0 < kppWeight 1 := kppWeight_pos le_rfl
  have htsum : 0 ≤ ∑' n : ℕ, kppWeight (n + 2) :=
    tsum_nonneg fun n ↦ kppWeight_nonneg (n + 2)
  linarith

/-- Concrete nontrivial witness on `φ = Finsupp.single 1 1`: `φ 0 = 0`, the KPP weighted sum on
`Finset.Icc 1 2` equals `2 - √2`, strictly dominating the classical $p = 2$ weight `1 / 4` while
staying strictly below the discrete gradient energy `2` (`1 / 4 < 2 - √2 < 2`). -/
theorem kpp_hardy_witness_single_one :
    (Finsupp.single (1 : ℕ) (1 : ℝ)) 0 = 0 ∧
      ∑ n ∈ Finset.Icc 1 2, kppWeight n * ((Finsupp.single (1 : ℕ) (1 : ℝ)) n) ^ 2 =
        2 - Real.sqrt 2 ∧
      (1 / 4 : ℝ) < 2 - Real.sqrt 2 ∧
      2 - Real.sqrt 2 <
        ∑ n ∈ Finset.range 2,
          ((Finsupp.single (1 : ℕ) (1 : ℝ)) (n + 1) -
            (Finsupp.single (1 : ℕ) (1 : ℝ)) n) ^ 2 := by
  have h0 : (Finsupp.single (1 : ℕ) (1 : ℝ)) 0 = 0 := by simp
  have h2 : (Finsupp.single (1 : ℕ) (1 : ℝ)) 2 = 0 :=
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 1)
  have hgt : (1 / 4 : ℝ) < 2 - Real.sqrt 2 := by
    simpa [kppWeight_one] using one_div_four_mul_sq_lt_kppWeight (n := 1) le_rfl
  refine ⟨h0, ?_, hgt, ?_⟩
  · rw [sum_Icc_one_eq_sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h2]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, h0, h2, Finsupp.single_eq_same]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    linarith

end PaperLib.SequenceSpace
