/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Landau's Discrete $L^p$ Hardy Inequality and Sharp Constant

This module establishes Hardy's discrete $L^p$ inequality for Cesàro averages of nonnegative
sequences (via Elliott's elementary telescoping, Young, and Hölder proof), Landau's discrete
$L^p$ Hardy inequality for finitely supported functions on $\mathbb{N}$ vanishing at $0$, and
sharpness of the optimal constant $C_p = ((p - 1) / p)^p$ for every $p > 1$.

## Main declarations

* `SequenceSpace.sum_div_rpow_le_hardy`, `SequenceSpace.summable_div_rpow_of_summable_rpow`,
  `SequenceSpace.tsum_div_rpow_le_hardy`: finite-horizon and infinite-series discrete $L^p$ Hardy
  inequalities for partial Cesàro averages of nonnegative sequences (`1 < p`).
* `SequenceSpace.summable_abs_sub_succ_rpow_of_finsupp`,
  `SequenceSpace.summable_abs_succ_div_rpow_of_finsupp`: summability of discrete gradient and
  weighted $L^p$ norms on `ℕ →₀ ℝ` (`0 < p`).
* `SequenceSpace.discrete_hardy_inequality_finset`,
  `SequenceSpace.discrete_hardy_inequality_finsupp`: Landau's discrete $L^p$ Hardy inequality on
  `Finset.Icc 1 N` and on `ℕ →₀ ℝ` with `φ 0 = 0` (`1 < p`).
* `SequenceSpace.discrete_hardy_constant_sharp`: sharpness of $((p - 1) / p)^p$ (`1 < p`).
* `SequenceSpace.discrete_hardy_witness_single_one`: nontrivial witness at $p = 2$ on
  `Finsupp.single 1 1` evaluating the weighted term to $1 / 4$ and the gradient energy to $2$.
-/

public section

open Filter Finset
open scoped BigOperators

namespace SequenceSpace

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

private lemma elliott_step {p : ℝ} (hp : 1 < p) {c_prev c_curr a : ℝ}
    (hprev : 0 ≤ c_prev) (hcurr : 0 ≤ c_curr) (n : ℕ)
    (hrel : a = ((n + 1 : ℕ) : ℝ) * c_curr - (n : ℝ) * c_prev) :
    c_curr ^ p - (p / (p - 1)) * c_curr ^ (p - 1) * a ≤
      ((n : ℝ) / (p - 1)) * c_prev ^ p - (((n + 1 : ℕ) : ℝ) / (p - 1)) * c_curr ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hyoung : c_curr ^ (p - 1) * c_prev ≤ ((p - 1) / p) * c_curr ^ p + (1 / p) * c_prev ^ p := by
    have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hcurr (p - 1)) hprev
      (holderConjugate_conj hp).symm
    rw [rpow_sub_one_rpow_conj hcurr hp] at h
    exact h.trans_eq (by field_simp [hp0.ne', hp1.ne'])
  have hmul : (p * (n : ℝ) / (p - 1)) * (c_curr ^ (p - 1) * c_prev) ≤
      (n : ℝ) * c_curr ^ p + ((n : ℝ) / (p - 1)) * c_prev ^ p :=
    (mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ p * (n : ℝ) / (p - 1))).trans_eq
      (by field_simp [hp0.ne', hp1.ne'])
  have hpow : c_curr ^ (p - 1) * c_curr = c_curr ^ p := by
    rcases hcurr.eq_or_lt with rfl | hpos
    · simp [hp0.ne', hp1.ne']
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  have hlhs : c_curr ^ p - (p / (p - 1)) * c_curr ^ (p - 1) * a =
      (1 - p * ((n + 1 : ℕ) : ℝ) / (p - 1)) * c_curr ^ p +
        (p * (n : ℝ) / (p - 1)) * (c_curr ^ (p - 1) * c_prev) := by
    rw [hrel, show (p / (p - 1)) * c_curr ^ (p - 1) *
        (((n + 1 : ℕ) : ℝ) * c_curr - (n : ℝ) * c_prev) =
        (p * ((n + 1 : ℕ) : ℝ) / (p - 1)) * (c_curr ^ (p - 1) * c_curr) -
          (p * (n : ℝ) / (p - 1)) * (c_curr ^ (p - 1) * c_prev) by ring, hpow]; ring
  have hcomb : (1 - p * ((n + 1 : ℕ) : ℝ) / (p - 1)) * c_curr ^ p + (n : ℝ) * c_curr ^ p =
      -(((n + 1 : ℕ) : ℝ) / (p - 1)) * c_curr ^ p := by push_cast; field_simp [hp1.ne']; ring
  linarith

/-- **Discrete $L^p$ Hardy inequality** on a finite horizon `N` for partial Cesàro averages of a
nonnegative sequence `a : ℕ → ℝ` and exponent `p > 1`. -/
theorem sum_div_rpow_le_hardy {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.range n, a k) / (n : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ k ∈ Finset.range N, (a k) ^ p := by
  rw [sum_Icc_one_eq_sum_range_succ]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_conj hp
  let c : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.range n, a k) / (n : ℝ)
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦
    div_nonneg (Finset.sum_nonneg fun k _ ↦ ha k) (Nat.cast_nonneg n)
  have hc_mul : ∀ n : ℕ, (n : ℝ) * c n = ∑ k ∈ Finset.range n, a k := fun n ↦ by
    cases n with
    | zero => simp [c]
    | succ m => exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hrel : ∀ n : ℕ, a n = ((n + 1 : ℕ) : ℝ) * c (n + 1) - (n : ℝ) * c n := fun n ↦ by
    rw [hc_mul (n + 1), hc_mul n, Finset.sum_range_succ]; ring
  let S : ℝ := ∑ n ∈ Finset.range N, (c (n + 1)) ^ p
  let A : ℝ := ∑ k ∈ Finset.range N, (a k) ^ p
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hc_nonneg (n + 1)) p
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (ha k) p
  have hteles : S ≤ q * ∑ n ∈ Finset.range N, (c (n + 1)) ^ (p - 1) * a n := by
    have hsum_le := Finset.sum_le_sum (s := Finset.range N) fun n _ ↦
      elliott_step hp (hc_nonneg n) (hc_nonneg (n + 1)) n (hrel n)
    rw [Finset.sum_sub_distrib, show ∑ n ∈ Finset.range N, q * c (n + 1) ^ (p - 1) * a n =
          q * ∑ n ∈ Finset.range N, c (n + 1) ^ (p - 1) * a n by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum_le
    have hteles_eq :
        ∑ n ∈ Finset.range N,
          (((n : ℝ) / (p - 1)) * (c n) ^ p - (((n + 1 : ℕ) : ℝ) / (p - 1)) * (c (n + 1)) ^ p) =
          -((N : ℝ) / (p - 1)) * (c N) ^ p := by
      simpa using Finset.sum_range_sub' (fun n ↦ ((n : ℝ) / (p - 1)) * (c n) ^ p) N
    have hnonneg : 0 ≤ ((N : ℝ) / (p - 1)) * (c N) ^ p :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg N) hp1.le) (Real.rpow_nonneg (hc_nonneg N) p)
    linarith
  have hholder :
      ∑ n ∈ Finset.range N, (c (n + 1)) ^ (p - 1) * a n ≤ S ^ (1 / q) * A ^ (1 / p) := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range N)
      (f := fun n ↦ (c (n + 1)) ^ (p - 1)) (g := a) hpq.symm
      (fun n _ ↦ Real.rpow_nonneg (hc_nonneg (n + 1)) (p - 1)) (fun n _ ↦ ha n)
    have hS_eq : ∑ n ∈ Finset.range N, ((c (n + 1)) ^ (p - 1)) ^ q = S :=
      Finset.sum_congr rfl fun n _ ↦ rpow_sub_one_rpow_conj (hc_nonneg (n + 1)) hp
    simpa only [hS_eq] using h
  have hS_le : S ≤ q * (S ^ (1 / q) * A ^ (1 / p)) :=
    hteles.trans (mul_le_mul_of_nonneg_left hholder (div_nonneg hp0.le hp1.le))
  change S ≤ q ^ p * A
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · rw [← hS0]; exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p) hA_nonneg
  · have hS_split : S = S ^ (1 / p) * S ^ (1 / q) := by
      rw [← Real.rpow_add hSpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hSp_le : S ^ (1 / p) ≤ q * A ^ (1 / p) :=
      le_of_mul_le_mul_right (by linarith [hS_le, hS_split]) (Real.rpow_pos_of_pos hSpos (1 / q))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSpos.le (1 / p)) hSp_le hp0.le
    rw [← Real.rpow_mul hSpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hp0.le hp1.le) (Real.rpow_nonneg hA_nonneg (1 / p)),
      ← Real.rpow_mul hA_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow

private lemma sum_range_succ_div_rpow_le_tsum {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable (fun k : ℕ ↦ (a k) ^ p)) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑' k : ℕ, (a k) ^ p := by
  rw [← sum_Icc_one_eq_sum_range_succ (fun n ↦ ((∑ k ∈ Finset.range n, a k) / (n : ℝ)) ^ p) N]
  exact (sum_div_rpow_le_hardy hp ha N).trans
    (mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum (Finset.range N) (fun k _ ↦ Real.rpow_nonneg (ha k) p))
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) p))

/-- If `a : ℕ → ℝ` is nonnegative and `∑' k, a k ^ p` converges for `p > 1`, then the `p`-th
powers of its partial Cesàro averages are summable. -/
theorem summable_div_rpow_of_summable_rpow {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ p)) :
    Summable (fun n : ℕ ↦ ((∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ)) ^ p) :=
  summable_of_sum_range_le
    (fun _ ↦ Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ ha k) (Nat.cast_nonneg _)) p)
    (sum_range_succ_div_rpow_le_tsum hp ha hsum)

/-- **Infinite-series discrete $L^p$ Hardy inequality** for nonnegative sequences `a : ℕ → ℝ` with
`Summable (fun k ↦ a k ^ p)` and `p > 1`. -/
theorem tsum_div_rpow_le_hardy {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable (fun k : ℕ ↦ (a k) ^ p)) :
    ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑' k : ℕ, (a k) ^ p :=
  (summable_div_rpow_of_summable_rpow hp ha hsum).tsum_le_of_sum_range_le
    (sum_range_succ_div_rpow_le_tsum hp ha hsum)

private lemma finsupp_eq_zero_of_sup_lt (φ : ℕ →₀ ℝ) {n : ℕ} (hn : φ.support.sup id < n) :
    φ n = 0 := by
  by_contra hne
  have hle : n ≤ φ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

private lemma abs_sub_succ_rpow_eq_zero {p : ℝ} (hp : 0 < p) (φ : ℕ →₀ ℝ) {n : ℕ}
    (hn : n ∉ Finset.range (φ.support.sup id + 1)) : |φ n - φ (n + 1)| ^ p = 0 := by
  rw [Finset.mem_range, not_lt] at hn
  simp [finsupp_eq_zero_of_sup_lt φ (by omega : _ < n),
    finsupp_eq_zero_of_sup_lt φ (by omega : _ < n + 1), hp.ne']

private lemma abs_succ_div_rpow_eq_zero {p : ℝ} (hp : 0 < p) (φ : ℕ →₀ ℝ) {n : ℕ}
    (hn : n ∉ Finset.range (φ.support.sup id + 1)) :
    |φ (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p = 0 := by
  rw [Finset.mem_range, not_lt] at hn
  simp [finsupp_eq_zero_of_sup_lt φ (by omega : _ < n + 1), hp.ne']

/-- For any `p > 0` and finitely supported `φ : ℕ →₀ ℝ`, the discrete $p$-energy
`n ↦ |φ n - φ (n + 1)| ^ p` is summable. -/
theorem summable_abs_sub_succ_rpow_of_finsupp {p : ℝ} (hp : 0 < p) (φ : ℕ →₀ ℝ) :
    Summable (fun n : ℕ ↦ |φ n - φ (n + 1)| ^ p) :=
  summable_of_ne_finset_zero fun _ ↦ abs_sub_succ_rpow_eq_zero hp φ

/-- For any `p > 0` and finitely supported `φ : ℕ →₀ ℝ`, the weighted discrete $L^p$ series
`n ↦ |φ (n + 1)| ^ p / (n + 1) ^ p` is summable. -/
theorem summable_abs_succ_div_rpow_of_finsupp {p : ℝ} (hp : 0 < p) (φ : ℕ →₀ ℝ) :
    Summable (fun n : ℕ ↦ |φ (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p) :=
  summable_of_ne_finset_zero fun _ ↦ abs_succ_div_rpow_eq_zero hp φ

/-- **Finite-horizon Landau discrete $L^p$ Hardy inequality**: for `p > 1` and any sequence
`φ : ℕ → ℝ` with `φ 0 = 0`,
`((p - 1) / p) ^ p * ∑ n ∈ Finset.Icc 1 N, |φ n| ^ p / n ^ p ≤ ∑ n < N, |φ n - φ (n + 1)| ^ p`.
-/
theorem discrete_hardy_inequality_finset {p : ℝ} (hp : 1 < p) {φ : ℕ → ℝ} (hφ0 : φ 0 = 0)
    (N : ℕ) :
    ((p - 1) / p) ^ p * ∑ n ∈ Finset.Icc 1 N, |φ n| ^ p / (n : ℝ) ^ p ≤
      ∑ n ∈ Finset.range N, |φ n - φ (n + 1)| ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let a : ℕ → ℝ := fun k ↦ |φ k - φ (k + 1)|
  have habs_le : ∀ n, |φ n| ≤ ∑ k ∈ Finset.range n, a k := fun n ↦ by
    rw [show φ n = ∑ k ∈ Finset.range n, (φ (k + 1) - φ k) by
      rw [Finset.sum_range_sub φ n, hφ0, sub_zero]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ abs_sub_comm (φ (k + 1)) (φ k))
  have hsum_le :
      ∑ n ∈ Finset.Icc 1 N, |φ n| ^ p / (n : ℝ) ^ p ≤
        ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.range n, a k) / (n : ℝ)) ^ p :=
    Finset.sum_le_sum fun n _ ↦ by
      rw [← Real.div_rpow (abs_nonneg (φ n)) (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n))
        (div_le_div_of_nonneg_right (habs_le n) (Nat.cast_nonneg n)) hp0.le
  have hcancel : ((p - 1) / p) ^ p * (p / (p - 1)) ^ p = 1 := by
    rw [← Real.mul_rpow (div_nonneg hp1.le hp0.le) (div_nonneg hp0.le hp1.le),
      show ((p - 1) / p) * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.one_rpow]
  have hmul := mul_le_mul_of_nonneg_left
    (hsum_le.trans (sum_div_rpow_le_hardy hp (fun _ ↦ abs_nonneg _) N))
    (Real.rpow_nonneg (div_nonneg hp1.le hp0.le) p)
  exact hmul.trans_eq (by rw [← mul_assoc, hcancel, one_mul])

/-- **Landau's discrete $L^p$ Hardy inequality** for finitely supported functions `φ : ℕ →₀ ℝ`
vanishing at `0` and exponent `p > 1`:
`((p - 1) / p) ^ p * ∑' n, |φ (n + 1)| ^ p / (n + 1) ^ p ≤ ∑' n, |φ n - φ (n + 1)| ^ p`. -/
theorem discrete_hardy_inequality_finsupp {p : ℝ} (hp : 1 < p) {φ : ℕ →₀ ℝ} (hφ0 : φ 0 = 0) :
    ((p - 1) / p) ^ p * ∑' n : ℕ, |φ (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p ≤
      ∑' n : ℕ, |φ n - φ (n + 1)| ^ p := by
  have hp0 : 0 < p := by linarith
  rw [tsum_eq_sum fun _ ↦ abs_succ_div_rpow_eq_zero hp0 φ,
      ← sum_Icc_one_eq_sum_range_succ (fun n ↦ |φ n| ^ p / (n : ℝ) ^ p),
      tsum_eq_sum fun _ ↦ abs_sub_succ_rpow_eq_zero hp0 φ]
  exact discrete_hardy_inequality_finset hp hφ0 (φ.support.sup id + 1)

private lemma add_one_rpow_sub_rpow_le {x α : ℝ} (hx : 0 < x) (hα0 : 0 < α) (hα1 : α < 1) :
    (x + 1) ^ α - x ^ α ≤ α * x ^ (α - 1) := by
  have h1 : (1 + 1 / x) ^ α ≤ 1 + α / x := by
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := α) (w₂ := 1 - α)
      (p₁ := 1 + 1 / x) (p₂ := 1) hα0.le (by linarith) (by positivity) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at h; exact h.trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le α)
  have hlhs : x ^ α * (1 + 1 / x) ^ α = (x + 1) ^ α := by
    rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp [hx.ne']
  have hrhs : x ^ α * (1 + α / x) = x ^ α + α * x ^ (α - 1) := by
    rw [show x ^ α * (1 + α / x) = x ^ α + α * (x ^ α / x) by ring, Real.rpow_sub hx,
      Real.rpow_one]
  linarith

private noncomputable def hardyTestFun (p : ℝ) (N : ℕ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range (2 * N))
    (fun n ↦
      if n = 0 then 0
      else if n ≤ N then (n : ℝ) ^ ((p - 1) / p)
      else if n < 2 * N then (N : ℝ) ^ ((p - 1) / p) * (2 - (n : ℝ) / (N : ℝ))
      else 0)
    (fun n hn ↦ by
      rw [Finset.mem_range]; by_contra hge
      have h0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      exact hn (by simp [h0, show ¬ n ≤ N by omega, hge]))

private lemma hardyTestFun_apply (p : ℝ) (N n : ℕ) :
    hardyTestFun p N n =
      if n = 0 then 0
      else if n ≤ N then (n : ℝ) ^ ((p - 1) / p)
      else if n < 2 * N then (N : ℝ) ^ ((p - 1) / p) * (2 - (n : ℝ) / (N : ℝ))
      else 0 := rfl

private lemma hardyTestFun_ramp {p : ℝ} {N n : ℕ} (hN : 1 ≤ N) (hlo : N ≤ n) (hhi : n ≤ 2 * N) :
    hardyTestFun p N n = (N : ℝ) ^ ((p - 1) / p) * (2 - (n : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hardyTestFun_apply]
  by_cases hle : n ≤ N
  · obtain rfl : n = N := by omega
    simp only [show n ≠ 0 by omega, le_rfl, ↓reduceIte, div_self hNpos.ne']; ring
  · by_cases hlt : n < 2 * N
    · simp only [show n ≠ 0 by omega, hle, hlt, ↓reduceIte]
    · obtain rfl : n = 2 * N := by omega
      simp only [show 2 * N ≠ 0 by omega, hle, hlt, ↓reduceIte]
      have h2 : ((2 * N : ℕ) : ℝ) / (N : ℝ) = 2 := by
        push_cast; exact mul_div_cancel_right₀ 2 hNpos.ne'
      rw [h2]; ring

private lemma hardyTestFun_grad_tsum_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, |hardyTestFun p N n - hardyTestFun p N (n + 1)| ^ p ≤
      2 + ((p - 1) / p) ^ p * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
  have hp0 : 0 < p := by linarith
  let α : ℝ := (p - 1) / p
  have hα0 : 0 < α := div_pos (by linarith) hp0
  have hα1 : α < 1 := (div_lt_one hp0).mpr (by linarith)
  have hα_sub : α - 1 = -(1 / p) := by simp only [α]; field_simp [hp0.ne']; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : ℕ →₀ ℝ := hardyTestFun p N
  have hgrad_tsum :
      ∑' n : ℕ, |φ n - φ (n + 1)| ^ p = ∑ n ∈ Finset.range (2 * N), |φ n - φ (n + 1)| ^ p :=
    tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [φ, hardyTestFun_apply, show n ≠ 0 by omega, show ¬ n ≤ N by omega,
        show ¬ n < 2 * N by omega, show ¬ n + 1 ≤ N by omega,
        show ¬ n + 1 < 2 * N by omega, hp0.ne']
  have hgrow :
      ∑ n ∈ Finset.Ico 1 N, |φ n - φ (n + 1)| ^ p ≤
        α ^ p * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
    have hle1 : ∑ n ∈ Finset.Ico 1 N, |φ n - φ (n + 1)| ^ p ≤
        α ^ p * ∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmono : (n : ℝ) ^ α ≤ ((n : ℝ) + 1) ^ α :=
        Real.rpow_le_rpow hn_pos.le (by linarith) hα0.le
      rw [show φ n = (n : ℝ) ^ α by simp [φ, hardyTestFun_apply, α, show n ≠ 0 by omega,
            show n ≤ N by omega],
          show φ (n + 1) = ((n : ℝ) + 1) ^ α by simp [φ, hardyTestFun_apply, α,
            show n + 1 ≤ N by omega],
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
      refine (Real.rpow_le_rpow (sub_nonneg.mpr hmono)
        (add_one_rpow_sub_rpow_le hn_pos hα0 hα1) hp0.le).trans_eq ?_
      rw [Real.mul_rpow hα0.le (Real.rpow_nonneg hn_pos.le (α - 1)), ← Real.rpow_mul hn_pos.le,
        hα_sub, show -(1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one, one_div]
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hα0.le p))
    rw [show Finset.Ico 1 N = Finset.Icc 1 (N - 1) by
          ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega, sum_Icc_one_eq_sum_range_succ]
    exact (Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N 1))
        (fun _ _ _ ↦ by positivity))
  have hramp : ∑ n ∈ Finset.Ico N (2 * N), |φ n - φ (n + 1)| ^ p = 1 := by
    have hterm : ∀ n ∈ Finset.Ico N (2 * N), |φ n - φ (n + 1)| ^ p = 1 / (N : ℝ) := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      have hdiff : φ n - φ (n + 1) = (N : ℝ) ^ (α - 1) := by
        change hardyTestFun p N n - hardyTestFun p N (n + 1) = (N : ℝ) ^ (α - 1)
        rw [hardyTestFun_ramp hN hn.1 (by omega), hardyTestFun_ramp hN (by omega) (by omega),
          ← mul_sub, show (2 - (n : ℝ) / (N : ℝ)) - (2 - ((n + 1 : ℕ) : ℝ) / (N : ℝ)) =
            1 / (N : ℝ) by push_cast; field_simp [hN_pos.ne']; ring,
          mul_one_div, Real.rpow_sub hN_pos, Real.rpow_one]
      rw [hdiff, abs_of_pos (Real.rpow_pos_of_pos hN_pos (α - 1)), ← Real.rpow_mul hN_pos.le,
        hα_sub, show -(1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one, one_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega,
      nsmul_eq_mul, mul_one_div, div_self hN_pos.ne']
  have hsplit : ∑ n ∈ Finset.range (2 * N), |φ n - φ (n + 1)| ^ p =
      |φ 0 - φ 1| ^ p + ∑ n ∈ Finset.Ico 1 N, |φ n - φ (n + 1)| ^ p +
        ∑ n ∈ Finset.Ico N (2 * N), |φ n - φ (n + 1)| ^ p := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (f := fun n ↦ |φ n - φ (n + 1)| ^ p) (Nat.zero_le N) (by omega),
      ← Finset.sum_Ico_consecutive (f := fun n ↦ |φ n - φ (n + 1)| ^ p) (Nat.zero_le 1) hN]
    simp
  linarith [hgrad_tsum, hsplit, show |φ 0 - φ 1| ^ p = 1 by simp [φ, hardyTestFun_apply, hN],
    hgrow, hramp]

private lemma hardyTestFun_weight_tsum_ge {p : ℝ} (hp : 1 < p) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
      ∑' n : ℕ, |hardyTestFun p N (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p := by
  have hp0 : 0 < p := by linarith
  rw [show ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, |hardyTestFun p N (k + 1)| ^ p / ((k + 1 : ℕ) : ℝ) ^ p from
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        rw [show hardyTestFun p N (k + 1) = ((k + 1 : ℕ) : ℝ) ^ ((p - 1) / p) by
              simp [hardyTestFun_apply, show k + 1 ≤ N by omega],
            abs_of_pos (Real.rpow_pos_of_pos hk_pos _), ← Real.rpow_mul hk_pos.le,
            show (p - 1) / p * p = p - 1 by field_simp [hp0.ne'], ← Real.rpow_sub hk_pos,
            show p - 1 - p = -1 by ring, Real.rpow_neg_one, one_div]
        push_cast; rfl]
  exact (summable_abs_succ_div_rpow_of_finsupp hp0 (hardyTestFun p N)).sum_le_tsum (Finset.range N)
    (fun _ _ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (Nat.cast_nonneg _) p))

/-- **Sharpness of Landau's discrete $L^p$ Hardy constant**: for every `p > 1` and every
`C > ((p - 1) / p) ^ p`, there exists a finitely supported function `φ : ℕ →₀ ℝ` with `φ 0 = 0`
violating the inequality with constant `C`. -/
theorem discrete_hardy_constant_sharp {p C : ℝ} (hp : 1 < p) (hC : ((p - 1) / p) ^ p < C) :
    ∃ φ : ℕ →₀ ℝ, φ 0 = 0 ∧
      ∑' n : ℕ, |φ n - φ (n + 1)| ^ p <
        C * ∑' n : ℕ, |φ (n + 1)| ^ p / ((n + 1 : ℕ) : ℝ) ^ p := by
  have hCpos : 0 < C := lt_trans (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) p) hC
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp
    Real.tendsto_sum_range_one_div_nat_succ_atTop) (2 / (C - ((p - 1) / p) ^ p) + 1)
  let N : ℕ := max N₀ 1
  have hH_gt : 2 / (C - ((p - 1) / p) ^ p) < ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
    linarith [hN₀ N (le_max_left N₀ 1)]
  have hstrict :
      2 + ((p - 1) / p) ^ p * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) <
        C * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
    linarith [(div_lt_iff₀' (sub_pos.mpr hC)).mp hH_gt]
  exact ⟨hardyTestFun p N, by simp [hardyTestFun_apply],
    lt_of_le_of_lt (hardyTestFun_grad_tsum_le hp (le_max_right N₀ 1))
      (lt_of_lt_of_le hstrict
        (mul_le_mul_of_nonneg_left (hardyTestFun_weight_tsum_ge hp N) hCpos.le))⟩

/-- Concrete nontrivial witness for `discrete_hardy_inequality_finsupp` at `p = 2` on
`φ = Finsupp.single 1 1`, where `φ 0 = 0`, the weighted left-hand side evaluates to `1 / 4`,
and the discrete gradient energy evaluates to `2` (`1 / 4 ≤ 2`). -/
theorem discrete_hardy_witness_single_one :
    (Finsupp.single (1 : ℕ) (1 : ℝ)) 0 = 0 ∧
      ((2 - 1) / 2 : ℝ) ^ (2 : ℝ) *
        ∑' n : ℕ, |(Finsupp.single (1 : ℕ) (1 : ℝ)) (n + 1)| ^ (2 : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) = 1 / 4 ∧
      ∑' n : ℕ, |(Finsupp.single (1 : ℕ) (1 : ℝ)) n -
        (Finsupp.single (1 : ℕ) (1 : ℝ)) (n + 1)| ^ (2 : ℝ) = 2 := by
  have hge2 : ∀ n ≥ 2, (Finsupp.single (1 : ℕ) (1 : ℝ)) n = 0 := fun n hn ↦
    Finsupp.single_eq_of_ne (by omega : n ≠ 1)
  refine ⟨by simp, ?_, ?_⟩
  · rw [tsum_eq_single 0 (fun n hn ↦ by simp [hge2 (n + 1) (by omega)])]
    norm_num
  · rw [tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          simp [hge2 n hn, hge2 (n + 1) (by omega)]),
        Finset.sum_range_succ, Finset.sum_range_one]
    simp [hge2 2 le_rfl]; norm_num

end SequenceSpace
