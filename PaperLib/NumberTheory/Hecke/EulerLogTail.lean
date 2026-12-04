/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P1.PartialSummation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight

import Mathlib.Topology.MetricSpace.Basic

/-!
# Partial-Summation Tail Remainders for Euler-Logarithm Dirichlet Series

This module defines the reciprocal-logarithm partial-summation tail remainder `tailRemainder`
associated to a sequence of functions `f : ℕ → ℂ → ℂ` and a real cutoff `x : ℝ`, establishes its
continuity and uniform `O(ε / log x)` asymptotic decay on subsets `S ⊆ ℂ`, computes its explicit
logarithmic form for the pole-oscillation kernel `heckePoleOscillation t₀` for `2 < x`, and proves
uniform convergence of both norm-grouped integer tail sums
`∑ n ∈ Icc ⌈x⌉₊ N, weightEulerLogTerm w n s` and prime-power ideal tail sums over `x ≤ N(A) ≤ X`
from an additive decomposition of the logarithmic-derivative partial sums
`weightLogDerivPartialSum w (n : ℝ) s = L₀ s + g n s + f n s` for any multiplicative ideal
weight `w` over a number field `F` (universe-polymorphic).

All definitions and theorems are established unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Hecke.tailRemainder`: the partial-summation tail remainder
  `-invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s - ∑' n, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n
  else 0`.

## Main results

* `PaperLib.NumberTheory.Hecke.tailRemainder_def` and
  `PaperLib.NumberTheory.Hecke.tailRemainder_zero`:
  the defining formula and vanishing at the identically zero sequence.
* `PaperLib.NumberTheory.Hecke.tailRemainder_poleOscillation_eq` and
  `PaperLib.NumberTheory.Hecke.tailRemainder_poleOscillation_eq_real`: explicit logarithmic forms
  for `heckePoleOscillation t₀` when `2 < x`.
* `PaperLib.NumberTheory.Hecke.continuousOn_tailRemainder`: continuity on `S` for `2 < x` when each
  `f n` (`1 ≤ n`) is continuous and uniformly bounded on `S`.
* `PaperLib.NumberTheory.Hecke.norm_tailRemainder_lt_two_mul_div_log`: uniform
  `< 2 * ε / Real.log x` asymptotic bound when `f → 0` uniformly on `S`.
* `PaperLib.NumberTheory.Hecke.tendstoUniformlyOn_weightEulerLogTerm_of_decomp`: uniform convergence
  on `S` of both integer-norm and prime-power Euler-logarithm tails to
  `tailRemainder g x s + tailRemainder f x s` for every `2 < x`.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics **97**, Cambridge University Press, Cambridge, 2006,
  `doi:10.1017/cbo9780511618314`.
* K. Conrad, *Partial Euler Products on the Critical Line*, Canad. J. Math. **57** (2005),
  267–297, `doi:10.4153/cjm-2005-012-6`.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer Monographs
  in Mathematics, Springer-Verlag, Berlin, 2004, `doi:10.1007/978-3-662-07001-7`.
* S. J. Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*, Cambridge Studies
  in Advanced Mathematics **14**, Cambridge University Press, Cambridge, 1988,
  `doi:10.1017/cbo9780511623707`.
-/

public section
noncomputable section

open Filter NumberField NumberField.HeckeAnalytic
open scoped nonZeroDivisors NumberField

namespace PaperLib.NumberTheory.Hecke

/-! ### 1. Partial-summation tail remainder -/

/-- The partial-summation tail remainder at real cutoff `x` associated to a sequence of complex
functions `f : ℕ → ℂ → ℂ`:
`-invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s - ∑' n, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n
else 0`. -/
def tailRemainder (f : ℕ → ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  -invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s -
    ∑' n : ℕ, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n else 0

/-- Defining formula for `tailRemainder`. -/
theorem tailRemainder_def (f : ℕ → ℂ → ℂ) (x : ℝ) (s : ℂ) :
    tailRemainder f x s =
      -invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s -
        ∑' n : ℕ, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n else 0 :=
  (rfl)

/-- The tail remainder of the identically zero sequence vanishes. -/
@[simp]
theorem tailRemainder_zero (x : ℝ) (s : ℂ) :
    tailRemainder (fun _ _ ↦ 0) x s = 0 := by
  rw [tailRemainder_def]
  simp

private lemma three_le_natCeil_of_two_lt {x : ℝ} (hx : 2 < x) : 3 ≤ ⌈x⌉₊ :=
  Nat.succ_le_of_lt (Nat.cast_lt.mp (((by norm_num : ((2 : ℕ) : ℝ) ≤ 2).trans_lt hx).trans_le
    (Nat.le_ceil x)))

/-- Explicit logarithmic form of `tailRemainder (heckePoleOscillation t₀) x s` for `2 < x`,
indexed by the natural inequality `⌈x⌉₊ ≤ n`. -/
theorem tailRemainder_poleOscillation_eq (t₀ : ℝ) {x : ℝ} (hx : 2 < x) (s : ℂ) :
    tailRemainder (heckePoleOscillation t₀) x s =
      -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) / (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) -
        ∑' n : ℕ,
          if ⌈x⌉₊ ≤ n then
            heckePoleOscillation t₀ (n - 1) s *
              (((Real.log (n : ℝ) : ℂ))⁻¹ - ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
          else 0 := by
  have hM : 3 ≤ ⌈x⌉₊ := three_le_natCeil_of_two_lt hx
  have h1 : 1 < ⌈x⌉₊ - 1 := by omega
  rw [tailRemainder_def, invLogWeight_of_one_lt h1]
  have hhead :
      -((Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ))⁻¹ * heckePoleOscillation t₀ (⌈x⌉₊ - 1) s =
        -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) / (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) := by
    rw [neg_div, div_eq_inv_mul, neg_mul]
  rw [hhead]
  congr 1
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · congr 1
    rw [invLogDiff_of_three_le (by omega), Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_inv]
  · rfl

/-- Explicit logarithmic form of `tailRemainder (heckePoleOscillation t₀) x s` for `2 < x`,
expressed using the real cutoff condition `x ≤ (n : ℝ)`. -/
theorem tailRemainder_poleOscillation_eq_real (t₀ : ℝ) {x : ℝ} (hx : 2 < x) (s : ℂ) :
    tailRemainder (heckePoleOscillation t₀) x s =
      -(heckePoleOscillation t₀ (⌈x⌉₊ - 1) s) / (Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) : ℂ) -
        ∑' n : ℕ,
          if x ≤ (n : ℝ) then
            heckePoleOscillation t₀ (n - 1) s *
              (((Real.log (n : ℝ) : ℂ))⁻¹ - ((Real.log ((n - 1 : ℕ) : ℝ) : ℂ))⁻¹)
          else 0 := by
  rw [tailRemainder_poleOscillation_eq t₀ hx s]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [Nat.ceil_le]

/-- Continuity of `tailRemainder f x` on `S` for `2 < x` when every `f n` (`1 ≤ n`) is continuous
on `S` and uniformly bounded on `S`. -/
theorem continuousOn_tailRemainder {f : ℕ → ℂ → ℂ} {S : Set ℂ} {x : ℝ} (hx : 2 < x)
    (hcont : ∀ n : ℕ, 1 ≤ n → ContinuousOn (f n) S)
    (hbdd : ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S, ‖f n s‖ ≤ C) :
    ContinuousOn (tailRemainder f x) S := by
  obtain ⟨C, hC, hfbdd⟩ := hbdd
  have hM3 : 3 ≤ ⌈x⌉₊ := three_le_natCeil_of_two_lt hx
  have hhead : ContinuousOn (fun s ↦ -invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s) S :=
    continuousOn_const.mul (hcont (⌈x⌉₊ - 1) (by omega))
  have htail : ContinuousOn
      (fun s ↦ ∑' n : ℕ, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n else 0) S :=
    continuousOn_tsum_mul_invLogDiff_tail hM3 hC
      (fun n hn ↦ hcont (n - 1) (by omega))
      (fun n hn s hs ↦ hfbdd (n - 1) (by omega) s hs)
  exact hhead.sub htail

/-- Uniform `2 * ε / log x` bound on `tailRemainder f x` when `f` converges uniformly to `0` on
`S`. -/
theorem norm_tailRemainder_lt_two_mul_div_log {f : ℕ → ℂ → ℂ} {S : Set ℂ}
    (hf : TendstoUniformlyOn f (fun _ ↦ 0) Filter.atTop S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 4 ≤ x₀ ∧ ∀ x ≥ x₀, ∀ s ∈ S,
      ‖tailRemainder f x s‖ < 2 * ε / Real.log x := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hf) _ hε3)
  let x₀ : ℝ := max 16 ((N₀ + 2 : ℕ) : ℝ)
  refine ⟨x₀, le_trans (by norm_num) (le_max_left _ _), fun x hx s hs ↦ ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxN : ((N₀ + 2 : ℕ) : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hceil_ge_N : N₀ + 2 ≤ ⌈x⌉₊ :=
    Nat.cast_le.mp (hxN.trans (Nat.le_ceil x))
  have hceil_ge_16 : 16 ≤ ⌈x⌉₊ :=
    Nat.cast_le.mp (((by norm_num : ((16 : ℕ) : ℝ) ≤ 16).trans hx16).trans (Nat.le_ceil x))
  have hsmall : ∀ m : ℕ, ⌈x⌉₊ - 1 ≤ m → ‖f m s‖ ≤ ε / 3 := fun m hm ↦ by
    have hlt := hN₀ m (by omega) s hs
    rw [dist_zero_left] at hlt
    exact hlt.le
  have h1lt : 1 < ⌈x⌉₊ - 1 := by omega
  have hlogM_pos : 0 < Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast h1lt)
  have hhead_le :
      ‖-invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s‖ ≤
        (ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    rw [norm_mul, norm_neg, invLogWeight_eq_ofReal h1lt, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hlogM_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hsmall (⌈x⌉₊ - 1) le_rfl) (inv_nonneg.mpr hlogM_pos.le)
  have h3le : 3 ≤ ⌈x⌉₊ := by omega
  have htail_le :
      ‖∑' n : ℕ, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n else 0‖ ≤
        (ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) :=
    norm_tsum_mul_invLogDiff_tail_le (φ := fun m ↦ f m s) h3le hε3.le
      (fun n hn ↦ hsmall (n - 1) (by omega))
  have htot_le :
      ‖tailRemainder f x s‖ ≤ (2 * ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    calc ‖tailRemainder f x s‖
        ≤ ‖-invLogWeight (⌈x⌉₊ - 1) * f (⌈x⌉₊ - 1) s‖ +
            ‖∑' n : ℕ, if ⌈x⌉₊ ≤ n then f (n - 1) s * invLogDiff n else 0‖ :=
          norm_sub_le _ _
      _ ≤ (ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) +
            (ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) :=
          add_le_add hhead_le htail_le
      _ = (2 * ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by ring
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have h4_le_sqrt : 4 ≤ Real.sqrt x := by
    nlinarith [Real.sqrt_nonneg x]
  have hsqrt_lt_sub : Real.sqrt x < x - 1 := by
    nlinarith
  have hsub_le_ceil : x - 1 ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    have h1le : 1 ≤ ⌈x⌉₊ := by omega
    rw [Nat.cast_sub h1le, Nat.cast_one]
    have hx_le : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    linarith
  have hsqrt_lt_M : Real.sqrt x < ((⌈x⌉₊ - 1 : ℕ) : ℝ) :=
    hsqrt_lt_sub.trans_le hsub_le_ceil
  have hlog_gt_half : Real.log x / 2 < Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    rw [← Real.log_sqrt (by linarith)]
    exact Real.log_lt_log hsqrt_pos hsqrt_lt_M
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hratio_lt :
      (2 * ε / 3) / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) <
        (2 * ε / 3) / (Real.log x / 2) :=
    div_lt_div_of_pos_left (by positivity) (half_pos hlogx_pos) hlog_gt_half
  have hfour_thirds : (2 * ε / 3) / (Real.log x / 2) = (4 * ε / 3) / Real.log x := by
    field_simp [hlogx_pos.ne']
    ring
  have hlt_two : (4 * ε / 3) / Real.log x < 2 * ε / Real.log x :=
    div_lt_div_of_pos_right (by linarith) hlogx_pos
  exact htot_le.trans_lt (hratio_lt.trans (hfour_thirds.trans_lt hlt_two))

/-! ### 2. Uniform Euler-logarithm tail convergence from an additive decomposition -/

private lemma tendstoUniformlyOn_invLogWeight_mul_of_eventually_bdd
    {S : Set ℂ} {φ : ℕ → ℂ → ℂ} {N₀ : ℕ} {C : ℝ}
    (hφ : ∀ N, N₀ ≤ N → ∀ s ∈ S, ‖φ N s‖ ≤ C) :
    TendstoUniformlyOn (fun N s ↦ invLogWeight N * φ N s) (fun _ ↦ 0) Filter.atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbound_tend :
      Filter.Tendsto (fun N : ℕ ↦ ‖invLogWeight N‖ * C) Filter.atTop (nhds 0) := by
    have h := (tendsto_invLogWeight.norm).mul_const C
    rwa [norm_zero, zero_mul] at h
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hbound_tend).2 ε hε)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ N₁)] with N hN s hs
  rw [dist_zero_left, norm_mul]
  calc ‖invLogWeight N‖ * ‖φ N s‖
      ≤ ‖invLogWeight N‖ * C :=
        mul_le_mul_of_nonneg_left (hφ N ((le_max_left _ _).trans hN) s hs) (norm_nonneg _)
    _ < ε := hN₁ N ((le_max_right _ _).trans hN)

private lemma tendstoUniformlyOn_sum_Icc_mul_invLogDiff_of_eventually_bdd
    {S : Set ℂ} {M : ℕ} (hM : 3 ≤ M) {φ : ℕ → ℂ → ℂ} {N₀ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ n, N₀ ≤ n → ∀ s ∈ S, ‖φ (n - 1) s‖ ≤ C) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.Icc M N, φ (n - 1) s * invLogDiff n)
      (fun s ↦ ∑' n : ℕ, if M ≤ n then φ (n - 1) s * invLogDiff n else 0)
      Filter.atTop S := by
  let M' : ℕ := max M N₀
  have hM'3 : 3 ≤ M' := hM.trans (le_max_left _ _)
  have htail : TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.Icc M' N, φ (n - 1) s * invLogDiff n)
      (fun s ↦ ∑' n : ℕ, if M' ≤ n then φ (n - 1) s * invLogDiff n else 0)
      Filter.atTop S :=
    tendstoUniformlyOn_sum_Icc_mul_invLogDiff hM'3 hC
      (fun n hn ↦ hφ n ((le_max_right M N₀).trans hn))
  have htsum_eq : ∀ s ∈ S,
      ∑ n ∈ Finset.Ico M M', φ (n - 1) s * invLogDiff n +
        (∑' n : ℕ, if M' ≤ n then φ (n - 1) s * invLogDiff n else 0) =
      ∑' n : ℕ, if M ≤ n then φ (n - 1) s * invLogDiff n else 0 := by
    intro s hs
    let g1 : ℕ → ℂ := fun n ↦ if M' ≤ n then φ (n - 1) s * invLogDiff n else 0
    let g3 : ℕ → ℂ := fun n ↦ if M ≤ n then φ (n - 1) s * invLogDiff n else 0
    have hsum1 : Summable g1 :=
      summable_mul_invLogDiff_tail (φ := fun m ↦ φ m s) hM'3
        (fun n hn ↦ hφ n ((le_max_right M N₀).trans hn) s hs)
    have hsum3 : Summable g3 := by
      refine hsum1.congr_atTop ?_
      filter_upwards [Filter.eventually_ge_atTop M'] with n hn
      have hMn : M ≤ n := (le_max_left M N₀).trans hn
      dsimp only [g1, g3]
      rw [ite_eq_left hn, ite_eq_left hMn]
    have hsplit1 := (hsum1.sum_add_tsum_nat_add M').symm
    have hsum1_zero : ∑ i ∈ Finset.range M', g1 i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ M' ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      exact ite_eq_right hnot
    rw [hsum1_zero, zero_add] at hsplit1
    have hsplit3 := (hsum3.sum_add_tsum_nat_add M').symm
    have hsum3_eq : ∑ i ∈ Finset.range M', g3 i =
        ∑ n ∈ Finset.Ico M M', φ (n - 1) s * invLogDiff n := by
      have hfilt : (Finset.range M').filter (fun i ↦ M ≤ i) = Finset.Ico M M' := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      dsimp only [g3]
      rw [← Finset.sum_filter, hfilt]
    have htsum_shift : (∑' i : ℕ, g1 (i + M')) = ∑' i : ℕ, g3 (i + M') := by
      refine tsum_congr fun i ↦ ?_
      have h1 : M' ≤ i + M' := Nat.le_add_left M' i
      have h2 : M ≤ i + M' := (le_max_left M N₀).trans h1
      dsimp only [g1, g3]
      rw [ite_eq_left h1, ite_eq_left h2]
    dsimp only [g1, g3] at hsplit1 hsplit3 hsum3_eq htsum_shift
    rw [hsplit3, hsum3_eq, hsplit1, htsum_shift]
  rw [Metric.tendstoUniformlyOn_iff] at htail ⊢
  intro ε hε
  filter_upwards [htail ε hε, Filter.eventually_ge_atTop M'] with N hN hM'N s hs
  have hdisj : Disjoint (Finset.Ico M M') (Finset.Icc M' N) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hn1 hn2
    omega
  have hunion : Finset.Ico M M' ∪ Finset.Icc M' N = Finset.Icc M N := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    have hMM' : M ≤ M' := le_max_left M N₀
    omega
  rw [← htsum_eq s hs, ← hunion, Finset.sum_union hdisj, dist_add_left]
  exact hN s hs

private lemma tendstoUniformlyOn_partialSummation_piece
    {S : Set ℂ} {x : ℝ} (hx : 2 < x) {φ : ℕ → ℂ → ℂ} {N₀ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hφ_bdd : ∀ N, N₀ ≤ N → ∀ s ∈ S, ‖φ N s‖ ≤ C) :
    TendstoUniformlyOn
      (fun N s ↦
        invLogWeight N * φ N s - invLogWeight (⌈x⌉₊ - 1) * φ (⌈x⌉₊ - 1) s -
          ∑ n ∈ Finset.Icc ⌈x⌉₊ N, φ (n - 1) s * invLogDiff n)
      (tailRemainder φ x) Filter.atTop S := by
  have hM3 : 3 ≤ ⌈x⌉₊ := three_le_natCeil_of_two_lt hx
  have hφ_tend := tendstoUniformlyOn_invLogWeight_mul_of_eventually_bdd hφ_bdd
  have hsum := tendstoUniformlyOn_sum_Icc_mul_invLogDiff_of_eventually_bdd hM3 hC
    (N₀ := N₀ + 1) (fun n hn s hs ↦ hφ_bdd (n - 1) (by omega) s hs)
  rw [Metric.tendstoUniformlyOn_iff] at hφ_tend hsum ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [hφ_tend (ε / 2) hε2, hsum (ε / 2) hε2] with N h1 h2 s hs
  have h1s := h1 s hs
  have h2s := h2 s hs
  rw [dist_zero_left] at h1s
  rw [dist_eq_norm] at h2s ⊢
  rw [tailRemainder_def]
  set T : ℂ := ∑' n : ℕ, if ⌈x⌉₊ ≤ n then φ (n - 1) s * invLogDiff n else 0
  set S_N : ℂ := ∑ n ∈ Finset.Icc ⌈x⌉₊ N, φ (n - 1) s * invLogDiff n
  have hdiff :
      -invLogWeight (⌈x⌉₊ - 1) * φ (⌈x⌉₊ - 1) s - T -
        (invLogWeight N * φ N s - invLogWeight (⌈x⌉₊ - 1) * φ (⌈x⌉₊ - 1) s - S_N) =
      -(invLogWeight N * φ N s) + (S_N - T) := by
    ring
  rw [hdiff]
  calc ‖-(invLogWeight N * φ N s) + (S_N - T)‖
      ≤ ‖-(invLogWeight N * φ N s)‖ + ‖S_N - T‖ := norm_add_le _ _
    _ = ‖invLogWeight N * φ N s‖ + ‖T - S_N‖ := by rw [norm_neg, norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add h1s h2s
    _ = ε := add_halves ε

private lemma invLogDiff_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    invLogDiff n = invLogWeight n - invLogWeight (n - 1) := by
  have h := sum_Icc_invLogDiff hn le_rfl
  rwa [Finset.Icc_self, Finset.sum_singleton] at h

private lemma sum_Icc_invLogWeight_mul_sub (S_seq : ℕ → ℂ) {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, invLogWeight n * (S_seq n - S_seq (n - 1)) =
      invLogWeight N * S_seq N - invLogWeight (M - 1) * S_seq (M - 1) -
        ∑ n ∈ Finset.Icc M N, S_seq (n - 1) * invLogDiff n := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [invLogDiff_eq_sub hM]
    ring
  | succ k hMk ih =>
    have hIcc : Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc M k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih,
      invLogDiff_eq_sub (by omega), Nat.add_sub_cancel]
    ring

section EulerLogAssembly

variable {F : Type*} [Field F] [NumberField F]

private lemma weightEulerLogTerm_eq_invLogWeight_mul_sub
    (w : TauCeti.MultiplicativeIdealWeight F) {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    weightEulerLogTerm w n s =
      invLogWeight n *
        (weightLogDerivPartialSum w (n : ℝ) s -
          weightLogDerivPartialSum w ((n - 1 : ℕ) : ℝ) s) := by
  have h1lt : 1 < n := by omega
  have hterm : ∑ m ∈ Finset.Icc n n, weightEulerLogTerm w m s = weightEulerLogTerm w n s := by
    rw [Finset.Icc_self, Finset.sum_singleton]
  have hbetween := sum_Icc_weightEulerLogTerm_between w (x := (n : ℝ)) (X := (n : ℝ))
    (Nat.cast_nonneg n) le_rfl s
  rw [Nat.ceil_natCast, Nat.floor_natCast, hterm] at hbetween
  rw [hbetween, weightLogDerivPartialSum_eq_idealSummatory w (Nat.cast_nonneg n) s,
    weightLogDerivPartialSum_eq_idealSummatory w (Nat.cast_nonneg (n - 1)) s,
    TauCeti.idealSummatory_eq_sum_Icc_normCoeff, TauCeti.idealSummatory_eq_sum_Icc_normCoeff,
    Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    omega
  rw [hIcc, Finset.sum_insert hnotmem, add_sub_cancel_right,
    TauCeti.normCoeff_mul_absNorm_cpow, TauCeti.normCoeff_eq_sum_normFiber,
    invLogWeight_of_one_lt h1lt, mul_comm _ ((n : ℂ) ^ (-s)), ← mul_assoc, Finset.mul_sum]
  classical
  have hfilter_norm :
      ∑ I ∈ TauCeti.normFiber F n,
        ((Real.log (n : ℝ) : ℂ))⁻¹ * (n : ℂ) ^ (-s) *
          w.toIdealArithmeticFunction.vonMangoldtTransform I =
      ∑ I ∈ (TauCeti.normFiber F n).filter
          (fun I : (Ideal (𝓞 F))⁰ ↦ IsPrimePow (I : Ideal (𝓞 F))),
        ((Real.log (n : ℝ) : ℂ))⁻¹ * (n : ℂ) ^ (-s) *
          w.toIdealArithmeticFunction.vonMangoldtTransform I := by
    refine (Finset.sum_filter_of_ne fun I _ hne ↦ ?_).symm
    by_contra hnot
    apply hne
    rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
      TauCeti.IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hnot,
      mul_zero, mul_zero]
  rw [hfilter_norm]
  have himg :
      ((TauCeti.primePowersLE F (n : ℝ)).filter
          (fun A : TauCeti.IdealPrimePower F ↦
            (n : ℝ) ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).image
          (fun A : TauCeti.IdealPrimePower F ↦ (A : (Ideal (𝓞 F))⁰)) =
        (TauCeti.normFiber F n).filter
          (fun I : (Ideal (𝓞 F))⁰ ↦ IsPrimePow (I : Ideal (𝓞 F))) := by
    ext I
    simp only [Finset.mem_image, Finset.mem_filter, TauCeti.mem_normLE, TauCeti.mem_normFiber]
    constructor
    · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
      exact ⟨by exact_mod_cast le_antisymm h1 h2, A.2⟩
    · rintro ⟨hIn, hpp⟩
      exact ⟨⟨I, hpp⟩, ⟨by rw [hIn], by rw [hIn]⟩, rfl⟩
  rw [← himg, Finset.sum_image (fun A _ B _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hA
  have h1' : (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ) ≤ (n : ℝ) :=
    (TauCeti.mem_normLE (fun B : TauCeti.IdealPrimePower F ↦
      Ideal.absNorm (B : Ideal (𝓞 F)))).mp h1
  have hAn : Ideal.absNorm (A : Ideal (𝓞 F)) = n := by
    exact_mod_cast le_antisymm h1' h2
  have hlog_n : Real.log (n : ℝ) =
      (TauCeti.primePowerExponent A : ℝ) *
        Real.log (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℝ) := by
    rw [← hAn, TauCeti.absNorm_eq_absNorm_primePowerBase_pow, Nat.cast_pow, Real.log_pow]
  have hlog_base_ne :
      (Real.log (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have h2' : (2 : ℝ) ≤ Ideal.absNorm (TauCeti.primePowerBase A).asIdeal :=
      TauCeti.two_le_absNorm_asIdeal_real (TauCeti.primePowerBase A)
    exact (Real.log_pos (by linarith)).ne'
  have hexp_ne : (TauCeti.primePowerExponent A : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.primePowerExponent_pos A).ne'
  rw [hAn, TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
    TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    TauCeti.IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
      (TauCeti.prime_primePowerBase A) (TauCeti.primePowerExponent_pos A)
      (TauCeti.primePowerBase_pow_primePowerExponent A),
    hlog_n, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv,
    mul_inv]
  field_simp [hexp_ne, hlog_base_ne]

/-- From an additive decomposition `weightLogDerivPartialSum w n s = L₀ s + g n s + f n s` on `S`
with `f → 0` uniformly on `S` and `g` uniformly bounded on `S`, both the integer-norm tail sums
`∑ n ∈ Icc ⌈x⌉₊ N, weightEulerLogTerm w n s` and the prime-power tail sums over `[x, X]` converge
uniformly on `S` to `tailRemainder g x s + tailRemainder f x s` for every `2 < x`. -/
theorem tendstoUniformlyOn_weightEulerLogTerm_of_decomp
    (w : TauCeti.MultiplicativeIdealWeight F) {S : Set ℂ} {L₀ : ℂ → ℂ} {g f : ℕ → ℂ → ℂ}
    (hdecomp : ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S,
      weightLogDerivPartialSum w (n : ℝ) s = L₀ s + g n s + f n s)
    (hf_unif : TendstoUniformlyOn f (fun _ ↦ 0) Filter.atTop S)
    (hg_bdd : ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ s ∈ S, ‖g n s‖ ≤ C)
    {x : ℝ} (hx : 2 < x) :
    TendstoUniformlyOn
        (fun N s ↦ ∑ n ∈ Finset.Icc ⌈x⌉₊ N, weightEulerLogTerm w n s)
        (fun s ↦ tailRemainder g x s + tailRemainder f x s) Filter.atTop S ∧
      TendstoUniformlyOn
        (fun (X : ℝ) (s : ℂ) ↦
          ∑ A ∈ (TauCeti.primePowersLE F X).filter
              (fun A : TauCeti.IdealPrimePower F ↦
                x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ)),
            w (A : Ideal (𝓞 F)) /
              ((TauCeti.primePowerExponent A : ℂ) *
                (Ideal.absNorm (A : Ideal (𝓞 F)) : ℂ) ^ s))
        (fun s ↦ tailRemainder g x s + tailRemainder f x s) Filter.atTop S := by
  set M : ℕ := ⌈x⌉₊
  have hM3 : 3 ≤ M := three_le_natCeil_of_two_lt hx
  have hM1 : 1 ≤ M := by omega
  obtain ⟨Cg, hCg, hgbdd⟩ := hg_bdd
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hf_unif) 1 zero_lt_one)
  have hf_bdd : ∀ N, N₀ ≤ N → ∀ s ∈ S, ‖f N s‖ ≤ 1 := fun N hN s hs ↦ by
    have hlt : dist 0 (f N s) < 1 := hN₀ N hN s hs
    rw [dist_zero_left] at hlt
    exact hlt.le
  have hg_piece := tendstoUniformlyOn_partialSummation_piece (S := S) hx hCg hgbdd
  have hf_piece := tendstoUniformlyOn_partialSummation_piece (S := S) hx zero_le_one hf_bdd
  have hnat : TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.Icc M N, weightEulerLogTerm w n s)
      (fun s ↦ tailRemainder g x s + tailRemainder f x s) Filter.atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hg_piece hf_piece ⊢
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [hg_piece (ε / 2) hε2, hf_piece (ε / 2) hε2, Filter.eventually_ge_atTop M]
      with N hgN hfN hMN s hs
    have hsum_eq :
        ∑ n ∈ Finset.Icc M N, weightEulerLogTerm w n s =
          invLogWeight N * weightLogDerivPartialSum w (N : ℝ) s -
            invLogWeight (M - 1) * weightLogDerivPartialSum w ((M - 1 : ℕ) : ℝ) s -
            ∑ n ∈ Finset.Icc M N,
              weightLogDerivPartialSum w ((n - 1 : ℕ) : ℝ) s * invLogDiff n := by
      have hcongr : ∑ n ∈ Finset.Icc M N, weightEulerLogTerm w n s =
          ∑ n ∈ Finset.Icc M N, invLogWeight n *
            (weightLogDerivPartialSum w (n : ℝ) s -
              weightLogDerivPartialSum w ((n - 1 : ℕ) : ℝ) s) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn2 : 2 ≤ n := by
          have := (Finset.mem_Icc.mp hn).1
          omega
        exact weightEulerLogTerm_eq_invLogWeight_mul_sub w hn2 s
      rw [hcongr, sum_Icc_invLogWeight_mul_sub
        (fun k ↦ weightLogDerivPartialSum w (k : ℝ) s) hM1 hMN]
    have hN1 : 1 ≤ N := hM1.trans hMN
    have hMsub1 : 1 ≤ M - 1 := by omega
    have htel : ∑ n ∈ Finset.Icc M N, L₀ s * invLogDiff n =
        L₀ s * (invLogWeight N - invLogWeight (M - 1)) := by
      rw [← Finset.mul_sum, sum_Icc_invLogDiff hM1 hMN]
    have hsplit_sum :
        ∑ n ∈ Finset.Icc M N, weightLogDerivPartialSum w ((n - 1 : ℕ) : ℝ) s * invLogDiff n =
          L₀ s * (invLogWeight N - invLogWeight (M - 1)) +
            (∑ n ∈ Finset.Icc M N, g (n - 1) s * invLogDiff n) +
            ∑ n ∈ Finset.Icc M N, f (n - 1) s * invLogDiff n := by
      have hterm : ∀ n ∈ Finset.Icc M N,
          weightLogDerivPartialSum w ((n - 1 : ℕ) : ℝ) s * invLogDiff n =
            (L₀ s * invLogDiff n + g (n - 1) s * invLogDiff n) +
              f (n - 1) s * invLogDiff n := by
        intro n hn
        have hn1 : 1 ≤ n - 1 := by
          have := (Finset.mem_Icc.mp hn).1
          omega
        rw [hdecomp (n - 1) hn1 s hs]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, htel]
    have hident :
        ∑ n ∈ Finset.Icc M N, weightEulerLogTerm w n s =
          (invLogWeight N * g N s - invLogWeight (M - 1) * g (M - 1) s -
              ∑ n ∈ Finset.Icc M N, g (n - 1) s * invLogDiff n) +
            (invLogWeight N * f N s - invLogWeight (M - 1) * f (M - 1) s -
              ∑ n ∈ Finset.Icc M N, f (n - 1) s * invLogDiff n) := by
      rw [hsum_eq, hdecomp N hN1 s hs, hdecomp (M - 1) hMsub1 s hs, hsplit_sum]
      ring
    rw [hident]
    calc dist (tailRemainder g x s + tailRemainder f x s)
          ((invLogWeight N * g N s - invLogWeight (M - 1) * g (M - 1) s -
              ∑ n ∈ Finset.Icc M N, g (n - 1) s * invLogDiff n) +
            (invLogWeight N * f N s - invLogWeight (M - 1) * f (M - 1) s -
              ∑ n ∈ Finset.Icc M N, f (n - 1) s * invLogDiff n))
        ≤ dist (tailRemainder g x s)
            (invLogWeight N * g N s - invLogWeight (M - 1) * g (M - 1) s -
              ∑ n ∈ Finset.Icc M N, g (n - 1) s * invLogDiff n) +
          dist (tailRemainder f x s)
            (invLogWeight N * f N s - invLogWeight (M - 1) * f (M - 1) s -
              ∑ n ∈ Finset.Icc M N, f (n - 1) s * invLogDiff n) :=
          dist_add_add_le _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hgN s hs) (hfN s hs)
      _ = ε := add_halves ε
  refine ⟨hnat, ?_⟩
  have hfloor_tend : Filter.Tendsto (fun X : ℝ ↦ ⌊X⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨(b : ℝ), fun X hX ↦ Nat.le_floor hX⟩
  have hcomp : TendstoUniformlyOn
      (fun (X : ℝ) (s : ℂ) ↦ ∑ n ∈ Finset.Icc M ⌊X⌋₊, weightEulerLogTerm w n s)
      (fun s ↦ tailRemainder g x s + tailRemainder f x s) Filter.atTop S :=
    fun u hu ↦ hfloor_tend.eventually (hnat u hu)
  refine hcomp.congr ?_
  filter_upwards [Filter.eventually_ge_atTop x] with X hxX s _
  exact sum_Icc_weightEulerLogTerm_between w (by linarith) hxX s

end EulerLogAssembly

end PaperLib.NumberTheory.Hecke
