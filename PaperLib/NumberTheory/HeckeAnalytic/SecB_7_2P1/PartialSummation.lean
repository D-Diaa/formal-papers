/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Partial Summation and Prime-Power Norm Regrouping for Hecke Analytic Series

This module establishes the discrete partial summation apparatus, uniform convergence criteria for
inverse-logarithm weighted tails, prime-power norm regrouping for multiplicative ideal weights, and
the boundary pole oscillation kernel used in the analytic study of Euler logarithms of Hecke
$L$-functions on the vertical line $\mathrm{Re}(s) = 1$.

## Main declarations

* `verticalLineSegment`, `mem_verticalLineSegment`, `isCompact_verticalLineSegment`,
  `re_eq_one_of_mem_verticalLineSegment`: vertical line segments $\{1 + it : t \in K\} \subset
  \mathbb{C}$ and their compactness.
* `invLogWeight`, `invLogDiff`, `sum_Icc_invLogDiff`, `sum_Icc_norm_invLogDiff`,
  `summable_norm_invLogDiff_tail`, `tsum_norm_invLogDiff_tail`: the sequence $a_n = 1 / \log n$
  ($n > 1$) and telescoping properties of its first differences.
* `sum_Icc_zero_mul_eq_partialSummation`, `sum_Icc_mul_eq_partialSummation`: discrete partial
  summation formulas on `[0, N]` and `[M, N]`.
* `summable_mul_invLogDiff_tail`, `norm_tsum_mul_invLogDiff_tail_le`,
  `tendstoUniformlyOn_sum_Icc_mul_invLogDiff`, `continuousOn_tsum_mul_invLogDiff_tail`: absolute
  and uniform convergence of inverse-logarithm difference tails.
* `primePowerNormFiber`, `weightLogDerivCoeff`, `weightLogDerivPartialSum`,
  `weightLogDerivPartialSum_eq_idealSummatory`, `weightEulerLogCoeff`, `weightEulerLogTerm`,
  `weightEulerLogTerm_eq_invLogWeight_mul`, `sum_Icc_weightEulerLogTerm_eq_primePowersLE`,
  `sum_Icc_weightEulerLogTerm_between`: prime-power norm regrouping for a
  `TauCeti.MultiplicativeIdealWeight`.
* `heckePoleOscillation`, `heckePoleOscillation_eq_sub_one_div`,
  `continuousOn_heckePoleOscillation`, `exists_pos_le_norm_one_add_I_mul_sub`,
  `norm_heckePoleOscillation_le`, `tendstoUniformlyOn_invLogWeight_mul_heckePoleOscillation`,
  `tendsto_heckePoleOscillation_at_pole`: the pole oscillation kernel
  $-(1 - n^{1 + it_0 - s}) / (1 + it_0 - s)$, its uniform bounds away from $1 + it_0$, and its
  removable singularity at $s = 1 + it_0$.

## Source correspondence

* Discrete partial summation, inverse-logarithm tail convergence, prime-power norm regrouping, and
  the pole oscillation kernel for Euler-logarithm analysis on the abscissa $\mathrm{Re}(s) = 1$.
-/

public section

noncomputable section

namespace NumberField.HeckeAnalytic

open Filter Topology
open scoped nonZeroDivisors NumberField

/-! ### 1. Vertical line segment and inverse-log weights -/

/-- The vertical line segment $\{1 + i t \mid t \in K\} \subset \mathbb{C}$ associated to a set
`K : Set ℝ` of imaginary parts. -/
def verticalLineSegment (K : Set ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) '' K

/-- Membership in `verticalLineSegment K`. -/
@[simp]
theorem mem_verticalLineSegment {K : Set ℝ} {s : ℂ} :
    s ∈ verticalLineSegment K ↔ ∃ t ∈ K, (1 : ℂ) + Complex.I * (t : ℂ) = s :=
  Iff.rfl

/-- The vertical line segment over a compact real set is compact in `ℂ`. -/
theorem isCompact_verticalLineSegment {K : Set ℝ} (hK : IsCompact K) :
    IsCompact (verticalLineSegment K) :=
  hK.image (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))

/-- Every point on `verticalLineSegment K` has real part `1`. -/
theorem re_eq_one_of_mem_verticalLineSegment {K : Set ℝ} {s : ℂ}
    (hs : s ∈ verticalLineSegment K) : s.re = 1 := by
  obtain ⟨t, _, rfl⟩ := hs
  simp

/-- The inverse-logarithm weight $a_n = (\log n)^{-1}$ for $n > 1$, and $0$ for $n \le 1$. -/
def invLogWeight (n : ℕ) : ℂ :=
  if 1 < n then ((Real.log (n : ℝ) : ℂ))⁻¹ else 0

/-- At `n = 0`, `invLogWeight` vanishes. -/
@[simp]
theorem invLogWeight_zero : invLogWeight 0 = 0 := by
  simp [invLogWeight]

/-- At `n = 1`, `invLogWeight` vanishes. -/
@[simp]
theorem invLogWeight_one : invLogWeight 1 = 0 := by
  simp [invLogWeight]

/-- For `1 < n`, `invLogWeight n` equals `(Real.log n : ℂ)⁻¹`. -/
theorem invLogWeight_of_one_lt {n : ℕ} (hn : 1 < n) :
    invLogWeight n = ((Real.log (n : ℝ) : ℂ))⁻¹ := by
  simp [invLogWeight, hn]

/-- For `1 < n`, `invLogWeight n` is the real scalar `(Real.log n)⁻¹` coerced to `ℂ`. -/
theorem invLogWeight_eq_ofReal {n : ℕ} (hn : 1 < n) :
    invLogWeight n = (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [invLogWeight_of_one_lt hn, Complex.ofReal_inv]

/-- The sequence `invLogWeight n` tends to `0` as `n → ∞`. -/
theorem tendsto_invLogWeight : Filter.Tendsto invLogWeight Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hcomp : Filter.Tendsto (fun n : ℕ ↦ (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at h0
    exact h0
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with n hn
  exact (invLogWeight_eq_ofReal hn).symm

/-- First backward difference $a_n - a_{n - 1}$ of `invLogWeight`. -/
def invLogDiff (n : ℕ) : ℂ :=
  invLogWeight n - invLogWeight (n - 1)

/-- For `3 ≤ n`, `invLogDiff n` is the real difference
`(Real.log n)⁻¹ - (Real.log (n - 1))⁻¹` coerced to `ℂ`. -/
theorem invLogDiff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    invLogDiff n =
      (((Real.log (n : ℝ))⁻¹ - (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [invLogDiff, invLogWeight_eq_ofReal (by omega), invLogWeight_eq_ofReal (by omega),
    Complex.ofReal_sub]

/-- For `3 ≤ n`, the norm of `invLogDiff n` is `(Real.log (n - 1))⁻¹ - (Real.log n)⁻¹`. -/
theorem norm_invLogDiff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ‖invLogDiff n‖ = (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹ := by
  rw [invLogDiff_of_three_le hn, Complex.norm_real, Real.norm_eq_abs]
  have hpos₁ : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hlt₁ : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n - 1 by omega)
  have hlog₁ : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos hlt₁
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos₁ hle
  have hinv_le : (Real.log (n : ℝ))⁻¹ ≤ (Real.log ((n - 1 : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ hlog₁ hlog_le
  rw [abs_of_nonpos (sub_nonpos.mpr hinv_le), neg_sub]

/-- Telescoping sum of `invLogDiff` over `Finset.Icc M N` for `1 ≤ M ≤ N`. -/
theorem sum_Icc_invLogDiff {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, invLogDiff n = invLogWeight N - invLogWeight (M - 1) := by
  have hshift : ∑ n ∈ Finset.Icc M N, invLogDiff n =
      ∑ k ∈ Finset.Ico (M - 1) N, (invLogWeight (k + 1) - invLogWeight k) := by
    refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_Ico]
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      omega
    · intro k _
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      rw [invLogDiff, Nat.sub_add_cancel (hM.trans hn.1)]
  rw [hshift, Finset.sum_Ico_sub _ (Nat.sub_le_of_le_add (hMN.trans (Nat.le_succ _)))]

/-- Telescoping sum of `‖invLogDiff n‖` over `Finset.Icc M N` for `3 ≤ M ≤ N`. -/
theorem sum_Icc_norm_invLogDiff {M N : ℕ} (hM : 3 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, ‖invLogDiff n‖ =
      (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ - (Real.log (N : ℝ))⁻¹ := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp [norm_invLogDiff_of_three_le hM]
  | succ k hMk ih =>
    have hIcc : Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc M k := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, norm_invLogDiff_of_three_le (by omega),
      Nat.add_sub_cancel]
    ring

/-- The tail sequence `n ↦ if M ≤ n then ‖invLogDiff n‖ else 0` is summable for `3 ≤ M`. -/
theorem summable_norm_invLogDiff_tail {M : ℕ} (hM : 3 ≤ M) :
    Summable (fun n : ℕ ↦ if M ≤ n then ‖invLogDiff n‖ else 0) := by
  refine summable_of_sum_range_le (c := (Real.log ((M - 1 : ℕ) : ℝ))⁻¹)
    (fun n ↦ by split_ifs <;> positivity) (fun N ↦ ?_)
  by_cases hMN : M ≤ N
  · rcases eq_or_lt_of_le hMN with rfl | hlt
    · have hzero : ∀ n ∈ Finset.range M, (if M ≤ n then ‖invLogDiff n‖ else 0) = 0 := by
        intro n hn
        simp only [Finset.mem_range] at hn
        simp [Nat.not_le.mpr hn]
      rw [Finset.sum_eq_zero hzero]
      exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M - 1 by omega)))
    · have hsub : (Finset.range N).filter (fun n ↦ M ≤ n) = Finset.Icc M (N - 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, hsub, sum_Icc_norm_invLogDiff hM (by omega)]
      have hlogN : 0 ≤ (Real.log ((N - 1 : ℕ) : ℝ))⁻¹ :=
        inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N - 1 by omega)))
      linarith
  · have hzero : ∀ n ∈ Finset.range N, (if M ≤ n then ‖invLogDiff n‖ else 0) = 0 := by
      intro n hn
      simp only [Finset.mem_range] at hn
      simp [show ¬ M ≤ n by omega]
    rw [Finset.sum_eq_zero hzero]
    exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M - 1 by omega)))

/-- The exact value of the tail sum of `‖invLogDiff n‖` for `n ≥ M` (`3 ≤ M`). -/
theorem tsum_norm_invLogDiff_tail {M : ℕ} (hM : 3 ≤ M) :
    ∑' n : ℕ, (if M ≤ n then ‖invLogDiff n‖ else 0) = (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ := by
  have hsum := summable_norm_invLogDiff_tail hM
  have htend_partial : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), if M ≤ n then ‖invLogDiff n‖ else 0)
      Filter.atTop (nhds (∑' n : ℕ, if M ≤ n then ‖invLogDiff n‖ else 0)) :=
    hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ ↦ (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ - (Real.log (N : ℝ))⁻¹)
      Filter.atTop (nhds ((Real.log ((M - 1 : ℕ) : ℝ))⁻¹ - 0)) :=
    tendsto_const_nhds.sub
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  rw [sub_zero] at htend_rhs
  have heq : Filter.EventuallyEq Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), if M ≤ n then ‖invLogDiff n‖ else 0)
      (fun N : ℕ ↦ (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ - (Real.log (N : ℝ))⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    have hfilt : (Finset.range (N + 1)).filter (fun n ↦ M ≤ n) = Finset.Icc M N := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilt, sum_Icc_norm_invLogDiff hM hMN]
  exact tendsto_nhds_unique (htend_partial.congr' heq) htend_rhs

/-! ### 2. Discrete partial summation -/

/-- Discrete partial summation on `Finset.Icc 0 N`. -/
theorem sum_Icc_zero_mul_eq_partialSummation (a b : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, a n * b n =
      a N * (∑ k ∈ Finset.Icc 0 N, b k) -
        ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 0 n, b k) * (a (n + 1) - a n) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIcc : Finset.Icc 0 (N + 1) = insert (N + 1) (Finset.Icc 0 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 0 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ]
    ring

/-- Discrete partial summation on `Finset.Icc M N` for `1 ≤ M ≤ N`. -/
theorem sum_Icc_mul_eq_partialSummation (a b : ℕ → ℂ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, a n * b n =
      a N * (∑ k ∈ Finset.Icc 0 N, b k) -
        a (M - 1) * (∑ k ∈ Finset.Icc 0 (M - 1), b k) -
        ∑ n ∈ Finset.Icc M N, (∑ k ∈ Finset.Icc 0 (n - 1), b k) * (a n - a (n - 1)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 0 M = insert M (Finset.Icc 0 (M - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : M ∉ Finset.Icc 0 (M - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [hIcc, Finset.sum_insert hnotmem]
    ring
  | succ k hMk ih =>
    have hIcc1 : Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc0 : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem1 : k + 1 ∉ Finset.Icc M k := by simp
    have hnotmem0 : k + 1 ∉ Finset.Icc 0 k := by simp
    rw [hIcc1, Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem1, ih,
      hIcc0, Finset.sum_insert hnotmem0, Nat.add_sub_cancel]
    ring

/-! ### 3. Uniform convergence and bounds for `invLogDiff` tails -/

/-- Absolute summability of `n ↦ if M ≤ n then φ (n - 1) * invLogDiff n else 0` when `φ (n - 1)`
is uniformly bounded for `n ≥ M ≥ 3`. -/
theorem summable_mul_invLogDiff_tail {M : ℕ} (hM : 3 ≤ M) {φ : ℕ → ℂ} {C : ℝ}
    (hφ : ∀ n, M ≤ n → ‖φ (n - 1)‖ ≤ C) :
    Summable (fun n : ℕ ↦ if M ≤ n then φ (n - 1) * invLogDiff n else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * (if M ≤ n then ‖invLogDiff n‖ else 0))
    ((summable_norm_invLogDiff_tail hM).mul_left C) (fun n ↦ ?_)
  split_ifs with h
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hφ n h) (norm_nonneg _)
  · simp

/-- Norm bound `C / log (M - 1)` for the `invLogDiff` tail sum when `‖φ (n - 1)‖ ≤ C` for
`n ≥ M ≥ 3`. -/
theorem norm_tsum_mul_invLogDiff_tail_le {M : ℕ} (hM : 3 ≤ M) {φ : ℕ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ n, M ≤ n → ‖φ (n - 1)‖ ≤ C) :
    ‖∑' n : ℕ, (if M ≤ n then φ (n - 1) * invLogDiff n else 0)‖ ≤
      C / Real.log ((M - 1 : ℕ) : ℝ) := by
  have hdom : Summable (fun n : ℕ ↦ C * (if M ≤ n then ‖invLogDiff n‖ else 0)) :=
    (summable_norm_invLogDiff_tail hM).mul_left C
  have hle : ∀ n : ℕ,
      ‖if M ≤ n then φ (n - 1) * invLogDiff n else 0‖ ≤
        C * (if M ≤ n then ‖invLogDiff n‖ else 0) := by
    intro n
    split_ifs with h
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφ n h) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg hC le_rfl
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖if M ≤ n then φ (n - 1) * invLogDiff n else 0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
  calc ‖∑' n : ℕ, (if M ≤ n then φ (n - 1) * invLogDiff n else 0)‖
      ≤ ∑' n : ℕ, ‖if M ≤ n then φ (n - 1) * invLogDiff n else 0‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, C * (if M ≤ n then ‖invLogDiff n‖ else 0) :=
        hnorm_sum.tsum_le_tsum hle hdom
    _ = C * ∑' n : ℕ, (if M ≤ n then ‖invLogDiff n‖ else 0) := tsum_mul_left
    _ = C / Real.log ((M - 1 : ℕ) : ℝ) := by
        rw [tsum_norm_invLogDiff_tail hM, div_eq_mul_inv]

/-- Uniform convergence on `S` of the `Finset.Icc M N` partial sums of `φ (n - 1) s * invLogDiff n`
to the tail `tsum`, when `‖φ (n - 1) s‖ ≤ C` uniformly on `S` for `n ≥ M ≥ 3`. -/
theorem tendstoUniformlyOn_sum_Icc_mul_invLogDiff {S : Set ℂ} {M : ℕ} (hM : 3 ≤ M)
    {φ : ℕ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ n, M ≤ n → ∀ s ∈ S, ‖φ (n - 1) s‖ ≤ C) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.Icc M N, φ (n - 1) s * invLogDiff n)
      (fun s ↦ ∑' n : ℕ, if M ≤ n then φ (n - 1) s * invLogDiff n else 0)
      Filter.atTop S := by
  have hu : Summable (fun n : ℕ ↦ C * (if M ≤ n then ‖invLogDiff n‖ else 0)) :=
    (summable_norm_invLogDiff_tail hM).mul_left C
  have hbound : ∀ n : ℕ, ∀ s ∈ S,
      ‖if M ≤ n then φ (n - 1) s * invLogDiff n else 0‖ ≤
        C * (if M ≤ n then ‖invLogDiff n‖ else 0) := by
    intro n s hs
    split_ifs with h
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφ n h s hs) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg hC le_rfl
  have hrange : TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range (N + 1), if M ≤ n then φ (n - 1) s * invLogDiff n else 0)
      (fun s ↦ ∑' n : ℕ, if M ≤ n then φ (n - 1) s * invLogDiff n else 0)
      Filter.atTop S := fun u hu' ↦
    (Filter.tendsto_add_atTop_nat 1).eventually (tendstoUniformlyOn_tsum_nat hu hbound u hu')
  refine hrange.congr ?_
  filter_upwards [Filter.eventually_ge_atTop M] with N hMN s _
  dsimp only
  have hfilt : (Finset.range (N + 1)).filter (fun n ↦ M ≤ n) = Finset.Icc M N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilt]

/-- Continuity on `S` of the `invLogDiff` tail sum when each `φ (n - 1)` is continuous on `S` and
uniformly bounded on `S` for `n ≥ M ≥ 3`. -/
theorem continuousOn_tsum_mul_invLogDiff_tail {S : Set ℂ} {M : ℕ} (hM : 3 ≤ M)
    {φ : ℕ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ n, M ≤ n → ContinuousOn (φ (n - 1)) S)
    (hφ : ∀ n, M ≤ n → ∀ s ∈ S, ‖φ (n - 1) s‖ ≤ C) :
    ContinuousOn
      (fun s ↦ ∑' n : ℕ, if M ≤ n then φ (n - 1) s * invLogDiff n else 0) S := by
  refine (tendstoUniformlyOn_sum_Icc_mul_invLogDiff hM hC hφ).continuousOn
    (Filter.Frequently.of_forall fun N ↦ ?_)
  refine continuousOn_finsetSum _ fun n hn ↦ ?_
  exact (hcont n (Finset.mem_Icc.mp hn).1).mul continuousOn_const

/-! ### 4. Prime-power norm regrouping for a `MultiplicativeIdealWeight` -/

section PrimePowerRegrouping

/-- The finite fibre of prime-power ideals of `𝓞 F` with absolute norm equal to `n`. -/
def primePowerNormFiber (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Finset (TauCeti.IdealPrimePower F) :=
  (TauCeti.primePowersLE F (n : ℝ)).filter (fun A ↦ Ideal.absNorm (A : Ideal (𝓞 F)) = n)

variable {F : Type*} [Field F] [NumberField F]

/-- Membership in `primePowerNormFiber F n`. -/
@[simp]
theorem mem_primePowerNormFiber {n : ℕ} {A : TauCeti.IdealPrimePower F} :
    A ∈ primePowerNormFiber F n ↔ Ideal.absNorm (A : Ideal (𝓞 F)) = n := by
  simp only [primePowerNormFiber, Finset.mem_filter, TauCeti.mem_normLE]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h], h⟩⟩

/-- No prime-power ideal has absolute norm `0`. -/
@[simp]
theorem primePowerNormFiber_zero : primePowerNormFiber F 0 = ∅ := by
  ext A
  simp only [mem_primePowerNormFiber, Finset.notMem_empty, iff_false]
  intro h
  have h2 : (2 : ℝ) ≤ Ideal.absNorm (A : Ideal (𝓞 F)) :=
    TauCeti.two_le_absNorm_idealPrimePower_real A
  rw [h] at h2
  norm_num at h2

/-- No prime-power ideal has absolute norm `1`. -/
@[simp]
theorem primePowerNormFiber_one : primePowerNormFiber F 1 = ∅ := by
  ext A
  simp only [mem_primePowerNormFiber, Finset.notMem_empty, iff_false]
  intro h
  have h2 : (2 : ℝ) ≤ Ideal.absNorm (A : Ideal (𝓞 F)) :=
    TauCeti.two_le_absNorm_idealPrimePower_real A
  rw [h] at h2
  norm_num at h2

/-- The `n`-th logarithmic-derivative coefficient `c_n(w) / n^s` attached to a multiplicative
ideal weight `w`. -/
def weightLogDerivCoeff (w : TauCeti.MultiplicativeIdealWeight F) (n : ℕ) (s : ℂ) : ℂ :=
  TauCeti.normCoeff F w.toIdealArithmeticFunction.vonMangoldtTransform n / (n : ℂ) ^ s

/-- The inclusive partial sum `∑_{k=0}^{⌊x⌋₊} weightLogDerivCoeff w k s`. -/
def weightLogDerivPartialSum (w : TauCeti.MultiplicativeIdealWeight F) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, weightLogDerivCoeff w k s

/-- For `0 ≤ x`, `weightLogDerivPartialSum w x s` equals the ideal summatory function of the
norm-twisted von Mangoldt transform of `w`. -/
theorem weightLogDerivPartialSum_eq_idealSummatory (w : TauCeti.MultiplicativeIdealWeight F)
    {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    weightLogDerivPartialSum w x s =
      TauCeti.idealSummatory F
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I *
          (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s)) x := by
  have h0 : 0 ≤ ⌊x⌋₊ := Nat.zero_le _
  have hfloor :
      TauCeti.idealSummatory F
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I *
          (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s)) x =
      TauCeti.idealSummatory F
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I *
          (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s)) (⌊x⌋₊ : ℝ) := by
    rw [TauCeti.idealSummatory_apply, TauCeti.idealSummatory_apply]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    exact TauCeti.normLE_eq_normLE_natFloor
      (fun I : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 F))) hx
  rw [weightLogDerivPartialSum,
    ← Finset.insert_Icc_add_one_left_eq_Icc h0,
    Finset.sum_insert (by simp), zero_add,
    weightLogDerivCoeff, ArithmeticFunction.map_zero, zero_div, zero_add,
    hfloor, TauCeti.idealSummatory_eq_sum_Icc_normCoeff, Nat.floor_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.normCoeff_mul_absNorm_cpow, weightLogDerivCoeff, Complex.cpow_neg, div_eq_mul_inv]

/-- The `n`-th Euler-logarithm coefficient
`∑_{N(A) = n} w(A) / exp(A)` over prime-power ideals `A` of absolute norm `n`. -/
def weightEulerLogCoeff (w : TauCeti.MultiplicativeIdealWeight F) (n : ℕ) : ℂ :=
  ∑ A ∈ primePowerNormFiber F n, w (A : Ideal (𝓞 F)) / (TauCeti.primePowerExponent A : ℂ)

/-- The `n`-th Euler-logarithm Dirichlet term `weightEulerLogCoeff w n / n^s`. -/
def weightEulerLogTerm (w : TauCeti.MultiplicativeIdealWeight F) (n : ℕ) (s : ℂ) : ℂ :=
  weightEulerLogCoeff w n / (n : ℂ) ^ s

/-- For `1 < n`, `weightEulerLogCoeff w n` equals `(log n)⁻¹` times the `n`-th norm coefficient
of the von Mangoldt transform of `w`. -/
private theorem weightEulerLogCoeff_eq_inv_log_mul_normCoeff
    (w : TauCeti.MultiplicativeIdealWeight F) {n : ℕ} :
    weightEulerLogCoeff w n =
      ((Real.log (n : ℝ) : ℂ))⁻¹ *
        TauCeti.normCoeff F w.toIdealArithmeticFunction.vonMangoldtTransform n := by
  classical
  rw [weightEulerLogCoeff, TauCeti.normCoeff_eq_sum_normFiber, Finset.mul_sum]
  have himg :
      (primePowerNormFiber F n).image (fun A : TauCeti.IdealPrimePower F ↦ (A : (Ideal (𝓞 F))⁰)) =
        (TauCeti.normFiber F n).filter
          (fun I : (Ideal (𝓞 F))⁰ ↦ IsPrimePow (I : Ideal (𝓞 F))) := by
    ext I
    simp only [Finset.mem_image, Finset.mem_filter, mem_primePowerNormFiber, TauCeti.mem_normFiber]
    constructor
    · rintro ⟨A, hAn, rfl⟩
      exact ⟨hAn, A.2⟩
    · rintro ⟨hIn, hpp⟩
      exact ⟨⟨I, hpp⟩, hIn, rfl⟩
  have hfilter :
      ∑ I ∈ TauCeti.normFiber F n,
        ((Real.log (n : ℝ) : ℂ))⁻¹ * w.toIdealArithmeticFunction.vonMangoldtTransform I =
      ∑ I ∈ (TauCeti.normFiber F n).filter
          (fun I : (Ideal (𝓞 F))⁰ ↦ IsPrimePow (I : Ideal (𝓞 F))),
        ((Real.log (n : ℝ) : ℂ))⁻¹ * w.toIdealArithmeticFunction.vonMangoldtTransform I := by
    refine (Finset.sum_filter_of_ne fun I _ hne ↦ ?_).symm
    by_contra hnot
    apply hne
    rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
      TauCeti.IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hnot,
      mul_zero, mul_zero]
  rw [hfilter, ← himg,
    Finset.sum_image (fun A _ B _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAn : Ideal.absNorm (A : Ideal (𝓞 F)) = n := mem_primePowerNormFiber.mp hA
  have hlog_n : Real.log (n : ℝ) =
      (TauCeti.primePowerExponent A : ℝ) *
        Real.log (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℝ) := by
    rw [← hAn, TauCeti.absNorm_eq_absNorm_primePowerBase_pow, Nat.cast_pow, Real.log_pow]
  have hlog_base_ne :
      (Real.log (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have h2 : (2 : ℝ) ≤ Ideal.absNorm (TauCeti.primePowerBase A).asIdeal :=
      TauCeti.two_le_absNorm_asIdeal_real (TauCeti.primePowerBase A)
    exact (Real.log_pos (by linarith)).ne'
  have hexp_ne : (TauCeti.primePowerExponent A : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.primePowerExponent_pos A).ne'
  rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
    TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    TauCeti.IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
      (TauCeti.prime_primePowerBase A) (TauCeti.primePowerExponent_pos A)
      (TauCeti.primePowerBase_pow_primePowerExponent A),
    hlog_n, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hexp_ne, hlog_base_ne]

/-- The key prime-power regrouping identity: each Euler-logarithm Dirichlet term is
`invLogWeight n` times the corresponding logarithmic-derivative Dirichlet term. -/
theorem weightEulerLogTerm_eq_invLogWeight_mul (w : TauCeti.MultiplicativeIdealWeight F)
    (n : ℕ) (s : ℂ) :
    weightEulerLogTerm w n s = invLogWeight n * weightLogDerivCoeff w n s := by
  by_cases hn : 1 < n
  · rw [weightEulerLogTerm, weightEulerLogCoeff_eq_inv_log_mul_normCoeff w,
      invLogWeight_of_one_lt hn, weightLogDerivCoeff, mul_div_assoc]
  · have hle : n = 0 ∨ n = 1 := by omega
    rcases hle with rfl | rfl
    · simp [weightEulerLogTerm, weightEulerLogCoeff]
    · simp [weightEulerLogTerm, weightEulerLogCoeff]

/-- Summing `weightEulerLogTerm w n s` over `0 ≤ n ≤ ⌊X⌋₊` recovers the Euler-logarithm sum over
`TauCeti.primePowersLE F X` for `0 ≤ X`. -/
theorem sum_Icc_weightEulerLogTerm_eq_primePowersLE (w : TauCeti.MultiplicativeIdealWeight F)
    {X : ℝ} (hX : 0 ≤ X) (s : ℂ) :
    ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, weightEulerLogTerm w n s =
      ∑ A ∈ TauCeti.primePowersLE F X,
        w (A : Ideal (𝓞 F)) /
          ((TauCeti.primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 F)) : ℂ) ^ s) := by
  have hmaps : ∀ A ∈ TauCeti.primePowersLE F X,
      Ideal.absNorm (A : Ideal (𝓞 F)) ∈ Finset.Icc 0 ⌊X⌋₊ := fun A hA ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ((TauCeti.mem_normLE
      (fun B : TauCeti.IdealPrimePower F ↦ Ideal.absNorm (B : Ideal (𝓞 F)))).mp hA)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : (n : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hX)
  have hfilt :
      (TauCeti.primePowersLE F X).filter
          (fun A : TauCeti.IdealPrimePower F ↦ Ideal.absNorm (A : Ideal (𝓞 F)) = n) =
        primePowerNormFiber F n := by
    ext A
    simp only [Finset.mem_filter, TauCeti.mem_normLE, mem_primePowerNormFiber]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hn_le, h⟩⟩
  rw [hfilt, weightEulerLogTerm, weightEulerLogCoeff, Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [mem_primePowerNormFiber.mp hA, div_div]

/-- Summing `weightEulerLogTerm w n s` over `⌈x⌉₊ ≤ n ≤ ⌊X⌋₊` recovers the Euler-logarithm sum
over prime-power ideals with absolute norm in `[x, X]` for `0 ≤ x ≤ X`. -/
theorem sum_Icc_weightEulerLogTerm_between (w : TauCeti.MultiplicativeIdealWeight F)
    {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (s : ℂ) :
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊X⌋₊, weightEulerLogTerm w n s =
      ∑ A ∈ (TauCeti.primePowersLE F X).filter
          (fun A : TauCeti.IdealPrimePower F ↦ x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ)),
        w (A : Ideal (𝓞 F)) /
          ((TauCeti.primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 F)) : ℂ) ^ s) := by
  have hmaps : ∀ A ∈ (TauCeti.primePowersLE F X).filter
      (fun A : TauCeti.IdealPrimePower F ↦ x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ)),
      Ideal.absNorm (A : Ideal (𝓞 F)) ∈ Finset.Icc ⌈x⌉₊ ⌊X⌋₊ := by
    intro A hA
    obtain ⟨hAX, hxA⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hxA, Nat.le_floor ((TauCeti.mem_normLE
      (fun B : TauCeti.IdealPrimePower F ↦ Ideal.absNorm (B : Ideal (𝓞 F)))).mp hAX)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hxn, hnX⟩ := Finset.mem_Icc.mp hn
  have hxn_real : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr hxn)
  have hnX_real : (n : ℝ) ≤ X :=
    (Nat.cast_le.mpr hnX).trans (Nat.floor_le (hx.trans hxX))
  have hfilt :
      ((TauCeti.primePowersLE F X).filter
          (fun A : TauCeti.IdealPrimePower F ↦ x ≤ (Ideal.absNorm (A : Ideal (𝓞 F)) : ℝ))).filter
          (fun A : TauCeti.IdealPrimePower F ↦ Ideal.absNorm (A : Ideal (𝓞 F)) = n) =
        primePowerNormFiber F n := by
    ext A
    simp only [Finset.mem_filter, TauCeti.mem_normLE, mem_primePowerNormFiber]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by rw [h]; exact hnX_real, by rw [h]; exact hxn_real⟩, h⟩⟩
  rw [hfilt, weightEulerLogTerm, weightEulerLogCoeff, Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [mem_primePowerNormFiber.mp hA, div_div]

end PrimePowerRegrouping

/-! ### 5. The pole oscillation function `heckePoleOscillation` -/

/-- The pole oscillation kernel `-(1 - n ^ (1 + I * t₀ - s)) / (1 + I * t₀ - s)` measuring the
oscillation of a simple pole at `1 + I * t₀` against `n ^ (-s)`. -/
def heckePoleOscillation (t₀ : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  -(1 - (n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)) / (1 + Complex.I * (t₀ : ℂ) - s)

/-- Alternative numerator form `(n ^ (1 + I * t₀ - s) - 1) / (1 + I * t₀ - s)` of
`heckePoleOscillation`. -/
theorem heckePoleOscillation_eq_sub_one_div (t₀ : ℝ) (n : ℕ) (s : ℂ) :
    heckePoleOscillation t₀ n s =
      ((n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s) - 1) / (1 + Complex.I * (t₀ : ℂ) - s) := by
  rw [heckePoleOscillation, neg_sub]

/-- On a vertical line segment `verticalLineSegment K` avoiding `t₀`, `heckePoleOscillation t₀ n`
is continuous for every `n ≥ 1`. -/
theorem continuousOn_heckePoleOscillation {t₀ : ℝ} {K : Set ℝ} (ht₀ : t₀ ∉ K) {n : ℕ}
    (hn : 1 ≤ n) :
    ContinuousOn (heckePoleOscillation t₀ n) (verticalLineSegment K) := by
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnum : Continuous (fun s : ℂ ↦ -(1 - (n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s))) := by
    refine Continuous.neg (continuous_const.sub ?_)
    have hdiff : Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)) :=
      (differentiable_const _ |>.sub differentiable_id).const_cpow (Or.inl hn_ne)
    exact hdiff.continuous
  have hden : Continuous (fun s : ℂ ↦ 1 + Complex.I * (t₀ : ℂ) - s) :=
    continuous_const.sub continuous_id
  refine hnum.continuousOn.div hden.continuousOn fun s hs ↦ ?_
  obtain ⟨t, htK, rfl⟩ := hs
  intro heq
  have hI : Complex.I * ((t₀ : ℂ) - (t : ℂ)) = 0 := by
    linear_combination heq
  have hsub : (t₀ : ℂ) - (t : ℂ) = 0 :=
    (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  have ht_eq : t₀ = t := by
    exact_mod_cast sub_eq_zero.mp hsub
  exact ht₀ (ht_eq ▸ htK)

/-- A compact set `K ⊂ ℝ` avoiding `t₀` stays at strictly positive distance from `1 + I * t₀`
along `verticalLineSegment K`. -/
theorem exists_pos_le_norm_one_add_I_mul_sub {t₀ : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (ht₀ : t₀ ∉ K) :
    ∃ c > 0, ∀ s ∈ verticalLineSegment K, c ≤ ‖1 + Complex.I * (t₀ : ℂ) - s‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hcomp : IsCompact (verticalLineSegment K) := isCompact_verticalLineSegment hK
    have hne : (verticalLineSegment K).Nonempty := hKne.image _
    have hcont : ContinuousOn (fun s : ℂ ↦ ‖1 + Complex.I * (t₀ : ℂ) - s‖)
        (verticalLineSegment K) :=
      (continuous_const.sub continuous_id).norm.continuousOn
    obtain ⟨s₀, hs₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
    refine ⟨‖1 + Complex.I * (t₀ : ℂ) - s₀‖, ?_, fun s hs ↦ hmin hs⟩
    refine norm_pos_iff.mpr ?_
    obtain ⟨t, htK, rfl⟩ := hs₀
    intro heq
    have hI : Complex.I * ((t₀ : ℂ) - (t : ℂ)) = 0 := by
      linear_combination heq
    have hsub : (t₀ : ℂ) - (t : ℂ) = 0 :=
      (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    have ht_eq : t₀ = t := by
      exact_mod_cast sub_eq_zero.mp hsub
    exact ht₀ (ht_eq ▸ htK)

/-- Uniform bound `‖heckePoleOscillation t₀ n s‖ ≤ 2 / c` on `verticalLineSegment K` whenever
`c ≤ ‖1 + I * t₀ - s‖` and `n ≥ 1`. -/
theorem norm_heckePoleOscillation_le {t₀ : ℝ} {K : Set ℝ} {c : ℝ} (hc : 0 < c)
    (hdist : ∀ s ∈ verticalLineSegment K, c ≤ ‖1 + Complex.I * (t₀ : ℂ) - s‖)
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ∈ verticalLineSegment K) :
    ‖heckePoleOscillation t₀ n s‖ ≤ 2 / c := by
  have hre_s : s.re = 1 := re_eq_one_of_mem_verticalLineSegment hs
  have hre_exp : (1 + Complex.I * (t₀ : ℂ) - s).re = 0 := by
    simp [hre_s]
  have hcpow : ‖(n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), hre_exp, Real.rpow_zero]
  have hnum : ‖1 - (n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)‖ ≤ 2 := by
    calc ‖1 - (n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)‖
        ≤ ‖(1 : ℂ)‖ + ‖(n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hcpow]; norm_num
  rw [heckePoleOscillation, norm_div, norm_neg]
  calc ‖1 - (n : ℂ) ^ (1 + Complex.I * (t₀ : ℂ) - s)‖ / ‖1 + Complex.I * (t₀ : ℂ) - s‖
      ≤ 2 / ‖1 + Complex.I * (t₀ : ℂ) - s‖ :=
        div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / c := div_le_div_of_nonneg_left (by norm_num) hc (hdist s hs)

/-- Uniform convergence to `0` of `invLogWeight N * heckePoleOscillation t₀ N s` on
`verticalLineSegment K` for compact `K` with `t₀ ∉ K`. -/
theorem tendstoUniformlyOn_invLogWeight_mul_heckePoleOscillation {t₀ : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (ht₀ : t₀ ∉ K) :
    TendstoUniformlyOn
      (fun N s ↦ invLogWeight N * heckePoleOscillation t₀ N s)
      (fun _ ↦ 0) Filter.atTop (verticalLineSegment K) := by
  obtain ⟨c, hc, hdist⟩ := exists_pos_le_norm_one_add_I_mul_sub hK ht₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbound_tend :
      Filter.Tendsto (fun N : ℕ ↦ ‖invLogWeight N‖ * (2 / c)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_invLogWeight.norm).mul_const (2 / c)
  filter_upwards [(tendsto_order.mp hbound_tend).2 ε hε, Filter.eventually_ge_atTop 1]
    with N hN hN1 s hs
  rw [dist_eq_norm, zero_sub, norm_neg, norm_mul]
  calc ‖invLogWeight N‖ * ‖heckePoleOscillation t₀ N s‖
      ≤ ‖invLogWeight N‖ * (2 / c) :=
        mul_le_mul_of_nonneg_left (norm_heckePoleOscillation_le hc hdist hN1 hs) (norm_nonneg _)
    _ < ε := hN

/-- Removable singularity of `heckePoleOscillation t₀ n` at `s = 1 + I * t₀`: the punctured limit
as `s → 1 + I * t₀` is `Real.log n`. -/
theorem tendsto_heckePoleOscillation_at_pole (t₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (heckePoleOscillation t₀ n)
      (nhdsWithin (1 + Complex.I * (t₀ : ℂ)) {1 + Complex.I * (t₀ : ℂ)}ᶜ)
      (nhds (Real.log (n : ℝ) : ℂ)) := by
  set p : ℂ := 1 + Complex.I * (t₀ : ℂ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hderiv :
      HasDerivAt (fun w : ℂ ↦ (n : ℂ) ^ w) ((n : ℂ) ^ (0 : ℂ) * Complex.log (n : ℂ)) 0 :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hn_ne)).hasDerivAt
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_zero, one_mul, hlog] at hderiv
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hmap : Filter.Tendsto (fun s : ℂ ↦ p - s) (nhdsWithin p {p}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun s : ℂ ↦ p - s) p :=
        continuousAt_const.sub continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      exact sub_ne_zero.mpr (Ne.symm hs)
  have hcomp := hslope.comp hmap
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [Function.comp_apply, slope_def_field, sub_zero, Complex.cpow_zero,
    heckePoleOscillation_eq_sub_one_div, p]

end NumberField.HeckeAnalytic
