/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.MultiplicativeSumG

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Summation-by-Parts Asymptotics for the Montgomery–Vaughan Large-Sieve Denominator

This module establishes the exact Abel summation identity, monotonicity transfer, zero-integral
concavity partial-fraction telescoping lower bound, and asymptotic regime closure (`y / q ≥ 2500`)
for the Montgomery–Vaughan weighted arithmetic large-sieve denominator `mvSieveDenom q N Z`
(Montgomery & Vaughan 1973, *Mathematika* 20, §4, pp. 125–127).

## Mathematical overview

1. **Positivity, boundary evaluations, and `N`-antitonicity**:
   `mvSieveDenom_of_lt_one`, `mvSieveDenom_one_right`, `mvSieveDenom_nonneg`,
   `mvSieveDenom_ge_first_term`, `mvSieveDenom_pos`, and `mvSieveDenom_anti_N`.
2. **Exact Abel summation, comparison, and totient scaling**:
   `mvSieveDenom_step_totientSumG` computes the discrete differences of `totientSumG q`,
   `mvSieveDenom_eq_abel_sum` expresses `mvSieveDenom q N Z` via summation by parts against the
   positive decreasing weights `(N + (3 / 2) * m * Z)⁻¹`, `abel_mvSieveDenom_ge` transfers any
   pointwise lower bound on `totientSumG q`, and `totient_div_mul_mvSieveDenom_one_le` deduces
   `((φ(q) : ℝ) / q) * mvSieveDenom 1 N Z ≤ mvSieveDenom q N Z` from the coprime totient scaling
   inequality for `totientSumG`.
3. **Zero-integral concavity partial-fraction telescoping**:
   `log_succ_div_mul_inv_ge_telescoping` uses strict concavity of `Real.log` on `(0, ∞)` to bound
   `Real.log ((m + 1) / m) * (N + A * m)⁻¹` from below by an exact telescoping logarithmic
   difference, yielding the closed-form lower bound `mvSieveDenom_one_ge_closed_form` for `Z ≥ 40`.
4. **Master asymptotic Brun–Titchmarsh bound (`y / q ≥ 2500`) and truncation sharpness**:
   `mvSieveDenom_one_ge_half_log_linear`, `mvSieveDenom_large_u_sieve_bound`, and
   `large_u_brunTitchmarsh_from_totientSumG` prove
   `Z / 2 + 1 + (mvSieveDenom q N Z)⁻¹ < 2 * y / (φ(q) * Real.log (y / q))` throughout the entire
   asymptotic range `y / q ≥ 2500` at `Z = ⌊√(2 (y / q) / 3)⌋₊`. Finally,
   `mvSieveDenom_bounded_Z_no_log_saving` and `mvSieveDenom_linear_Z_no_log_saving` establish that
   both bounded (`Z = 1`) and linear (`Z = N`) truncations lose the `log N` saving, confirming the
   order-of-magnitude optimality of `Z = Θ(√N)`.

## Main declarations

* `ProgressionSieve.mvSieveDenom_of_lt_one`, `mvSieveDenom_one_right`, `mvSieveDenom_nonneg`,
  `mvSieveDenom_ge_first_term`, `mvSieveDenom_pos`, `mvSieveDenom_anti_N`.
* `ProgressionSieve.mvSieveDenom_step_totientSumG`, `mvSieveDenom_eq_abel_sum`,
  `abel_mvSieveDenom_ge`, `totient_div_mul_mvSieveDenom_one_le`.
* `ProgressionSieve.log_succ_div_mul_inv_ge_telescoping`, `mvSieveDenom_one_ge_closed_form`,
  `mvSieveDenom_one_ge_half_log_linear`.
* `ProgressionSieve.mvSieveDenom_large_u_sieve_bound`, `large_u_brunTitchmarsh_from_totientSumG`,
  `mvSieveDenom_bounded_Z_no_log_saving`, `mvSieveDenom_linear_Z_no_log_saving`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### 1. Boundary Evaluations, Positivity, and Parameter Monotonicity -/

private lemma da_totientSumG_def (q : ℕ) (z : ℝ) :
    totientSumG q z = ∑ d ∈ coprimeSqfreeSupport q z, (Nat.totient d : ℝ)⁻¹ := rfl

private lemma da_mvSieveDenom_def (q : ℕ) (N Z : ℝ) :
    mvSieveDenom q N Z = ∑ d ∈ coprimeSqfreeSupport q Z,
      ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹ := rfl

private lemma da_coprimeSqfreeSupport_floor (q : ℕ) (z : ℝ) :
    coprimeSqfreeSupport q (⌊z⌋₊ : ℝ) = coprimeSqfreeSupport q z := by
  ext d
  rw [mem_coprimeSqfreeSupport_iff, mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]

private lemma da_coprimeSqfreeSupport_zero (q : ℕ) : coprimeSqfreeSupport q 0 = ∅ := by
  ext d
  rw [mem_coprimeSqfreeSupport_iff]
  simp only [Nat.floor_zero, Finset.notMem_empty, iff_false]
  omega

private lemma da_totientSumG_zero (q : ℕ) : totientSumG q 0 = 0 := by
  rw [da_totientSumG_def, da_coprimeSqfreeSupport_zero, Finset.sum_empty]

private lemma da_Icc_insert_right {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma da_notMem_Icc_succ (a b : ℕ) : b + 1 ∉ Finset.Icc a b := by
  simp only [Finset.mem_Icc]
  omega

private lemma da_weight_denom_pos {N Z : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (m : ℕ) :
    0 < N + (3 / 2 : ℝ) * (m : ℝ) * Z := by
  linarith [show 0 ≤ (3 / 2 : ℝ) * (m : ℝ) * Z by positivity]

private lemma da_weight_diff_nonneg {N Z : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (m : ℕ) :
    0 ≤ (N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ (da_weight_denom_pos hN hZ m) (by linarith))

/-- When `Z < 1`, the support `coprimeSqfreeSupport q Z` is empty and `mvSieveDenom q N Z = 0`. -/
theorem mvSieveDenom_of_lt_one (q : ℕ) (N : ℝ) {Z : ℝ} (hZ : Z < 1) :
    mvSieveDenom q N Z = 0 := by
  rw [da_mvSieveDenom_def]
  have hsupp : coprimeSqfreeSupport q Z = ∅ := by
    ext d
    rw [mem_coprimeSqfreeSupport_iff]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨⟨hd1, hdZ⟩, _, _⟩
    rcases lt_or_ge Z 0 with hneg | _
    · have hfl : ⌊Z⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    · have hfl : ⌊Z⌋₊ = 0 := Nat.floor_eq_zero.mpr hZ
      omega
  rw [hsupp, Finset.sum_empty]

/-- At `Z = 1`, only `d = 1` contributes to `mvSieveDenom q N 1`, yielding `(N + 3 / 2)⁻¹`. -/
theorem mvSieveDenom_one_right (q : ℕ) (N : ℝ) :
    mvSieveDenom q N 1 = (N + 3 / 2)⁻¹ := by
  rw [da_mvSieveDenom_def]
  have hsupp : coprimeSqfreeSupport q 1 = {1} := by
    ext d
    rw [mem_coprimeSqfreeSupport_iff, Finset.mem_singleton]
    rw [show ⌊(1 : ℝ)⌋₊ = 1 by norm_num]
    refine ⟨fun h ↦ by omega, ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, Nat.coprime_one_left q⟩
  rw [hsupp, Finset.sum_singleton, Nat.totient_one]
  norm_num

/-- Nonnegativity `0 ≤ mvSieveDenom q N Z` for `0 < N` and `0 ≤ Z`. -/
theorem mvSieveDenom_nonneg (q : ℕ) {N Z : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) :
    0 ≤ mvSieveDenom q N Z := by
  rw [da_mvSieveDenom_def]
  refine Finset.sum_nonneg (fun d _ ↦ ?_)
  have hphi : (0 : ℝ) ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
  have hden : 0 ≤ N + (3 / 2 : ℝ) * (d : ℝ) * Z := (da_weight_denom_pos hN hZ d).le
  positivity

/-- The `d = 1` summand bounds `mvSieveDenom q N Z` from below whenever `0 < N` and `1 ≤ Z`. -/
theorem mvSieveDenom_ge_first_term (q : ℕ) {N Z : ℝ} (hN : 0 < N) (hZ : 1 ≤ Z) :
    (N + (3 / 2 : ℝ) * Z)⁻¹ ≤ mvSieveDenom q N Z := by
  rw [da_mvSieveDenom_def]
  have hmem : 1 ∈ coprimeSqfreeSupport q Z := by
    rw [mem_coprimeSqfreeSupport_iff]
    exact ⟨⟨le_rfl, Nat.le_floor (by exact_mod_cast hZ)⟩, squarefree_one, Nat.coprime_one_left q⟩
  have hle := Finset.single_le_sum
    (f := fun d : ℕ ↦ ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹)
    (fun d _ ↦ by
      have hphi : (0 : ℝ) ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
      have hden : 0 ≤ N + (3 / 2 : ℝ) * (d : ℝ) * Z :=
        (da_weight_denom_pos hN (by linarith) d).le
      positivity)
    hmem
  simpa [Nat.totient_one] using hle

/-- Strict positivity `0 < mvSieveDenom q N Z` whenever `0 < N` and `1 ≤ Z`. -/
theorem mvSieveDenom_pos (q : ℕ) {N Z : ℝ} (hN : 0 < N) (hZ : 1 ≤ Z) :
    0 < mvSieveDenom q N Z :=
  lt_of_lt_of_le (inv_pos.mpr (by linarith)) (mvSieveDenom_ge_first_term q hN hZ)

/-- Antitonicity of `mvSieveDenom q N Z` in the interval length parameter `N > 0` for `0 ≤ Z`. -/
theorem mvSieveDenom_anti_N (q : ℕ) {N₁ N₂ Z : ℝ}
    (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂) (hZ : 0 ≤ Z) :
    mvSieveDenom q N₂ Z ≤ mvSieveDenom q N₁ Z := by
  rw [da_mvSieveDenom_def, da_mvSieveDenom_def]
  refine Finset.sum_le_sum (fun d hd ↦ ?_)
  rw [mem_coprimeSqfreeSupport_iff] at hd
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd.1.1))
  have hden₁ : 0 < N₁ + (3 / 2 : ℝ) * (d : ℝ) * Z := da_weight_denom_pos hN₁ hZ d
  exact inv_anti₀ (mul_pos hphi_pos hden₁)
    (mul_le_mul_of_nonneg_left (by linarith) hphi_pos.le)

/-! ### 2. Exact Abel Summation Identity, Monotonicity Comparison, and Totient Scaling -/

private lemma da_coprimeSqfreeSupport_succ (q k : ℕ) :
    coprimeSqfreeSupport q ((k + 1 : ℕ) : ℝ) =
      if Squarefree (k + 1) ∧ Nat.Coprime (k + 1) q then
        insert (k + 1) (coprimeSqfreeSupport q (k : ℝ))
      else
        coprimeSqfreeSupport q (k : ℝ) := by
  ext d
  split_ifs with hk
  · simp only [Finset.mem_insert, mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    refine ⟨fun ⟨⟨hd1, hdle⟩, hsq, hcop⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hdle with rfl | hdlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd1, Nat.lt_succ_iff.mp hdlt⟩, hsq, hcop⟩
    · rintro (rfl | ⟨⟨hd1, hdle⟩, hsq, hcop⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hk.1, hk.2⟩
      · exact ⟨⟨hd1, by omega⟩, hsq, hcop⟩
  · simp only [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
    refine ⟨fun ⟨⟨hd1, hdle⟩, hsq, hcop⟩ ↦ ?_, fun ⟨⟨hd1, hdle⟩, hsq, hcop⟩ ↦ ?_⟩
    · rcases eq_or_lt_of_le hdle with rfl | hdlt
      · exact False.elim (hk ⟨hsq, hcop⟩)
      · exact ⟨⟨hd1, Nat.lt_succ_iff.mp hdlt⟩, hsq, hcop⟩
    · exact ⟨⟨hd1, by omega⟩, hsq, hcop⟩

private lemma da_notMem_coprimeSqfreeSupport_self_succ (q k : ℕ) :
    k + 1 ∉ coprimeSqfreeSupport q (k : ℝ) := by
  rw [mem_coprimeSqfreeSupport_iff, Nat.floor_natCast]
  omega

/-- Discrete first difference of `totientSumG q` at any positive integer `m ≥ 1`. -/
theorem mvSieveDenom_step_totientSumG (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    totientSumG q (m : ℝ) - totientSumG q ((m - 1 : ℕ) : ℝ) =
      if Squarefree m ∧ Nat.Coprime m q then (Nat.totient m : ℝ)⁻¹ else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 1 - 1 = k by omega, da_totientSumG_def, da_totientSumG_def,
    da_coprimeSqfreeSupport_succ]
  split_ifs with hk
  · rw [Finset.sum_insert (da_notMem_coprimeSqfreeSupport_self_succ q k)]
    ring
  · ring

private lemma da_abel_sum_nat (q : ℕ) (w : ℕ → ℝ) (M : ℕ) :
    ∑ d ∈ coprimeSqfreeSupport q (M : ℝ), (Nat.totient d : ℝ)⁻¹ * w d =
      (∑ m ∈ Finset.Icc 1 (M - 1), totientSumG q (m : ℝ) * (w m - w (m + 1))) +
        totientSumG q (M : ℝ) * w M := by
  induction M with
  | zero =>
    simp [da_coprimeSqfreeSupport_zero, da_totientSumG_zero]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.zero_add, Nat.sub_self, Nat.cast_one]
      rw [show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty, zero_add, da_totientSumG_def,
        Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d hd ↦ ?_)
      rw [mem_coprimeSqfreeSupport_iff, Nat.floor_one] at hd
      have hd1 : d = 1 := by omega
      subst hd1
      rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
      have hsub1 : j + 1 + 1 - 1 = j + 1 := by omega
      have hsub2 : j + 1 - 1 = j := by omega
      rw [da_coprimeSqfreeSupport_succ, hsub1, da_Icc_insert_right (by omega),
        Finset.sum_insert (da_notMem_Icc_succ 1 j)]
      rw [hsub2] at ih
      have hstep := mvSieveDenom_step_totientSumG q (m := j + 1 + 1) (by omega)
      rw [hsub1] at hstep
      split_ifs at hstep ⊢ with hsqcop
      · have hG : totientSumG q ((j + 1 + 1 : ℕ) : ℝ) =
            totientSumG q ((j + 1 : ℕ) : ℝ) + (Nat.totient (j + 1 + 1) : ℝ)⁻¹ := by linarith
        rw [Finset.sum_insert (da_notMem_coprimeSqfreeSupport_self_succ q (j + 1)), ih, hG]
        ring
      · have hG : totientSumG q ((j + 1 + 1 : ℕ) : ℝ) = totientSumG q ((j + 1 : ℕ) : ℝ) := by
          linarith
        rw [ih, hG]
        ring

/-- Exact summation-by-parts (Abel summation) representation of `mvSieveDenom q N Z` in terms of
the coprime totient summatory function `totientSumG q` (Montgomery & Vaughan 1973, §4, p. 126). -/
theorem mvSieveDenom_eq_abel_sum (q : ℕ) (N Z : ℝ) :
    mvSieveDenom q N Z =
      (∑ m ∈ Finset.Icc 1 (⌊Z⌋₊ - 1), totientSumG q (m : ℝ) *
          ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
        totientSumG q (⌊Z⌋₊ : ℝ) * (N + (3 / 2 : ℝ) * (⌊Z⌋₊ : ℝ) * Z)⁻¹ := by
  rw [da_mvSieveDenom_def, ← da_coprimeSqfreeSupport_floor]
  have hcongr : ∑ d ∈ coprimeSqfreeSupport q (⌊Z⌋₊ : ℝ),
        ((Nat.totient d : ℝ) * (N + (3 / 2 : ℝ) * (d : ℝ) * Z))⁻¹ =
      ∑ d ∈ coprimeSqfreeSupport q (⌊Z⌋₊ : ℝ),
        (Nat.totient d : ℝ)⁻¹ * (N + (3 / 2 : ℝ) * (d : ℝ) * Z)⁻¹ :=
    Finset.sum_congr rfl (fun _ _ ↦ mul_inv _ _)
  rw [hcongr, da_abel_sum_nat q (fun m : ℕ ↦ (N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹) ⌊Z⌋₊]
  congr 1
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  push_cast
  rfl

/-- Abel monotonicity comparison: because `(N + (3 / 2) * m * Z)⁻¹` is positive and decreasing in
`m`, any pointwise lower bound `L m ≤ totientSumG q (m : ℝ)` on `1 ≤ m ≤ ⌊Z⌋₊` transfers directly
to a lower bound on `mvSieveDenom q N Z`. -/
theorem abel_mvSieveDenom_ge {q : ℕ} {N Z : ℝ} (hN : 0 < N) (hZ : 1 ≤ Z)
    {L : ℕ → ℝ} (hL : ∀ m ∈ Finset.Icc 1 ⌊Z⌋₊, L m ≤ totientSumG q (m : ℝ)) :
    (∑ m ∈ Finset.Icc 1 (⌊Z⌋₊ - 1), L m *
        ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
      L ⌊Z⌋₊ * (N + (3 / 2 : ℝ) * (⌊Z⌋₊ : ℝ) * Z)⁻¹ ≤ mvSieveDenom q N Z := by
  rw [mvSieveDenom_eq_abel_sum]
  have hM1 : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
  have hZ0 : 0 ≤ Z := by linarith
  have hsum : ∑ m ∈ Finset.Icc 1 (⌊Z⌋₊ - 1), L m *
          ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹) ≤
      ∑ m ∈ Finset.Icc 1 (⌊Z⌋₊ - 1), totientSumG q (m : ℝ) *
          ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹) := by
    refine Finset.sum_le_sum (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    exact mul_le_mul_of_nonneg_right (hL m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩))
      (da_weight_diff_nonneg hN hZ0 m)
  have hlast := mul_le_mul_of_nonneg_right (hL ⌊Z⌋₊ (Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩))
    (inv_nonneg.mpr (da_weight_denom_pos hN hZ0 ⌊Z⌋₊).le)
  linarith

/-- Unconditional totient scaling for `mvSieveDenom`: for all `q : ℕ`, `0 < N`, and `1 ≤ Z`,
`((φ(q) : ℝ) / q) * mvSieveDenom 1 N Z ≤ mvSieveDenom q N Z` (combining
`totient_div_mul_totientSumG_one_le` with Abel summation; Montgomery & Vaughan 1973, Lemma 4 and
§4). -/
theorem totient_div_mul_mvSieveDenom_one_le {q : ℕ} {N Z : ℝ}
    (hN : 0 < N) (hZ : 1 ≤ Z) :
    ((Nat.totient q : ℝ) / (q : ℝ)) * mvSieveDenom 1 N Z ≤ mvSieveDenom q N Z := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Nat.totient_zero, Nat.cast_zero, zero_div, zero_mul]
    exact mvSieveDenom_nonneg 0 hN (by linarith)
  · have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hscale := totient_div_mul_totientSumG_one_le hq
    have h_eq := mvSieveDenom_eq_abel_sum 1 N Z
    have h_cmp := abel_mvSieveDenom_ge (q := q) hN hZ
      (L := fun m : ℕ ↦ ((Nat.totient q : ℝ) / (q : ℝ)) * totientSumG 1 (m : ℝ))
      (fun m _ ↦ hscale (m : ℝ))
    calc ((Nat.totient q : ℝ) / (q : ℝ)) * mvSieveDenom 1 N Z
        = (∑ m ∈ Finset.Icc 1 (⌊Z⌋₊ - 1),
            (((Nat.totient q : ℝ) / (q : ℝ)) * totientSumG 1 (m : ℝ)) *
              ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
          (((Nat.totient q : ℝ) / (q : ℝ)) * totientSumG 1 (⌊Z⌋₊ : ℝ)) *
            (N + (3 / 2 : ℝ) * (⌊Z⌋₊ : ℝ) * Z)⁻¹ := by
          rw [h_eq, mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
          · ring
      _ ≤ mvSieveDenom q N Z := h_cmp

/-! ### 3. Zero-Integral Concavity Partial-Fraction Bound and Closed-Form Tail Telescoping -/

/-- Concavity partial-fraction lower bound: by concavity of `Real.log` on `(0, ∞)`, for all
`0 < N`, `0 ≤ A`, and `1 ≤ m`, the weighted discrete logarithmic step
`Real.log ((m + 1) / m) * (N + A * m)⁻¹` dominates an exact telescoping difference
`N⁻¹ * (Real.log ((m + 1) / m) - Real.log ((N + A * (m + 1)) / (N + A * m)))` without requiring
integral comparison. -/
theorem log_succ_div_mul_inv_ge_telescoping {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A)
    {m : ℕ} (hm : 1 ≤ m) :
    N⁻¹ *
      (Real.log (((m : ℝ) + 1) / (m : ℝ)) -
        Real.log ((N + A * ((m : ℝ) + 1)) / (N + A * (m : ℝ)))) ≤
      Real.log (((m : ℝ) + 1) / (m : ℝ)) * (N + A * (m : ℝ))⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hden_pos : 0 < N + A * (m : ℝ) := by linarith [mul_nonneg hA hm_pos.le]
  set θ : ℝ := A * (m : ℝ) / (N + A * (m : ℝ))
  set x : ℝ := (m : ℝ)⁻¹
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hA hm_pos.le) hden_pos.le
  have h1θ : 0 ≤ 1 - θ := by
    have hsub : 1 - θ = N / (N + A * (m : ℝ)) := by
      dsimp [θ]
      field_simp [hden_pos.ne']
      ring
    exact hsub ▸ div_nonneg hN.le hden_pos.le
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr (by linarith [inv_pos.mpr hm_pos] : 0 < 1 + x))
    h1θ hθ0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have hcomb_arg : (1 - θ) * 1 + θ * (1 + x) = (N + A * ((m : ℝ) + 1)) / (N + A * (m : ℝ)) := by
    dsimp [θ, x]
    field_simp [hm_pos.ne', hden_pos.ne']
    ring
  have h1x_eq : 1 + x = ((m : ℝ) + 1) / (m : ℝ) := by
    dsimp [x]
    field_simp [hm_pos.ne']
  rw [hcomb_arg, h1x_eq] at hconc
  have hcoef : N⁻¹ - (N + A * (m : ℝ))⁻¹ = N⁻¹ * θ := by
    dsimp [θ]
    field_simp [hN.ne', hden_pos.ne']
    ring
  have hmul_conc := mul_le_mul_of_nonneg_left hconc (inv_nonneg.mpr hN.le)
  rw [← mul_assoc, ← hcoef, sub_mul] at hmul_conc
  linarith

private lemma da_reverse_abel_tail (w : ℕ → ℝ) {M : ℕ} (hM : 20 ≤ M) :
    (∑ m ∈ Finset.Icc 20 (M - 1),
      (Real.log ((m : ℝ) + 1) + (985 / 1000 : ℝ)) * (w m - w (m + 1))) +
      (Real.log ((M : ℝ) + 1) + (985 / 1000 : ℝ)) * w M =
    (Real.log 21 + (985 / 1000 : ℝ)) * w 20 +
      ∑ m ∈ Finset.Icc 21 M, Real.log (((m : ℝ) + 1) / (m : ℝ)) * w m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction k with
  | zero =>
    rw [show Finset.Icc 20 (20 + 0 - 1) = ∅ by simp, show Finset.Icc 21 (20 + 0) = ∅ by simp,
      Finset.sum_empty, Finset.sum_empty, zero_add, add_zero]
    norm_num
  | succ j ih =>
    have hsub1 : 20 + (j + 1) - 1 = 20 + j := by omega
    have hIcc1 : Finset.Icc 20 (20 + j) = insert (20 + j) (Finset.Icc 20 (20 + j - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 20 + j ∉ Finset.Icc 20 (20 + j - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsub1, hIcc1, Finset.sum_insert hnot1, ← Nat.add_assoc 20 j 1,
      da_Icc_insert_right (by omega : 21 ≤ 20 + j + 1),
      Finset.sum_insert (da_notMem_Icc_succ 21 (20 + j))]
    rw [Nat.add_assoc 20 j 1]
    have hm_pos : (0 : ℝ) < ((20 + (j + 1) : ℕ) : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((20 + (j + 1) : ℕ) : ℝ) + 1 := by positivity
    have hcast_eq : ((20 + j : ℕ) : ℝ) + 1 = ((20 + (j + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    have hlog_div :
        Real.log ((((20 + (j + 1) : ℕ) : ℝ) + 1) / ((20 + (j + 1) : ℕ) : ℝ)) =
          Real.log (((20 + (j + 1) : ℕ) : ℝ) + 1) -
            Real.log (((20 + j : ℕ) : ℝ) + 1) := by
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', hcast_eq]
    rw [hlog_div]
    have hexp_step :
        (Real.log (((20 + j : ℕ) : ℝ) + 1) + 985 / 1000) * (w (20 + j) - w (20 + (j + 1))) +
          (Real.log (((20 + (j + 1) : ℕ) : ℝ) + 1) + 985 / 1000) * w (20 + (j + 1)) =
        (Real.log (((20 + j : ℕ) : ℝ) + 1) + 985 / 1000) * w (20 + j) +
          (Real.log (((20 + (j + 1) : ℕ) : ℝ) + 1) -
            Real.log (((20 + j : ℕ) : ℝ) + 1)) * w (20 + (j + 1)) := by ring
    linarith [ih, hexp_step]

private lemma da_telescope_log_sum {N Z : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) {M : ℕ} (hM : 20 ≤ M) :
    ∑ m ∈ Finset.Icc 21 M,
      (Real.log (((m : ℝ) + 1) / (m : ℝ)) -
        Real.log
          ((N + (3 / 2 : ℝ) * Z * ((m : ℝ) + 1)) /
            (N + (3 / 2 : ℝ) * Z * (m : ℝ)))) =
      Real.log
        ((((M : ℝ) + 1) / 21) *
          ((N + (63 / 2 : ℝ) * Z) / (N + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction k with
  | zero =>
    rw [show Finset.Icc 21 (20 + 0) = ∅ by simp, Finset.sum_empty]
    have hden : 0 < N + (63 / 2 : ℝ) * Z := by linarith
    have harg :
        ((((20 + 0 : ℕ) : ℝ) + 1) / 21) *
          ((N + (63 / 2 : ℝ) * Z) /
            (N + (3 / 2 : ℝ) * Z * (((20 + 0 : ℕ) : ℝ) + 1))) = 1 := by
      push_cast
      rw [show N + (3 / 2 : ℝ) * Z * (20 + 1) = N + (63 / 2 : ℝ) * Z by ring]
      field_simp [hden.ne']
      norm_num
    rw [harg, Real.log_one]
  | succ j ih =>
    rw [← Nat.add_assoc 20 j 1, da_Icc_insert_right (by omega : 21 ≤ 20 + j + 1),
      Finset.sum_insert (da_notMem_Icc_succ 21 (20 + j)), ih, Nat.add_assoc 20 j 1]
    set m : ℕ := 20 + (j + 1)
    have hm_eq : ((20 + j : ℕ) : ℝ) + 1 = (m : ℝ) := by
      dsimp [m]
      push_cast
      ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      dsimp [m]
      positivity
    have hd_m : 0 < N + (3 / 2 : ℝ) * Z * (m : ℝ) := by positivity
    have hd_m1 : 0 < N + (3 / 2 : ℝ) * Z * ((m : ℝ) + 1) := by positivity
    have hq1_pos :
        0 < ((m : ℝ) / 21) * ((N + (63 / 2 : ℝ) * Z) / (N + (3 / 2 : ℝ) * Z * (m : ℝ))) := by
      positivity
    have hq2_pos : 0 < ((m : ℝ) + 1) / (m : ℝ) := by positivity
    have hq3_pos :
        0 < (N + (3 / 2 : ℝ) * Z * ((m : ℝ) + 1)) / (N + (3 / 2 : ℝ) * Z * (m : ℝ)) := by
      positivity
    rw [hm_eq]
    have hcomb1 := (Real.log_mul hq1_pos.ne' hq2_pos.ne').symm
    have hcomb2 := (Real.log_div (mul_pos hq1_pos hq2_pos).ne' hq3_pos.ne').symm
    have h_alg :
        ((((m : ℝ) / 21) * ((N + (63 / 2 : ℝ) * Z) / (N + (3 / 2 : ℝ) * Z * (m : ℝ)))) *
            (((m : ℝ) + 1) / (m : ℝ))) /
          ((N + (3 / 2 : ℝ) * Z * ((m : ℝ) + 1)) / (N + (3 / 2 : ℝ) * Z * (m : ℝ))) =
        (((m : ℝ) + 1) / 21) *
          ((N + (63 / 2 : ℝ) * Z) / (N + (3 / 2 : ℝ) * Z * ((m : ℝ) + 1))) := by
      field_simp [hm_pos.ne', hd_m.ne', hd_m1.ne']
    linarith [hcomb1, hcomb2, congrArg Real.log h_alg]

/-- Unconditional closed-form lower bound on `mvSieveDenom 1 N Z` for `0 < N` and `40 ≤ Z`
obtained by combining `abel_mvSieveDenom_ge` with `log_add_985_le_totientSumG_one` (`m ≥ 20`),
reverse summation by parts on `20 ≤ m ≤ ⌊Z⌋₊`, and concavity partial-fraction telescoping on
`21 ≤ m ≤ ⌊Z⌋₊` (Montgomery & Vaughan 1973, §4, pp. 126–127). -/
theorem mvSieveDenom_one_ge_closed_form {N Z : ℝ} (hN : 0 < N) (hZ : 40 ≤ Z) :
    (∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) *
        ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
      (Real.log 21 + (985 / 1000 : ℝ)) * (N + 30 * Z)⁻¹ +
      N⁻¹ * Real.log ((((⌊Z⌋₊ : ℝ) + 1) / 21) *
        ((N + (63 / 2 : ℝ) * Z) / (N + (3 / 2 : ℝ) * Z * ((⌊Z⌋₊ : ℝ) + 1)))) ≤
      mvSieveDenom 1 N Z := by
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hM40 : 40 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
  set w : ℕ → ℝ := fun m ↦ (N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹
  set L : ℕ → ℝ := fun m ↦
    if m ≤ 19 then totientSumG 1 (m : ℝ) else Real.log ((m : ℝ) + 1) + (985 / 1000 : ℝ)
  have hL_le : ∀ m ∈ Finset.Icc 1 ⌊Z⌋₊, L m ≤ totientSumG 1 (m : ℝ) := by
    intro m _
    dsimp [L]
    split_ifs with hm19
    · exact le_rfl
    · exact log_add_985_le_totientSumG_one (by omega)
  have h_abel := abel_mvSieveDenom_ge (q := 1) hN hZ1 hL_le
  have hsplit : Finset.Icc 1 (⌊Z⌋₊ - 1) = Finset.Icc (1 : ℕ) 19 ∪ Finset.Icc 20 (⌊Z⌋₊ - 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) 19) (Finset.Icc 20 (⌊Z⌋₊ - 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  have h_wstep : ∀ m : ℕ,
      (N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹ =
        w m - w (m + 1) := fun m ↦ by
    dsimp [w]
    push_cast
    rfl
  have h_sum_split :
      (∑ m ∈ Finset.Icc 1 (⌊Z⌋₊ - 1), L m *
          ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
        L ⌊Z⌋₊ * (N + (3 / 2 : ℝ) * (⌊Z⌋₊ : ℝ) * Z)⁻¹ =
      (∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) * (w m - w (m + 1))) +
        ((∑ m ∈ Finset.Icc 20 (⌊Z⌋₊ - 1),
          (Real.log ((m : ℝ) + 1) + (985 / 1000 : ℝ)) * (w m - w (m + 1))) +
          (Real.log ((⌊Z⌋₊ : ℝ) + 1) + (985 / 1000 : ℝ)) * w ⌊Z⌋₊) := by
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ m ∈ Finset.Icc (1 : ℕ) 19, L m *
            ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹) =
        ∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) * (w m - w (m + 1)) := by
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      rw [h_wstep]
      dsimp [L]
      simp only [hm.2, ↓reduceIte]
    have hs2 : ∑ m ∈ Finset.Icc 20 (⌊Z⌋₊ - 1), L m *
            ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹) =
        ∑ m ∈ Finset.Icc 20 (⌊Z⌋₊ - 1),
          (Real.log ((m : ℝ) + 1) + (985 / 1000 : ℝ)) * (w m - w (m + 1)) := by
      refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      have hnot19 : ¬ m ≤ 19 := by omega
      rw [h_wstep]
      dsimp [L]
      simp only [hnot19, ↓reduceIte]
    have hLM : L ⌊Z⌋₊ = Real.log ((⌊Z⌋₊ : ℝ) + 1) + (985 / 1000 : ℝ) := by
      have hnotM : ¬ ⌊Z⌋₊ ≤ 19 := by omega
      dsimp [L]
      simp only [hnotM, ↓reduceIte]
    rw [hs1, hs2, hLM]
    dsimp [w]
    ring
  rw [h_sum_split, da_reverse_abel_tail w (by omega)] at h_abel
  have h_tel_sum :
      N⁻¹ * Real.log ((((⌊Z⌋₊ : ℝ) + 1) / 21) *
        ((N + (63 / 2 : ℝ) * Z) / (N + (3 / 2 : ℝ) * Z * ((⌊Z⌋₊ : ℝ) + 1)))) ≤
      ∑ m ∈ Finset.Icc 21 ⌊Z⌋₊, Real.log (((m : ℝ) + 1) / (m : ℝ)) * w m := by
    rw [← da_telescope_log_sum hN hZ0 (by omega), Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    have hstep := log_succ_div_mul_inv_ge_telescoping hN (by linarith : 0 ≤ (3 / 2 : ℝ) * Z)
      (m := m) (by omega)
    have hw_eq : (N + ((3 / 2 : ℝ) * Z) * (m : ℝ))⁻¹ = w m := by
      dsimp [w]
      ring_nf
    rwa [hw_eq] at hstep
  have hw20 : w 20 = (N + 30 * Z)⁻¹ := by
    dsimp [w]
    norm_num
  have hpref_eq : ∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) *
        ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹) =
      ∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) * (w m - w (m + 1)) :=
    Finset.sum_congr rfl (fun m _ ↦ by rw [h_wstep])
  rw [hw20, ← hpref_eq] at h_abel
  linarith [h_abel, h_tel_sum]

/-! ### 4. Explicit Prefix Moments, Rational Logarithm Bounds, and Asymptotic Regime (`u ≥ 2500`) -/

private lemma da_not_sqfree_of_sq_dvd {p n : ℕ} (hp : p.Prime) (hdvd : p * p ∣ n) :
    ¬ Squarefree n :=
  fun hsq ↦ hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))

private lemma da_sqfree_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) ∧ Nat.totient (p * q) = (p - 1) * (q - 1) := by
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr (fun h ↦ hne ((hq.dvd_iff_eq hp.ne_one).mp h).symm)
  exact ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq.squarefree⟩,
    by rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]⟩

private lemma da_mem_supp19_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 19) :
    p ∈ coprimeSqfreeSupport 1 19 := by
  rw [mem_coprimeSqfreeSupport_iff, show ⌊(19 : ℝ)⌋₊ = 19 by norm_num]
  exact ⟨⟨hp.one_le, hle⟩, hp.squarefree, Nat.coprime_one_right p⟩

private lemma da_mem_supp19_of_mul_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hle : p * q ≤ 19) :
    p * q ∈ coprimeSqfreeSupport 1 19 := by
  rw [mem_coprimeSqfreeSupport_iff, show ⌊(19 : ℝ)⌋₊ = 19 by norm_num]
  exact ⟨⟨Nat.mul_pos hp.pos hq.pos, hle⟩, (da_sqfree_mul_primes hp hq hne).1,
    Nat.coprime_one_right _⟩

private lemma da_coprimeSqfreeSupport_19 :
    coprimeSqfreeSupport 1 19 = {1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19} := by
  ext d
  constructor
  · intro hd
    rw [mem_coprimeSqfreeSupport_iff, show ⌊(19 : ℝ)⌋₊ = 19 by norm_num] at hd
    rcases hd with ⟨⟨hd1, hd19⟩, hsq, _⟩
    have hnot4 : ¬ 4 ∣ d := fun h ↦ da_not_sqfree_of_sq_dvd Nat.prime_two h hsq
    have hnot9 : ¬ 9 ∣ d := fun h ↦ da_not_sqfree_of_sq_dvd Nat.prime_three h hsq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [mem_coprimeSqfreeSupport_iff, show ⌊(19 : ℝ)⌋₊ = 19 by norm_num]
      exact ⟨⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_right 1⟩
    · exact da_mem_supp19_of_prime Nat.prime_two (by omega)
    · exact da_mem_supp19_of_prime Nat.prime_three (by omega)
    · exact da_mem_supp19_of_prime (by norm_num) (by omega)
    · exact da_mem_supp19_of_mul_primes 2 3 Nat.prime_two Nat.prime_three (by decide) (by omega)
    · exact da_mem_supp19_of_prime (by norm_num) (by omega)
    · exact da_mem_supp19_of_mul_primes 2 5 Nat.prime_two (by norm_num) (by decide) (by omega)
    · exact da_mem_supp19_of_prime (by norm_num) (by omega)
    · exact da_mem_supp19_of_prime (by norm_num) (by omega)
    · exact da_mem_supp19_of_mul_primes 2 7 Nat.prime_two (by norm_num) (by decide) (by omega)
    · exact da_mem_supp19_of_mul_primes 3 5 Nat.prime_three (by norm_num) (by decide) (by omega)
    · exact da_mem_supp19_of_prime (by norm_num) (by omega)
    · exact da_mem_supp19_of_prime (by norm_num) (by omega)

private lemma da_coprimeSqfreeSupport_20 :
    coprimeSqfreeSupport 1 20 = coprimeSqfreeSupport 1 19 := by
  have h20 : ¬ Squarefree 20 := da_not_sqfree_of_sq_dvd Nat.prime_two (by decide)
  have hstep := da_coprimeSqfreeSupport_succ 1 19
  norm_num at hstep
  simp only [h20, ↓reduceIte] at hstep
  exact hstep

private lemma da_totient_small_lo :
    Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧ Nat.totient 5 = 4 ∧
      Nat.totient 6 = 2 ∧ Nat.totient 7 = 6 ∧ Nat.totient 10 = 4 := by
  refine ⟨Nat.totient_one, Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
    Nat.totient_prime (by norm_num), ?_, Nat.totient_prime (by norm_num), ?_⟩
  · exact (da_sqfree_mul_primes Nat.prime_two Nat.prime_three (by decide)).2
  · exact (da_sqfree_mul_primes Nat.prime_two (by norm_num : Nat.Prime 5) (by decide)).2

private lemma da_totient_small_hi :
    Nat.totient 11 = 10 ∧ Nat.totient 13 = 12 ∧ Nat.totient 14 = 6 ∧
      Nat.totient 15 = 8 ∧ Nat.totient 17 = 16 ∧ Nat.totient 19 = 18 := by
  refine ⟨Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), ?_, ?_,
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)⟩
  · exact (da_sqfree_mul_primes Nat.prime_two (by norm_num : Nat.Prime 7) (by decide)).2
  · exact (da_sqfree_mul_primes Nat.prime_three (by norm_num : Nat.Prime 5) (by decide)).2

private lemma da_sum_totient_19 (g : ℕ → ℕ → ℝ) :
    ∑ d ∈ coprimeSqfreeSupport 1 19, g d (Nat.totient d) =
      g 1 1 + g 2 1 + g 3 2 + g 5 4 + g 6 2 + g 7 6 + g 10 4 + g 11 10 + g 13 12 +
        g 14 6 + g 15 8 + g 17 16 + g 19 18 := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h10⟩ := da_totient_small_lo
  obtain ⟨h11, h13, h14, h15, h17, h19⟩ := da_totient_small_hi
  rw [da_coprimeSqfreeSupport_19]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, h1, h2, h3, h5, h6, h7, h10, h11, h13, h14, h15, h17,
    h19]
  ring

private lemma da_G1_eval_19 : totientSumG 1 19 = 3067 / 720 := by
  rw [da_totientSumG_def, da_sum_totient_19 (fun _ t ↦ (t : ℝ)⁻¹)]
  norm_num

private lemma da_G1_eval_20 : totientSumG 1 20 = 3067 / 720 := by
  rw [da_totientSumG_def, da_coprimeSqfreeSupport_20, ← da_totientSumG_def, da_G1_eval_19]

private lemma da_S1_eval_19 :
    ∑ d ∈ coprimeSqfreeSupport 1 19, (d : ℝ) * (Nat.totient d : ℝ)⁻¹ = 15067 / 720 := by
  rw [da_sum_totient_19 (fun d t ↦ (d : ℝ) * (t : ℝ)⁻¹)]
  norm_num

private lemma da_S2_eval_19 :
    ∑ d ∈ coprimeSqfreeSupport 1 19, (d : ℝ) ^ 2 * (Nat.totient d : ℝ)⁻¹ = 138247 / 720 := by
  rw [da_sum_totient_19 (fun d t ↦ (d : ℝ) ^ 2 * (t : ℝ)⁻¹)]
  norm_num

private lemma da_log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) :
    1 - x⁻¹ ≤ Real.log x := by
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hle
  linarith

private lemma da_log_five_bounds :
    (7 * 0.6931471803 - 3 / 125) / 3 < Real.log 5 ∧
      Real.log 5 < (7 * 0.6931471808 - 3 / 128) / 3 := by
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h_eq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, show (125 : ℝ) = (5 : ℝ) ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    ring
  have h_ub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128 / 125)
  have h_lb := da_log_ge_one_sub_inv (by norm_num : (0 : ℝ) < 128 / 125)
  exact ⟨by linarith, by linarith⟩

private lemma da_log_three_bounds :
    (4 * 0.6931471803 + (7 * 0.6931471803 - 3 / 125) / 3 + 1 / 81) / 4 < Real.log 3 ∧
      Real.log 3 < (4 * 0.6931471808 + (7 * 0.6931471808 - 3 / 128) / 3 + 1 / 80) / 4 := by
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  obtain ⟨h5_lo, h5_hi⟩ := da_log_five_bounds
  have h_eq : Real.log (81 / 80 : ℝ) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (81 : ℝ) = (3 : ℝ) ^ 4 by norm_num, show (80 : ℝ) = (2 : ℝ) ^ 4 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  have h_ub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 81 / 80)
  have h_lb := da_log_ge_one_sub_inv (by norm_num : (0 : ℝ) < 81 / 80)
  exact ⟨by linarith, by linarith⟩

private lemma da_rational_log_estimates :
    (1 / 2 : ℝ) * Real.log 6 < 89592 / 100000 ∧
      Real.log 21 < 30447 / 10000 ∧
      (2295 / 10000 : ℝ) < Real.log (307 / 244 : ℝ) ∧
      (4162 / 10000 : ℝ) < Real.log (185 / 122 : ℝ) ∧
      Real.log ((3 / 2 : ℝ) * (5 / 2 : ℝ) ^ 8) < 7737 / 1000 := by
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  obtain ⟨h5_lo, h5_hi⟩ := da_log_five_bounds
  obtain ⟨h3_lo, h3_hi⟩ := da_log_three_bounds
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h7_hi : Real.log 7 < 194604 / 100000 := by
    have h49 : Real.log (49 / 48 : ℝ) = 2 * Real.log 7 - 4 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num, show (48 : ℝ) = (2 : ℝ) ^ 4 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      ring
    have hub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 48)
    linarith
  have h21 : Real.log 21 = Real.log 3 + Real.log 7 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h_mid : Real.log (307 / 244 : ℝ) =
      Real.log 5 - 2 * Real.log 2 + Real.log (307 / 305 : ℝ) := by
    rw [show (307 / 244 : ℝ) = (5 / (2 : ℝ) ^ 2) * (307 / 305 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  have h_mid_lb := da_log_ge_one_sub_inv (by norm_num : (0 : ℝ) < 307 / 305)
  have h_end : Real.log (185 / 122 : ℝ) =
      Real.log 3 - Real.log 2 + Real.log (185 / 183 : ℝ) := by
    rw [show (185 / 122 : ℝ) = (3 / 2 : ℝ) * (185 / 183 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h_end_lb := da_log_ge_one_sub_inv (by norm_num : (0 : ℝ) < 185 / 183)
  have h_anchor : Real.log ((3 / 2 : ℝ) * (5 / 2 : ℝ) ^ 8) =
      Real.log 3 + 8 * Real.log 5 - 9 * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
    ring
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma da_log_piecewise_secant {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ 1 / 61) :
    (if r ≤ 1 / 122 then (2295 / 10000 : ℝ) * (122 * r)
      else (2295 / 10000 : ℝ) * (2 - 122 * r) + (4162 / 10000 : ℝ) * (122 * r - 1)) ≤
      Real.log (1 + (63 / 2 : ℝ) * r) := by
  obtain ⟨_, _, h_mid_lo, h_end_lo, _⟩ := da_rational_log_estimates
  split_ifs with hhalf
  · have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 307 / 244))
      (by linarith : 0 ≤ 1 - 122 * r) (by positivity : 0 ≤ 122 * r) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    rw [show (1 - 122 * r) * 1 + (122 * r) * (307 / 244 : ℝ) = 1 + (63 / 2 : ℝ) * r by ring]
      at hconc
    nlinarith
  · have hhalf' : 1 / 122 < r := not_le.mp hhalf
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 307 / 244))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 185 / 122))
      (by linarith : 0 ≤ 2 - 122 * r) (by linarith : 0 ≤ 122 * r - 1) (by ring)
    simp only [smul_eq_mul] at hconc
    rw [show (2 - 122 * r) * (307 / 244 : ℝ) + (122 * r - 1) * (185 / 122 : ℝ) =
      1 + (63 / 2 : ℝ) * r by ring] at hconc
    have hm1 : (2295 / 10000 : ℝ) * (2 - 122 * r) ≤ (2 - 122 * r) * Real.log (307 / 244 : ℝ) := by
      nlinarith
    have hm2 : (4162 / 10000 : ℝ) * (122 * r - 1) ≤ (122 * r - 1) * Real.log (185 / 122 : ℝ) := by
      nlinarith
    linarith

private lemma da_prefix_function_lb {N Z : ℝ} (hN : 0 < N) (hZ0 : 0 ≤ Z)
    (hr : Z / N ≤ 1 / 61) :
    (2 / 25 : ℝ) + (19 / 5 : ℝ) * (Z / N) ≤
      N * ((∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) *
            ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
          (Real.log 21 + (985 / 1000 : ℝ)) * (N + 30 * Z)⁻¹) +
        Real.log (1 + (63 / 2 : ℝ) * (Z / N)) - Real.log 21 - (1 / 2 : ℝ) * Real.log 6 := by
  obtain ⟨hlog6_hi, hlog21_hi, _, _, _⟩ := da_rational_log_estimates
  set r : ℝ := Z / N
  have hr0 : 0 ≤ r := div_nonneg hZ0 hN.le
  set w : ℕ → ℝ := fun m ↦ (N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹
  have hab20 := da_abel_sum_nat 1 w 20
  norm_num at hab20
  rw [da_coprimeSqfreeSupport_20, da_G1_eval_20] at hab20
  have hw20 : w 20 = (N + 30 * Z)⁻¹ := by
    dsimp [w]
    norm_num
  set C : ℝ := (3067 / 720 : ℝ) - (Real.log 21 + (985 / 1000 : ℝ))
  have hsum_w :
      N * ((∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) *
            ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹)) +
          (Real.log 21 + (985 / 1000 : ℝ)) * (N + 30 * Z)⁻¹) =
      N * (∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹ * w d) -
        N * (C * (N + 30 * Z)⁻¹) := by
    have hcongr :
        ∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) *
            ((N + (3 / 2 : ℝ) * (m : ℝ) * Z)⁻¹ - (N + (3 / 2 : ℝ) * ((m : ℝ) + 1) * Z)⁻¹) =
        ∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) * (w m - w (m + 1)) := by
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      dsimp [w]
      push_cast
      rfl
    rw [hcongr]
    rw [hw20] at hab20
    have h_lin : ∑ m ∈ Finset.Icc (1 : ℕ) 19, totientSumG 1 (m : ℝ) * (w m - w (m + 1)) =
        (∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹ * w d) -
          (3067 / 720 : ℝ) * (N + 30 * Z)⁻¹ := by linarith [hab20]
    rw [h_lin]
    dsimp [C]
    ring
  rw [hsum_w]
  have hZ_eq : Z = N * r := by
    dsimp [r]
    field_simp [hN.ne']
  have h_quad_each :
      ∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹ *
          (1 - (3 / 2 : ℝ) * (d : ℝ) * r + (9 / 4 : ℝ) * (d : ℝ) ^ 2 * r ^ 2 / (179 / 122 : ℝ)) ≤
      N * ∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹ * w d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd ↦ ?_)
    rw [mem_coprimeSqfreeSupport_iff, show ⌊(19 : ℝ)⌋₊ = 19 by norm_num] at hd
    have hd19 : (d : ℝ) ≤ 19 := by exact_mod_cast hd.1.2
    have hNw : N * ((Nat.totient d : ℝ)⁻¹ * w d) =
        (Nat.totient d : ℝ)⁻¹ * (1 + (3 / 2 : ℝ) * (d : ℝ) * r)⁻¹ := by
      dsimp [w]
      rw [hZ_eq]
      have hden_pos : 0 < 1 + (3 / 2 : ℝ) * (d : ℝ) * r := by positivity
      field_simp [hN.ne', hden_pos.ne']
    rw [hNw]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    set x : ℝ := (3 / 2 : ℝ) * (d : ℝ) * r
    have hx_max : 1 + x ≤ 179 / 122 := by
      dsimp [x]
      nlinarith
    have hx1_pos : 0 < 1 + x := by positivity
    have hprod_le : (1 + x) * (1 - x + x ^ 2 / (179 / 122 : ℝ)) ≤ 1 := by
      have hid : (1 + x) * (1 - x + x ^ 2 / (179 / 122 : ℝ)) =
          1 - x ^ 2 * ((179 / 122 : ℝ) - (1 + x)) / (179 / 122 : ℝ) := by ring
      have hnn := div_nonneg (mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 179 / 122 - (1 + x)))
        (by norm_num : (0 : ℝ) ≤ 179 / 122)
      linarith
    have hle_inv : 1 - x + x ^ 2 / (179 / 122 : ℝ) ≤ (1 + x)⁻¹ := by
      calc 1 - x + x ^ 2 / (179 / 122 : ℝ)
          = ((1 + x) * (1 - x + x ^ 2 / (179 / 122 : ℝ))) * (1 + x)⁻¹ := by
            field_simp [hx1_pos.ne']
        _ ≤ 1 * (1 + x)⁻¹ := mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hx1_pos.le)
        _ = (1 + x)⁻¹ := one_mul _
    have hsq_x : x ^ 2 = (9 / 4 : ℝ) * (d : ℝ) ^ 2 * r ^ 2 := by
      dsimp [x]
      ring
    rwa [hsq_x] at hle_inv
  have h_sum_eval :
      ∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹ *
          (1 - (3 / 2 : ℝ) * (d : ℝ) * r + (9 / 4 : ℝ) * (d : ℝ) ^ 2 * r ^ 2 / (179 / 122 : ℝ)) =
      (3067 / 720 : ℝ) - (15067 / 480 : ℝ) * r + (8433067 / 28640 : ℝ) * r ^ 2 := by
    have h1 := da_G1_eval_19
    rw [da_totientSumG_def] at h1
    have hexp :
        ∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹ *
            (1 - (3 / 2 : ℝ) * (d : ℝ) * r + (9 / 4 : ℝ) * (d : ℝ) ^ 2 * r ^ 2 / (179 / 122 : ℝ)) =
        (∑ d ∈ coprimeSqfreeSupport 1 19, (Nat.totient d : ℝ)⁻¹) -
          (3 / 2 : ℝ) * r * (∑ d ∈ coprimeSqfreeSupport 1 19, (d : ℝ) * (Nat.totient d : ℝ)⁻¹) +
          ((9 / 4 : ℝ) / (179 / 122 : ℝ)) * r ^ 2 *
            (∑ d ∈ coprimeSqfreeSupport 1 19, (d : ℝ) ^ 2 * (Nat.totient d : ℝ)⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hexp, h1, da_S1_eval_19, da_S2_eval_19]
    ring
  rw [h_sum_eval] at h_quad_each
  have hC_lo : (2299 / 10000 : ℝ) < C := by
    dsimp [C]
    linarith
  have h_w20_sec :
      N * (C * (N + 30 * Z)⁻¹) ≤ C - (2299 / 10000 : ℝ) * (1830 / 91 : ℝ) * r := by
    have h1_30 : 0 < 1 + 30 * r := by positivity
    have hNw20 : N * (C * (N + 30 * Z)⁻¹) = C * (1 + 30 * r)⁻¹ := by
      rw [hZ_eq]
      field_simp [hN.ne', h1_30.ne']
    rw [hNw20]
    have h_inv_ub : (1 + 30 * r)⁻¹ ≤ 1 - (1830 / 91 : ℝ) * r := by
      have hid : (1 + 30 * r) * (1 - (1830 / 91 : ℝ) * r) =
          1 + (54900 / 91 : ℝ) * r * ((1 / 61 : ℝ) - r) := by ring
      have hge1 : 1 ≤ (1 + 30 * r) * (1 - (1830 / 91 : ℝ) * r) := by
        have hnn := mul_nonneg (by positivity : 0 ≤ (54900 / 91 : ℝ) * r)
          (by linarith : 0 ≤ (1 / 61 : ℝ) - r)
        linarith
      calc (1 + 30 * r)⁻¹ = 1 * (1 + 30 * r)⁻¹ := (one_mul _).symm
        _ ≤ ((1 + 30 * r) * (1 - (1830 / 91 : ℝ) * r)) * (1 + 30 * r)⁻¹ :=
          mul_le_mul_of_nonneg_right hge1 (inv_nonneg.mpr h1_30.le)
        _ = 1 - (1830 / 91 : ℝ) * r := by field_simp [h1_30.ne']
    linarith [mul_le_mul_of_nonneg_left h_inv_ub (by linarith : 0 ≤ C),
      mul_le_mul_of_nonneg_right hC_lo.le (by positivity : 0 ≤ (1830 / 91 : ℝ) * r)]
  have hC_cancel : (3067 / 720 : ℝ) - C - Real.log 21 = 985 / 1000 := by
    dsimp [C]
    ring
  have h_lg_sec := da_log_piecewise_secant hr0 hr
  split_ifs at h_lg_sec with hhalf
  · have hsos1 :
        0 ≤ ((8908 / 100000 : ℝ) - (2 / 25 : ℝ)) +
          (-(15067 / 480 : ℝ) + (2299 / 10000 : ℝ) * (1830 / 91 : ℝ) +
            (2295 / 10000 : ℝ) * 122 - (19 / 5 : ℝ)) * r + (8433067 / 28640 : ℝ) * r ^ 2 := by
      nlinarith [sq_nonneg (r - (4 / 1000 : ℝ))]
    linarith [h_quad_each, h_w20_sec, hC_cancel, h_lg_sec, hlog6_hi, hsos1]
  · have hsos2 :
        0 ≤ ((8908 / 100000 : ℝ) + 2 * (2295 / 10000 : ℝ) - (4162 / 10000 : ℝ) - (2 / 25 : ℝ)) +
          (-(15067 / 480 : ℝ) + (2299 / 10000 : ℝ) * (1830 / 91 : ℝ) +
            122 * ((4162 / 10000 : ℝ) - (2295 / 10000 : ℝ)) - (19 / 5 : ℝ)) * r +
          (8433067 / 28640 : ℝ) * r ^ 2 := by
      nlinarith [sq_nonneg (r - (132 / 10000 : ℝ))]
    linarith [h_quad_each, h_w20_sec, hC_cancel, h_lg_sec, hlog6_hi, hsos2]

private lemma da_s_ge_40_and_ratio {u : ℝ} (hu : 2500 ≤ u) :
    (40 : ℝ) ≤ Real.sqrt (2 * u / 3) ∧
      (⌊Real.sqrt (2 * u / 3)⌋₊ : ℝ) / (u + 1) ≤ 1 / 61 := by
  set s : ℝ := Real.sqrt (2 * u / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * u / 3 := Real.sq_sqrt (by positivity)
  have hs40 : (40 : ℝ) ≤ s := by
    dsimp [s]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  refine ⟨hs40, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have hsq_ineq : (61 * s) ^ 2 ≤ (u + 1) ^ 2 := by
    calc (61 * s) ^ 2 = 3721 * s ^ 2 := by ring
      _ = 3721 * (2 * u / 3) := by rw [hs_sq]
      _ ≤ (u + 1) ^ 2 := by nlinarith
  have h61s := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith) hsq_ineq
  linarith [Nat.floor_le hs_pos.le]

/-- Explicit unconditional linear-excess lower bound on `(u + 1) * mvSieveDenom 1 (u + 1) Z` at
the optimal sifting parameter `Z = (⌊√(2 u / 3)⌋₊ : ℝ)` for every `u ≥ 2500`:
`(1 / 2) * Real.log u + 2 / 25 + (19 / 5) * (Z / (u + 1)) ≤ (u + 1) * mvSieveDenom 1 (u + 1) Z`. -/
theorem mvSieveDenom_one_ge_half_log_linear {u : ℝ} (hu : 2500 ≤ u) :
    (1 / 2 : ℝ) * Real.log u + (2 / 25 : ℝ) +
      (19 / 5 : ℝ) * ((⌊Real.sqrt (2 * u / 3)⌋₊ : ℝ) / (u + 1)) ≤
      (u + 1) * mvSieveDenom 1 (u + 1) (⌊Real.sqrt (2 * u / 3)⌋₊ : ℝ) := by
  set s : ℝ := Real.sqrt (2 * u / 3)
  set M : ℕ := ⌊s⌋₊
  set Z : ℝ := (M : ℝ)
  set N₁ : ℝ := u + 1
  have hN₁_pos : 0 < N₁ := by
    dsimp [N₁]
    linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * u / 3 := Real.sq_sqrt (by positivity)
  obtain ⟨hs40, hr_le⟩ := da_s_ge_40_and_ratio hu
  have hZ40 : (40 : ℝ) ≤ Z := by
    dsimp [Z]
    exact_mod_cast Nat.le_floor (by exact_mod_cast hs40)
  have hZ_le_s : Z ≤ s := Nat.floor_le hs_pos.le
  have hs_lt_M1 : s < (M : ℝ) + 1 := Nat.lt_floor_add_one s
  have h_closed := mvSieveDenom_one_ge_closed_form hN₁_pos hZ40
  rw [Nat.floor_natCast M] at h_closed
  have h_mul_closed := mul_le_mul_of_nonneg_left h_closed hN₁_pos.le
  have h_ratio :
      s / 2 ≤ ((M : ℝ) + 1) * N₁ / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1)) := by
    have hden_pos : 0 < N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hZ_mul : Z * ((M : ℝ) + 1) ≤ s * ((M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hZ_le_s (by positivity)
    dsimp [N₁]
    nlinarith [hs_lt_M1, hZ_mul, hs_sq]
  have hs_half_eq : s / 2 = Real.sqrt (u / 6) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc s / 2 = Real.sqrt (2 * u / 3) / Real.sqrt 4 := by rw [← h4]
      _ = Real.sqrt ((2 * u / 3) / 4) := (Real.sqrt_div (by positivity) 4).symm
      _ = Real.sqrt (u / 6) := by
        congr 1
        ring
  have h_log_arg_le :
      Real.sqrt (u / 6) * ((1 + (63 / 2 : ℝ) * (Z / N₁)) / 21) ≤
        (((M : ℝ) + 1) / 21) *
          ((N₁ + (63 / 2 : ℝ) * Z) / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1))) := by
    rw [← hs_half_eq]
    have hden_pos : 0 < N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1) := by positivity
    have hrew : (((M : ℝ) + 1) / 21) *
          ((N₁ + (63 / 2 : ℝ) * Z) / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1))) =
        (((M : ℝ) + 1) * N₁ / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1))) *
          ((1 + (63 / 2 : ℝ) * (Z / N₁)) / 21) := by field_simp [hN₁_pos.ne', hden_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h_ratio (by positivity)
  have h_log_lb : (1 / 2 : ℝ) * Real.log u - (1 / 2 : ℝ) * Real.log 6 +
        Real.log (1 + (63 / 2 : ℝ) * (Z / N₁)) - Real.log 21 ≤
      Real.log ((((M : ℝ) + 1) / 21) *
        ((N₁ + (63 / 2 : ℝ) * Z) / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1)))) := by
    have hle := Real.log_le_log (by positivity) h_log_arg_le
    have h_exp_log : Real.log (Real.sqrt (u / 6) * ((1 + (63 / 2 : ℝ) * (Z / N₁)) / 21)) =
        (1 / 2 : ℝ) * Real.log u - (1 / 2 : ℝ) * Real.log 6 +
          Real.log (1 + (63 / 2 : ℝ) * (Z / N₁)) - Real.log 21 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num)]
      ring
    linarith
  have hN_cancel : N₁ * (N₁⁻¹ * Real.log ((((M : ℝ) + 1) / 21) *
        ((N₁ + (63 / 2 : ℝ) * Z) / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1))))) =
      Real.log ((((M : ℝ) + 1) / 21) *
        ((N₁ + (63 / 2 : ℝ) * Z) / (N₁ + (3 / 2 : ℝ) * Z * ((M : ℝ) + 1)))) := by
    field_simp [hN₁_pos.ne']
  linarith [h_mul_closed, h_log_lb, hN_cancel,
    da_prefix_function_lb hN₁_pos (by linarith : 0 ≤ Z) hr_le]

/-- General unconditional asymptotic Brun–Titchmarsh sieve upper bound for any interval length
`0 < N ≤ y / q + 1` in the regime `y / q ≥ 2500` (`q ≥ 1`; Montgomery & Vaughan 1973, Theorem 2,
§4, pp. 125–127). -/
theorem mvSieveDenom_large_u_sieve_bound {q : ℕ} (hq : 1 ≤ q) {y N : ℝ}
    (hu : 2500 ≤ y / (q : ℝ)) (hN_pos : 0 < N) (hN_le : N ≤ y / (q : ℝ) + 1) :
    (⌊Real.sqrt (2 * (y / (q : ℝ)) / 3)⌋₊ : ℝ) / 2 + 1 +
      (mvSieveDenom q N (⌊Real.sqrt (2 * (y / (q : ℝ)) / 3)⌋₊ : ℝ))⁻¹ <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  set u : ℝ := y / (q : ℝ)
  set s : ℝ := Real.sqrt (2 * u / 3)
  set Z : ℝ := (⌊s⌋₊ : ℝ)
  have hq_pos_nat : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos_nat)
  have hq_div_phi : 1 ≤ (q : ℝ) / (Nat.totient q : ℝ) :=
    (one_le_div hphi_pos).mpr (by exact_mod_cast Nat.totient_le q)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * u / 3 := Real.sq_sqrt (by positivity)
  obtain ⟨hs40, hr_ub⟩ := da_s_ge_40_and_ratio hu
  have hZ40 : (40 : ℝ) ≤ Z := by
    dsimp [Z]
    exact_mod_cast Nat.le_floor (by exact_mod_cast hs40)
  have hZ_le_s : Z ≤ s := Nat.floor_le hs_pos.le
  have hs_lt_Z1 : s - 1 < Z := by linarith [show s < Z + 1 from Nat.lt_floor_add_one s]
  set L : ℝ := Real.log u
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set D_num : ℝ := (1 / 2 : ℝ) * L + (2 / 25 : ℝ) + (19 / 5 : ℝ) * (Z / (u + 1))
  have hD_num_pos : 0 < D_num := by positivity
  have hD1_lb : D_num / (u + 1) ≤ mvSieveDenom 1 (u + 1) Z := by
    rw [div_le_iff₀ (by linarith), mul_comm]
    exact mvSieveDenom_one_ge_half_log_linear hu
  have hDq_lb : ((Nat.totient q : ℝ) / (q : ℝ)) * (D_num / (u + 1)) ≤ mvSieveDenom q N Z := by
    have h1 := mul_le_mul_of_nonneg_left hD1_lb
      (div_nonneg (Nat.cast_nonneg q.totient) (Nat.cast_nonneg q))
    have h2 := totient_div_mul_mvSieveDenom_one_le (q := q)
      (by linarith : 0 < u + 1) (by linarith : 1 ≤ Z)
    linarith [mvSieveDenom_anti_N q hN_pos hN_le (by linarith : 0 ≤ Z)]
  have hDq_inv_ub :
      (mvSieveDenom q N Z)⁻¹ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * ((u + 1) / D_num) := by
    have hinv := inv_anti₀ (by positivity) hDq_lb
    rwa [show (((Nat.totient q : ℝ) / (q : ℝ)) * (D_num / (u + 1)))⁻¹ =
      ((q : ℝ) / (Nat.totient q : ℝ)) * ((u + 1) / D_num) by
      field_simp [hq_pos.ne', hphi_pos.ne', hD_num_pos.ne']] at hinv
  suffices h_one : Z / 2 + 1 + (u + 1) / D_num < 2 * u / L by
    have h_z_scale := le_mul_of_one_le_left (by linarith : 0 ≤ Z / 2 + 1) hq_div_phi
    have h_rhs_eq : ((q : ℝ) / (Nat.totient q : ℝ)) * (2 * u / L) =
        2 * y / ((Nat.totient q : ℝ) * L) := by
      dsimp [u]
      field_simp [hq_pos.ne', hphi_pos.ne', hL_pos.ne']
    linarith [mul_lt_mul_of_pos_left h_one (div_pos hq_pos hphi_pos)]
  rw [lt_div_iff₀ hL_pos]
  have h_uD : 2 * u * D_num =
      u * L + 2 * u * ((2 / 25 : ℝ) + (19 / 5 : ℝ) * (Z / (u + 1))) := by
    dsimp [D_num]
    ring
  have hexp : (Z / 2 + 1 + (u + 1) / D_num) * L * D_num = L * (Z / 2 + 1) * D_num + u * L + L := by
    field_simp [hD_num_pos.ne']
    ring
  rw [← mul_lt_mul_iff_left₀ hD_num_pos, hexp, h_uD]
  suffices h_red : L + L * (Z / 2 + 1) * D_num <
      2 * u * ((2 / 25 : ℝ) + (19 / 5 : ℝ) * (Z / (u + 1))) by linarith
  set w : ℝ := Real.sqrt s
  set v : ℝ := Real.sqrt w
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hs_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hw_pos
  have hv4 : v ^ 4 = s := by
    calc v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = s := by rw [Real.sq_sqrt hw_pos.le, Real.sq_sqrt hs_pos.le]
  have hu_v8 : u = (3 / 2 : ℝ) * v ^ 8 := by
    calc u = (3 / 2 : ℝ) * s ^ 2 := by linarith [hs_sq]
      _ = (3 / 2 : ℝ) * (v ^ 4) ^ 2 := by rw [hv4]
      _ = (3 / 2 : ℝ) * v ^ 8 := by ring
  have hv_ge : (5 / 2 : ℝ) ≤ v :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hv_pos.le (by nlinarith [hu, hu_v8])
  obtain ⟨_, _, _, _, hL_anchor⟩ := da_rational_log_estimates
  set L_ub : ℝ := (16 / 5 : ℝ) * v - 263 / 1000
  have hL_le : L ≤ L_ub := by
    have hL_split : L = Real.log ((3 / 2 : ℝ) * (5 / 2 : ℝ) ^ 8) + 8 * Real.log (2 * v / 5) := by
      dsimp [L]
      rw [hu_v8, show (3 / 2 : ℝ) * v ^ 8 = ((3 / 2 : ℝ) * (5 / 2 : ℝ) ^ 8) * (2 * v / 5) ^ 8
        by ring, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      rfl
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * v / 5), show L_ub =
      (16 / 5 : ℝ) * v - 263 / 1000 from rfl]
  have hL_ub_pos : 0 < L_ub := by linarith [show L_ub = (16 / 5 : ℝ) * v - 263 / 1000 from rfl]
  have hD_num_ub : D_num ≤ (1 / 2 : ℝ) * L_ub + 3 / 20 := by
    dsimp [D_num]
    linarith
  have hrhs_le : L + L * (Z / 2 + 1) * D_num ≤
      L_ub + L_ub * (v ^ 4 / 2 + 1) * ((1 / 2 : ℝ) * L_ub + 3 / 20) := by
    have h2 := mul_le_mul hL_le (by linarith [hZ_le_s, hv4] : Z / 2 + 1 ≤ v ^ 4 / 2 + 1)
      (by linarith) hL_ub_pos.le
    linarith [mul_le_mul h2 hD_num_ub hD_num_pos.le (by positivity)]
  have hlhs_ge : 2 * u * (2 / 25 : ℝ) + 2 * (999 / 1000 : ℝ) * (19 / 5 : ℝ) * (v ^ 4 - 1) ≤
      2 * u * ((2 / 25 : ℝ) + (19 / 5 : ℝ) * (Z / (u + 1))) := by
    have hu_ratio : (999 / 1000 : ℝ) ≤ u / (u + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hprod := mul_le_mul hu_ratio (by linarith [hs_lt_Z1, hv4] : v ^ 4 - 1 ≤ Z)
      (by linarith [hs40, hv4]) (by positivity)
    rw [show 2 * u * ((2 / 25 : ℝ) + (19 / 5 : ℝ) * (Z / (u + 1))) =
      2 * u * (2 / 25 : ℝ) + 2 * (19 / 5 : ℝ) * ((u / (u + 1)) * Z) by ring]
    linarith
  set t : ℝ := v - 5 / 2
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    linarith
  set P_tail : ℝ := (583667667 / 64000000 : ℝ) + (49096367 / 320000 : ℝ) * t +
    (143539593 / 320000 : ℝ) * t ^ 2 + (239899331 / 400000 : ℝ) * t ^ 3 +
    (1704419331 / 4000000 : ℝ) * t ^ 4 + (107363 / 625 : ℝ) * t ^ 5 +
    (986 / 25 : ℝ) * t ^ 6 + (24 / 5 : ℝ) * t ^ 7 + (6 / 25 : ℝ) * t ^ 8
  have hP_pos : 0 < P_tail := by positivity
  have hv_t : v = 5 / 2 + t := by
    dsimp [t]
    ring
  have hdiff : (2 * u * (2 / 25 : ℝ) + 2 * (999 / 1000 : ℝ) * (19 / 5 : ℝ) * (v ^ 4 - 1)) -
      (L_ub + L_ub * (v ^ 4 / 2 + 1) * ((1 / 2 : ℝ) * L_ub + 3 / 20)) = P_tail := by
    dsimp [L_ub, P_tail]
    rw [hu_v8, hv_t]
    ring
  linarith

/-- Master unconditional asymptotic Brun–Titchmarsh inequality (`y / q ≥ 2500`, `q ≥ 1`) at the
integer interval count `N = ((⌊y / q⌋₊ + 1 : ℕ) : ℝ)` and optimal truncation
`Z = (⌊√(2 (y / q) / 3)⌋₊ : ℝ)` (Montgomery & Vaughan 1973, Theorem 2, §4, pp. 125–127). -/
theorem large_u_brunTitchmarsh_from_totientSumG {q : ℕ} (hq : 1 ≤ q) {y : ℝ}
    (hu : 2500 ≤ y / (q : ℝ)) :
    (⌊Real.sqrt (2 * (y / (q : ℝ)) / 3)⌋₊ : ℝ) / 2 + 1 +
      (mvSieveDenom q ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ)
        (⌊Real.sqrt (2 * (y / (q : ℝ)) / 3)⌋₊ : ℝ))⁻¹ <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hN_pos : (0 : ℝ) < ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hN_le : ((⌊y / (q : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ y / (q : ℝ) + 1 := by
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ y / (q : ℝ))]
  exact mvSieveDenom_large_u_sieve_bound hq hu hN_pos hN_le

/-! ### 5. Truncation Sharpness: Suboptimality of `Z = 1` and `Z = N` -/

/-- Bounded truncation (`Z = 1`) loses the entire logarithmic sieve saving: for all `N ≥ 9`,
`2 * N / Real.log N < (mvSieveDenom 1 N 1)⁻¹`. -/
theorem mvSieveDenom_bounded_Z_no_log_saving {N : ℝ} (hN : 9 ≤ N) :
    2 * N / Real.log N < (mvSieveDenom 1 N 1)⁻¹ := by
  rw [mvSieveDenom_one_right, inv_inv]
  obtain ⟨h3_lo, _⟩ := da_log_three_bounds
  have hlog9 : 2 < Real.log 9 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hlogN_gt2 : 2 < Real.log N :=
    lt_of_lt_of_le hlog9 (Real.log_le_log (by norm_num) hN)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma da_totient_eq_prod_primeFactors {d : ℕ} (hd : Squarefree d) :
    (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  induction d using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact False.elim (not_squarefree_zero hd)
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    obtain ⟨p, hp_prime, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
    have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
    have hpm_not_dvd : ¬ p ∣ m := by
      rintro ⟨k, rfl⟩
      exact da_not_sqfree_of_sq_dvd hp_prime ⟨k, by ring⟩ hd
    have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hpm_not_dvd
    have hsq_pm := (Nat.squarefree_mul hcop).mp hd
    have hm_lt : m < p * m := by nlinarith [hp_prime.two_le, Nat.pos_of_ne_zero hm0]
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_prime, Nat.cast_mul,
      Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors,
      hp_prime.primeFactors, Finset.prod_singleton, ih m hm_lt hsq_pm.2,
      Nat.cast_sub hp_prime.one_le, Nat.cast_one]

private lemma da_prod_one_add_le_exp_sum (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p) :
    ∏ p ∈ S, (1 + f p) ≤ Real.exp (∑ p ∈ S, f p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons q T hqT ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Real.exp_add]
    have hfq : 0 ≤ f q := hf q (Finset.mem_cons_self q T)
    have hfT : ∀ p ∈ T, 0 ≤ f p := fun p hp ↦ hf p (Finset.mem_cons_of_mem hp)
    exact mul_le_mul (by linarith [Real.add_one_le_exp (f q)]) (ih hfT)
      (Finset.prod_nonneg (fun p hp ↦ by linarith [hfT p hp])) (Real.exp_pos (f q)).le

private lemma da_sqfree_and_pf_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨squarefree_one, by simp⟩
  | cons q T hqT ih =>
    rw [Finset.prod_cons]
    have hq_pr : q.Prime := hS q (Finset.mem_cons_self q T)
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_cons_of_mem hp)
    obtain ⟨hsq_T, hpf_T⟩ := ih hT_pr
    have hcop_qT : Nat.Coprime q (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right (fun p hp ↦ ?_)
      have hp_pr : p.Prime := hT_pr p hp
      have hne : q ≠ p := fun h ↦ hqT (h ▸ hp)
      exact hq_pr.coprime_iff_not_dvd.mpr
        (fun hdvd ↦ hne ((hp_pr.dvd_iff_eq hq_pr.ne_one).mp hdvd).symm)
    refine ⟨(Nat.squarefree_mul hcop_qT).mpr ⟨hq_pr.squarefree, hsq_T⟩, ?_⟩
    rw [Nat.Coprime.primeFactors_mul hcop_qT, hq_pr.primeFactors, hpf_T]
    ext x
    simp

private lemma da_sum_inv_mul_totient_lt_three (Z : ℝ) :
    ∑ d ∈ coprimeSqfreeSupport 1 Z, ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ < 3 := by
  set P : Finset ℕ := (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime
  have h_sub_pow :
      coprimeSqfreeSupport 1 Z ⊆ P.powerset.image (fun S : Finset ℕ ↦ ∏ p ∈ S, p) := by
    intro d hd
    rw [mem_coprimeSqfreeSupport_iff] at hd
    rw [Finset.mem_image]
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hd.2.1⟩
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd.1.1
    have hp_le_d : p ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, le_trans hp_le_d hd.1.2⟩,
      hp_prime⟩
  have h_le_img := Finset.sum_le_sum_of_subset_of_nonneg h_sub_pow
    (f := fun d : ℕ ↦ ((d : ℝ) * (Nat.totient d : ℝ))⁻¹) (fun _ _ _ ↦ by positivity)
  have h_img_le_pow :
      ∑ d ∈ P.powerset.image (fun S : Finset ℕ ↦ ∏ p ∈ S, p), ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
    refine le_trans (Finset.sum_image_le_of_nonneg (fun _ _ ↦ by positivity)) ?_
    refine Finset.sum_le_sum (fun S hS ↦ ?_)
    rw [Finset.mem_powerset] at hS
    obtain ⟨h_sqfree_S, h_pf_eq⟩ :=
      da_sqfree_and_pf_of_primes (fun p hp ↦ (Finset.mem_filter.mp (hS hp)).2)
    rw [da_totient_eq_prod_primeFactors h_sqfree_S, h_pf_eq, Nat.cast_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  rw [← Finset.prod_one_add] at h_img_le_pow
  have h_prod_exp := da_prod_one_add_le_exp_sum P (fun p ↦ ((p : ℝ) * ((p : ℝ) - 1))⁻¹)
    (fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      exact inv_nonneg.mpr (by nlinarith))
  have h_sum_primes_le_one : ∑ p ∈ P, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 1 := by
    have hP_sub : P ⊆ Finset.Icc 2 ⌊Z⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hP_sub
      (f := fun k : ℕ ↦ ((k : ℝ) * ((k : ℝ) - 1))⁻¹) (fun k hk _ ↦ by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        exact inv_nonneg.mpr (by nlinarith))
    have htel : ∀ M : ℕ, ∑ k ∈ Finset.Icc 2 M, ((k : ℝ) * ((k : ℝ) - 1))⁻¹ ≤ 1 := by
      intro M
      rcases lt_or_ge M 2 with hM2 | hM2
      · have h_emp : Finset.Icc 2 M = ∅ := by
          ext k
          simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [h_emp, Finset.sum_empty]
        norm_num
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM2
        clear hM2
        have h_eq : ∑ k ∈ Finset.Icc 2 (2 + m), ((k : ℝ) * ((k : ℝ) - 1))⁻¹ =
            1 - ((2 + m : ℕ) : ℝ)⁻¹ := by
          induction m with
          | zero => norm_num
          | succ r ihr =>
            rw [← Nat.add_assoc 2 r 1, da_Icc_insert_right (by omega : 2 ≤ 2 + r + 1),
              Finset.sum_insert (da_notMem_Icc_succ 2 (2 + r)), ihr, Nat.add_assoc 2 r 1]
            have hk1 : (0 : ℝ) < ((2 + r : ℕ) : ℝ) := by positivity
            have hk2 : (0 : ℝ) < ((2 + (r + 1) : ℕ) : ℝ) := by positivity
            have hcast_r : ((2 + (r + 1) : ℕ) : ℝ) - 1 = ((2 + r : ℕ) : ℝ) := by
              push_cast
              ring
            rw [hcast_r]
            field_simp [hk1.ne', hk2.ne']
            push_cast
            ring
        rw [h_eq]
        linarith [show (0 : ℝ) ≤ ((2 + m : ℕ) : ℝ)⁻¹ by positivity]
    exact le_trans hle1 (htel ⌊Z⌋₊)
  linarith [Real.exp_le_exp.mpr h_sum_primes_le_one,
    lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)]

/-- Linear truncation (`Z = N`) also loses the logarithmic sieve saving: when `Z = N`, the
denominator term `(3 / 2) * d * N` dominates `N`, forcing `mvSieveDenom 1 N N < 2 * N⁻¹` for all
`N ≥ 1` and hence `2 * N / Real.log N < N / 2 < (mvSieveDenom 1 N N)⁻¹` for all `N ≥ 55`. -/
theorem mvSieveDenom_linear_Z_no_log_saving {N : ℝ} (hN : 55 ≤ N) :
    2 * N / Real.log N < (mvSieveDenom 1 N N)⁻¹ := by
  have hN_pos : 0 < N := by linarith
  have hD_pos : 0 < mvSieveDenom 1 N N := mvSieveDenom_pos 1 hN_pos (by linarith)
  have hD_lt : mvSieveDenom 1 N N < 2 * N⁻¹ := by
    have h_term_le :
        mvSieveDenom 1 N N ≤
          ((2 / 3 : ℝ) * N⁻¹) *
            ∑ d ∈ coprimeSqfreeSupport 1 N, ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ := by
      rw [da_mvSieveDenom_def, Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd ↦ ?_)
      rw [mem_coprimeSqfreeSupport_iff] at hd
      have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd.1.1
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
      have hrew : ((2 / 3 : ℝ) * N⁻¹) * ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ =
          ((Nat.totient d : ℝ) * ((3 / 2 : ℝ) * (d : ℝ) * N))⁻¹ := by
        field_simp [hN_pos.ne', hd_rpos.ne', hphi_pos.ne']
      rw [hrew]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hphi_pos.le)
    have hmul_lt := mul_lt_mul_of_pos_left (da_sum_inv_mul_totient_lt_three N)
      (by positivity : 0 < (2 / 3 : ℝ) * N⁻¹)
    linarith
  have h_inv_gt : N / 2 < (mvSieveDenom 1 N N)⁻¹ := by
    have hinv := inv_strictAnti₀ hD_pos hD_lt
    have heq : (2 * N⁻¹)⁻¹ = N / 2 := by field_simp [hN_pos.ne']
    rwa [heq] at hinv
  have hexp4_lt55 : Real.exp 4 < 55 := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [he4]
    have hp4 : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide : 4 ≠ 0)
    linarith [show (2.7182818286 : ℝ) ^ 4 < 55 by norm_num]
  have hlogN_gt4 : 4 < Real.log N := by
    have hle := Real.log_lt_log (Real.exp_pos 4) (lt_of_lt_of_le hexp4_lt55 hN)
    rwa [Real.log_exp] at hle
  have h_div_lt : 2 * N / Real.log N < N / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  exact lt_trans h_div_lt h_inv_gt

end PaperLib.NumberTheory.Sieve.ProgressionSieve
