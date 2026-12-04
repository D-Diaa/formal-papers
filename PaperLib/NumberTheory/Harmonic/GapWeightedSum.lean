module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic-Gap Weighted Sums and the Logarithmic Lower-Bound Conjecture

This module develops the harmonic-gap weighted sum
$$S_n := \sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})},$$
where $H_k = \sum_{j = 1}^{k} \frac{1}{j}$ is the $k$-th harmonic number, together with its basic
evaluations, positivity, elementary two-sided algebraic and logarithmic bounds
$$n \log n \le n H_{n - 1} \le S_n \le \frac{2 n^2}{n + 1} H_n - n \le 2 n \log n + n$$
(for $n \ge 1$), and the canonical open conjecture of Darij Grinberg and Nadia Lafrenière
(*Algebraic Combinatorics* 7 (2024), no. 2, 275–326) asserting that
$n \log n + n \log(\log n) \le S_n$ for all $n \ge 2$. All theorems in this module are proved
under standard Lean axioms.

## Main declarations

- `Harmonic.harmonicGapWeightedSum`, `Harmonic.harmonicGapWeightedSum_def`:
  the harmonic-gap weighted sum $\sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})}$.
- `Harmonic.harmonicGapWeightedSum_zero`, `Harmonic.harmonicGapWeightedSum_one`,
  `Harmonic.harmonicGapWeightedSum_two`, `Harmonic.harmonicGapWeightedSum_three`,
  `Harmonic.harmonicGapWeightedSum_nonneg`, `Harmonic.harmonicGapWeightedSum_pos`:
  exact values at $n \in \{0, 1, 2, 3\}$, nonnegativity for all $n$, and strict positivity for
  $n \ge 2$.
- `Harmonic.mul_harmonic_pred_le_harmonicGapWeightedSum`,
  `Harmonic.mul_log_le_harmonicGapWeightedSum`,
  `Harmonic.harmonicGapWeightedSum_le_two_mul_sq_div_add_one`,
  `Harmonic.harmonicGapWeightedSum_le_two_mul_harmonic_sub`,
  `Harmonic.harmonicGapWeightedSum_le_two_mul_log_add`:
  two-sided algebraic and logarithmic bounds on `Harmonic.harmonicGapWeightedSum`.
- `Harmonic.HarmonicGapLowerBoundConjecture`,
  `Harmonic.harmonicGapLowerBoundConjecture_def`,
  `Harmonic.harmonicGapLowerBoundConjecture_iff`:
  the open lower-bound conjecture $n \log n + n \log(\log n) \le S_n$ for all $n \ge 2$.
- `Harmonic.two_mul_log_two_add_le_harmonicGapWeightedSum_two`,
  `Harmonic.three_mul_log_three_add_le_harmonicGapWeightedSum_three`,
  `Harmonic.log_log_le_harmonicGapWeightedSum_div_sub_log`,
  `Harmonic.tendsto_harmonicGapWeightedSum_div_sub_log_atTop`:
  unconditional verifications at $n = 2$ and $n = 3$, and conditional divergence of
  $S_n / n - \log n$ to $+\infty$ under `Harmonic.HarmonicGapLowerBoundConjecture`.
-/

public section

namespace Harmonic

/-! ### Harmonic-Gap Weighted Sum and Basic Properties -/

/-- The harmonic-gap weighted sum $\sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})}$, where $H_k$
denotes the $k$-th harmonic number. For $n \le 1$ the index interval $[2, n]$ is empty and the
sum evaluates to $0$. -/
noncomputable def harmonicGapWeightedSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 n, (n : ℝ) / ((i : ℝ) * ((harmonic n : ℝ) - (harmonic (i - 1) : ℝ)))

/-- Definitional expansion of `Harmonic.harmonicGapWeightedSum`. -/
theorem harmonicGapWeightedSum_def (n : ℕ) :
    harmonicGapWeightedSum n =
      ∑ i ∈ Finset.Icc 2 n, (n : ℝ) / ((i : ℝ) * ((harmonic n : ℝ) - (harmonic (i - 1) : ℝ))) := by
  rfl

private lemma harmonic_sub_eq_sum_Icc {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) = ∑ k ∈ Finset.Icc i n, (k : ℝ)⁻¹ := by
  have h1 : harmonic n = ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Finset.Ico_add_one_right_eq_Icc]
  have h2 : harmonic (i - 1) = ∑ k ∈ Finset.Ico 1 i, (k : ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, ← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hi]
  have hsum : harmonic (i - 1) + ∑ k ∈ Finset.Ico i (n + 1), (k : ℚ)⁻¹ = harmonic n := by
    rw [h1, h2]
    exact Finset.sum_Ico_consecutive (fun k ↦ (k : ℚ)⁻¹) hi (Nat.le_succ_of_le hin)
  have hsub : harmonic n - harmonic (i - 1) = ∑ k ∈ Finset.Ico i (n + 1), (k : ℚ)⁻¹ :=
    sub_eq_of_eq_add' hsum.symm
  rw [← Rat.cast_sub, hsub, Finset.Ico_add_one_right_eq_Icc]
  simp

private lemma harmonic_sub_ge_div {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ((n + 1 - i : ℕ) : ℝ) / n ≤ (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) := by
  rw [harmonic_sub_eq_sum_Icc hi hin]
  have hle : ∑ _k ∈ Finset.Icc i n, (n : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc i n, (k : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk.2
    exact inv_anti₀ hk_pos hkn
  simpa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv] using hle

private lemma harmonic_sub_le_div {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) ≤ ((n + 1 - i : ℕ) : ℝ) / i := by
  rw [harmonic_sub_eq_sum_Icc hi hin]
  have hle : ∑ k ∈ Finset.Icc i n, (k : ℝ)⁻¹ ≤ ∑ _k ∈ Finset.Icc i n, (i : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hik : (i : ℝ) ≤ k := Nat.cast_le.mpr hk.1
    exact inv_anti₀ hi_pos hik
  simpa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv] using hle

private lemma harmonic_sub_pos {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    0 < (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) := by
  have h1 : (0 : ℝ) < ((n + 1 - i : ℕ) : ℝ) / n := by
    have hnum : (0 : ℝ) < ((n + 1 - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact div_pos hnum hden
  exact lt_of_lt_of_le h1 (harmonic_sub_ge_div hi hin)

private lemma log_le_harmonic_pred {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ (harmonic (n - 1) : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [harmonic_zero]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr hk1
      have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.log_div (by positivity) hpos.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        push_cast
        field_simp
        ring
      have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [harmonic_succ]
        push_cast
        rfl
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [hcast, hharm]
      linarith

private lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [harmonic_succ, harmonic_zero]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr hk1
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hstep : ((k + 2 : ℕ) : ℝ)⁻¹ ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
        push_cast
        field_simp
        ring
      have hharm : (harmonic (k + 2) : ℝ) = (harmonic (k + 1) : ℝ) + ((k + 2 : ℕ) : ℝ)⁻¹ := by
        rw [harmonic_succ]
        push_cast
        ring
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      change (harmonic (k + 2) : ℝ) ≤ 1 + Real.log ((k + 1 + 1 : ℕ) : ℝ)
      rw [hcast, hharm]
      linarith

@[simp, grind =]
theorem harmonicGapWeightedSum_zero : harmonicGapWeightedSum 0 = 0 := by
  simp [harmonicGapWeightedSum_def]

@[simp, grind =]
theorem harmonicGapWeightedSum_one : harmonicGapWeightedSum 1 = 0 := by
  simp [harmonicGapWeightedSum_def]

/-- Exact evaluation at `n = 2`: `harmonicGapWeightedSum 2 = 2`. -/
@[simp, grind =]
theorem harmonicGapWeightedSum_two : harmonicGapWeightedSum 2 = 2 := by
  rw [harmonicGapWeightedSum_def]
  norm_num [harmonic_succ, harmonic_zero]

/-- Exact evaluation at `n = 3`: `harmonicGapWeightedSum 3 = 24 / 5`. -/
theorem harmonicGapWeightedSum_three : harmonicGapWeightedSum 3 = 24 / 5 := by
  rw [harmonicGapWeightedSum_def, Finset.sum_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self,
    Finset.sum_singleton]
  norm_num [harmonic_succ, harmonic_zero]

/-- For every `n : ℕ`, `harmonicGapWeightedSum n` is nonnegative. -/
theorem harmonicGapWeightedSum_nonneg (n : ℕ) : 0 ≤ harmonicGapWeightedSum n := by
  rw [harmonicGapWeightedSum_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hsub : 0 < (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) :=
    harmonic_sub_pos (by omega) hi.2
  positivity

/-- For every `n ≥ 2`, `harmonicGapWeightedSum n` is strictly positive. -/
theorem harmonicGapWeightedSum_pos {n : ℕ} (hn : 2 ≤ n) : 0 < harmonicGapWeightedSum n := by
  rw [harmonicGapWeightedSum_def]
  refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
  · rw [Finset.mem_Icc] at hi
    have hsub : 0 < (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) :=
      harmonic_sub_pos (by omega) hi.2
    positivity
  · have hsub : 0 < (harmonic n : ℝ) - (harmonic (2 - 1) : ℝ) :=
      harmonic_sub_pos (by omega) hn
    have hn0 : (0 : ℝ) < n := by positivity
    positivity

/-- Elementary harmonic lower bound: for every `n : ℕ`,
$n H_{n - 1} \le \sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})}$. Equality holds for
$n \in \{0, 1, 2\}$. -/
theorem mul_harmonic_pred_le_harmonicGapWeightedSum (n : ℕ) :
    (n : ℝ) * (harmonic (n - 1) : ℝ) ≤ harmonicGapWeightedSum n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · match n with
    | 0 => simp [harmonic_zero]
    | 1 => simp [harmonic_zero]
  · rw [harmonicGapWeightedSum_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hreindex : (n : ℝ) * (harmonic (n - 1) : ℝ) =
        ∑ i ∈ Finset.Icc 2 n, (n : ℝ) / ((n + 1 - i : ℕ) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ n + 1 - j)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁
          have := Finset.mem_Icc.mp hj₂
          omega)
        (fun i hi ↦ ⟨n + 1 - i, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hi; omega,
          by have := Finset.mem_Icc.mp hi; omega⟩,
          by have := Finset.mem_Icc.mp hi; omega⟩)
        fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      have heq : n + 1 - (n + 1 - j) = j := by omega
      rw [heq, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
    rw [hreindex]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have hsub_pos : 0 < (harmonic n : ℝ) - (harmonic (i - 1) : ℝ) :=
      harmonic_sub_pos (by omega) hi.2
    have hden_pos : 0 < (i : ℝ) * ((harmonic n : ℝ) - (harmonic (i - 1) : ℝ)) :=
      mul_pos hi_pos hsub_pos
    have hle : (i : ℝ) * ((harmonic n : ℝ) - (harmonic (i - 1) : ℝ)) ≤
        ((n + 1 - i : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (harmonic_sub_le_div (by omega) hi.2) hi_pos.le
      rwa [mul_div_cancel₀ _ hi_pos.ne'] at h
    exact div_le_div_of_nonneg_left hn_pos.le hden_pos hle

/-- Elementary logarithmic lower bound: for every `n : ℕ`,
$n \log n \le \sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})}$. -/
theorem mul_log_le_harmonicGapWeightedSum (n : ℕ) :
    (n : ℝ) * Real.log n ≤ harmonicGapWeightedSum n := by
  cases n with
  | zero => simp
  | succ k =>
    exact (mul_le_mul_of_nonneg_left (log_le_harmonic_pred (Nat.succ_pos k))
      (Nat.cast_nonneg _)).trans (mul_harmonic_pred_le_harmonicGapWeightedSum (k + 1))

/-- Algebraic harmonic upper bound: for every `n : ℕ`,
$\sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})} \le \frac{2 n^2}{n + 1} H_n - n$.
Equality holds for $n \in \{0, 1, 2\}$. -/
theorem harmonicGapWeightedSum_le_two_mul_sq_div_add_one (n : ℕ) :
    harmonicGapWeightedSum n ≤
      2 * (n : ℝ) ^ 2 / ((n : ℝ) + 1) * (harmonic n : ℝ) - n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · match n with
    | 0 => norm_num [harmonic_zero]
    | 1 => norm_num [harmonic_succ, harmonic_zero]
  · rw [harmonicGapWeightedSum_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hterm : ∑ i ∈ Finset.Icc 2 n,
          (n : ℝ) / ((i : ℝ) * ((harmonic n : ℝ) - (harmonic (i - 1) : ℝ))) ≤
        ∑ i ∈ Finset.Icc 2 n,
          ((n : ℝ) ^ 2 / ((n : ℝ) + 1)) *
            ((i : ℝ)⁻¹ + (((n + 1 - i : ℕ) : ℝ))⁻¹) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      have hmi_pos : (0 : ℝ) < ((n + 1 - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hge := harmonic_sub_ge_div (by omega) hi.2
      have hden_le : (i : ℝ) * (((n + 1 - i : ℕ) : ℝ) / n) ≤
          (i : ℝ) * ((harmonic n : ℝ) - (harmonic (i - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hge hi_pos.le
      have hden_pos : 0 < (i : ℝ) * (((n + 1 - i : ℕ) : ℝ) / n) :=
        mul_pos hi_pos (div_pos hmi_pos hn_pos)
      have hdiv := div_le_div_of_nonneg_left hn_pos.le hden_pos hden_le
      refine hdiv.trans_eq ?_
      have hcast : ((n + 1 - i : ℕ) : ℝ) = (n : ℝ) + 1 - i := by
        rw [Nat.cast_sub (by omega : i ≤ n + 1)]
        push_cast
        rfl
      rw [hcast]
      have hsub_ne : (n : ℝ) + 1 - i ≠ 0 := by
        rw [← hcast]
        exact hmi_pos.ne'
      field_simp [hn_pos.ne', hn1_pos.ne', hi_pos.ne', hsub_ne]
      ring
    have hsum1 : ∑ i ∈ Finset.Icc 2 n, (i : ℝ)⁻¹ = (harmonic n : ℝ) - 1 := by
      have h := harmonic_sub_eq_sum_Icc (i := 2) (n := n) (by omega) hn
      simpa [harmonic_succ, harmonic_zero] using h.symm
    have hsum2 : ∑ i ∈ Finset.Icc 2 n, (((n + 1 - i : ℕ) : ℝ))⁻¹ =
        (harmonic n : ℝ) - (n : ℝ)⁻¹ := by
      have hbij : ∑ i ∈ Finset.Icc 2 n, (((n + 1 - i : ℕ) : ℝ))⁻¹ =
          ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ)⁻¹ := by
        refine Finset.sum_bij (fun i _ ↦ n + 1 - i)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hi; omega,
            by have := Finset.mem_Icc.mp hi; omega⟩)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have := Finset.mem_Icc.mp hi₁
            have := Finset.mem_Icc.mp hi₂
            omega)
          (fun j hj ↦ ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
            by have := Finset.mem_Icc.mp hj; omega⟩,
            by have := Finset.mem_Icc.mp hj; omega⟩)
          fun _ _ ↦ rfl
      rw [hbij]
      have hpred : (harmonic n : ℝ) = (harmonic (n - 1) : ℝ) + (n : ℝ)⁻¹ := by
        have h := harmonic_succ (n - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
        rw [h]
        push_cast
        rfl
      have hharm : ∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ)⁻¹ = (harmonic (n - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp
      linarith
    refine hterm.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum1, hsum2]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring

/-- Simplified harmonic upper bound: for every `n : ℕ`,
$\sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})} \le 2 n H_n - n$. -/
theorem harmonicGapWeightedSum_le_two_mul_harmonic_sub (n : ℕ) :
    harmonicGapWeightedSum n ≤ 2 * (n : ℝ) * (harmonic n : ℝ) - n := by
  refine (harmonicGapWeightedSum_le_two_mul_sq_div_add_one n).trans ?_
  have hharm_nn : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have hfrac : 2 * (n : ℝ) ^ 2 / ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hfrac hharm_nn]

/-- Elementary logarithmic upper bound: for every `n ≥ 1`,
$\sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})} \le 2 n \log n + n$. -/
theorem harmonicGapWeightedSum_le_two_mul_log_add {n : ℕ} (hn : 1 ≤ n) :
    harmonicGapWeightedSum n ≤ 2 * (n : ℝ) * Real.log n + n := by
  have h1 := harmonicGapWeightedSum_le_two_mul_harmonic_sub n
  have h2 := harmonic_le_one_add_log hn
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
  linarith

/-! ### Harmonic-Gap Lower-Bound Conjecture and Base Cases -/

/-- **Harmonic-Gap Lower Bound Conjecture** (Darij Grinberg and Nadia Lafrenière,
*Algebraic Combinatorics* 7 (2024), no. 2, 275–326): for every integer $n \ge 2$,
$$n \log n + n \log(\log n) \le \sum_{i = 2}^{n} \frac{n}{i(H_n - H_{i - 1})}.$$
This open conjecture asserts that the $n \log n + n \log(\log n)$ leading asymptotic scale of
`Harmonic.harmonicGapWeightedSum` holds globally as a lower bound for all $n \ge 2$. -/
def HarmonicGapLowerBoundConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) ≤ harmonicGapWeightedSum n

/-- Definitional equality for `Harmonic.HarmonicGapLowerBoundConjecture`. -/
theorem harmonicGapLowerBoundConjecture_def :
    HarmonicGapLowerBoundConjecture =
      (∀ n : ℕ, 2 ≤ n →
        (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) ≤ harmonicGapWeightedSum n) := by
  rfl

/-- Characterization of `Harmonic.HarmonicGapLowerBoundConjecture`. -/
@[simp, grind =]
theorem harmonicGapLowerBoundConjecture_iff :
    HarmonicGapLowerBoundConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) ≤ harmonicGapWeightedSum n := by
  rfl

/-- Unconditional verification of the conjectured lower bound at `n = 2`:
$2 \log 2 + 2 \log(\log 2) \le S_2 = 2$. -/
theorem two_mul_log_two_add_le_harmonicGapWeightedSum_two :
    (2 : ℝ) * Real.log 2 + (2 : ℝ) * Real.log (Real.log 2) ≤ harmonicGapWeightedSum 2 := by
  rw [harmonicGapWeightedSum_two]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos zero_lt_two
    norm_num at h
    exact h
  have hlog_log_nonpos : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos (Real.log_nonneg one_le_two) hlog2_le
  linarith

/-- Unconditional verification of the conjectured lower bound at `n = 3`:
$3 \log 3 + 3 \log(\log 3) \le S_3 = \frac{24}{5}$. -/
theorem three_mul_log_three_add_le_harmonicGapWeightedSum_three :
    (3 : ℝ) * Real.log 3 + (3 : ℝ) * Real.log (Real.log 3) ≤ harmonicGapWeightedSum 3 := by
  rw [harmonicGapWeightedSum_three]
  have hprod : (3 : ℝ) = ((4 / 3 : ℝ) ^ 3) * (81 / 64 : ℝ) := by norm_num
  have hlog3_eq : Real.log 3 = 3 * Real.log (4 / 3 : ℝ) + Real.log (81 / 64 : ℝ) := by
    conv_lhs => rw [hprod]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h1 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  have h2 : Real.log (81 / 64 : ℝ) ≤ 17 / 64 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 81 / 64 by norm_num)
    linarith
  have hlog3_le : Real.log 3 ≤ 81 / 64 := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_log3_le : Real.log (Real.log 3) ≤ 17 / 64 :=
    (Real.log_le_log hlog3_pos hlog3_le).trans h2
  linarith

/-- Conditional normalized excess bound: assuming `Harmonic.HarmonicGapLowerBoundConjecture`,
every $n \ge 2$ satisfies $\log(\log n) \le S_n / n - \log n$. -/
theorem log_log_le_harmonicGapWeightedSum_div_sub_log
    (h : HarmonicGapLowerBoundConjecture) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log n) ≤ harmonicGapWeightedSum n / n - Real.log n := by
  have hbound := (harmonicGapLowerBoundConjecture_iff.mp h) n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv : Real.log n + Real.log (Real.log n) ≤ harmonicGapWeightedSum n / n := by
    rw [le_div_iff₀ hn_pos]
    linarith
  linarith

/-- Conditional unboundedness of the normalized excess $S_n / n - \log n$: assuming
`Harmonic.HarmonicGapLowerBoundConjecture`, $S_n / n - \log n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_harmonicGapWeightedSum_div_sub_log_atTop
    (h : HarmonicGapLowerBoundConjecture) :
    Filter.Tendsto (fun n : ℕ ↦ harmonicGapWeightedSum n / n - Real.log n)
      Filter.atTop Filter.atTop := by
  have hll : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦
      log_log_le_harmonicGapWeightedSum_div_sub_log h hn⟩) hll

end Harmonic
