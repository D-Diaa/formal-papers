/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.NumberTheory.ZetaValues

/-!
# Quadratic Perturbed Gradient Recursions and Harmonic Smoothing Sums

Self-contained discrete inequality infrastructure for inexact proximal-gradient, accelerated
first-order, and Moreau–Nesterov smoothing methods:

1. **Quadratic root inequalities**: closed-form upper bounds `t ≤ b / 2 + √(c + b ^ 2 / 4)` and
   `t ≤ √c + b` (with squared companion `t ^ 2 ≤ (√c + b) ^ 2`) for nonnegative solutions of
   `t ^ 2 ≤ c + b * t`.
2. **Schmidt–Le Roux–Bach discrete quadratic recursions**: prefix-maximum resolution of both the
   exclusive recursion `t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i` (`k ≥ 1`) and the
   inclusive recursion `t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i` (`k ≥ 1`) under
   nonnegativity `0 ≤ t k`, `0 ≤ ν k`, initial bound `t 0 ^ 2 ≤ T 0`, and `Monotone T`.
3. **Perturbed geometric square-root contractions**: for
   `ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * √(ρ k) + b` (`0 ≤ ρ k`), both the signed Young contraction
   (`0 < q ≤ 1`, arbitrary `a, b : ℝ`, asymptotic level `ν_Y = b / q + a ^ 2 / (4 * q ^ 2)`) and
   the exact fixed-point clipped contraction (`0 < q ≤ 1 / 2`, `0 ≤ a`, `0 ≤ b`, asymptotic level
   `ν_★ = ((a + √(a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2`, with one-step clipped contraction for
   `max 0 (ρ k - ν_★)` and unrolled horizon bounds).
4. **Harmonic partial sum bounds via `ζ(2)` and `ζ(4)`**: strict and non-strict uniform bounds
   `< π ^ 2 / 6` and `< π ^ 4 / 90` for `∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ p` (`p = 2, 4`),
   general harmonically dominated sequences `0 ≤ f k ≤ δ / (k + 1)`, and capped harmonic schedules
   `δ_k = min δ̄ (δ / (k + 1))`.
5. **Non-vacuity and hypothesis-sharpness counterexamples**: nontrivial sequence attaining the
   tight quadratic recursion bound with equality, counterexamples refuting the quadratic recursion
   when `t 0 ^ 2 ≤ T 0` or `Monotone T` is dropped, and an explicit counterexample showing that
   the unclipped signed contraction around the exact fixed point `ν_★` fails when `ρ 0 < ν_★`.

## Main declarations

- **Quadratic root inequalities**:
  `Optimization.le_add_sqrt_of_sq_le_add_mul`, `Optimization.le_sqrt_add_of_sq_le_add_mul`,
  `Optimization.sq_le_sq_sqrt_add_of_sq_le_add_mul`.
- **Schmidt–Le Roux–Bach discrete quadratic recursions**:
  `Optimization.le_of_sq_le_add_sum_range_mul`,
  `Optimization.le_sqrt_add_sum_of_sq_le_add_sum_range_mul`,
  `Optimization.sq_le_sq_sqrt_add_sum_of_sq_le_add_sum_range_mul`,
  `Optimization.le_of_sq_le_add_sum_range_succ_mul`,
  `Optimization.le_sqrt_add_sum_of_sq_le_add_sum_range_succ_mul`,
  `Optimization.sq_le_sq_sqrt_add_sum_of_sq_le_add_sum_range_succ_mul`.
- **Perturbed geometric square-root contractions**:
  `Optimization.sub_le_one_sub_mul_sub_of_le_one_sub_two_mul_add_sqrt`,
  `Optimization.le_add_pow_mul_sub_of_le_one_sub_two_mul_add_sqrt`,
  `Optimization.max_sub_fixedPoint_le_of_le_one_sub_two_mul_add_sqrt`,
  `Optimization.le_fixedPoint_add_pow_mul_max_of_le_one_sub_two_mul_add_sqrt`,
  `Optimization.le_fixedPoint_add_pow_mul_of_le_one_sub_two_mul_add_sqrt`.
- **Harmonic partial sum bounds via `ζ(2)` and `ζ(4)`**:
  `Optimization.sum_range_one_div_succ_sq_lt`, `Optimization.sum_range_one_div_succ_sq_le`,
  `Optimization.sum_range_one_div_succ_pow_four_lt`,
  `Optimization.sum_range_one_div_succ_pow_four_le`,
  `Optimization.sum_range_sq_le_of_le_div_succ`,
  `Optimization.sum_range_pow_four_le_of_le_div_succ`,
  `Optimization.sum_range_min_div_succ_sq_le`, `Optimization.sum_range_min_div_succ_pow_four_le`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.exists_sq_le_add_sum_range_succ_mul_eq_bound`,
  `Optimization.exists_not_le_sqrt_add_sum_without_init`,
  `Optimization.exists_not_le_sqrt_add_sum_without_monotone`,
  `Optimization.exists_not_unclipped_fixedPoint_contraction`.
-/

public section

noncomputable section

namespace Optimization

/-! ### 1. Quadratic root inequalities -/

section QuadraticRoot

/-- **Quadratic root inequality (discriminant form).** If `t ^ 2 ≤ c + b * t`, then
`t ≤ b / 2 + √(c + b ^ 2 / 4)`. Note that completing the square gives
`0 ≤ (t - b / 2) ^ 2 ≤ c + b ^ 2 / 4` automatically. -/
theorem le_add_sqrt_of_sq_le_add_mul {t b c : ℝ} (hsq : t ^ 2 ≤ c + b * t) :
    t ≤ b / 2 + Real.sqrt (c + b ^ 2 / 4) := by
  have hcomplete : (t - b / 2) ^ 2 ≤ c + b ^ 2 / 4 := by
    nlinarith [hsq]
  have hsub : t - b / 2 ≤ Real.sqrt (c + b ^ 2 / 4) :=
    Real.le_sqrt_of_sq_le hcomplete
  linarith

/-- Helper bound `b / 2 + √(c + (b / 2) ^ 2) ≤ √c + b` for `0 ≤ c` and `0 ≤ b`. -/
private lemma half_add_sqrt_add_half_sq_le {b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) :
    b / 2 + Real.sqrt (c + (b / 2) ^ 2) ≤ Real.sqrt c + b := by
  have hrad : Real.sqrt (c + (b / 2) ^ 2) ≤ Real.sqrt c + b / 2 := by
    refine Real.sqrt_le_left (by positivity) |>.2 ?_
    have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    have hcross : 0 ≤ b * Real.sqrt c := mul_nonneg hb (Real.sqrt_nonneg c)
    nlinarith
  linarith

/-- **Subadditive quadratic root inequality.** If `0 ≤ c`, `0 ≤ b`, and `t ^ 2 ≤ c + b * t`, then
`t ≤ √c + b`. -/
theorem le_sqrt_add_of_sq_le_add_mul {t b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hsq : t ^ 2 ≤ c + b * t) :
    t ≤ Real.sqrt c + b := by
  have htight := le_add_sqrt_of_sq_le_add_mul hsq
  have hrew : c + b ^ 2 / 4 = c + (b / 2) ^ 2 := by ring
  rw [hrew] at htight
  exact htight.trans (half_add_sqrt_add_half_sq_le hc hb)

/-- **Squared subadditive quadratic root inequality.** If `0 ≤ t`, `0 ≤ c`, `0 ≤ b`, and
`t ^ 2 ≤ c + b * t`, then `t ^ 2 ≤ (√c + b) ^ 2`. -/
theorem sq_le_sq_sqrt_add_of_sq_le_add_mul {t b c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hsq : t ^ 2 ≤ c + b * t) :
    t ^ 2 ≤ (Real.sqrt c + b) ^ 2 :=
  pow_le_pow_left₀ ht (le_sqrt_add_of_sq_le_add_mul hc hb hsq) 2

end QuadraticRoot

/-! ### 2. Schmidt–Le Roux–Bach discrete quadratic recursions -/

section QuadraticRecursion

/-- **Schmidt–Le Roux–Bach discrete quadratic recursion (exclusive prefix, tight form).** If
`0 ≤ t k` and `0 ≤ ν k` for all `k`, `t 0 ^ 2 ≤ T 0`, `T` is monotone, and
`t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i` for every `k ≥ 1`, then for all `k : ℕ`,
`t k ≤ (∑ i ∈ Finset.range k, ν i) / 2 + √(T k + ((∑ i ∈ Finset.range k, ν i) / 2) ^ 2)`. -/
theorem le_of_sq_le_add_sum_range_mul {t ν T : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hν : ∀ k, 0 ≤ ν k) (h0 : t 0 ^ 2 ≤ T 0) (hT : Monotone T)
    (hrec : ∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i) (k : ℕ) :
    t k ≤ (∑ i ∈ Finset.range k, ν i) / 2 +
      Real.sqrt (T k + ((∑ i ∈ Finset.range k, ν i) / 2) ^ 2) := by
  let S : ℝ := ∑ i ∈ Finset.range k, ν i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hν i
  have hT0 : 0 ≤ T 0 := (sq_nonneg (t 0)).trans h0
  have hTk : 0 ≤ T k := hT0.trans (hT (Nat.zero_le k))
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.range (k + 1)) t
    ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_mem)
  have htk_le_tj : t k ≤ t j := hj_max k (Finset.mem_range.2 (Nat.lt_succ_self k))
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have ht0_le : t 0 ≤ Real.sqrt (T k) :=
      Real.le_sqrt_of_sq_le (h0.trans (hT (Nat.zero_le k)))
    have hsqrt_le : Real.sqrt (T k) ≤ Real.sqrt (T k + (S / 2) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (S / 2)))
    linarith
  · have hsum_le : ∑ i ∈ Finset.range j, ν i * t i ≤ S * t j := by
      calc
        ∑ i ∈ Finset.range j, ν i * t i
            ≤ ∑ i ∈ Finset.range j, ν i * t j := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hij : i ≤ k := (Nat.lt_of_lt_of_le (Finset.mem_range.1 hi) hjk).le
              exact mul_le_mul_of_nonneg_left
                (hj_max i (Finset.mem_range.2 (Nat.lt_succ_of_le hij))) (hν i)
        _ = (∑ i ∈ Finset.range j, ν i) * t j := (Finset.sum_mul _ _ _).symm
        _ ≤ S * t j := by
              refine mul_le_mul_of_nonneg_right ?_ (ht j)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
                fun i _ _ ↦ hν i
    have htj_sq : t j ^ 2 ≤ T k + S * t j := by
      calc
        t j ^ 2 ≤ T j + ∑ i ∈ Finset.range j, ν i * t i := hrec j hj_pos
        _ ≤ T k + S * t j := add_le_add (hT hjk) hsum_le
    have htj_bound := le_add_sqrt_of_sq_le_add_mul htj_sq
    have hrew : T k + S ^ 2 / 4 = T k + (S / 2) ^ 2 := by ring
    rw [hrew] at htj_bound
    exact htk_le_tj.trans htj_bound

/-- **Schmidt–Le Roux–Bach discrete quadratic recursion (exclusive prefix, subadditive form).**
Under the hypotheses of `le_of_sq_le_add_sum_range_mul`,
`t k ≤ √(T k) + ∑ i ∈ Finset.range k, ν i` for all `k : ℕ`. -/
theorem le_sqrt_add_sum_of_sq_le_add_sum_range_mul {t ν T : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hν : ∀ k, 0 ≤ ν k) (h0 : t 0 ^ 2 ≤ T 0) (hT : Monotone T)
    (hrec : ∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i) (k : ℕ) :
    t k ≤ Real.sqrt (T k) + ∑ i ∈ Finset.range k, ν i := by
  have hTk : 0 ≤ T k := ((sq_nonneg (t 0)).trans h0).trans (hT (Nat.zero_le k))
  have hSk : 0 ≤ ∑ i ∈ Finset.range k, ν i := Finset.sum_nonneg fun i _ ↦ hν i
  exact (le_of_sq_le_add_sum_range_mul ht hν h0 hT hrec k).trans
    (half_add_sqrt_add_half_sq_le hTk hSk)

/-- **Schmidt–Le Roux–Bach discrete quadratic recursion (exclusive prefix, squared form).**
Under the hypotheses of `le_of_sq_le_add_sum_range_mul`,
`t k ^ 2 ≤ (√(T k) + ∑ i ∈ Finset.range k, ν i) ^ 2` for all `k : ℕ`. -/
theorem sq_le_sq_sqrt_add_sum_of_sq_le_add_sum_range_mul {t ν T : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hν : ∀ k, 0 ≤ ν k) (h0 : t 0 ^ 2 ≤ T 0) (hT : Monotone T)
    (hrec : ∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i) (k : ℕ) :
    t k ^ 2 ≤ (Real.sqrt (T k) + ∑ i ∈ Finset.range k, ν i) ^ 2 :=
  pow_le_pow_left₀ (ht k) (le_sqrt_add_sum_of_sq_le_add_sum_range_mul ht hν h0 hT hrec k) 2

/-- **Schmidt–Le Roux–Bach discrete quadratic recursion (inclusive prefix, tight form).** If
`0 ≤ t k` and `0 ≤ ν k` for all `k`, `t 0 ^ 2 ≤ T 0`, `T` is monotone, and
`t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i` for every `k ≥ 1`, then for all `k : ℕ`,
`t k ≤ (∑ i ∈ Finset.range (k + 1), ν i) / 2 +
  √(T k + ((∑ i ∈ Finset.range (k + 1), ν i) / 2) ^ 2)`. -/
theorem le_of_sq_le_add_sum_range_succ_mul {t ν T : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hν : ∀ k, 0 ≤ ν k) (h0 : t 0 ^ 2 ≤ T 0) (hT : Monotone T)
    (hrec : ∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i) (k : ℕ) :
    t k ≤ (∑ i ∈ Finset.range (k + 1), ν i) / 2 +
      Real.sqrt (T k + ((∑ i ∈ Finset.range (k + 1), ν i) / 2) ^ 2) := by
  let S : ℝ := ∑ i ∈ Finset.range (k + 1), ν i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hν i
  have hT0 : 0 ≤ T 0 := (sq_nonneg (t 0)).trans h0
  have hTk : 0 ≤ T k := hT0.trans (hT (Nat.zero_le k))
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.range (k + 1)) t
    ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_mem)
  have htk_le_tj : t k ≤ t j := hj_max k (Finset.mem_range.2 (Nat.lt_succ_self k))
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have ht0_le : t 0 ≤ Real.sqrt (T k) :=
      Real.le_sqrt_of_sq_le (h0.trans (hT (Nat.zero_le k)))
    have hsqrt_le : Real.sqrt (T k) ≤ Real.sqrt (T k + (S / 2) ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (S / 2)))
    linarith
  · have hsum_le : ∑ i ∈ Finset.range (j + 1), ν i * t i ≤ S * t j := by
      calc
        ∑ i ∈ Finset.range (j + 1), ν i * t i
            ≤ ∑ i ∈ Finset.range (j + 1), ν i * t j := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hik : i < k + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.1 hi)
                (Nat.succ_le_succ hjk)
              exact mul_le_mul_of_nonneg_left (hj_max i (Finset.mem_range.2 hik)) (hν i)
        _ = (∑ i ∈ Finset.range (j + 1), ν i) * t j := (Finset.sum_mul _ _ _).symm
        _ ≤ S * t j := by
              refine mul_le_mul_of_nonneg_right ?_ (ht j)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ hjk)) fun i _ _ ↦ hν i
    have htj_sq : t j ^ 2 ≤ T k + S * t j := by
      calc
        t j ^ 2 ≤ T j + ∑ i ∈ Finset.range (j + 1), ν i * t i := hrec j hj_pos
        _ ≤ T k + S * t j := add_le_add (hT hjk) hsum_le
    have htj_bound := le_add_sqrt_of_sq_le_add_mul htj_sq
    have hrew : T k + S ^ 2 / 4 = T k + (S / 2) ^ 2 := by ring
    rw [hrew] at htj_bound
    exact htk_le_tj.trans htj_bound

/-- **Schmidt–Le Roux–Bach discrete quadratic recursion (inclusive prefix, subadditive form).**
Under the hypotheses of `le_of_sq_le_add_sum_range_succ_mul`,
`t k ≤ √(T k) + ∑ i ∈ Finset.range (k + 1), ν i` for all `k : ℕ`. -/
theorem le_sqrt_add_sum_of_sq_le_add_sum_range_succ_mul {t ν T : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hν : ∀ k, 0 ≤ ν k) (h0 : t 0 ^ 2 ≤ T 0) (hT : Monotone T)
    (hrec : ∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i) (k : ℕ) :
    t k ≤ Real.sqrt (T k) + ∑ i ∈ Finset.range (k + 1), ν i := by
  have hTk : 0 ≤ T k := ((sq_nonneg (t 0)).trans h0).trans (hT (Nat.zero_le k))
  have hSk : 0 ≤ ∑ i ∈ Finset.range (k + 1), ν i := Finset.sum_nonneg fun i _ ↦ hν i
  exact (le_of_sq_le_add_sum_range_succ_mul ht hν h0 hT hrec k).trans
    (half_add_sqrt_add_half_sq_le hTk hSk)

/-- **Schmidt–Le Roux–Bach discrete quadratic recursion (inclusive prefix, squared form).**
Under the hypotheses of `le_of_sq_le_add_sum_range_succ_mul`,
`t k ^ 2 ≤ (√(T k) + ∑ i ∈ Finset.range (k + 1), ν i) ^ 2` for all `k : ℕ`. -/
theorem sq_le_sq_sqrt_add_sum_of_sq_le_add_sum_range_succ_mul {t ν T : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hν : ∀ k, 0 ≤ ν k) (h0 : t 0 ^ 2 ≤ T 0) (hT : Monotone T)
    (hrec : ∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i) (k : ℕ) :
    t k ^ 2 ≤ (Real.sqrt (T k) + ∑ i ∈ Finset.range (k + 1), ν i) ^ 2 :=
  pow_le_pow_left₀ (ht k) (le_sqrt_add_sum_of_sq_le_add_sum_range_succ_mul ht hν h0 hT hrec k) 2

end QuadraticRecursion

/-! ### 3. Perturbed geometric square-root contractions -/

section SqrtContraction

/-- **One-step signed Young contraction.** If `0 < q`, `0 ≤ ρ_curr`, and
`ρ_next ≤ (1 - 2 * q) * ρ_curr + a * √ρ_curr + b`, then with `ν_Y = b / q + a ^ 2 / (4 * q ^ 2)`,
`ρ_next - ν_Y ≤ (1 - q) * (ρ_curr - ν_Y)`. -/
theorem sub_le_one_sub_mul_sub_of_le_one_sub_two_mul_add_sqrt {ρ_curr ρ_next q a b : ℝ}
    (hq : 0 < q) (hρ : 0 ≤ ρ_curr)
    (hstep : ρ_next ≤ (1 - 2 * q) * ρ_curr + a * Real.sqrt ρ_curr + b) :
    ρ_next - (b / q + a ^ 2 / (4 * q ^ 2)) ≤
      (1 - q) * (ρ_curr - (b / q + a ^ 2 / (4 * q ^ 2))) := by
  have hsq : Real.sqrt ρ_curr ^ 2 = ρ_curr := Real.sq_sqrt hρ
  have hyoung : a * Real.sqrt ρ_curr ≤ q * ρ_curr + a ^ 2 / (4 * q) := by
    have hnonneg : 0 ≤ (2 * q * Real.sqrt ρ_curr - a) ^ 2 / (4 * q) := by positivity
    have hident :
        q * ρ_curr + a ^ 2 / (4 * q) - a * Real.sqrt ρ_curr =
          (2 * q * Real.sqrt ρ_curr - a) ^ 2 / (4 * q) := by
      field_simp [hq.ne']
      nlinarith [hsq]
    linarith
  have hident2 : q * (b / q + a ^ 2 / (4 * q ^ 2)) = b + a ^ 2 / (4 * q) := by
    field_simp [hq.ne']
  linarith

/-- **Unrolled signed Young contraction.** If `0 < q ≤ 1`, `0 ≤ ρ k` for all `k`, and
`ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * √(ρ k) + b` for all `k`, then for every `K : ℕ`,
`ρ K ≤ (b / q + a ^ 2 / (4 * q ^ 2)) + (1 - q) ^ K * (ρ 0 - (b / q + a ^ 2 / (4 * q ^ 2)))`. -/
theorem le_add_pow_mul_sub_of_le_one_sub_two_mul_add_sqrt {ρ : ℕ → ℝ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hρ : ∀ k, 0 ≤ ρ k)
    (hstep : ∀ k, ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * Real.sqrt (ρ k) + b) (K : ℕ) :
    ρ K ≤ (b / q + a ^ 2 / (4 * q ^ 2)) +
      (1 - q) ^ K * (ρ 0 - (b / q + a ^ 2 / (4 * q ^ 2))) := by
  let ν : ℝ := b / q + a ^ 2 / (4 * q ^ 2)
  suffices hsub : ρ K - ν ≤ (1 - q) ^ K * (ρ 0 - ν) by linarith
  induction K with
  | zero => simp
  | succ k ih =>
    have hone_step : ρ (k + 1) - ν ≤ (1 - q) * (ρ k - ν) :=
      sub_le_one_sub_mul_sub_of_le_one_sub_two_mul_add_sqrt hq0 (hρ k) (hstep k)
    have hmul : (1 - q) * (ρ k - ν) ≤ (1 - q) * ((1 - q) ^ k * (ρ 0 - ν)) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hq1)
    calc
      ρ (k + 1) - ν ≤ (1 - q) * ((1 - q) ^ k * (ρ 0 - ν)) := hone_step.trans hmul
      _ = (1 - q) ^ (k + 1) * (ρ 0 - ν) := by rw [pow_succ', mul_assoc]

/-- **One-step clipped contraction around the exact square-root fixed point.** If `0 < q ≤ 1 / 2`,
`0 ≤ ρ_curr`, `0 ≤ a`, `0 ≤ b`, and `ρ_next ≤ (1 - 2 * q) * ρ_curr + a * √ρ_curr + b`, then for
`ν_★ = ((a + √(a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2`, one has
`max 0 (ρ_next - ν_★) ≤ (1 - q) * max 0 (ρ_curr - ν_★)`. -/
theorem max_sub_fixedPoint_le_of_le_one_sub_two_mul_add_sqrt {ρ_curr ρ_next q a b : ℝ}
    (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hρ : 0 ≤ ρ_curr) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ρ_next ≤ (1 - 2 * q) * ρ_curr + a * Real.sqrt ρ_curr + b) :
    max 0 (ρ_next - ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2) ≤
      (1 - q) * max 0 (ρ_curr - ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2) := by
  set s := Real.sqrt (a ^ 2 + 8 * q * b)
  set t := (a + s) / (4 * q)
  have hrad_nn : 0 ≤ a ^ 2 + 8 * q * b := by positivity
  have hs_sq : s ^ 2 = a ^ 2 + 8 * q * b := Real.sq_sqrt hrad_nn
  have hs_ge_a : a ≤ s := by
    rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have ht_nn : 0 ≤ t := by positivity
  have ht_fixed : 2 * q * t ^ 2 = a * t + b := by
    have h4q : (4 * q : ℝ) ≠ 0 := by positivity
    dsimp only [t]
    field_simp [h4q]
    nlinarith [hs_sq]
  have h2qt_ge_a : a ≤ 2 * q * t := by
    have hrew : 2 * q * t = (a + s) / 2 := by
      dsimp only [t]
      field_simp [hq0.ne']
      ring
    linarith
  set u := Real.sqrt ρ_curr
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg ρ_curr
  have hu_sq : u ^ 2 = ρ_curr := Real.sq_sqrt hρ
  have h1mq : 0 ≤ 1 - q := by linarith
  have h1m2q : 0 ≤ 1 - 2 * q := by linarith
  rcases le_total u t with hut | htu
  · have hu2_le : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu_nn hut 2
    have hnext_le : ρ_next ≤ t ^ 2 := by
      have h1 : (1 - 2 * q) * u ^ 2 ≤ (1 - 2 * q) * t ^ 2 :=
        mul_le_mul_of_nonneg_left hu2_le h1m2q
      have h2 : a * u ≤ a * t := mul_le_mul_of_nonneg_left hut ha
      nlinarith [hstep, hu_sq, ht_fixed, h1, h2]
    have hmax_zero : max 0 (ρ_next - t ^ 2) = 0 := max_eq_left (by linarith)
    rw [hmax_zero]
    exact mul_nonneg h1mq (le_max_left 0 _)
  · have ht2_le : t ^ 2 ≤ ρ_curr := by
      rw [← hu_sq]
      exact pow_le_pow_left₀ ht_nn htu 2
    have hmax_curr : max 0 (ρ_curr - t ^ 2) = ρ_curr - t ^ 2 := max_eq_right (by linarith)
    rw [hmax_curr]
    refine max_le (mul_nonneg h1mq (by linarith)) ?_
    have hfactor :
        (1 - 2 * q) * u ^ 2 + a * u + b - t ^ 2 - (1 - q) * (u ^ 2 - t ^ 2) =
          (u - t) * (a - q * (u + t)) := by
      nlinarith [ht_fixed]
    have hqut : a ≤ q * (u + t) := by nlinarith [htu, hq0, h2qt_ge_a]
    have hprod_nonpos : (u - t) * (a - q * (u + t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [hstep, hu_sq, hfactor, hprod_nonpos]

/-- **Unrolled clipped contraction around the exact square-root fixed point.** If `0 < q ≤ 1 / 2`,
`0 ≤ ρ k` for all `k`, `0 ≤ a`, `0 ≤ b`, and
`ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * √(ρ k) + b` for all `k`, then for every `K : ℕ`,
`ρ K ≤ ν_★ + (1 - q) ^ K * max 0 (ρ 0 - ν_★)` where
`ν_★ = ((a + √(a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2`. -/
theorem le_fixedPoint_add_pow_mul_max_of_le_one_sub_two_mul_add_sqrt {ρ : ℕ → ℝ} {q a b : ℝ}
    (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hρ : ∀ k, 0 ≤ ρ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ k, ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * Real.sqrt (ρ k) + b) (K : ℕ) :
    ρ K ≤ ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2 +
      (1 - q) ^ K * max 0 (ρ 0 - ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2) := by
  let ν : ℝ := ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2
  suffices hmax : max 0 (ρ K - ν) ≤ (1 - q) ^ K * max 0 (ρ 0 - ν) by
    linarith [le_max_right 0 (ρ K - ν)]
  induction K with
  | zero => simp
  | succ k ih =>
    have hone_step : max 0 (ρ (k + 1) - ν) ≤ (1 - q) * max 0 (ρ k - ν) :=
      max_sub_fixedPoint_le_of_le_one_sub_two_mul_add_sqrt hq0 hq_half (hρ k) ha hb (hstep k)
    have hmul : (1 - q) * max 0 (ρ k - ν) ≤ (1 - q) * ((1 - q) ^ k * max 0 (ρ 0 - ν)) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    calc
      max 0 (ρ (k + 1) - ν) ≤ (1 - q) * ((1 - q) ^ k * max 0 (ρ 0 - ν)) := hone_step.trans hmul
      _ = (1 - q) ^ (k + 1) * max 0 (ρ 0 - ν) := by rw [pow_succ', mul_assoc]

/-- **Unrolled nonnegative fixed-point contraction.** Under the hypotheses of
`le_fixedPoint_add_pow_mul_max_of_le_one_sub_two_mul_add_sqrt`,
`ρ K ≤ ((a + √(a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2 + (1 - q) ^ K * ρ 0` for all `K : ℕ`. -/
theorem le_fixedPoint_add_pow_mul_of_le_one_sub_two_mul_add_sqrt {ρ : ℕ → ℝ} {q a b : ℝ}
    (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hρ : ∀ k, 0 ≤ ρ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ k, ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * Real.sqrt (ρ k) + b) (K : ℕ) :
    ρ K ≤ ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2 + (1 - q) ^ K * ρ 0 := by
  set ν : ℝ := ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2
  have hmax_le : max 0 (ρ 0 - ν) ≤ ρ 0 :=
    max_le (hρ 0) (by linarith [sq_nonneg ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q))])
  have hpow_nn : 0 ≤ (1 - q) ^ K := pow_nonneg (by linarith) K
  have h1 := le_fixedPoint_add_pow_mul_max_of_le_one_sub_two_mul_add_sqrt hq0 hq_half hρ ha hb
    hstep K
  have h2 : (1 - q) ^ K * max 0 (ρ 0 - ν) ≤ (1 - q) ^ K * ρ 0 :=
    mul_le_mul_of_nonneg_left hmax_le hpow_nn
  linarith

end SqrtContraction

/-! ### 4. Harmonic partial sum bounds via `ζ(2)` and `ζ(4)` -/

section ZetaPartialSums

/-- Strict partial-sum helper for positive summable series: if `HasSum f S` and `0 < f k` for all
`k : ℕ`, then `∑ k ∈ Finset.range K, f k < S` for every `K : ℕ`. -/
private lemma sum_range_lt_of_hasSum_pos {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S)
    (hpos : ∀ k, 0 < f k) (K : ℕ) :
    ∑ k ∈ Finset.range K, f k < S := by
  have hle : ∑ k ∈ Finset.range (K + 1), f k ≤ S :=
    sum_le_hasSum (Finset.range (K + 1)) (fun k _ ↦ (hpos k).le) hf
  rw [Finset.sum_range_succ] at hle
  linarith [hpos K]

/-- **Strict Basel partial-sum bound (`ζ(2)`).** For every `K : ℕ`,
`∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ 2 < π ^ 2 / 6`. -/
theorem sum_range_one_div_succ_sq_lt (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 < Real.pi ^ 2 / 6 := by
  have hshift : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
  exact sum_range_lt_of_hasSum_pos hshift (fun k ↦ by positivity) K

/-- **Basel partial-sum bound (`ζ(2)`).** For every `K : ℕ`,
`∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ 2 ≤ π ^ 2 / 6`. -/
theorem sum_range_one_div_succ_sq_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 :=
  (sum_range_one_div_succ_sq_lt K).le

/-- **Strict `ζ(4)` partial-sum bound.** For every `K : ℕ`,
`∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ 4 < π ^ 4 / 90`. -/
theorem sum_range_one_div_succ_pow_four_lt (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 4 < Real.pi ^ 4 / 90 := by
  have hshift : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) 1).2 hasSum_zeta_four
  exact sum_range_lt_of_hasSum_pos hshift (fun k ↦ by positivity) K

/-- **`ζ(4)` partial-sum bound.** For every `K : ℕ`,
`∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ 4 ≤ π ^ 4 / 90`. -/
theorem sum_range_one_div_succ_pow_four_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 4 ≤ Real.pi ^ 4 / 90 :=
  (sum_range_one_div_succ_pow_four_lt K).le

/-- **Squared partial-sum bound for harmonically dominated sequences.** If `0 ≤ f k` and
`f k ≤ δ / ((k : ℝ) + 1)` for all `k ∈ Finset.range K`, then
`∑ k ∈ Finset.range K, f k ^ 2 ≤ (π ^ 2 / 6) * δ ^ 2`. -/
theorem sum_range_sq_le_of_le_div_succ {f : ℕ → ℝ} {δ : ℝ} {K : ℕ}
    (hf0 : ∀ k ∈ Finset.range K, 0 ≤ f k)
    (hf : ∀ k ∈ Finset.range K, f k ≤ δ / ((k : ℝ) + 1)) :
    ∑ k ∈ Finset.range K, f k ^ 2 ≤ (Real.pi ^ 2 / 6) * δ ^ 2 := by
  calc
    ∑ k ∈ Finset.range K, f k ^ 2
        ≤ ∑ k ∈ Finset.range K, δ ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hpow : f k ^ 2 ≤ (δ / ((k : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (hf0 k hk) (hf k hk) 2
          exact hpow.trans_eq (by rw [div_pow, mul_one_div])
    _ = δ ^ 2 * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ δ ^ 2 * (Real.pi ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (sum_range_one_div_succ_sq_le K) (sq_nonneg δ)
    _ = (Real.pi ^ 2 / 6) * δ ^ 2 := mul_comm _ _

/-- **Fourth-power partial-sum bound for harmonically dominated sequences.** If `0 ≤ f k` and
`f k ≤ δ / ((k : ℝ) + 1)` for all `k ∈ Finset.range K`, then
`∑ k ∈ Finset.range K, f k ^ 4 ≤ (π ^ 4 / 90) * δ ^ 4`. -/
theorem sum_range_pow_four_le_of_le_div_succ {f : ℕ → ℝ} {δ : ℝ} {K : ℕ}
    (hf0 : ∀ k ∈ Finset.range K, 0 ≤ f k)
    (hf : ∀ k ∈ Finset.range K, f k ≤ δ / ((k : ℝ) + 1)) :
    ∑ k ∈ Finset.range K, f k ^ 4 ≤ (Real.pi ^ 4 / 90) * δ ^ 4 := by
  have hδ4 : 0 ≤ δ ^ 4 := by
    have hrew : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
    rw [hrew]
    exact sq_nonneg (δ ^ 2)
  calc
    ∑ k ∈ Finset.range K, f k ^ 4
        ≤ ∑ k ∈ Finset.range K, δ ^ 4 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 4) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hpow : f k ^ 4 ≤ (δ / ((k : ℝ) + 1)) ^ 4 :=
            pow_le_pow_left₀ (hf0 k hk) (hf k hk) 4
          exact hpow.trans_eq (by rw [div_pow, mul_one_div])
    _ = δ ^ 4 * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ 4 := (Finset.mul_sum _ _ _).symm
    _ ≤ δ ^ 4 * (Real.pi ^ 4 / 90) :=
          mul_le_mul_of_nonneg_left (sum_range_one_div_succ_pow_four_le K) hδ4
    _ = (Real.pi ^ 4 / 90) * δ ^ 4 := mul_comm _ _

/-- **Squared partial-sum bound for capped harmonic schedules.** For `0 ≤ δbar`, `0 ≤ δ`, and all
`K : ℕ`, `∑ k ∈ Finset.range K, (min δbar (δ / ((k : ℝ) + 1))) ^ 2 ≤ (π ^ 2 / 6) * δ ^ 2`. -/
theorem sum_range_min_div_succ_sq_le {δbar δ : ℝ} (hδbar : 0 ≤ δbar) (hδ : 0 ≤ δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (min δbar (δ / ((k : ℝ) + 1))) ^ 2 ≤ (Real.pi ^ 2 / 6) * δ ^ 2 :=
  sum_range_sq_le_of_le_div_succ (f := fun k ↦ min δbar (δ / ((k : ℝ) + 1)))
    (fun _ _ ↦ le_min hδbar (div_nonneg hδ (by positivity)))
    (fun _ _ ↦ min_le_right _ _)

/-- **Fourth-power partial-sum bound for capped harmonic schedules.** For `0 ≤ δbar`, `0 ≤ δ`, and
all `K : ℕ`, `∑ k ∈ Finset.range K, (min δbar (δ / ((k : ℝ) + 1))) ^ 4 ≤ (π ^ 4 / 90) * δ ^ 4`. -/
theorem sum_range_min_div_succ_pow_four_le {δbar δ : ℝ} (hδbar : 0 ≤ δbar) (hδ : 0 ≤ δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (min δbar (δ / ((k : ℝ) + 1))) ^ 4 ≤ (Real.pi ^ 4 / 90) * δ ^ 4 :=
  sum_range_pow_four_le_of_le_div_succ (f := fun k ↦ min δbar (δ / ((k : ℝ) + 1)))
    (fun _ _ ↦ le_min hδbar (div_nonneg hδ (by positivity)))
    (fun _ _ ↦ min_le_right _ _)

end ZetaPartialSums

/-! ### 5. Non-vacuity and hypothesis-sharpness counterexamples -/

section Witnesses

/-- **Non-vacuity and tightness witness for `le_of_sq_le_add_sum_range_succ_mul`.** There exist
nonnegative sequences `t, ν, T : ℕ → ℝ` with `t 0 > 0`, `ν 1 > 0`, `t 0 ^ 2 ≤ T 0`, `Monotone T`,
and `t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i` for all `k ≥ 1`, such that the tight
discriminant bound holds with exact equality at `k = 1`. -/
theorem exists_sq_le_add_sum_range_succ_mul_eq_bound :
    ∃ t ν T : ℕ → ℝ,
      (∀ k, 0 ≤ t k) ∧
      (∀ k, 0 ≤ ν k) ∧
      0 < t 0 ∧
      0 < ν 1 ∧
      t 0 ^ 2 ≤ T 0 ∧
      Monotone T ∧
      (∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range (k + 1), ν i * t i) ∧
      t 1 = (∑ i ∈ Finset.range 2, ν i) / 2 +
        Real.sqrt (T 1 + ((∑ i ∈ Finset.range 2, ν i) / 2) ^ 2) := by
  refine ⟨fun k ↦ if k = 0 then 2 else 4, fun k ↦ if k = 1 then 3 else 0, fun _ ↦ 4,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    by norm_num, by norm_num, by norm_num, monotone_const, ?_, ?_⟩
  · intro k hk
    have hmem : (1 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
    have hsingle :
        ((if (1 : ℕ) = 1 then (3 : ℝ) else 0) * (if (1 : ℕ) = 0 then 2 else 4)) ≤
          ∑ i ∈ Finset.range (k + 1),
            (if i = 1 then (3 : ℝ) else 0) * (if i = 0 then 2 else 4) :=
      Finset.single_le_sum
        (f := fun i ↦ (if i = 1 then (3 : ℝ) else 0) * (if i = 0 then 2 else 4))
        (fun i _ ↦ by split_ifs <;> norm_num) hmem
    have hval : ((if (1 : ℕ) = 1 then (3 : ℝ) else 0) * (if (1 : ℕ) = 0 then 2 else 4)) = 12 := by
      norm_num
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    linarith
  · have hsum : (∑ i ∈ Finset.range 2, if i = 1 then (3 : ℝ) else 0) = 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hsum]
    have hrad : (4 : ℝ) + (3 / 2) ^ 2 = (5 / 2) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **Sharpness of the initial bound `t 0 ^ 2 ≤ T 0` in
`le_sqrt_add_sum_of_sq_le_add_sum_range_mul`.** Dropping `t 0 ^ 2 ≤ T 0` while preserving all
other hypotheses refutes `t 1 ≤ √(T 1) + ∑ i ∈ Finset.range 1, ν i`. -/
theorem exists_not_le_sqrt_add_sum_without_init :
    ∃ t ν T : ℕ → ℝ,
      (∀ k, 0 ≤ t k) ∧
      (∀ k, 0 ≤ ν k) ∧
      Monotone T ∧
      (∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i) ∧
      ¬ (t 1 ≤ Real.sqrt (T 1) + ∑ i ∈ Finset.range 1, ν i) := by
  refine ⟨fun k ↦ if k = 0 then 4 else 2, fun k ↦ if k = 0 then 1 else 0, fun _ ↦ 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    monotone_const, ?_, ?_⟩
  · intro k hk
    have hmem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.2 (by omega)
    have hsingle :
        ((if (0 : ℕ) = 0 then (1 : ℝ) else 0) * (if (0 : ℕ) = 0 then 4 else 2)) ≤
          ∑ i ∈ Finset.range k, (if i = 0 then (1 : ℝ) else 0) * (if i = 0 then 4 else 2) :=
      Finset.single_le_sum
        (f := fun i ↦ (if i = 0 then (1 : ℝ) else 0) * (if i = 0 then 4 else 2))
        (fun i _ ↦ by split_ifs <;> norm_num) hmem
    have hval : ((if (0 : ℕ) = 0 then (1 : ℝ) else 0) * (if (0 : ℕ) = 0 then 4 else 2)) = 4 := by
      norm_num
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    linarith
  · rw [Finset.sum_range_one]
    norm_num

/-- **Sharpness of `Monotone T` in `le_sqrt_add_sum_of_sq_le_add_sum_range_mul`.** Dropping
monotonicity of `T` while preserving `0 ≤ t k`, `0 ≤ ν k`, `t 0 ^ 2 ≤ T 0`, and the exclusive
quadratic recursion for all `k ≥ 1` refutes `t 2 ≤ √(T 2) + ∑ i ∈ Finset.range 2, ν i`. -/
theorem exists_not_le_sqrt_add_sum_without_monotone :
    ∃ t ν T : ℕ → ℝ,
      (∀ k, 0 ≤ t k) ∧
      (∀ k, 0 ≤ ν k) ∧
      t 0 ^ 2 ≤ T 0 ∧
      (∀ k, 1 ≤ k → t k ^ 2 ≤ T k + ∑ i ∈ Finset.range k, ν i * t i) ∧
      ¬ (t 2 ≤ Real.sqrt (T 2) + ∑ i ∈ Finset.range 2, ν i) := by
  refine ⟨fun k ↦ if k = 0 then 0 else if k = 1 then 3 else 2,
    fun k ↦ if k = 1 then 4 / 3 else 0,
    fun k ↦ if k = 1 then 9 else 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    by norm_num, ?_, ?_⟩
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Finset.sum_range_one]
      norm_num
    · have hmem : (1 : ℕ) ∈ Finset.range k := Finset.mem_range.2 hk2
      have hsingle :
          ((if (1 : ℕ) = 1 then (4 / 3 : ℝ) else 0) *
            (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 3 else 2)) ≤
            ∑ i ∈ Finset.range k,
              (if i = 1 then (4 / 3 : ℝ) else 0) *
                (if i = 0 then 0 else if i = 1 then 3 else 2) :=
        Finset.single_le_sum
          (f := fun i ↦ (if i = 1 then (4 / 3 : ℝ) else 0) *
            (if i = 0 then 0 else if i = 1 then 3 else 2))
          (fun i _ ↦ by split_ifs <;> norm_num) hmem
      have hval :
          ((if (1 : ℕ) = 1 then (4 / 3 : ℝ) else 0) *
            (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 3 else 2)) = 4 := by
        norm_num
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp only [hk0, hk1, ↓reduceIte]
      linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num

/-- **Necessity of clipping `max 0 (ρ 0 - ν_★)` in
`le_fixedPoint_add_pow_mul_max_of_le_one_sub_two_mul_add_sqrt`.** At `a = 0`, `b = 1`,
`q = 1 / 4 ∈ (0, 1 / 2]`, and `ρ 0 = 0`, `ρ k = 1` (`k ≥ 1`), the exact fixed point is `ν_★ = 2`,
every step satisfies `ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * √(ρ k) + b`, and yet the unclipped
signed bound `ρ 1 ≤ ν_★ + (1 - q) * (ρ 0 - ν_★)` fails (`1 ≤ 1 / 2` is false). -/
theorem exists_not_unclipped_fixedPoint_contraction :
    ∃ (ρ : ℕ → ℝ) (q a b : ℝ),
      0 < q ∧ q ≤ 1 / 2 ∧
      (∀ k, 0 ≤ ρ k) ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (∀ k, ρ (k + 1) ≤ (1 - 2 * q) * ρ k + a * Real.sqrt (ρ k) + b) ∧
      ¬ (ρ 1 ≤ ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2 +
          (1 - q) * (ρ 0 - ((a + Real.sqrt (a ^ 2 + 8 * q * b)) / (4 * q)) ^ 2)) := by
  refine ⟨fun k ↦ if k = 0 then 0 else 1, 1 / 4, 0, 1,
    by norm_num, by norm_num,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> norm_num
  · have hν :
        (((0 : ℝ) + Real.sqrt ((0 : ℝ) ^ 2 + 8 * (1 / 4) * 1)) / (4 * (1 / 4))) ^ 2 = 2 := by
      have hrad : (0 : ℝ) ^ 2 + 8 * (1 / 4) * 1 = 2 := by norm_num
      rw [hrad, zero_add, show (4 : ℝ) * (1 / 4) = 1 by norm_num, div_one]
      exact Real.sq_sqrt (by norm_num)
    rw [hν]
    norm_num

end Witnesses

end Optimization

end

end
