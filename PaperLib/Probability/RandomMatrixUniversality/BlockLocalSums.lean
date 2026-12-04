/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockLocalShift

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Log-Cutoff Harmonic & Pairwise Sum Bounds

Establishes deterministic bounds on `rigidBlockBox` for the 1-body derivative sum
`∑ j, (logCutoffDeriv E₀ d₁ d₂ (u j))^2` and the 2-body difference quotient sum
`∑_{i < j} (logCutoff E₀ d₁ d₂ (u j) - logCutoff E₀ d₁ d₂ (u i))^2 / (u j - u i)^2`.
-/

public section
noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ProbabilityTheory

private lemma sum_Ico_inv_sq_le (m₀ n : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ m ∈ Finset.Ico m₀ n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (m₀ : ℝ) := by
  rcases le_or_gt n m₀ with hle | hlt
  · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]; positivity
  · have hsplit : Finset.Ico m₀ n = insert m₀ (Finset.Ico (m₀ + 1) n) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m₀ ∉ Finset.Ico (m₀ + 1) n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
    have hfirst : (1 : ℝ) / (m₀ : ℝ) ^ 2 ≤ 1 / (m₀ : ℝ) := by
      refine one_div_le_one_div_of_le hm₀_pos ?_
      nlinarith
    have hterm : ∀ m ∈ Finset.Ico (m₀ + 1) n,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤
          (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm2]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hcast, div_sub_div _ _ hm1_pos.ne' hm_pos.ne', one_mul, mul_one,
        show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring]
      refine one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos) ?_
      nlinarith
    have hrest :
        ∑ m ∈ Finset.Ico (m₀ + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (m₀ : ℝ) := by
      calc ∑ m ∈ Finset.Ico (m₀ + 1) n, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Ico (m₀ + 1) n,
              ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ r ∈ Finset.range (n - (m₀ + 1)),
              ((1 : ℝ) / ((m₀ + r : ℕ) : ℝ) -
                (1 : ℝ) / ((m₀ + (r + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have h1 : m₀ + 1 + r - 1 = m₀ + r := by omega
            have h2 : m₀ + 1 + r = m₀ + (r + 1) := by omega
            rw [h1, h2]
        _ = (1 : ℝ) / (m₀ : ℝ) - (1 : ℝ) / ((m₀ + (n - (m₀ + 1)) : ℕ) : ℝ) := by
            simpa using Finset.sum_range_sub'
              (fun r : ℕ ↦ (1 : ℝ) / ((m₀ + r : ℕ) : ℝ)) (n - (m₀ + 1))
        _ ≤ 1 / (m₀ : ℝ) := sub_le_self _ (by positivity)
    calc (1 : ℝ) / (m₀ : ℝ) ^ 2 + ∑ m ∈ Finset.Ico (m₀ + 1) n, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ 1 / (m₀ : ℝ) + 1 / (m₀ : ℝ) := add_le_add hfirst hrest
      _ = 2 / (m₀ : ℝ) := by ring

private lemma sum_Ico_inv_le (m₀ m₁ : ℕ) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m₁) :
    ∑ m ∈ Finset.Ico m₀ m₁, (1 : ℝ) / (m : ℝ) ≤
      Real.log ((m₁ : ℝ) / (m₀ : ℝ)) + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [Finset.Ico_self, Finset.sum_empty, div_self (by positivity), Real.log_one]; norm_num
  · have hsplit : Finset.Ico m₀ m₁ = insert m₀ (Finset.Ico (m₀ + 1) m₁) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m₀ ∉ Finset.Ico (m₀ + 1) m₁ := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
    have hfirst : (1 : ℝ) / (m₀ : ℝ) ≤ 1 := div_le_one_of_le₀ hm₀_ge1 hm₀_pos.le
    have hterm : ∀ m ∈ Finset.Ico (m₀ + 1) m₁,
        (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
      intro m hm_mem
      rw [Finset.mem_Ico] at hm_mem
      have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', hcast] at hlog
      have hdiv : ((m : ℝ) - 1) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      rw [hcast]
      linarith
    have hrest : ∑ m ∈ Finset.Ico (m₀ + 1) m₁, (1 : ℝ) / (m : ℝ) ≤
        Real.log ((m₁ : ℝ) / (m₀ : ℝ)) := by
      have hpos_m : 0 < m₀ + (m₁ - (m₀ + 1)) := by omega
      calc ∑ m ∈ Finset.Ico (m₀ + 1) m₁, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ Finset.Ico (m₀ + 1) m₁,
              (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = ∑ r ∈ Finset.range (m₁ - (m₀ + 1)),
              (Real.log ((m₀ + (r + 1) : ℕ) : ℝ) - Real.log ((m₀ + r : ℕ) : ℝ)) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have h1 : m₀ + 1 + r - 1 = m₀ + r := by omega
            have h2 : m₀ + 1 + r = m₀ + (r + 1) := by omega
            rw [h1, h2]
        _ = Real.log ((m₀ + (m₁ - (m₀ + 1)) : ℕ) : ℝ) - Real.log (m₀ : ℝ) := by
            simpa using Finset.sum_range_sub
              (fun r : ℕ ↦ Real.log ((m₀ + r : ℕ) : ℝ)) (m₁ - (m₀ + 1))
        _ ≤ Real.log (m₁ : ℝ) - Real.log (m₀ : ℝ) := by
            refine sub_le_sub_right (Real.log_le_log (by positivity) ?_) _
            exact_mod_cast (by omega : m₀ + (m₁ - (m₀ + 1)) ≤ m₁)
        _ = Real.log ((m₁ : ℝ) / (m₀ : ℝ)) := by
            have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
            exact (Real.log_div hm₁_pos.ne' hm₀_pos.ne').symm
    linarith

private lemma sum_Ico_inv_rpow_three_halves_le (m₀ n : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ m ∈ Finset.Ico m₀ n, (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) ≤
      4 / Real.sqrt (m₀ : ℝ) := by
  rcases le_or_gt n m₀ with hle | hlt
  · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]; positivity
  · have hsplit : Finset.Ico m₀ n = insert m₀ (Finset.Ico (m₀ + 1) n) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m₀ ∉ Finset.Ico (m₀ + 1) n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
    have hsq₀ : Real.sqrt (m₀ : ℝ) ≤ (m₀ : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hm₀_ge1 (by norm_num)
    have hfirst : (1 : ℝ) / (m₀ : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 / Real.sqrt (m₀ : ℝ) := by
      have h1 : (1 : ℝ) / (m₀ : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 / Real.sqrt (m₀ : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm₀_pos) hsq₀
      have h2 : (1 : ℝ) / Real.sqrt (m₀ : ℝ) ≤ 2 / Real.sqrt (m₀ : ℝ) := by
        gcongr; norm_num
      exact h1.trans h2
    have hterm : ∀ m ∈ Finset.Ico (m₀ + 1) n,
        (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) ≤
          2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ) := by
      intro m hm_mem
      rw [Finset.mem_Ico] at hm_mem
      have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - 1)
      have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : m - 1 ≤ m)
      have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsq1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hsq1_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt hm1_le
      have hdiff_sq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        nlinarith [Real.mul_self_sqrt hm_pos.le, Real.mul_self_sqrt hm1_pos.le, hcast]
      have hdiff_ge : 1 / (2 * Real.sqrt (m : ℝ)) ≤
          Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
        have hsum_le :
            Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
          linarith
        have hinv := one_div_le_one_div_of_le hsum_pos hsum_le
        have heq : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) =
            1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          eq_one_div_of_mul_eq_one_left hdiff_sq
        rwa [← heq] at hinv
      have hrpow_eq : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * Real.sqrt (m : ℝ) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hden_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
            ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right hsq1_le hsq_pos.le
          _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have hsub_eq : 2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ) =
          2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
        field_simp [hsq1_pos.ne', hsq_pos.ne']
      rw [hrpow_eq, hsub_eq]
      calc 1 / ((m : ℝ) * Real.sqrt (m : ℝ))
          = (2 * (1 / (2 * Real.sqrt (m : ℝ)))) / (m : ℝ) := by
            field_simp [hm_pos.ne', hsq_pos.ne']
        _ ≤ (2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) / (m : ℝ) := by gcongr
        _ ≤ (2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) /
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hsq1_le))
              (mul_pos hsq1_pos hsq_pos) hden_le
    have hrest : ∑ m ∈ Finset.Ico (m₀ + 1) n, (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) ≤
        2 / Real.sqrt (m₀ : ℝ) := by
      calc ∑ m ∈ Finset.Ico (m₀ + 1) n, (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2)
          ≤ ∑ m ∈ Finset.Ico (m₀ + 1) n,
              (2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ r ∈ Finset.range (n - (m₀ + 1)),
              (2 / Real.sqrt ((m₀ + r : ℕ) : ℝ) -
                2 / Real.sqrt ((m₀ + (r + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have h1 : m₀ + 1 + r - 1 = m₀ + r := by omega
            have h2 : m₀ + 1 + r = m₀ + (r + 1) := by omega
            rw [h1, h2]
        _ = 2 / Real.sqrt (m₀ : ℝ) - 2 / Real.sqrt ((m₀ + (n - (m₀ + 1)) : ℕ) : ℝ) := by
            simpa using Finset.sum_range_sub'
              (fun r : ℕ ↦ 2 / Real.sqrt ((m₀ + r : ℕ) : ℝ)) (n - (m₀ + 1))
        _ ≤ 2 / Real.sqrt (m₀ : ℝ) := sub_le_self _ (by positivity)
    calc (1 : ℝ) / (m₀ : ℝ) ^ ((3 : ℝ) / 2) +
          ∑ m ∈ Finset.Ico (m₀ + 1) n, (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2)
        ≤ 2 / Real.sqrt (m₀ : ℝ) + 2 / Real.sqrt (m₀ : ℝ) := add_le_add hfirst hrest
      _ = 4 / Real.sqrt (m₀ : ℝ) := by ring

private lemma sq_log_le_sixteen_sqrt {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
  set s := Real.sqrt (Real.sqrt t)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht_pos)
  have hpow : s ^ 4 = t := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt t) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg t)]
      _ = t := Real.sq_sqrt ht_pos.le
  have hlog_le : Real.log t ≤ 4 * s := by
    have hs_log := Real.log_le_sub_one_of_pos hs_pos
    rw [← hpow, Real.log_pow]
    push_cast
    linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  calc (Real.log t) ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    _ = 16 * s ^ 2 := by ring
    _ = 16 * Real.sqrt t := by rw [Real.sq_sqrt (Real.sqrt_nonneg t)]

private lemma log_clamped_ratio_eq {E₀ d₁ d₂ x₁ x₂ : ℝ}
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    |Real.log (clampedDist E₀ d₁ d₂ x₂) - Real.log (clampedDist E₀ d₁ d₂ x₁)| =
      Real.log (max (clampedDist E₀ d₁ d₂ x₁) (clampedDist E₀ d₁ d₂ x₂) /
        min (clampedDist E₀ d₁ d₂ x₁) (clampedDist E₀ d₁ d₂ x₂)) := by
  set r₁ := clampedDist E₀ d₁ d₂ x₁
  set r₂ := clampedDist E₀ d₁ d₂ x₂
  have hr1_pos : 0 < r₁ := lt_of_lt_of_le hd₁ (clampedDist_ge hd)
  have hr2_pos : 0 < r₂ := lt_of_lt_of_le hd₁ (clampedDist_ge hd)
  rcases le_total r₁ r₂ with hr | hr
  · rw [min_eq_left hr, max_eq_right hr,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hr1_pos hr)),
      Real.log_div hr2_pos.ne' hr1_pos.ne']
  · rw [min_eq_right hr, max_eq_left hr, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hr2_pos hr)),
      Real.log_div hr1_pos.ne' hr2_pos.ne']

theorem sum_logCutoffDeriv_sq_le {N a K : ℕ} (hN : 1 ≤ N) (haK : a + K ≤ N)
    {Δ₀ d₁ d₂ C₀ : ℝ} (_hΔ : 0 ≤ Δ₀) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (_hC₀ : 0 ≤ C₀)
    (E₀ : ℝ) (j₀ : Fin K)
    (hj₀ : |classicalIncLoc N (blockIdx haK j₀) - E₀| ≤ C₀ / (N : ℝ))
    (hscale : 4 * (Δ₀ + C₀ / (N : ℝ)) ≤ d₁)
    {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K haK Δ₀) :
    ∑ j : Fin K, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 ≤
      9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL_pos : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  let γ := fun j : Fin K ↦ classicalIncLoc N (blockIdx haK j)
  let Sact := (Finset.univ : Finset (Fin K)).filter fun j ↦ d₁ < |u j - E₀|
  have hsum_act : ∑ j : Fin K, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 =
      ∑ j ∈ Sact, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ d₁ < |u j - E₀|)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ ¬ d₁ < |u j - E₀|),
        (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle : |u j - E₀| ≤ d₁ := not_lt.mp (Finset.mem_filter.mp hj).2
      simp [logCutoffDeriv_def, hle]
    rw [hzero, add_zero]
  have hterm_le : ∀ j ∈ Sact, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 ≤
      (9 * (N : ℝ) ^ 2 / (16 * (Real.log (d₂ / d₁)) ^ 2)) *
        ((1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2) ∧
      j.val ≠ j₀.val := fun j hj ↦ by
    have hd1_lt : d₁ < |u j - E₀| := (Finset.mem_filter.mp hj).2
    have hu_j : |u j - γ j| < Δ₀ := (rigidBlockBox_def N a K haK Δ₀ ▸ hu) j
    have hne : j.val ≠ j₀.val := by
      intro heq
      have hj_eq : j = j₀ := Fin.ext heq
      subst hj_eq
      have htri : |u j - E₀| ≤ |u j - γ j| + |γ j - E₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u j - γ j) (γ j - E₀)
      linarith
    let m : ℕ := Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
    have hm_pos : 1 ≤ m := by dsimp only [m]; omega
    have hγ_lower : Real.pi * (m : ℝ) / (N : ℝ) ≤ |γ j - γ j₀| := by
      rcases le_total j₀ j with hle | hle
      · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK j).val - (blockIdx haK j₀).val = m := by
          simp only [blockIdx_def, m]; omega
        rw [hsub] at hb
        exact hb.trans (le_abs_self _)
      · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK j₀).val - (blockIdx haK j).val = m := by
          simp only [blockIdx_def, m]; omega
        rw [hsub] at hb
        rw [abs_sub_comm]
        exact hb.trans (le_abs_self _)
    have htri : |γ j - γ j₀| ≤ |u j - E₀| + |u j - γ j| + |γ j₀ - E₀| := by
      have heq : γ j - γ j₀ = (u j - E₀) - (u j - γ j) - (γ j₀ - E₀) := by ring
      rw [heq]
      linarith [abs_sub ((u j - E₀) - (u j - γ j)) (γ j₀ - E₀),
        abs_sub (u j - E₀) (u j - γ j)]
    have hu_lower : 2 * (m : ℝ) / (N : ℝ) ≤ |u j - E₀| := by
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have h1 : 3 * ((m : ℝ) / (N : ℝ)) ≤ |u j - E₀| + d₁ / 4 := by
        calc 3 * ((m : ℝ) / (N : ℝ))
            = 3 * (m : ℝ) / (N : ℝ) := by ring
          _ ≤ Real.pi * (m : ℝ) / (N : ℝ) := by gcongr
          _ ≤ |γ j - γ j₀| := hγ_lower
          _ ≤ |u j - E₀| + |u j - γ j| + |γ j₀ - E₀| := htri
          _ ≤ |u j - E₀| + Δ₀ + C₀ / (N : ℝ) := by linarith
          _ ≤ |u j - E₀| + d₁ / 4 := by linarith
      have h2 : 2 * ((m : ℝ) / (N : ℝ)) ≤ |u j - E₀| := by linarith [hd1_lt]
      linarith [show 2 * (m : ℝ) / (N : ℝ) = 2 * ((m : ℝ) / (N : ℝ)) by ring]
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hder := abs_logCutoffDeriv_le E₀ d₁ d₂ (u j) hd₁ hd
    have hder_m : |logCutoffDeriv E₀ d₁ d₂ (u j)| ≤
        3 * (N : ℝ) / (4 * Real.log (d₂ / d₁) * (m : ℝ)) := by
      calc |logCutoffDeriv E₀ d₁ d₂ (u j)|
          ≤ 3 / (2 * Real.log (d₂ / d₁) * |u j - E₀|) := hder
        _ ≤ 3 / (2 * Real.log (d₂ / d₁) * (2 * (m : ℝ) / (N : ℝ))) := by
            gcongr
        _ = 3 * (N : ℝ) / (4 * Real.log (d₂ / d₁) * (m : ℝ)) := by
            field_simp [hL_pos.ne', hm_r_pos.ne', hN_pos.ne']; ring
    refine ⟨?_, hne⟩
    calc (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2
        = |logCutoffDeriv E₀ d₁ d₂ (u j)| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * (N : ℝ) / (4 * Real.log (d₂ / d₁) * (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hder_m 2
      _ = (9 * (N : ℝ) ^ 2 / (16 * (Real.log (d₂ / d₁)) ^ 2)) *
            ((1 : ℝ) / (m : ℝ) ^ 2) := by
          ring
  let S₁ := Sact.filter fun j : Fin K ↦ j₀.val < j.val
  let S₂ := Sact.filter fun j : Fin K ↦ j.val < j₀.val
  have hS_eq : Sact = S₁ ∪ S₂ := by
    ext j
    simp only [S₁, S₂, Sact, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hne := (hterm_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl ⟨hj, hgt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hsum1 :
      ∑ j ∈ S₁,
        (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun j : Fin K ↦ j.val - j₀.val) S₁ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab; ext; omega
    have hmap : ∀ j ∈ S₁, j.val - j₀.val ∈ Finset.Ico 1 (K + 1) := fun j hj ↦ by
      have h2 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hterm_eq : ∀ j ∈ S₁,
        (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2 =
          (1 : ℝ) / ((j.val - j₀.val : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
      have h2 := (Finset.mem_filter.mp hj).2
      have heq : Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) = j.val - j₀.val := by omega
      rw [heq]
    calc ∑ j ∈ S₁, (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2
        = ∑ j ∈ S₁, (1 : ℝ) / ((j.val - j₀.val : ℕ) : ℝ) ^ 2 :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ m ∈ S₁.image (fun j : Fin K ↦ j.val - j₀.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 / ((1 : ℕ) : ℝ) := sum_Ico_inv_sq_le 1 (K + 1) le_rfl
      _ = 2 := by norm_num
  have hsum2 :
      ∑ j ∈ S₂,
        (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun j : Fin K ↦ j₀.val - j.val) S₂ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab; ext; omega
    have hmap : ∀ j ∈ S₂, j₀.val - j.val ∈ Finset.Ico 1 (K + 1) := fun j hj ↦ by
      have h2 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hterm_eq : ∀ j ∈ S₂,
        (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2 =
          (1 : ℝ) / ((j₀.val - j.val : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
      have h2 := (Finset.mem_filter.mp hj).2
      have heq : Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) = j₀.val - j.val := by omega
      rw [heq]
    calc ∑ j ∈ S₂, (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2
        = ∑ j ∈ S₂, (1 : ℝ) / ((j₀.val - j.val : ℕ) : ℝ) ^ 2 :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ m ∈ S₂.image (fun j : Fin K ↦ j₀.val - j.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun _ _ _ ↦ by positivity
      _ ≤ 2 / ((1 : ℕ) : ℝ) := sum_Ico_inv_sq_le 1 (K + 1) le_rfl
      _ = 2 := by norm_num
  rw [hsum_act]
  calc ∑ j ∈ Sact, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2
      ≤ ∑ j ∈ Sact, (9 * (N : ℝ) ^ 2 / (16 * (Real.log (d₂ / d₁)) ^ 2)) *
          ((1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun j hj ↦ (hterm_le j hj).1
    _ = (9 * (N : ℝ) ^ 2 / (16 * (Real.log (d₂ / d₁)) ^ 2)) *
          ∑ j ∈ Sact,
            (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (9 * (N : ℝ) ^ 2 / (16 * (Real.log (d₂ / d₁)) ^ 2)) *
          ((∑ j ∈ S₁, (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2) +
            ∑ j ∈ S₂,
              (1 : ℝ) / (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ^ 2) := by
        rw [hS_eq, Finset.sum_union hdisj]
    _ ≤ (9 * (N : ℝ) ^ 2 / (16 * (Real.log (d₂ / d₁)) ^ 2)) * (2 + 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
    _ = 9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2) := by ring

theorem sum_pair_logCutoff_sq_div_sq_le {N a K : ℕ} (hN : 1 ≤ N) (haK : a + K ≤ N)
    {yL yR Δ₀ d₁ d₂ κ C₀ : ℝ} (hΔ : 0 ≤ Δ₀) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₀ : 0 ≤ C₀)
    (ha_lo : κ * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ) * (N : ℝ))
    (E₀ : ℝ) (j₀ : Fin K)
    (hj₀ : |classicalIncLoc N (blockIdx haK j₀) - E₀| ≤ C₀ / (N : ℝ))
    (hscale : 4 * ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 2) ≤ d₁ * (N : ℝ))
    {u : Fin K → ℝ} (hu_ch : u ∈ blockChamber K yL yR)
    (hu_box : u ∈ rigidBlockBox N a K haK Δ₀) :
    ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 /
          (u p.1.2 - u p.1.1) ^ 2 ≤
      9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
        (2 * (Real.log (d₂ / d₁) + 6) +
          192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ + 1)) *
            (Real.log (d₂ / d₁) + 6)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd₂ : 0 < d₂ := hd₁.trans hd
  have hL_pos : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  let γ := fun j : Fin K ↦ classicalIncLoc N (blockIdx haK j)
  let M₁ : ℕ := Nat.floor (d₁ * (N : ℝ))
  let M_Δ : ℕ := Nat.ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ)) + 1
  let M_far : ℕ := Nat.ceil ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3) + 1
  let M₂ : ℕ := max M₁ M_far
  have hΔN_nn : 0 ≤ (Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) := by positivity
  have hM₁_ge8 : 8 ≤ M₁ := by
    have h8 : (8 : ℝ) ≤ d₁ * (N : ℝ) := by linarith
    exact Nat.le_floor h8
  have hM₁_pos : 1 ≤ M₁ := by omega
  have hM₁_rpos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
  have hM₁_le : (M₁ : ℝ) ≤ d₁ * (N : ℝ) := Nat.floor_le (by positivity)
  have hM₁_ge_half : d₁ * (N : ℝ) / 2 ≤ (M₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (d₁ * (N : ℝ))
    have h1 : (8 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_ge8
    linarith
  have hMΔ_le_M₁ : M_Δ ≤ M₁ := by
    have hceil : (M_Δ : ℝ) ≤ (Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 2 := by
      dsimp only [M_Δ]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hΔN_nn]
    exact Nat.le_floor (by linarith)
  have hM₁_le_M₂ : M₁ ≤ M₂ := le_max_left _ _
  have hM₂_ge1 : 1 ≤ M₂ := le_trans hM₁_pos hM₁_le_M₂
  have hM₂_rpos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂_ge1
  have hM₂_le_d₂N : (M₂ : ℝ) ≤ d₂ * (N : ℝ) := by
    have h1 : (Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) ≤ d₁ * (N : ℝ) / 4 := by linarith
    have hd₂N_ge8 : (8 : ℝ) ≤ d₂ * (N : ℝ) := by
      have : d₁ * (N : ℝ) < d₂ * (N : ℝ) := mul_lt_mul_of_pos_right hd hN_pos
      linarith [show (8 : ℝ) ≤ d₁ * (N : ℝ) by linarith]
    have hMfar_le : (M_far : ℝ) ≤ d₂ * (N : ℝ) := by
      have hceil : (M_far : ℝ) ≤ (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3 + 2 := by
        dsimp only [M_far]; rw [Nat.cast_add, Nat.cast_one]
        have hnn : 0 ≤ (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3 := by positivity
        linarith [Nat.ceil_lt_add_one hnn]
      have hnum : (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3 ≤
          (5 / 12 : ℝ) * (d₂ * (N : ℝ)) := by
        have : d₁ * (N : ℝ) ≤ d₂ * (N : ℝ) := mul_le_mul_of_nonneg_right hd.le hN_pos.le
        linarith [show (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) =
          d₂ * (N : ℝ) + (Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) by ring]
      linarith
    have hM₁_le_d₂N : (M₁ : ℝ) ≤ d₂ * (N : ℝ) :=
      hM₁_le.trans (mul_le_mul_of_nonneg_right hd.le hN_pos.le)
    dsimp only [M₂]
    rw [Nat.cast_max]
    exact max_le hM₁_le_d₂N hMfar_le
  have hM₂_div_M₁ : (M₂ : ℝ) / (M₁ : ℝ) ≤ 2 * (d₂ / d₁) := by
    calc (M₂ : ℝ) / (M₁ : ℝ) ≤ (d₂ * (N : ℝ)) / (d₁ * (N : ℝ) / 2) :=
          div_le_div₀ (mul_nonneg hd₂.le hN_pos.le) hM₂_le_d₂N (by positivity) hM₁_ge_half
      _ = 2 * (d₂ / d₁) := by field_simp [hN_pos.ne', hd₁.ne']
  let q_fn : {ij : Fin K × Fin K // ij.1 < ij.2} → ℕ := fun p ↦
    min (Int.natAbs ((p.1.1.val : ℤ) - (j₀.val : ℤ)))
      (Int.natAbs ((p.1.2.val : ℤ) - (j₀.val : ℤ)))
  let m_fn : {ij : Fin K × Fin K // ij.1 < ij.2} → ℕ := fun p ↦ p.1.2.val - p.1.1.val
  have hγ_lower : ∀ j : Fin K,
      Real.pi * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) ≤
        |γ j - γ j₀| := by
    intro j
    let qj := Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
    rcases le_total j₀ j with hle | hle
    · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
      have hb := classicalIncLoc_sub_ge hN hle'
      have hsub : (blockIdx haK j).val - (blockIdx haK j₀).val = qj := by
        simp only [blockIdx_def, qj]; omega
      rw [hsub] at hb
      exact hb.trans (le_abs_self _)
    · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
      have hb := classicalIncLoc_sub_ge hN hle'
      have hsub : (blockIdx haK j₀).val - (blockIdx haK j).val = qj := by
        simp only [blockIdx_def, qj]; omega
      rw [hsub] at hb
      rw [abs_sub_comm]
      exact hb.trans (le_abs_self _)
  have hγ_upper : ∀ j : Fin K,
      |γ j - γ j₀| ≤ (2 * Real.pi / Real.sqrt κ) *
        (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) := by
    intro j
    let qj := Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
    rcases le_total j₀ j with hle | hle
    · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
      have hb := classicalIncLoc_sub_le_bulk hN hκ hle'
        (by rw [blockIdx_def]; dsimp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j₀.val])
        (by
          rw [blockIdx_def]; dsimp
          have hj_le : ((a + j.val + 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
            exact_mod_cast (by omega : a + j.val + 1 ≤ a + K)
          push_cast at hj_le haK_hi ⊢; linarith)
      have hsub : (blockIdx haK j).val - (blockIdx haK j₀).val = qj := by
        simp only [blockIdx_def, qj]; omega
      rw [hsub] at hb
      rwa [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle'))]
    · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
      have hb := classicalIncLoc_sub_le_bulk hN hκ hle'
        (by rw [blockIdx_def]; dsimp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.val])
        (by
          rw [blockIdx_def]; dsimp
          have hj₀_le : ((a + j₀.val + 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
            exact_mod_cast (by omega : a + j₀.val + 1 ≤ a + K)
          push_cast at hj₀_le haK_hi ⊢; linarith)
      have hsub : (blockIdx haK j₀).val - (blockIdx haK j).val = qj := by
        simp only [blockIdx_def, qj]; omega
      rw [hsub] at hb
      rw [abs_sub_comm]
      rwa [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle'))]
  have hu_lower : ∀ j : Fin K,
      3 * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) -
          (Δ₀ + C₀ / (N : ℝ)) ≤
        |u j - E₀| := fun j ↦ by
    have hu_j : |u j - γ j| < Δ₀ := (rigidBlockBox_def N a K haK Δ₀ ▸ hu_box) j
    have htri : |γ j - γ j₀| ≤ |u j - E₀| + |u j - γ j| + |γ j₀ - E₀| := by
      have heq : γ j - γ j₀ = (u j - E₀) - (u j - γ j) - (γ j₀ - E₀) := by ring
      rw [heq]
      linarith [abs_sub ((u j - E₀) - (u j - γ j)) (γ j₀ - E₀),
        abs_sub (u j - E₀) (u j - γ j)]
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have h3 : 3 * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) ≤
        |γ j - γ j₀| := by
      calc 3 * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ)
          ≤ Real.pi * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) := by
            gcongr
        _ ≤ |γ j - γ j₀| := hγ_lower j
    linarith
  have hu_upper : ∀ j : Fin K,
      |u j - E₀| ≤ (2 * Real.pi / Real.sqrt κ) *
          (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) +
          (Δ₀ + C₀ / (N : ℝ)) := fun j ↦ by
    have hu_j : |u j - γ j| < Δ₀ := (rigidBlockBox_def N a K haK Δ₀ ▸ hu_box) j
    have htri : |u j - E₀| ≤ |γ j - γ j₀| + |u j - γ j| + |γ j₀ - E₀| := by
      have heq : u j - E₀ = (γ j - γ j₀) + (u j - γ j) + (γ j₀ - E₀) := by ring
      rw [heq]
      linarith [abs_add_le ((γ j - γ j₀) + (u j - γ j)) (γ j₀ - E₀),
        abs_add_le (γ j - γ j₀) (u j - γ j)]
    linarith [hγ_upper j]
  let T : {ij : Fin K × Fin K // ij.1 < ij.2} → ℝ := fun p ↦
    (logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 /
      (u p.1.2 - u p.1.1) ^ 2
  have hT_zero_far : ∀ p, M₂ < q_fn p → T p = 0 := fun p hq ↦ by
    have hge_M₂ : (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3 ≤ (q_fn p : ℝ) := by
      have hceil := Nat.le_ceil ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3)
      have hfar_lt : M_far ≤ q_fn p := (le_max_right M₁ M_far).trans hq.le
      have hcast : (Nat.ceil ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3) : ℝ) ≤
          (q_fn p : ℝ) := by
        exact_mod_cast (by dsimp only [M_far] at hfar_lt; omega :
          Nat.ceil ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3) ≤ q_fn p)
      exact hceil.trans hcast
    have hd2_le : ∀ j : Fin K, q_fn p ≤ Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) →
        d₂ ≤ |u j - E₀| := fun j hqj ↦ by
      have hqj_r : (q_fn p : ℝ) ≤ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) := by
        exact_mod_cast hqj
      have h3 : (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) ≤ 3 * (q_fn p : ℝ) := by linarith
      have h4 : d₂ + (Δ₀ + C₀ / (N : ℝ)) ≤ 3 * (q_fn p : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]; linarith
      have h5 : 3 * (q_fn p : ℝ) / (N : ℝ) ≤
          3 * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) := by gcongr
      linarith [hu_lower j]
    have h1 := logCutoff_eq_zero hd₁ hd (hd2_le p.1.1 (min_le_left _ _))
    have h2 := logCutoff_eq_zero hd₁ hd (hd2_le p.1.2 (min_le_right _ _))
    dsimp only [T]; rw [h1, h2, sub_self, zero_pow two_ne_zero, zero_div]
  have hrlo_ge : ∀ p : {ij : Fin K × Fin K // ij.1 < ij.2},
      T p ≠ 0 → (max M₁ (q_fn p) : ℝ) / (N : ℝ) ≤
        min (clampedDist E₀ d₁ d₂ (u p.1.1)) (clampedDist E₀ d₁ d₂ (u p.1.2)) :=
    fun p hne ↦ by
      let r₁ := clampedDist E₀ d₁ d₂ (u p.1.1)
      let r₂ := clampedDist E₀ d₁ d₂ (u p.1.2)
      have hlt_d₂ : min r₁ r₂ < d₂ := by
        by_contra hge
        push Not at hge
        have hd2_1 : d₂ ≤ |u p.1.1 - E₀| := by
          by_contra hlt
          push Not at hlt
          have hc : r₁ < d₂ := by
            dsimp only [r₁]
            rw [clampedDist_def]
            exact min_lt_of_left_lt (max_lt hlt hd)
          have hmin : min r₁ r₂ < d₂ := min_lt_of_left_lt hc
          linarith
        have hd2_2 : d₂ ≤ |u p.1.2 - E₀| := by
          by_contra hlt
          push Not at hlt
          have hc : r₂ < d₂ := by
            dsimp only [r₂]
            rw [clampedDist_def]
            exact min_lt_of_left_lt (max_lt hlt hd)
          have hmin : min r₁ r₂ < d₂ := min_lt_of_right_lt hc
          linarith
        apply hne
        dsimp only [T]
        rw [logCutoff_eq_zero hd₁ hd hd2_1, logCutoff_eq_zero hd₁ hd hd2_2, sub_self,
          zero_pow two_ne_zero, zero_div]
      rcases le_or_gt (q_fn p) M₁ with hqM₁ | hM₁q
      · rw [max_eq_left (by exact_mod_cast hqM₁ : (q_fn p : ℝ) ≤ (M₁ : ℝ))]
        calc (M₁ : ℝ) / (N : ℝ) ≤ (d₁ * (N : ℝ)) / (N : ℝ) :=
              div_le_div_of_nonneg_right hM₁_le hN_pos.le
          _ = d₁ := mul_div_cancel_right₀ d₁ hN_pos.ne'
          _ ≤ min r₁ r₂ := le_min (clampedDist_ge hd.le) (clampedDist_ge hd.le)
      · rw [max_eq_right (by exact_mod_cast hM₁q.le : (M₁ : ℝ) ≤ (q_fn p : ℝ))]
        have hMΔ_lt : M_Δ ≤ q_fn p := le_trans hMΔ_le_M₁ hM₁q.le
        have hΔ_bd : Δ₀ + C₀ / (N : ℝ) ≤ (q_fn p : ℝ) / (N : ℝ) := by
          have hceil := Nat.le_ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ))
          have hcast :
              (Nat.ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ)) : ℝ) ≤ (q_fn p : ℝ) := by
            exact_mod_cast (by dsimp only [M_Δ] at hMΔ_lt; omega :
              Nat.ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ)) ≤ q_fn p)
          rw [le_div_iff₀ hN_pos]
          exact hceil.trans hcast
        have hpt : ∀ j : Fin K, q_fn p ≤ Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) →
            (q_fn p : ℝ) / (N : ℝ) ≤ clampedDist E₀ d₁ d₂ (u j) ∨
              clampedDist E₀ d₁ d₂ (u j) = d₂ := fun j hqj ↦ by
          rcases le_or_gt d₂ |u j - E₀| with hge | hlt
          · right
            rw [clampedDist_def, min_eq_right (hge.trans (le_max_left _ _))]
          · left
            have hqj_r : (q_fn p : ℝ) ≤
                (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) := by
              exact_mod_cast hqj
            have hlow := hu_lower j
            have h1 : 3 * (q_fn p : ℝ) / (N : ℝ) ≤
                3 * (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) := by gcongr
            have h2 : (q_fn p : ℝ) / (N : ℝ) ≤ |u j - E₀| := by
              have hq_nn : 0 ≤ (q_fn p : ℝ) / (N : ℝ) := by positivity
              have hmul : 3 * ((q_fn p : ℝ) / (N : ℝ)) = 3 * (q_fn p : ℝ) / (N : ℝ) := by ring
              linarith [hΔ_bd, hlow, h1, hq_nn, hmul]
            have h3 : |u j - E₀| ≤ clampedDist E₀ d₁ d₂ (u j) := by
              rw [clampedDist_def]
              exact le_min (le_max_left _ _) hlt.le
            exact h2.trans h3
        have hpt_min : ∀ j : Fin K, q_fn p ≤ Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) →
            clampedDist E₀ d₁ d₂ (u j) < d₂ →
            (q_fn p : ℝ) / (N : ℝ) ≤ clampedDist E₀ d₁ d₂ (u j) :=
          fun j hqj hj_lt ↦ by
            rcases hpt j hqj with hle | heq
            · exact hle
            · exfalso; linarith
        rcases le_total r₁ r₂ with hr | hr
        · rw [min_eq_left hr] at hlt_d₂ ⊢
          exact hpt_min p.1.1 (min_le_left _ _) hlt_d₂
        · rw [min_eq_right hr] at hlt_d₂ ⊢
          exact hpt_min p.1.2 (min_le_right _ _) hlt_d₂
  have hT_caseA : ∀ p : {ij : Fin K × Fin K // ij.1 < ij.2},
      T p ≤ (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
        ((N : ℝ) ^ 2 / (max M₁ (q_fn p) : ℝ) ^ 2) := fun p ↦ by
    by_cases hT0 : T p = 0
    · rw [hT0]; positivity
    have hdiff_pos : 0 < u p.1.2 - u p.1.1 :=
      sub_pos.mpr ((blockChamber_def K yL yR ▸ hu_ch).1 p.2)
    set r₁ := clampedDist E₀ d₁ d₂ (u p.1.1)
    set r₂ := clampedDist E₀ d₁ d₂ (u p.1.2)
    set r_lo := min r₁ r₂
    set r_hi := max r₁ r₂
    have hrlo_pos : 0 < r_lo :=
      lt_of_lt_of_le hd₁ (le_min (clampedDist_ge hd.le) (clampedDist_ge hd.le))
    have hlog_eq : |Real.log r₂ - Real.log r₁| = Real.log (r_hi / r_lo) :=
      log_clamped_ratio_eq hd₁ hd.le
    have hrlo_le_hi : r_lo ≤ r_hi := le_trans (min_le_left _ _) (le_max_left _ _)
    have hlog_bd : Real.log (r_hi / r_lo) ≤ (u p.1.2 - u p.1.1) / r_lo := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hrlo_pos hrlo_le_hi) hrlo_pos)
      have hsub : r_hi - r_lo = |r₂ - r₁| := by
        rcases le_total r₁ r₂ with hr | hr
        · rw [show r_lo = r₁ from min_eq_left hr, show r_hi = r₂ from max_eq_right hr,
            abs_of_nonneg (sub_nonneg.mpr hr)]
        · rw [show r_lo = r₂ from min_eq_right hr, show r_hi = r₁ from max_eq_left hr,
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr)]
      have hcd := abs_clampedDist_sub_le E₀ d₁ d₂ (u p.1.1) (u p.1.2)
      rw [abs_of_pos hdiff_pos] at hcd
      have h2 : r_hi / r_lo - 1 = (r_hi - r_lo) / r_lo := by field_simp [hrlo_pos.ne']
      calc Real.log (r_hi / r_lo) ≤ (r_hi - r_lo) / r_lo := by linarith
        _ = |r₂ - r₁| / r_lo := by rw [hsub]
        _ ≤ (u p.1.2 - u p.1.1) / r_lo := div_le_div_of_nonneg_right hcd hrlo_pos.le
    have hcut : |logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)| ≤
        (3 / (2 * Real.log (d₂ / d₁))) * ((u p.1.2 - u p.1.1) / r_lo) := by
      calc |logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)|
          ≤ (3 / (2 * Real.log (d₂ / d₁))) * |Real.log r₂ - Real.log r₁| :=
            abs_logCutoff_sub_le_clamped hd₁ hd (u p.1.1) (u p.1.2)
        _ = (3 / (2 * Real.log (d₂ / d₁))) * Real.log (r_hi / r_lo) := by rw [hlog_eq]
        _ ≤ (3 / (2 * Real.log (d₂ / d₁))) * ((u p.1.2 - u p.1.1) / r_lo) := by gcongr
    have hdiv_le : |logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)| /
        (u p.1.2 - u p.1.1) ≤ (3 / (2 * Real.log (d₂ / d₁))) / r_lo := by
      rw [div_le_div_iff₀ hdiff_pos hrlo_pos]
      have hmul := mul_le_mul_of_nonneg_right hcut hrlo_pos.le
      calc |logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)| * r_lo
          ≤ ((3 / (2 * Real.log (d₂ / d₁))) * ((u p.1.2 - u p.1.1) / r_lo)) * r_lo := hmul
        _ = (3 / (2 * Real.log (d₂ / d₁))) * (u p.1.2 - u p.1.1) := by
            field_simp [hrlo_pos.ne']
    have hrlo_min : (max M₁ (q_fn p) : ℝ) / (N : ℝ) ≤ r_lo := hrlo_ge p hT0
    have hmax_pos : (0 : ℝ) < (max M₁ (q_fn p) : ℝ) :=
      lt_of_lt_of_le hM₁_rpos (le_max_left _ _)
    have hinv_le : (1 : ℝ) / r_lo ≤ (N : ℝ) / (max M₁ (q_fn p) : ℝ) := by
      rw [div_le_div_iff₀ hrlo_pos hmax_pos, one_mul]
      rw [div_le_iff₀ hN_pos] at hrlo_min
      linarith
    have hfinal_abs : |logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)| /
        (u p.1.2 - u p.1.1) ≤
        (3 / (2 * Real.log (d₂ / d₁))) * ((N : ℝ) / (max M₁ (q_fn p) : ℝ)) := by
      calc |logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)| /
            (u p.1.2 - u p.1.1)
          ≤ (3 / (2 * Real.log (d₂ / d₁))) * ((1 : ℝ) / r_lo) := by
            simpa [div_eq_mul_inv] using hdiv_le
        _ ≤ (3 / (2 * Real.log (d₂ / d₁))) * ((N : ℝ) / (max M₁ (q_fn p) : ℝ)) := by
            gcongr
    calc T p = (|logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)| /
            (u p.1.2 - u p.1.1)) ^ 2 := by
          dsimp only [T]
          rw [← div_pow, ← sq_abs ((logCutoff E₀ d₁ d₂ (u p.1.2) -
            logCutoff E₀ d₁ d₂ (u p.1.1)) / (u p.1.2 - u p.1.1)),
            abs_div, abs_of_pos hdiff_pos]
      _ ≤ ((3 / (2 * Real.log (d₂ / d₁))) * ((N : ℝ) / (max M₁ (q_fn p) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfinal_abs 2
      _ = (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
            ((N : ℝ) ^ 2 / (max M₁ (q_fn p) : ℝ) ^ 2) := by
          ring
  let C_κ := 2 * Real.pi / Real.sqrt κ + 1
  have hT_caseB : ∀ p : {ij : Fin K × Fin K // ij.1 < ij.2},
      max M₁ (q_fn p / 2) < m_fn p →
      T p ≤ (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
        (16 * Real.sqrt (3 * C_κ) * (N : ℝ) ^ 2 /
          (Real.sqrt (max M₁ (q_fn p) : ℝ) * (m_fn p : ℝ) ^ ((3 : ℝ) / 2))) :=
    fun p hm_gt ↦ by
      by_cases hT0 : T p = 0
      · rw [hT0]; positivity
      have hm_ge_M₁ : M₁ < m_fn p := lt_of_le_of_lt (le_max_left _ _) hm_gt
      have hm_ge_MΔ : M_Δ ≤ m_fn p := le_trans hMΔ_le_M₁ hm_ge_M₁.le
      have hq_lt_2m : q_fn p < 2 * m_fn p := by
        have : q_fn p / 2 < m_fn p := lt_of_le_of_lt (le_max_right _ _) hm_gt
        omega
      have hm_pos : (0 : ℝ) < (m_fn p : ℝ) := by
        exact_mod_cast (by dsimp only [m_fn]; have := p.2; omega : 0 < m_fn p)
      have hΔm : (Δ₀ + C₀ / (N : ℝ)) ≤ (m_fn p : ℝ) / (N : ℝ) := by
        have hceil := Nat.le_ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ))
        have hcast :
            (Nat.ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ)) : ℝ) ≤ (m_fn p : ℝ) := by
          exact_mod_cast (by dsimp only [M_Δ] at hm_ge_MΔ; omega :
            Nat.ceil ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ)) ≤ m_fn p)
        rw [le_div_iff₀ hN_pos]; exact hceil.trans hcast
      have hgap_u : (m_fn p : ℝ) / (N : ℝ) ≤ u p.1.2 - u p.1.1 := by
        have hle' : blockIdx haK p.1.1 ≤ blockIdx haK p.1.2 := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left p.2.le a
        have hγ_gap := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK p.1.2).val - (blockIdx haK p.1.1).val = m_fn p := by
          simp only [blockIdx_def, m_fn]
          have : p.1.1.val ≤ p.1.2.val := p.2.le
          omega
        rw [hsub] at hγ_gap
        have hu1 := (abs_lt.mp ((rigidBlockBox_def N a K haK Δ₀ ▸ hu_box) p.1.1)).2
        have hu2 := (abs_lt.mp ((rigidBlockBox_def N a K haK Δ₀ ▸ hu_box) p.1.2)).1
        have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
        have h3m : 3 * ((m_fn p : ℝ) / (N : ℝ)) ≤ γ p.1.2 - γ p.1.1 := by
          calc 3 * ((m_fn p : ℝ) / (N : ℝ))
              = 3 * (m_fn p : ℝ) / (N : ℝ) := by ring
            _ ≤ Real.pi * (m_fn p : ℝ) / (N : ℝ) := by gcongr
            _ ≤ γ p.1.2 - γ p.1.1 := hγ_gap
        have hΔ_le : Δ₀ ≤ (m_fn p : ℝ) / (N : ℝ) :=
          (le_add_of_nonneg_right (by positivity)).trans hΔm
        linarith
      set r₁ := clampedDist E₀ d₁ d₂ (u p.1.1)
      set r₂ := clampedDist E₀ d₁ d₂ (u p.1.2)
      set r_lo := min r₁ r₂
      set r_hi := max r₁ r₂
      have hrlo_pos : 0 < r_lo :=
        lt_of_lt_of_le hd₁ (le_min (clampedDist_ge hd.le) (clampedDist_ge hd.le))
      have hlog_eq : |Real.log r₂ - Real.log r₁| = Real.log (r_hi / r_lo) :=
        log_clamped_ratio_eq hd₁ hd.le
      have hrlo_le_hi : r_lo ≤ r_hi := le_trans (min_le_left _ _) (le_max_left _ _)
      have hrhi_bd : r_hi ≤ r_lo ∨ r_hi ≤ 3 * C_κ * (m_fn p : ℝ) / (N : ℝ) := by
        by_cases h1 : r_hi ≤ d₁
        · left; exact h1.trans (le_min (clampedDist_ge hd.le) (clampedDist_ge hd.le))
        · right
          have hd1_lt : d₁ < r_hi := lt_of_not_ge h1
          have hq_sum_le : ∀ j ∈ ({p.1.1, p.1.2} : Finset (Fin K)),
              (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ≤
                (q_fn p : ℝ) + (m_fn p : ℝ) := by
            intro j hj
            have htri_nat : Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) ≤ q_fn p + m_fn p := by
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · dsimp only [q_fn, m_fn]; have := p.2; omega
              · rw [Finset.mem_singleton.mp hj2]
                dsimp only [q_fn, m_fn]; have := p.2; omega
            exact_mod_cast htri_nat
          have hpt_hi : ∀ j ∈ ({p.1.1, p.1.2} : Finset (Fin K)),
              d₁ < clampedDist E₀ d₁ d₂ (u j) →
              clampedDist E₀ d₁ d₂ (u j) ≤ 3 * C_κ * (m_fn p : ℝ) / (N : ℝ) :=
            fun j hj hlt ↦ by
              have hu_le : clampedDist E₀ d₁ d₂ (u j) ≤ max |u j - E₀| d₁ := by
                rw [clampedDist_def]; exact min_le_left _ _
              have hmax_eq : max |u j - E₀| d₁ = |u j - E₀| := by
                rcases le_total d₁ |u j - E₀| with h | h
                · exact max_eq_left h
                · exfalso; rw [max_eq_right h] at hu_le; linarith
              rw [hmax_eq] at hu_le
              have hq3m :
                  (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) ≤ 3 * (m_fn p : ℝ) := by
                have h1 := hq_sum_le j hj
                have h2 : (q_fn p : ℝ) ≤ 2 * (m_fn p : ℝ) := by exact_mod_cast hq_lt_2m.le
                linarith
              have hup := hu_upper j
              have hcoef : (2 * Real.pi / Real.sqrt κ) * (3 * (m_fn p : ℝ)) / (N : ℝ) +
                  (m_fn p : ℝ) / (N : ℝ) ≤ 3 * C_κ * (m_fn p : ℝ) / (N : ℝ) := by
                dsimp only [C_κ]
                rw [show 3 * (2 * Real.pi / Real.sqrt κ + 1) * (m_fn p : ℝ) / (N : ℝ) =
                    (2 * Real.pi / Real.sqrt κ) * (3 * (m_fn p : ℝ)) / (N : ℝ) +
                      3 * ((m_fn p : ℝ) / (N : ℝ)) by ring,
                  show (m_fn p : ℝ) / (N : ℝ) = 1 * ((m_fn p : ℝ) / (N : ℝ)) by ring]
                have : (0 : ℝ) ≤ (m_fn p : ℝ) / (N : ℝ) := by positivity
                linarith
              calc clampedDist E₀ d₁ d₂ (u j) ≤ |u j - E₀| := hu_le
                _ ≤ (2 * Real.pi / Real.sqrt κ) *
                      (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) : ℝ) / (N : ℝ) +
                      (Δ₀ + C₀ / (N : ℝ)) := hup
                _ ≤ (2 * Real.pi / Real.sqrt κ) * (3 * (m_fn p : ℝ)) / (N : ℝ) +
                      (m_fn p : ℝ) / (N : ℝ) := by gcongr
                _ ≤ 3 * C_κ * (m_fn p : ℝ) / (N : ℝ) := hcoef
          rcases le_total r₁ r₂ with hr | hr
          · have heq_hi : r_hi = r₂ := max_eq_right hr
            rw [heq_hi] at hd1_lt ⊢
            exact hpt_hi p.1.2 (by simp) hd1_lt
          · have heq_hi : r_hi = r₁ := max_eq_left hr
            rw [heq_hi] at hd1_lt ⊢
            exact hpt_hi p.1.1 (by simp) hd1_lt
      have hlog_sq_bd : (Real.log (r_hi / r_lo)) ^ 2 ≤
          16 * Real.sqrt (3 * C_κ) * Real.sqrt (m_fn p : ℝ) /
            Real.sqrt (max M₁ (q_fn p) : ℝ) := by
        have hmax_pos : (0 : ℝ) < (max M₁ (q_fn p) : ℝ) :=
          lt_of_lt_of_le hM₁_rpos (le_max_left _ _)
        rcases hrhi_bd with hle | hrhi_ub
        · have heq1 : r_hi / r_lo = 1 :=
            le_antisymm ((div_le_one hrlo_pos).mpr hle) ((one_le_div hrlo_pos).mpr hrlo_le_hi)
          rw [heq1, Real.log_one, zero_pow two_ne_zero]; positivity
        · have hratio_le :
              r_hi / r_lo ≤ 3 * C_κ * (m_fn p : ℝ) / (max M₁ (q_fn p) : ℝ) := by
            have hrlo_min : (max M₁ (q_fn p) : ℝ) / (N : ℝ) ≤ r_lo := hrlo_ge p hT0
            calc r_hi / r_lo ≤ (3 * C_κ * (m_fn p : ℝ) / (N : ℝ)) /
                  ((max M₁ (q_fn p) : ℝ) / (N : ℝ)) :=
                div_le_div₀ (by positivity) hrhi_ub (by positivity) hrlo_min
              _ = 3 * C_κ * (m_fn p : ℝ) / (max M₁ (q_fn p) : ℝ) := by
                field_simp [hN_pos.ne']
          have hratio_ge1 : 1 ≤ r_hi / r_lo := (one_le_div hrlo_pos).mpr hrlo_le_hi
          calc (Real.log (r_hi / r_lo)) ^ 2 ≤ 16 * Real.sqrt (r_hi / r_lo) :=
                sq_log_le_sixteen_sqrt hratio_ge1
            _ ≤ 16 * Real.sqrt (3 * C_κ * (m_fn p : ℝ) / (max M₁ (q_fn p) : ℝ)) := by
                gcongr
            _ = 16 * Real.sqrt (3 * C_κ) * Real.sqrt (m_fn p : ℝ) /
                  Real.sqrt (max M₁ (q_fn p) : ℝ) := by
                rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]; ring
      have hcut : (logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 ≤
          (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) * (Real.log (r_hi / r_lo)) ^ 2 := by
        have h1 := abs_logCutoff_sub_le_clamped (E₀ := E₀) hd₁ hd (u p.1.1) (u p.1.2)
        rw [hlog_eq] at h1
        calc (logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2
            = |logCutoff E₀ d₁ d₂ (u p.1.2) -
                logCutoff E₀ d₁ d₂ (u p.1.1)| ^ 2 := (sq_abs _).symm
          _ ≤ ((3 / (2 * Real.log (d₂ / d₁))) * Real.log (r_hi / r_lo)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) * (Real.log (r_hi / r_lo)) ^ 2 := by ring
      have hrpow_eq : (m_fn p : ℝ) ^ ((3 : ℝ) / 2) =
          (m_fn p : ℝ) ^ 2 / Real.sqrt (m_fn p : ℝ) := by
        rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hm_pos _).ne',
          ← Real.rpow_add hm_pos, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
      calc T p ≤ (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) * (Real.log (r_hi / r_lo)) ^ 2 /
            ((m_fn p : ℝ) / (N : ℝ)) ^ 2 := by
            dsimp only [T]
            exact div_le_div₀ (by positivity) hcut (by positivity)
              (pow_le_pow_left₀ (by positivity) hgap_u 2)
        _ ≤ (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
              (16 * Real.sqrt (3 * C_κ) * Real.sqrt (m_fn p : ℝ) /
                Real.sqrt (max M₁ (q_fn p) : ℝ)) / ((m_fn p : ℝ) / (N : ℝ)) ^ 2 := by
            gcongr
        _ = (9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
              (16 * Real.sqrt (3 * C_κ) * (N : ℝ) ^ 2 /
                (Real.sqrt (max M₁ (q_fn p) : ℝ) * (m_fn p : ℝ) ^ ((3 : ℝ) / 2))) := by
            rw [hrpow_eq]
            have hsqq : Real.sqrt (max M₁ (q_fn p) : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr (lt_of_lt_of_le hM₁_rpos (le_max_left _ _))).ne'
            have hsqm : Real.sqrt (m_fn p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hL_pos.ne', hsqq, hsqm, hm_pos.ne', hN_pos.ne']
  let S_act := Finset.univ.filter fun p : {ij : Fin K × Fin K // ij.1 < ij.2} ↦ q_fn p ≤ M₂
  have hsum_act : ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, T p = ∑ p ∈ S_act, T p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ q_fn p ≤ M₂)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ q_fn p ≤ M₂), T p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ hT_zero_far p (not_le.mp (Finset.mem_filter.mp hp).2)
    rw [hzero, add_zero]
  have hfib_card : ∀ (q m : ℕ), 1 ≤ m →
      (S_act.filter fun p ↦ q_fn p = q ∧ m_fn p = m).card ≤ 4 := fun q m _ ↦ by
    let g : {ij : Fin K × Fin K // ij.1 < ij.2} → Fin 4 := fun p ↦
      if Int.natAbs ((p.1.1.val : ℤ) - (j₀.val : ℤ)) = q then
        if j₀.val ≤ p.1.1.val then 0 else 1
      else
        if j₀.val ≤ p.1.2.val then 2 else 3
    refine (Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _)
      fun p hp r hr hge ↦ ?_).trans (by simp)
    have hp' := (Finset.mem_filter.mp hp).2
    have hr' := (Finset.mem_filter.mp hr).2
    have hq_p : Int.natAbs ((p.1.1.val : ℤ) - (j₀.val : ℤ)) = q ∨
        Int.natAbs ((p.1.2.val : ℤ) - (j₀.val : ℤ)) = q := by
      have : q_fn p = q := hp'.1
      dsimp only [q_fn] at this
      rcases min_cases (Int.natAbs ((p.1.1.val : ℤ) - (j₀.val : ℤ)))
          (Int.natAbs ((p.1.2.val : ℤ) - (j₀.val : ℤ))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (h ▸ this)
      · exact Or.inr (h ▸ this)
    have hq_r : Int.natAbs ((r.1.1.val : ℤ) - (j₀.val : ℤ)) = q ∨
        Int.natAbs ((r.1.2.val : ℤ) - (j₀.val : ℤ)) = q := by
      have : q_fn r = q := hr'.1
      dsimp only [q_fn] at this
      rcases min_cases (Int.natAbs ((r.1.1.val : ℤ) - (j₀.val : ℤ)))
          (Int.natAbs ((r.1.2.val : ℤ) - (j₀.val : ℤ))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (h ▸ this)
      · exact Or.inr (h ▸ this)
    have hm_p : p.1.1.val + m = p.1.2.val := by
      have := hp'.2; have := p.2; dsimp only [m_fn] at *; omega
    have hm_r : r.1.1.val + m = r.1.2.val := by
      have := hr'.2; have := r.2; dsimp only [m_fn] at *; omega
    dsimp only [g] at hge
    by_cases hp1q : Int.natAbs ((p.1.1.val : ℤ) - (j₀.val : ℤ)) = q <;>
      by_cases hr1q : Int.natAbs ((r.1.1.val : ℤ) - (j₀.val : ℤ)) = q
    · simp only [hp1q, hr1q, ↓reduceIte] at hge
      by_cases hple : j₀.val ≤ p.1.1.val <;> by_cases hrle : j₀.val ≤ r.1.1.val
      · simp only [hple, hrle, ↓reduceIte] at hge; ext <;> omega
      · simp only [hple, hrle, ↓reduceIte] at hge; exact absurd hge (by decide)
      · simp only [hple, hrle, ↓reduceIte] at hge; exact absurd hge (by decide)
      · simp only [hple, hrle, ↓reduceIte] at hge; ext <;> omega
    · simp only [hp1q, hr1q, ↓reduceIte] at hge
      exfalso
      by_cases hple : j₀.val ≤ p.1.1.val <;> by_cases hrle : j₀.val ≤ r.1.2.val <;>
        simp only [hple, hrle, ↓reduceIte] at hge <;> exact absurd hge (by decide)
    · simp only [hp1q, hr1q, ↓reduceIte] at hge
      exfalso
      by_cases hple : j₀.val ≤ p.1.2.val <;> by_cases hrle : j₀.val ≤ r.1.1.val <;>
        simp only [hple, hrle, ↓reduceIte] at hge <;> exact absurd hge (by decide)
    · simp only [hp1q, hr1q, ↓reduceIte] at hge
      have hp2q : Int.natAbs ((p.1.2.val : ℤ) - (j₀.val : ℤ)) = q := hq_p.resolve_left hp1q
      have hr2q : Int.natAbs ((r.1.2.val : ℤ) - (j₀.val : ℤ)) = q := hq_r.resolve_left hr1q
      by_cases hple : j₀.val ≤ p.1.2.val <;> by_cases hrle : j₀.val ≤ r.1.2.val
      · simp only [hple, hrle, ↓reduceIte] at hge; ext <;> omega
      · simp only [hple, hrle, ↓reduceIte] at hge; exact absurd hge (by decide)
      · simp only [hple, hrle, ↓reduceIte] at hge; exact absurd hge (by decide)
      · simp only [hple, hrle, ↓reduceIte] at hge; ext <;> omega
  let S_A := S_act.filter fun p ↦ m_fn p ≤ max M₁ (q_fn p / 2)
  let S_B := S_act.filter fun p ↦ max M₁ (q_fn p / 2) < m_fn p
  have hS_AB : S_act = S_A ∪ S_B := by
    ext p; simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases le_or_gt (m_fn p) (max M₁ (q_fn p / 2)) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj_AB : Disjoint S_A S_B := Finset.disjoint_left.mpr fun p hA hB ↦ by
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hB).2
    omega
  have hlog_q_bd : ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (1 : ℝ) / (q : ℝ) ≤
      Real.log (d₂ / d₁) + 4 := by
    have hM₂1 : ((M₂ + 1 : ℕ) : ℝ) ≤ 2 * (M₂ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge1
      linarith
    have hM₂1_pos : (0 : ℝ) < ((M₂ + 1 : ℕ) : ℝ) := by positivity
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (4 : ℝ) by norm_num)]
    calc ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Finset.Ico M₁ (M₂ + 1), (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
            fun _ _ _ ↦ by positivity
      _ ≤ Real.log (((M₂ + 1 : ℕ) : ℝ) / (M₁ : ℝ)) + 1 :=
          sum_Ico_inv_le M₁ (M₂ + 1) hM₁_pos (by omega)
      _ ≤ Real.log (4 * (d₂ / d₁)) + 1 := by
          gcongr
          calc ((M₂ + 1 : ℕ) : ℝ) / (M₁ : ℝ) ≤ 2 * ((M₂ : ℝ) / (M₁ : ℝ)) := by
                rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hM₂1 hM₁_rpos.le
            _ ≤ 2 * (2 * (d₂ / d₁)) := mul_le_mul_of_nonneg_left hM₂_div_M₁ (by norm_num)
            _ = 4 * (d₂ / d₁) := by ring
      _ = Real.log 4 + Real.log (d₂ / d₁) + 1 := by
          rw [Real.log_mul (by norm_num) (div_pos hd₂ hd₁).ne']
      _ ≤ Real.log (d₂ / d₁) + 4 := by linarith
  have hsum_A : ∑ p ∈ S_A, T p ≤
      9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 * (2 * (Real.log (d₂ / d₁) + 6)) := by
    have hfib_A : ∀ q ∈ Finset.range (M₂ + 1),
        ∑ p ∈ S_A.filter (fun p ↦ q_fn p = q), T p ≤
          9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
            ((max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2) := fun q _ ↦ by
      have hm_rng : ∀ p ∈ S_A.filter (fun p ↦ q_fn p = q),
          m_fn p ∈ Finset.Ico 1 (max M₁ (q / 2) + 1) := fun p hp ↦ by
        have h1 := (Finset.mem_filter.mp hp).1
        have hq_eq := (Finset.mem_filter.mp hp).2
        have hm_le := (Finset.mem_filter.mp h1).2
        rw [hq_eq] at hm_le
        exact Finset.mem_Ico.mpr ⟨by dsimp only [m_fn]; have := p.2; omega, by omega⟩
      have hbd_each : ∀ m ∈ Finset.Ico 1 (max M₁ (q / 2) + 1),
          ∑ p ∈ (S_A.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m), T p ≤
            4 * ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
              ((N : ℝ) ^ 2 / (max M₁ q : ℝ) ^ 2)) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hcard :
            ((S_A.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m)).card ≤ 4 := by
          refine le_trans (Finset.card_le_card fun p hp ↦ ?_) (hfib_card q m hm1)
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          have hp3 := Finset.mem_filter.mp hp2.1
          exact Finset.mem_filter.mpr ⟨hp3.1, hp2.2, hp1.2⟩
        calc ∑ p ∈ (S_A.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m), T p
            ≤ ∑ _p ∈ (S_A.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m),
                ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
                  ((N : ℝ) ^ 2 / (max M₁ q : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hq_eq : q_fn p = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              simpa only [hq_eq] using hT_caseA p
          _ = ((S_A.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m)).card •
                ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
                  ((N : ℝ) ^ 2 / (max M₁ q : ℝ) ^ 2)) :=
              Finset.sum_const _
          _ ≤ 4 * ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
                ((N : ℝ) ^ 2 / (max M₁ q : ℝ) ^ 2)) := by
              rw [nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      calc ∑ p ∈ S_A.filter (fun p ↦ q_fn p = q), T p
          = ∑ m ∈ Finset.Ico 1 (max M₁ (q / 2) + 1),
              ∑ p ∈ (S_A.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m), T p :=
            (Finset.sum_fiberwise_of_maps_to hm_rng T).symm
        _ ≤ ∑ _m ∈ Finset.Ico 1 (max M₁ (q / 2) + 1),
              4 * ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
                ((N : ℝ) ^ 2 / (max M₁ q : ℝ) ^ 2)) := Finset.sum_le_sum hbd_each
        _ = ((max M₁ (q / 2) : ℕ) : ℝ) *
              (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 / (max M₁ q : ℝ) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Ico, show max M₁ (q / 2) + 1 - 1 = max M₁ (q / 2)
              by omega, nsmul_eq_mul]
            ring
        _ ≤ (max M₁ q : ℝ) *
              (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 / (max M₁ q : ℝ) ^ 2) := by
            gcongr
            exact_mod_cast max_le_max le_rfl (Nat.div_le_self q 2)
        _ = 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
              ((max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2) := by ring
    have hq_rng : ∀ p ∈ S_A, q_fn p ∈ Finset.range (M₂ + 1) := fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    have hsum_q : ∑ q ∈ Finset.range (M₂ + 1), (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 ≤
        2 * (Real.log (d₂ / d₁) + 6) := by
      have hsplit : Finset.range (M₂ + 1) =
          Finset.range (M₁ + 1) ∪ Finset.Ico (M₁ + 1) (M₂ + 1) := by
        ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_q : Disjoint (Finset.range (M₁ + 1)) (Finset.Ico (M₁ + 1) (M₂ + 1)) :=
        Finset.disjoint_left.mpr fun q h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj_q]
      have hq1 :
          ∑ q ∈ Finset.range (M₁ + 1), (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 ≤ 2 := by
        have heq : ∑ q ∈ Finset.range (M₁ + 1), (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 =
            ((M₁ + 1 : ℕ) : ℝ) / (M₁ : ℝ) := by
          have : ∑ q ∈ Finset.range (M₁ + 1), (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 =
              ∑ _q ∈ Finset.range (M₁ + 1), (M₁ : ℝ) / (M₁ : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqM : (q : ℝ) ≤ (M₁ : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            rw [max_eq_left hqM]
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hM₁_rpos.ne']
        rw [heq]
        have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
        rw [div_le_iff₀ hM₁_rpos]
        push_cast; linarith
      have hq2 :
          ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1),
              (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 ≤
          Real.log (d₂ / d₁) + 4 := by
        have heq :
            ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1),
                (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 =
            ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (1 : ℝ) / (q : ℝ) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq_ge : (M₁ : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (by have := (Finset.mem_Ico.mp hq).1; omega : M₁ ≤ q)
          rw [max_eq_right hq_ge, sq, div_self_mul_self', one_div]
        rw [heq]
        exact hlog_q_bd
      calc _ ≤ 2 + (Real.log (d₂ / d₁) + 4) := add_le_add hq1 hq2
        _ ≤ 2 * (Real.log (d₂ / d₁) + 6) := by linarith [hL_pos]
    calc ∑ p ∈ S_A, T p
        = ∑ q ∈ Finset.range (M₂ + 1), ∑ p ∈ S_A.filter (fun p ↦ q_fn p = q), T p :=
          (Finset.sum_fiberwise_of_maps_to hq_rng T).symm
      _ ≤ ∑ q ∈ Finset.range (M₂ + 1),
            9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
              ((max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2) := Finset.sum_le_sum hfib_A
      _ = 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
            ∑ q ∈ Finset.range (M₂ + 1), (max M₁ q : ℝ) / (max M₁ q : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 * (2 * (Real.log (d₂ / d₁) + 6)) :=
          mul_le_mul_of_nonneg_left hsum_q (by positivity)
  have hsum_B : ∑ p ∈ S_B, T p ≤
      9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
        (192 * Real.sqrt (3 * C_κ) * (Real.log (d₂ / d₁) + 6)) := by
    have hfib_B : ∀ q ∈ Finset.range (M₂ + 1),
        ∑ p ∈ S_B.filter (fun p ↦ q_fn p = q), T p ≤
          9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
            (192 * Real.sqrt (3 * C_κ) * (1 / (max M₁ q : ℝ))) := fun q _ ↦ by
      have hm_rng : ∀ p ∈ S_B.filter (fun p ↦ q_fn p = q),
          m_fn p ∈ Finset.Ico (max M₁ (q / 2) + 1) (K + 1) := fun p hp ↦ by
        have h1 := (Finset.mem_filter.mp hp).1
        have hq_eq := (Finset.mem_filter.mp hp).2
        have hm_gt := (Finset.mem_filter.mp h1).2
        rw [hq_eq] at hm_gt
        exact Finset.mem_Ico.mpr ⟨hm_gt, by dsimp only [m_fn]; have := p.1.2.isLt; omega⟩
      have hbd_each : ∀ m ∈ Finset.Ico (max M₁ (q / 2) + 1) (K + 1),
          ∑ p ∈ (S_B.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m), T p ≤
            4 * ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
              (16 * Real.sqrt (3 * C_κ) * (N : ℝ) ^ 2 /
                (Real.sqrt (max M₁ q : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2)))) := fun m hm ↦ by
        have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
        have hcard :
            ((S_B.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m)).card ≤ 4 := by
          refine le_trans (Finset.card_le_card fun p hp ↦ ?_) (hfib_card q m hm1)
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          have hp3 := Finset.mem_filter.mp hp2.1
          exact Finset.mem_filter.mpr ⟨hp3.1, hp2.2, hp1.2⟩
        calc ∑ p ∈ (S_B.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m), T p
            ≤ ∑ _p ∈ (S_B.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m),
                ((9 / (4 * (Real.log (d₂ / d₁)) ^ 2)) *
                  (16 * Real.sqrt (3 * C_κ) * (N : ℝ) ^ 2 /
                    (Real.sqrt (max M₁ q : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2)))) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hpB := (Finset.mem_filter.mp hp).1
              have hq_eq : q_fn p = q := (Finset.mem_filter.mp hpB).2
              have hm_eq : m_fn p = m := (Finset.mem_filter.mp hp).2
              have hm_gt := (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2
              simpa only [hq_eq, hm_eq] using hT_caseB p hm_gt
          _ = ((S_B.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m)).card • _ :=
              Finset.sum_const _
          _ ≤ 4 * _ := by
              rw [nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      have hsq_half :
          Real.sqrt (max M₁ q : ℝ) ≤ 3 * Real.sqrt ((max M₁ (q / 2) + 1 : ℕ) : ℝ) := by
        have hle_mul : (max M₁ q : ℝ) ≤ 9 * ((max M₁ (q / 2) + 1 : ℕ) : ℝ) := by
          have : max M₁ q ≤ 2 * (max M₁ (q / 2) + 1) := by omega
          exact_mod_cast
            (this.trans (by omega : 2 * (max M₁ (q / 2) + 1) ≤ 9 * (max M₁ (q / 2) + 1)))
        calc Real.sqrt (max M₁ q : ℝ)
            ≤ Real.sqrt (9 * ((max M₁ (q / 2) + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hle_mul
          _ = Real.sqrt 9 * Real.sqrt ((max M₁ (q / 2) + 1 : ℕ) : ℝ) :=
              Real.sqrt_mul (by norm_num) _
          _ = 3 * Real.sqrt ((max M₁ (q / 2) + 1 : ℕ) : ℝ) := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hinv_m := sum_Ico_inv_rpow_three_halves_le (max M₁ (q / 2) + 1) (K + 1) (by omega)
      have hinv_m2 : ∑ m ∈ Finset.Ico (max M₁ (q / 2) + 1) (K + 1),
          (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) ≤ 12 / Real.sqrt (max M₁ q : ℝ) := by
        have hmax_pos : (0 : ℝ) < (max M₁ q : ℝ) :=
          lt_of_lt_of_le hM₁_rpos (le_max_left _ _)
        have hhalf_pos : (0 : ℝ) < ((max M₁ (q / 2) + 1 : ℕ) : ℝ) := by positivity
        have h1 : 4 / Real.sqrt ((max M₁ (q / 2) + 1 : ℕ) : ℝ) ≤
            12 / Real.sqrt (max M₁ q : ℝ) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hhalf_pos) (Real.sqrt_pos.mpr hmax_pos)]
          linarith [hsq_half]
        exact hinv_m.trans h1
      calc ∑ p ∈ S_B.filter (fun p ↦ q_fn p = q), T p
          = ∑ m ∈ Finset.Ico (max M₁ (q / 2) + 1) (K + 1),
              ∑ p ∈ (S_B.filter (fun p ↦ q_fn p = q)).filter (fun p ↦ m_fn p = m), T p :=
            (Finset.sum_fiberwise_of_maps_to hm_rng T).symm
        _ ≤ ∑ m ∈ Finset.Ico (max M₁ (q / 2) + 1) (K + 1),
              (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2) *
                (16 * Real.sqrt (3 * C_κ) / Real.sqrt (max M₁ q : ℝ)) *
                ((1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            exact (hbd_each m hm).trans_eq (by ring)
        _ = (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2) *
              (16 * Real.sqrt (3 * C_κ) / Real.sqrt (max M₁ q : ℝ)) *
              ∑ m ∈ Finset.Ico (max M₁ (q / 2) + 1) (K + 1),
                (1 : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [Finset.mul_sum]
        _ ≤ (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2) *
              (16 * Real.sqrt (3 * C_κ) / Real.sqrt (max M₁ q : ℝ)) *
              (12 / Real.sqrt (max M₁ q : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_m2 (by positivity)
        _ = 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
              (192 * Real.sqrt (3 * C_κ) * (1 / (max M₁ q : ℝ))) := by
            have hsq : Real.sqrt (max M₁ q : ℝ) * Real.sqrt (max M₁ q : ℝ) =
                (max M₁ q : ℝ) :=
              Real.mul_self_sqrt (le_trans hM₁_rpos.le (le_max_left _ _))
            calc _ = 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
                  (192 * Real.sqrt (3 * C_κ) *
                    (1 / (Real.sqrt (max M₁ q : ℝ) * Real.sqrt (max M₁ q : ℝ)))) := by ring
              _ = _ := by rw [hsq]
    have hq_rng : ∀ p ∈ S_B, q_fn p ∈ Finset.range (M₂ + 1) := fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    have hsum_q : ∑ q ∈ Finset.range (M₂ + 1), (1 : ℝ) / (max M₁ q : ℝ) ≤
        Real.log (d₂ / d₁) + 6 := by
      have hsplit : Finset.range (M₂ + 1) =
          Finset.range (M₁ + 1) ∪ Finset.Ico (M₁ + 1) (M₂ + 1) := by
        ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_q : Disjoint (Finset.range (M₁ + 1)) (Finset.Ico (M₁ + 1) (M₂ + 1)) :=
        Finset.disjoint_left.mpr fun q h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj_q]
      have hq1 : ∑ q ∈ Finset.range (M₁ + 1), (1 : ℝ) / (max M₁ q : ℝ) ≤ 2 := by
        have heq : ∑ q ∈ Finset.range (M₁ + 1), (1 : ℝ) / (max M₁ q : ℝ) =
            ((M₁ + 1 : ℕ) : ℝ) / (M₁ : ℝ) := by
          have : ∑ q ∈ Finset.range (M₁ + 1), (1 : ℝ) / (max M₁ q : ℝ) =
              ∑ _q ∈ Finset.range (M₁ + 1), (1 : ℝ) / (M₁ : ℝ) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqM : (q : ℝ) ≤ (M₁ : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            rw [max_eq_left hqM]
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        rw [heq, div_le_iff₀ hM₁_rpos]
        have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
        push_cast; linarith
      have hq2 : ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (1 : ℝ) / (max M₁ q : ℝ) ≤
          Real.log (d₂ / d₁) + 4 := by
        have heq : ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (1 : ℝ) / (max M₁ q : ℝ) =
            ∑ q ∈ Finset.Ico (M₁ + 1) (M₂ + 1), (1 : ℝ) / (q : ℝ) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq_ge : (M₁ : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (by have := (Finset.mem_Ico.mp hq).1; omega : M₁ ≤ q)
          rw [max_eq_right hq_ge]
        rw [heq]
        exact hlog_q_bd
      linarith
    calc ∑ p ∈ S_B, T p
        = ∑ q ∈ Finset.range (M₂ + 1), ∑ p ∈ S_B.filter (fun p ↦ q_fn p = q), T p :=
          (Finset.sum_fiberwise_of_maps_to hq_rng T).symm
      _ ≤ ∑ q ∈ Finset.range (M₂ + 1),
            9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
              (192 * Real.sqrt (3 * C_κ) * (1 / (max M₁ q : ℝ))) := Finset.sum_le_sum hfib_B
      _ = 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
            (192 * Real.sqrt (3 * C_κ) *
              ∑ q ∈ Finset.range (M₂ + 1), (1 : ℝ) / (max M₁ q : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
            (192 * Real.sqrt (3 * C_κ) * (Real.log (d₂ / d₁) + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_q (by positivity))
            (by positivity)
  rw [hsum_act, hS_AB, Finset.sum_union hdisj_AB]
  calc ∑ p ∈ S_A, T p + ∑ p ∈ S_B, T p
      ≤ 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 * (2 * (Real.log (d₂ / d₁) + 6)) +
          9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
            (192 * Real.sqrt (3 * C_κ) * (Real.log (d₂ / d₁) + 6)) := add_le_add hsum_A hsum_B
    _ = 9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
          (2 * (Real.log (d₂ / d₁) + 6) +
            192 * Real.sqrt (3 * C_κ) * (Real.log (d₂ / d₁) + 6)) := by ring

end ProbabilityTheory
