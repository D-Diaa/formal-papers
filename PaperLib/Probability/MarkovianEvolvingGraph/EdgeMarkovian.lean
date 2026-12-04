/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovianEvolvingGraph.BinomialExpansion

import Mathlib.Tactic.Positivity

/-!
# Harmonic Sum Estimation and Stationary Edge-Markovian Flooding Time Bounds

This module proves the three-regime harmonic sum estimate for `SimpleGraph.edgeExpansionRate` and
derives high-probability upper, lower, and tight two-sided concentration bounds on synchronous
flooding completion time in stationary edge-Markovian evolving graphs:

1. **Three-regime harmonic expansion sum bound
   (`SimpleGraph.harmonicExpansionSum_edgeExpansionRate_le`)**: splitting `1 ≤ i ≤ n / 2` at
   `⌊1 / p⌋₊` and `n / 1024` yields `O(log n / log (n * p) + log (log (n * p)))`.
2. **Upper, lower, and tight flooding bounds (`SimpleGraph.exists_edgeMarkovian_floodingTime_upper`,
   `SimpleGraph.edgeMarkovian_floodingTime_lower`,
   `SimpleGraph.exists_edgeMarkovian_floodingTime_tight`)**: stationary node expansion yields
   high-probability upper bounds, maximum-degree concentration yields `Ω(log |V| / log (|V| p̂))`
   lower bounds, and `p̂ ≤ |V| ^ (1 / log log |V|) / |V|` yields simultaneous two-sided
   `Θ(log |V| / log (|V| p̂))` concentration with probability at least `1 - 1 / |V|`.

## Main declarations

* `SimpleGraph.harmonicExpansionSum_edgeExpansionRate_le`,
  `SimpleGraph.exists_edgeMarkovian_floodingTime_upper`,
  `SimpleGraph.edgeMarkovian_floodingTime_lower`,
  `SimpleGraph.exists_edgeMarkovian_floodingTime_tight`.
* `SimpleGraph.edgeMarkovian_flooding_nontrivial_witness`: concrete `[Nontrivial]` witness.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SimpleGraph

/-! ### 3. Harmonic sum estimation and stationary Edge-MEG flooding bounds -/

section EdgeMarkovianFloodingBounds

private lemma exp_one_gt_two_point_five : (2.5 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 5) (by omega)
  rw [abs_le] at h
  have hsum := h.2
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma six_lt_log_of_le {x : ℝ} (hx : 1024 ≤ x) : (6 : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have he6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ (6 : ℕ) < (3 : ℝ) ^ (6 : ℕ) :=
    pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by omega)
  linarith [show (3 : ℝ) ^ (6 : ℕ) < 1024 by norm_num]

private lemma threshold_consequences {n : ℕ} {p : unitInterval} (hn2 : 2 ≤ n)
    (hp : 256 * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ)) :
    (128 : ℝ) < (n : ℝ) ∧ (4 : ℝ) < Real.log (n : ℝ) ∧ (1024 : ℝ) < (n : ℝ) * (p : ℝ) ∧
      0 < (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num)]
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h4, Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [exp_one_lt_three]
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (div_pos (by linarith) hn_pos) hp
  have hmul_le : 256 * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have := (div_le_iff₀ hn_pos).mp hp; linarith
  have hnp_le_n : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) :=
    mul_le_of_le_one_right hn_pos.le p.2.2
  have hn_gt_128 : (128 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt_4 : (4 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have he4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ (4 : ℕ) < (3 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by omega)
    linarith
  exact ⟨hn_gt_128, hlogn_gt_4, by linarith, hp_pos⟩

private lemma harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, div_one]
  have hterm : ∀ i ∈ Finset.Icc 2 M,
      (1 : ℝ) / (i : ℝ) ≤ Real.log (i : ℝ) - Real.log ((i - 1 : ℕ) : ℝ) := by
    intro i hi
    obtain ⟨hi2, _⟩ := Finset.mem_Icc.mp hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have him1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos him1_pos hi_pos)
    rw [Real.log_div him1_pos.ne' hi_pos.ne', div_sub_one hi_pos.ne'] at h1
    have h2 : (((i - 1 : ℕ) : ℝ) - (i : ℝ)) / (i : ℝ) = -((1 : ℝ) / (i : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]; ring
    linarith
  have htel : ∀ K : ℕ, 1 ≤ K →
      ∑ i ∈ Finset.Icc 2 K, (Real.log (i : ℝ) - Real.log ((i - 1 : ℕ) : ℝ)) =
        Real.log (K : ℝ) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  have hle := (Finset.sum_le_sum hterm).trans (htel M hM).le
  linarith

private lemma middle_regime_term_le {n i : ℕ} (hi2 : 2 ≤ i) (hin : 1024 * i ≤ n) :
    1 / ((i : ℝ) * Real.log (1 + (n : ℝ) / (32 * (i : ℝ)))) ≤
      4 * (Real.log (Real.log ((n : ℝ) / ((i - 1 : ℕ) : ℝ))) -
        Real.log (Real.log ((n : ℝ) / (i : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have him1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hni_ge : (1024 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]; exact_mod_cast hin
  have hBi_gt : (6 : ℝ) < Real.log ((n : ℝ) / (i : ℝ)) := six_lt_log_of_le hni_ge
  have hlog_k : Real.log ((n : ℝ) / (i : ℝ)) / 2 ≤
      Real.log (1 + (n : ℝ) / (32 * (i : ℝ))) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      show Real.log (1 + (n : ℝ) / (32 * (i : ℝ))) * 2 =
        Real.log ((1 + (n : ℝ) / (32 * (i : ℝ))) ^ (2 : ℕ)) by
        rw [Real.log_pow]; push_cast; ring]
    refine Real.log_le_log (by positivity) ?_
    set x : ℝ := (n : ℝ) / (32 * (i : ℝ))
    have hx_ge : (32 : ℝ) ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (show 32 * (32 * i) ≤ n by omega)
    have hni_eq : (n : ℝ) / (i : ℝ) = 32 * x := by dsimp only [x]; ring
    rw [hni_eq]
    nlinarith
  set B := Real.log ((n : ℝ) / (i : ℝ))
  set A := Real.log ((n : ℝ) / ((i - 1 : ℕ) : ℝ))
  have hAB_diff : A - B = Real.log ((i : ℝ) / ((i - 1 : ℕ) : ℝ)) := by
    simp only [A, B]
    rw [Real.log_div hn_pos.ne' him1_pos.ne', Real.log_div hn_pos.ne' hi_pos.ne',
      Real.log_div hi_pos.ne' him1_pos.ne']; ring
  have hAB_ge : (1 : ℝ) / (i : ℝ) ≤ A - B := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos him1_pos hi_pos)
    rw [Real.log_div him1_pos.ne' hi_pos.ne', div_sub_one hi_pos.ne'] at h1
    have hnum : (((i - 1 : ℕ) : ℝ) - (i : ℝ)) / (i : ℝ) = -((1 : ℝ) / (i : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]; ring
    have hneg : Real.log ((i : ℝ) / ((i - 1 : ℕ) : ℝ)) =
        -(Real.log (((i - 1 : ℕ) : ℝ)) - Real.log (i : ℝ)) := by
      rw [Real.log_div hi_pos.ne' him1_pos.ne']; ring
    linarith
  have hAB_le_one : A - B ≤ 1 := by
    rw [hAB_diff]
    refine (Real.log_le_sub_one_of_pos (div_pos hi_pos him1_pos)).trans ?_
    rw [div_sub_one him1_pos.ne', Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    have : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at this
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hA_pos : 0 < A := by
    have : (0 : ℝ) < 1 / (i : ℝ) := by positivity
    linarith
  have hlog_AB : (A - B) / A ≤ Real.log A - Real.log B := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < B) hA_pos)
    rw [Real.log_div (by linarith) hA_pos.ne', div_sub_one hA_pos.ne'] at h1
    have hneg : (B - A) / A = -((A - B) / A) := by ring
    linarith
  have hstep1 : 1 / ((i : ℝ) * Real.log (1 + (n : ℝ) / (32 * (i : ℝ)))) ≤
      2 / ((i : ℝ) * B) := by
    rw [show 2 / ((i : ℝ) * B) = 1 / ((i : ℝ) * (B / 2)) by ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hi_pos (by linarith))
      (mul_le_mul_of_nonneg_left hlog_k hi_pos.le)
  have hstep2 : 2 / ((i : ℝ) * B) ≤ 4 * ((A - B) / A) := by
    calc 2 / ((i : ℝ) * B) = 4 * ((1 / (i : ℝ)) / (2 * B)) := by ring
      _ ≤ 4 * ((A - B) / (2 * B)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAB_ge (by linarith))
            (by norm_num)
      _ ≤ 4 * ((A - B) / A) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (le_trans (by positivity) hAB_ge)
              hA_pos (by linarith)) (by norm_num)
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hlog_AB (by norm_num)))

private lemma log_log_middle_sum_le {n : ℕ} {p : unitInterval} (hn2 : 2 ≤ n)
    (hp : 256 * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ)) :
    ∑ i ∈ (Finset.Icc 1 (n / 2)).filter
        (fun i ↦ Nat.floor (1 / (p : ℝ)) < i ∧ i ≤ n / 1024),
      1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i)) ≤
      8 * Real.log (Real.log ((n : ℝ) * (p : ℝ))) := by
  obtain ⟨hn_gt_128, _, hnp_gt, hp_pos⟩ := threshold_consequences hn2 hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_np_gt : (6 : ℝ) < Real.log ((n : ℝ) * (p : ℝ)) := six_lt_log_of_le hnp_gt.le
  set a : ℕ := Nat.floor (1 / (p : ℝ))
  set b : ℕ := n / 1024
  have ha1 : 1 ≤ a :=
    (Nat.le_floor_iff (by positivity)).mpr (by simpa using (one_le_div hp_pos).mpr p.2.2)
  let S₂ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ a < i ∧ i ≤ b)
  by_cases hab : a + 1 ≤ b
  · have hS₂_sub : S₂ ⊆ Finset.Icc (a + 1) b := fun i hi ↦ by
      obtain ⟨_, hai, hib⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, hib⟩
    let g : ℕ → ℝ := fun j ↦ Real.log (Real.log ((n : ℝ) / (j : ℝ)))
    have hterm₂ : ∀ i ∈ Finset.Icc (a + 1) b,
        1 / ((i : ℝ) * Real.log (1 + (n : ℝ) / (32 * (i : ℝ)))) ≤ 4 * (g (i - 1) - g i) := by
      intro i hi
      obtain ⟨hia, hib⟩ := Finset.mem_Icc.mp hi
      exact middle_regime_term_le (by omega) (by omega)
    have htel₂ : ∀ K, a ≤ K → ∑ i ∈ Finset.Icc (a + 1) K, (g (i - 1) - g i) = g a - g K := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        have hIcc : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have hrate₂ : ∀ i ∈ S₂, edgeExpansionRate n p i = (n : ℝ) / (32 * (i : ℝ)) := by
      intro i hi
      obtain ⟨_, hai, _⟩ := Finset.mem_filter.mp hi
      have hip : 1 < (i : ℝ) * (p : ℝ) :=
        (div_lt_iff₀ hp_pos).mp
          ((Nat.lt_floor_add_one (1 / (p : ℝ))).trans_le (by exact_mod_cast hai))
      rw [edgeExpansionRate_def, min_eq_right]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))) (by norm_num)]
      nlinarith
    have hga_le : g a ≤ 2 * Real.log (Real.log ((n : ℝ) * (p : ℝ))) := by
      have ha_ge_half : 1 / (2 * (p : ℝ)) ≤ (a : ℝ) := by
        have hlt := Nat.lt_floor_add_one (1 / (p : ℝ))
        have haR1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha1
        rw [div_le_iff₀ (mul_pos two_pos hp_pos)]
        have := (div_le_iff₀ hp_pos).mp (show 1 / (p : ℝ) ≤ 2 * (a : ℝ) by linarith)
        linarith
      have hna_le : (n : ℝ) / (a : ℝ) ≤ 2 * ((n : ℝ) * (p : ℝ)) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr ha1)]
        have := mul_le_mul_of_nonneg_left ha_ge_half (by positivity : 0 ≤ 2 * ((n : ℝ) * (p : ℝ)))
        have hrew : 2 * ((n : ℝ) * (p : ℝ)) * (1 / (2 * (p : ℝ))) = (n : ℝ) := by field_simp
        linarith
      have hlog_na : Real.log ((n : ℝ) / (a : ℝ)) ≤ 2 * Real.log ((n : ℝ) * (p : ℝ)) := by
        have h1 := Real.log_le_log (div_pos hn_pos (Nat.cast_pos.mpr ha1)) hna_le
        rw [Real.log_mul two_pos.ne' (by positivity)] at h1
        have hlog2_lt : Real.log 2 < 1 :=
          (Real.log_lt_iff_lt_exp two_pos).mpr (by linarith [exp_one_gt_two_point_five])
        linarith
      have hlog_na_pos : 0 < Real.log ((n : ℝ) / (a : ℝ)) := by
        have hnb : (1024 : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (show 1024 * a ≤ n by omega)
        exact Real.log_pos (by linarith)
      have h2 := Real.log_le_log hlog_na_pos hlog_na
      rw [Real.log_mul two_pos.ne' (by linarith)] at h2
      have hlog2_lt : Real.log 2 < Real.log (Real.log ((n : ℝ) * (p : ℝ))) :=
        Real.log_lt_log two_pos (by linarith)
      linarith
    have hgb_nonneg : 0 ≤ g b := by
      have hnb : (1024 : ℝ) ≤ (n : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]; exact_mod_cast Nat.mul_div_le n 1024
      have hlog_b : (6 : ℝ) < Real.log ((n : ℝ) / (b : ℝ)) := six_lt_log_of_le hnb
      exact Real.log_nonneg (by linarith)
    calc ∑ i ∈ S₂, 1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i))
        = ∑ i ∈ S₂, 1 / ((i : ℝ) * Real.log (1 + (n : ℝ) / (32 * (i : ℝ)))) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hrate₂ i hi]
      _ ≤ ∑ i ∈ Finset.Icc (a + 1) b,
            1 / ((i : ℝ) * Real.log (1 + (n : ℝ) / (32 * (i : ℝ)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun i hi _ ↦ by
            have hi_pos : (0 : ℝ) < (i : ℝ) :=
              Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
            exact div_nonneg zero_le_one (mul_nonneg hi_pos.le
              (Real.log_nonneg (by
                linarith [show (0 : ℝ) ≤ (n : ℝ) / (32 * (i : ℝ)) by positivity])))
      _ ≤ ∑ i ∈ Finset.Icc (a + 1) b, 4 * (g (i - 1) - g i) := Finset.sum_le_sum hterm₂
      _ = 4 * (g a - g b) := by rw [← Finset.mul_sum, htel₂ b (by omega)]
      _ ≤ 8 * Real.log (Real.log ((n : ℝ) * (p : ℝ))) := by linarith
  · have hS₂_empty : S₂ = ∅ := by
      ext i; simp only [S₂, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    change ∑ i ∈ S₂, _ ≤ _
    rw [hS₂_empty, Finset.sum_empty]
    have : 0 < Real.log (Real.log ((n : ℝ) * (p : ℝ))) := Real.log_pos (by linarith)
    positivity

/-- Three-regime harmonic sum upper bound for `edgeExpansionRate n p`:
when `2 ≤ n` and `256 * log n / n ≤ p`,
`harmonicExpansionSum (edgeExpansionRate n p) (n / 2)` is at most
`9000 * (log n / log (n * p) + log (log (n * p)))`. -/
theorem harmonicExpansionSum_edgeExpansionRate_le {n : ℕ} {p : unitInterval}
    (hn2 : 2 ≤ n) (hp : 256 * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ)) :
    harmonicExpansionSum (edgeExpansionRate n p) (n / 2) ≤
      9000 * (Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ)) +
        Real.log (Real.log ((n : ℝ) * (p : ℝ)))) := by
  obtain ⟨hn_gt_128, hlogn_gt_4, hnp_gt, hp_pos⟩ := threshold_consequences hn2 hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnp_le_n : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le p.2.2
  have hlog_np_gt : (6 : ℝ) < Real.log ((n : ℝ) * (p : ℝ)) := six_lt_log_of_le hnp_gt.le
  have hratio_ge_one : 1 ≤ Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ)) :=
    (one_le_div (by linarith)).mpr (Real.log_le_log (by positivity) hnp_le_n)
  set a : ℕ := Nat.floor (1 / (p : ℝ))
  set b : ℕ := n / 1024
  let S₁ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ i ≤ a)
  let S₂ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ a < i ∧ i ≤ b)
  let S₃ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ ¬ i ≤ a ∧ ¬ (a < i ∧ i ≤ b))
  have hpart : Finset.Icc 1 (n / 2) = S₁ ∪ (S₂ ∪ S₃) := by
    ext i; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]; tauto
  have hS₁ : ∑ i ∈ S₁, 1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i)) ≤
      4 * (Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ))) := by
    have hlog_k1 : Real.log ((n : ℝ) * (p : ℝ)) / 2 ≤
        Real.log (1 + (n : ℝ) * (p : ℝ) / 32) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
        show Real.log (1 + (n : ℝ) * (p : ℝ) / 32) * 2 =
          Real.log ((1 + (n : ℝ) * (p : ℝ) / 32) ^ (2 : ℕ)) by
          rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hterm₁ : ∀ i ∈ S₁,
        1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i)) ≤
          (2 / Real.log ((n : ℝ) * (p : ℝ))) * (1 / (i : ℝ)) := by
      intro i hi
      obtain ⟨hi_mem, hi_le_a⟩ := Finset.mem_filter.mp hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
      have hip : (i : ℝ) * (p : ℝ) ≤ 1 :=
        (le_div_iff₀ hp_pos).mp ((Nat.cast_le.mpr hi_le_a).trans (Nat.floor_le (by positivity)))
      have hrate : edgeExpansionRate n p i = (n : ℝ) * (p : ℝ) / 32 := by
        rw [edgeExpansionRate_def, min_eq_left]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      rw [hrate, show (2 / Real.log ((n : ℝ) * (p : ℝ))) * (1 / (i : ℝ)) =
        1 / ((i : ℝ) * (Real.log ((n : ℝ) * (p : ℝ)) / 2)) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos (Nat.cast_pos.mpr hi1) (by linarith))
        (mul_le_mul_of_nonneg_left hlog_k1 (Nat.cast_nonneg i))
    calc ∑ i ∈ S₁, _
        ≤ ∑ i ∈ S₁, (2 / Real.log ((n : ℝ) * (p : ℝ))) * (1 / (i : ℝ)) :=
          Finset.sum_le_sum hterm₁
      _ ≤ ∑ i ∈ Finset.Icc 1 (n / 2), (2 / Real.log ((n : ℝ) * (p : ℝ))) * (1 / (i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ ↦ by positivity
      _ = (2 / Real.log ((n : ℝ) * (p : ℝ))) * ∑ i ∈ Finset.Icc 1 (n / 2), (1 : ℝ) / (i : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / Real.log ((n : ℝ) * (p : ℝ))) * (1 + Real.log ((n / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log _ (by omega)) (by positivity)
      _ ≤ 4 * (Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ))) := by
          have hlog_n2 : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.div_le_self n 2))
          calc (2 / Real.log ((n : ℝ) * (p : ℝ))) * (1 + Real.log ((n / 2 : ℕ) : ℝ))
              ≤ (2 / Real.log ((n : ℝ) * (p : ℝ))) * (2 * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 4 * (Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ))) := by ring
  have hS₂ : ∑ i ∈ S₂, 1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i)) ≤
      8 * Real.log (Real.log ((n : ℝ) * (p : ℝ))) := log_log_middle_sum_le hn2 hp
  have hS₃ : ∑ i ∈ S₃, 1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i)) ≤
      8704 * (Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ))) := by
    have hlog17 : (1 / 17 : ℝ) ≤ Real.log (1 + 1 / 16) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 17)
      have h2 : Real.log (1 + 1 / 16) = -Real.log (16 / 17) := by
        rw [show (1 + 1 / 16 : ℝ) = (16 / 17)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hterm₃ : ∀ i ∈ S₃,
        1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i)) ≤ 17408 / (n : ℝ) := by
      intro i hi
      obtain ⟨hi_mem, hcond⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hin2⟩ := Finset.mem_Icc.mp hi_mem
      have hi_ge_n : (n : ℝ) / 1024 ≤ (i : ℝ) := by
        have : (n : ℝ) ≤ 1024 * (i : ℝ) := by exact_mod_cast (show n ≤ 1024 * i by omega)
        linarith
      have hk_ge : (1 / 16 : ℝ) ≤ edgeExpansionRate n p i := by
        rw [edgeExpansionRate_def]; refine le_min (by linarith) ?_
        have : 2 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * i ≤ n by omega)
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hlog_ge : (1 / 17 : ℝ) ≤ Real.log (1 + edgeExpansionRate n p i) :=
        hlog17.trans (Real.log_le_log (by norm_num) (by linarith))
      calc 1 / ((i : ℝ) * Real.log (1 + edgeExpansionRate n p i))
          ≤ 1 / (((n : ℝ) / 1024) * (1 / 17)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul hi_ge_n hlog_ge (by norm_num) (Nat.cast_nonneg i))
        _ = 17408 / (n : ℝ) := by ring
    have hcard₃ : (S₃.card : ℝ) ≤ (n : ℝ) / 2 := by
      have hle : S₃.card ≤ n / 2 := by
        have hsub := Finset.card_le_card (Finset.filter_subset _ _ : S₃ ⊆ Finset.Icc 1 (n / 2))
        rw [Nat.card_Icc] at hsub
        exact le_trans hsub (by omega)
      have : 2 * (S₃.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (Nat.mul_le_mul_left 2 hle) (Nat.mul_div_le n 2))
      linarith
    calc ∑ i ∈ S₃, _ ≤ ∑ _i ∈ S₃, (17408 / (n : ℝ)) := Finset.sum_le_sum hterm₃
      _ = (S₃.card : ℝ) * (17408 / (n : ℝ)) := by simp
      _ ≤ ((n : ℝ) / 2) * (17408 / (n : ℝ)) := mul_le_mul_of_nonneg_right hcard₃ (by positivity)
      _ = 8704 := by field_simp; ring
      _ ≤ 8704 * (Real.log (n : ℝ) / Real.log ((n : ℝ) * (p : ℝ))) := by linarith
  have hd1 : Disjoint S₁ (S₂ ∪ S₃) := by
    rw [Finset.disjoint_left]
    intro i h1 h23
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h1 h23
    omega
  have hd2 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro i h2 h3
    simp only [S₂, S₃, Finset.mem_filter] at h2 h3
    tauto
  have hll_pos : 0 < Real.log (Real.log ((n : ℝ) * (p : ℝ))) := Real.log_pos (by linarith)
  rw [harmonicExpansionSum_def, hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  linarith

/-- **Stationary Edge-Markovian Flooding Upper Bound**: if `2 ≤ |V|` and
`256 * log |V| / |V| ≤ p̂` (`p̂ = edgeStationaryProb p q`), then there exists an integer bound
`B ≤ 198000 * (log |V| / log (|V| * p̂) + log (log (|V| * p̂)))` such that the stationary
edge-Markovian evolving graph finishes flooding within `B` steps with probability at least
`1 - ((|V| - 1 : ℕ) : ℝ) / |V| ^ 2` (and hence at least `1 - 1 / |V|`). -/
theorem exists_edgeMarkovian_floodingTime_upper {V : Type*} [Fintype V] {p q : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤
      (edgeStationaryProb p q : ℝ)) :
    ∃ B : ℕ,
      (B : ℝ) ≤ 198000 *
        (Real.log (Fintype.card V : ℝ) /
            Real.log ((Fintype.card V : ℝ) * (edgeStationaryProb p q : ℝ)) +
          Real.log (Real.log ((Fintype.card V : ℝ) * (edgeStationaryProb p q : ℝ)))) ∧
      1 - ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
        (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
          {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (B : ℕ∞)} ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
          {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (B : ℕ∞)} := by
  set n := Fintype.card V
  set pHat := edgeStationaryProb p q
  obtain ⟨hn_gt_128, _, _, hp_pos⟩ := threshold_consequences hn2 hp
  have hk_pos : ∀ i ∈ Finset.Icc 1 (n / 2), 0 < edgeExpansionRate n pHat i :=
    fun i hi ↦ edgeExpansionRate_pos (n := n) (by omega) (Finset.mem_Icc.mp hi).1 hp_pos
  have hk_anti : ∀ i ∈ Finset.Icc 1 (n / 2),
      ∀ j ∈ Finset.Icc i (n / 2), edgeExpansionRate n pHat j ≤ edgeExpansionRate n pHat i :=
    fun i hi _ hj ↦ edgeExpansionRate_anti n pHat (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  have hprob_n3 := binomialRandom_real_forall_isNodeExpander_ge (V := V) hn2 hp
  have hprob_n2 : 1 - 1 / (n : ℝ) ^ (2 : ℕ) ≤
      ((G(V, pHat)).map id).real
        {G : SimpleGraph V |
          ∀ i ∈ Finset.Icc 1 (n / 2), G.IsNodeExpander (i : ℝ) (edgeExpansionRate n pHat i)} := by
    rw [Measure.map_id]
    have hpow : 1 / (n : ℝ) ^ (4 : ℕ) ≤ 1 / (n : ℝ) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)) (by omega))
    linarith
  have hq_lt1 : 1 / (n : ℝ) ^ (2 : ℕ) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  obtain ⟨B, hB_le, hB_prob⟩ := exists_markovChainLaw_real_floodingTime_le_mul_harmonicExpansionSum
    hn2 (invariant_edgeMarkovianKernel V p q) measurable_id hk_pos hk_anti hq_lt1 hprob_n2
  have hharm := harmonicExpansionSum_edgeExpansionRate_le hn2 hp
  have hB_prob' : 1 - ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ (2 : ℕ)) ≤
      (markovChainLaw G(V, pHat) (edgeMarkovianKernel V p q)).real
        {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (B : ℕ∞)} := hB_prob
  refine ⟨B, by linarith, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using hB_prob'
  · have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hfrac : ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ (2 : ℕ)) ≤ 1 / (n : ℝ) := by
      calc ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ (2 : ℕ))
          ≤ (n : ℝ) * (1 / (n : ℝ) ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hsub_le (by positivity)
        _ = 1 / (n : ℝ) := by field_simp
    linarith

/-- **Stationary Edge-Markovian Flooding Lower Bound**: if `2 ≤ |V|` and
`256 * log |V| / |V| ≤ p̂`, then with probability at least `1 - 1 / |V| ^ 2` (and hence at least
`1 - 1 / |V|`), `floodingTime ω` strictly exceeds `⌊log |V| / (2 * log (|V| * p̂))⌋₊`. -/
theorem edgeMarkovian_floodingTime_lower {V : Type*} [Fintype V] {p q : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤
      (edgeStationaryProb p q : ℝ)) :
    let T₀ : ℕ := Nat.floor
      (Real.log (Fintype.card V : ℝ) /
        (2 * Real.log ((Fintype.card V : ℝ) * (edgeStationaryProb p q : ℝ))))
    1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
        {ω : ℕ → SimpleGraph V | (T₀ : ℕ∞) < floodingTime ω} ∧
    1 - 1 / (Fintype.card V : ℝ) ≤
      (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
        {ω : ℕ → SimpleGraph V | (T₀ : ℕ∞) < floodingTime ω} := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card V
  set pHat := edgeStationaryProb p q
  obtain ⟨hn_gt_128, _, hnp_gt, _⟩ := threshold_consequences hn2 hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_np_pos : 0 < Real.log ((n : ℝ) * (pHat : ℝ)) := Real.log_pos (by linarith)
  set T₀ : ℕ := Nat.floor (Real.log (n : ℝ) / (2 * Real.log ((n : ℝ) * (pHat : ℝ))))
  set D : ℕ := Nat.floor (2 * ((n : ℝ) * (pHat : ℝ)))
  let A : Set (SimpleGraph V) := {G : SimpleGraph V | G.maxDegree ≤ D}
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hAc_le : (G(V, pHat)).real Aᶜ ≤ 1 / (n : ℝ) ^ (3 : ℕ) := by
    have hsub : Aᶜ ⊆
        {G : SimpleGraph V |
          (1 + (1 : ℝ)) * (((n - 1 : ℕ) : ℝ) * (pHat : ℝ)) ≤ (G.maxDegree : ℝ)} := by
      intro G hG
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
      have hgt : 2 * ((n : ℝ) * (pHat : ℝ)) < (G.maxDegree : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hG)
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith [pHat.2.1]
    have hdeg := binomialRandom_real_maxDegree_tail_le (V := V) pHat (δ := 1) zero_le_one
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hdeg.trans ?_)
    have hnm1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
    have hnp_log : 256 * Real.log (n : ℝ) ≤ (n : ℝ) * (pHat : ℝ) := by
      linarith [(div_le_iff₀ hn_pos).mp hp]
    have hexp_arg : -(((n - 1 : ℕ) : ℝ) * (pHat : ℝ)) * (1 : ℝ) ^ 2 / (2 + 2 * (1 : ℝ) / 3) ≤
        -4 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hnm1_ge pHat.2.1
      norm_num
      linarith
    calc (n : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) * (pHat : ℝ)) * 1 ^ 2 / (2 + 2 * 1 / 3))
        ≤ (n : ℝ) * Real.exp (-4 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hn_pos.le
      _ = (n : ℝ) * (1 / (n : ℝ) ^ (4 : ℕ)) := by
          congr 1
          have : -4 * Real.log (n : ℝ) = -(Real.log (n : ℝ) * (4 : ℝ)) := by ring
          rw [this, Real.exp_neg, ← Real.rpow_def_of_pos hn_pos]; norm_num [one_div]
      _ = 1 / (n : ℝ) ^ (3 : ℕ) := by field_simp
  have h1_sub_A : 1 - (G(V, pHat)).real A ≤ 1 / (n : ℝ) ^ (3 : ℕ) := by
    have := measureReal_compl (μ := G(V, pHat)) hA_meas; rw [probReal_univ] at this; linarith
  have hT₀_le_n : (T₀ : ℝ) ≤ (n : ℝ) := by
    have hfl : (T₀ : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log ((n : ℝ) * (pHat : ℝ))) :=
      Nat.floor_le (by positivity)
    have : (1 : ℝ) < Real.log ((n : ℝ) * (pHat : ℝ)) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith [exp_one_lt_three])
    have hdiv_le := div_le_self (Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ))).le
      (show (1 : ℝ) ≤ 2 * Real.log ((n : ℝ) * (pHat : ℝ)) by linarith)
    have hlog_lt_n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith : (n : ℝ) - 1 ≤ n)
    linarith
  have hpow_lt : (1 + D) ^ T₀ < n := by
    have h1D_lt : ((1 + D : ℕ) : ℝ) < ((n : ℝ) * (pHat : ℝ)) ^ (3 / 2 : ℝ) := by
      have hD_le : (D : ℝ) ≤ 2 * ((n : ℝ) * (pHat : ℝ)) := Nat.floor_le (by positivity)
      have hcube : ((1 + D : ℕ) : ℝ) ^ (2 : ℕ) < ((n : ℝ) * (pHat : ℝ)) ^ (3 : ℕ) := by
        push_cast
        have : (1 + (D : ℝ)) ^ (2 : ℕ) ≤ 9 * ((n : ℝ) * (pHat : ℝ)) ^ (2 : ℕ) := by nlinarith
        nlinarith
      have hrpow_eq : (((n : ℝ) * (pHat : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
          ((n : ℝ) * (pHat : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← hrpow_eq] at hcube
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hcube
    have hpowR : (((1 + D) ^ T₀ : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_pow]
      have hfl : (T₀ : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log ((n : ℝ) * (pHat : ℝ))) :=
        Nat.floor_le (by positivity)
      calc (((1 + D : ℕ) : ℝ)) ^ T₀
          ≤ (((n : ℝ) * (pHat : ℝ)) ^ (3 / 2 : ℝ)) ^ T₀ :=
            pow_le_pow_left₀ (by positivity) h1D_lt.le T₀
        _ = Real.exp ((3 / 2 : ℝ) * Real.log ((n : ℝ) * (pHat : ℝ)) * (T₀ : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
              Real.rpow_def_of_pos (by positivity), Real.log_exp]; ring_nf
        _ ≤ Real.exp ((3 / 4 : ℝ) * Real.log (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left hfl
              (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.log ((n : ℝ) * (pHat : ℝ)))
            have hrew : (3 / 2 : ℝ) * Real.log ((n : ℝ) * (pHat : ℝ)) *
                (Real.log (n : ℝ) / (2 * Real.log ((n : ℝ) * (pHat : ℝ)))) =
                (3 / 4 : ℝ) * Real.log (n : ℝ) := by field_simp [hlog_np_pos.ne']; ring
            linarith
        _ < Real.exp (Real.log (n : ℝ)) :=
            Real.exp_lt_exp.mpr (by linarith [Real.log_pos (by linarith : (1 : ℝ) < n)])
        _ = (n : ℝ) := Real.exp_log hn_pos
    exact_mod_cast hpowR
  have hstat := markovChainLaw_real_forall_lt_mem_ge
    (invariant_edgeMarkovianKernel V p q) hA_meas T₀
  have hsub_ev : {ω : ℕ → SimpleGraph V | ∀ t < T₀, ω t ∈ A} ⊆
      {ω : ℕ → SimpleGraph V | (T₀ : ℕ∞) < floodingTime ω} :=
    fun ω hω ↦ lt_floodingTime_of_maxDegree_le (fun t ht ↦ hω t ht) hpow_lt
  have hprob_n2 : 1 - 1 / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw G(V, pHat) (edgeMarkovianKernel V p q)).real
        {ω : ℕ → SimpleGraph V | (T₀ : ℕ∞) < floodingTime ω} := by
    have hmul : (T₀ : ℝ) * (1 - (G(V, pHat)).real A) ≤ 1 / (n : ℝ) ^ (2 : ℕ) := by
      calc (T₀ : ℝ) * (1 - (G(V, pHat)).real A)
          ≤ (n : ℝ) * (1 / (n : ℝ) ^ (3 : ℕ)) :=
            mul_le_mul hT₀_le_n h1_sub_A (sub_nonneg.mpr measureReal_le_one) hn_pos.le
        _ = 1 / (n : ℝ) ^ (2 : ℕ) := by field_simp
    have hmono := measureReal_mono (μ := markovChainLaw G(V, pHat) (edgeMarkovianKernel V p q))
      hsub_ev
    linarith
  refine ⟨hprob_n2, ?_⟩
  have hpow : 1 / (n : ℝ) ^ (2 : ℕ) ≤ 1 / (n : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hn_pos (by nlinarith)
  linarith

/-- **Tight Two-Sided Concentration of Stationary Edge-Markovian Flooding Time**: when `2 ≤ |V|`
and `256 * log |V| / |V| ≤ p̂ ≤ exp (log |V| / log (log |V|)) / |V|`
(`|V| ^ (1 / log log |V|) / |V|`), there exists `B ≤ 396000 * (log |V| / log (|V| * p̂))` such that
with probability at least `1 - 1 / |V|`, BOTH `(⌊log |V| / (2 * log (|V| * p̂))⌋₊ : ℕ∞) <
floodingTime ω` AND `floodingTime ω ≤ B` hold simultaneously. -/
theorem exists_edgeMarkovian_floodingTime_tight {V : Type*} [Fintype V] {p q : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp_lo : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤
      (edgeStationaryProb p q : ℝ))
    (hp_hi : (edgeStationaryProb p q : ℝ) ≤
      Real.exp (Real.log (Fintype.card V : ℝ) / Real.log (Real.log (Fintype.card V : ℝ))) /
        (Fintype.card V : ℝ)) :
    let T₀ : ℕ := Nat.floor
      (Real.log (Fintype.card V : ℝ) /
        (2 * Real.log ((Fintype.card V : ℝ) * (edgeStationaryProb p q : ℝ))))
    ∃ B : ℕ,
      (B : ℝ) ≤ 396000 *
        (Real.log (Fintype.card V : ℝ) /
          Real.log ((Fintype.card V : ℝ) * (edgeStationaryProb p q : ℝ))) ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
          {ω : ℕ → SimpleGraph V |
            (T₀ : ℕ∞) < floodingTime ω ∧ floodingTime ω ≤ (B : ℕ∞)} := by
  set n := Fintype.card V
  set pHat := edgeStationaryProb p q
  obtain ⟨hn_gt_128, hlogn_gt_4, hnp_gt, _⟩ := threshold_consequences hn2 hp_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_np_pos : 0 < Real.log ((n : ℝ) * (pHat : ℝ)) := Real.log_pos (by linarith)
  have hloglog_n_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hnp_le_exp : (n : ℝ) * (pHat : ℝ) ≤
      Real.exp (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    have := (le_div_iff₀ hn_pos).mp hp_hi
    linarith
  have hlog_np_le : Real.log ((n : ℝ) * (pHat : ℝ)) ≤
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    have := Real.log_le_log (by positivity) hnp_le_exp
    rwa [Real.log_exp] at this
  have hnp_le_n : (n : ℝ) * (pHat : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le pHat.2.2
  have hdom : Real.log (Real.log ((n : ℝ) * (pHat : ℝ))) ≤
      Real.log (n : ℝ) / Real.log ((n : ℝ) * (pHat : ℝ)) := by
    have h1 : Real.log (Real.log ((n : ℝ) * (pHat : ℝ))) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log hlog_np_pos (Real.log_le_log (by positivity) hnp_le_n)
    have h2 : Real.log (Real.log (n : ℝ)) ≤
        Real.log (n : ℝ) / Real.log ((n : ℝ) * (pHat : ℝ)) := by
      rw [le_div_iff₀ hlog_np_pos]
      have := (le_div_iff₀ hloglog_n_pos).mp hlog_np_le
      linarith
    exact h1.trans h2
  obtain ⟨B, hB_le, hB_prob_sq, _⟩ := exists_edgeMarkovian_floodingTime_upper hn2 hp_lo
  have hlo_prob_sq := (edgeMarkovian_floodingTime_lower (V := V) hn2 hp_lo).1
  set T₀ : ℕ := Nat.floor (Real.log (n : ℝ) / (2 * Real.log ((n : ℝ) * (pHat : ℝ))))
  refine ⟨B, by linarith, ?_⟩
  have hinter : 1 - 1 / (n : ℝ) ^ (2 : ℕ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw G(V, pHat) (edgeMarkovianKernel V p q)).real
        ({ω : ℕ → SimpleGraph V | (T₀ : ℕ∞) < floodingTime ω} ∩
          {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (B : ℕ∞)}) :=
    measureReal_inter_ge_one_sub_add
      (measurableSet_lt_floodingTime_comp measurable_id (T₀ : ℕ∞))
      (measurableSet_floodingTime_comp_le measurable_id (B : ℕ∞))
      hlo_prob_sq hB_prob_sq
  have hsum_err : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ) + 1 / (n : ℝ) ^ (2 : ℕ) =
      1 / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  change 1 - 1 / (n : ℝ) ≤
    (markovChainLaw G(V, pHat) (edgeMarkovianKernel V p q)).real
      ({ω : ℕ → SimpleGraph V | (T₀ : ℕ∞) < floodingTime ω} ∩
        {ω : ℕ → SimpleGraph V | floodingTime ω ≤ (B : ℕ∞)})
  linarith


/-- Concrete `[Nontrivial]` witness: on any nontrivial finite vertex type `V`, at `p = 1` and
`q = 0`, `edgeStationaryProb 1 0 = 1` and the stationary edge-Markovian chain finishes flooding in
exact time `1` with probability `1`. -/
theorem edgeMarkovian_flooding_nontrivial_witness {V : Type*} [Fintype V] [Nontrivial V] :
    edgeStationaryProb 1 0 = 1 ∧
      1 ≤ (markovChainLaw G(V, edgeStationaryProb 1 0) (edgeMarkovianKernel V 1 0)).real
        {ω : ℕ → SimpleGraph V | floodingTime ω = 1} := by
  have hp1 : edgeStationaryProb 1 0 = 1 := by
    ext
    rw [coe_edgeStationaryProb_of_pos (by simp)]
    simp
  refine ⟨hp1, ?_⟩
  have hinv := invariant_edgeMarkovianKernel V 1 0
  have hall := markovChainLaw_real_forall_lt_mem_ge hinv
    (measurableSet_singleton (⊤ : SimpleGraph V)) 1
  have htop : (G(V, edgeStationaryProb 1 0)).real {(⊤ : SimpleGraph V)} = 1 := by
    rw [hp1, binomialRandom_one]
    simp [Measure.real]
  rw [htop] at hall
  have hsub : {ω : ℕ → SimpleGraph V | ∀ t < 1, ω t ∈ ({(⊤ : SimpleGraph V)} : Set _)} ⊆
      {ω : ℕ → SimpleGraph V | floodingTime ω = 1} := by
    intro ω hω
    have h0 : ω 0 = ⊤ := hω 0 Nat.zero_lt_one
    refine le_antisymm ?_ (one_le_floodingTime_of_nontrivial ω)
    change floodingTime ω ≤ ((1 : ℕ) : ℕ∞)
    rw [floodingTime_le_coe_congr (G₂ := fun _ ↦ ⊤) (fun t ht ↦ (show t = 0 by omega) ▸ h0)]
    exact (floodingTime_top_of_nontrivial (V := V)).le
  have hmono := measureReal_mono
    (μ := markovChainLaw G(V, edgeStationaryProb 1 0) (edgeMarkovianKernel V 1 0)) hsub
  linarith

end EdgeMarkovianFloodingBounds

end SimpleGraph
