/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovianEvolvingGraph.CellExpansion
public import PaperLib.Probability.MarkovianEvolvingGraph.StationaryFlooding

import Mathlib.Tactic.Positivity

/-!
# Harmonic Sum Bounds, Metric-Speed Lower Bounds, and Tight Geometric-MEG Flooding

This module combines the two-regime geometric node-expansion theorem on `GridPoint K` with the
stationary expansion-sum method and metric-propagation lower bounds to establish tight
high-probability bounds on synchronous flooding completion time in stationary geometric Markovian
evolving graphs:

1. **Two-regime geometric harmonic sum bound
   (`SimpleGraph.harmonicExpansionSum_geomExpansionRate_le`)**: splitting `1 ≤ i ≤ n / 2` across
   the clique-like `O(1 / i)` regime and the perimeter `O(1 / √i)` regime bounds
   `harmonicExpansionSum (geomExpansionRate δ R) (n / 2)` by
   `O(√(n / δ) / R + log (log (√δ * R)))`.
2. **Stationary Geometric-MEG flooding upper, lower, and tight concentration bounds
   (`SimpleGraph.exists_geometricMarkovian_floodingTime_upper`,
   `SimpleGraph.geometricMarkovian_floodingTime_lower`,
   `SimpleGraph.exists_geometricMarkovian_floodingTime_tight`)**: proves high-probability upper
   bounds `O(√(|V| / δ) / R + log (log (√δ * R)))`, metric-speed lower bounds
   `Ω(√(|V| / δ) / (R + r))`, and simultaneous two-sided `Θ(√(|V| / δ) / R)` concentration when
   `r = O(R)` and `R * log (log (√δ * R)) = O(√(|V| / δ))`, together with unit-density (`δ = 1`)
   specializations on `[0, √|V|]^2`.

## Main declarations

* `SimpleGraph.harmonicExpansionSum_geomExpansionRate_le`,
  `SimpleGraph.exists_geometricMarkovian_floodingTime_upper`,
  `SimpleGraph.exists_unitGeometricMarkovian_floodingTime_upper`.
* `SimpleGraph.markovChainLaw_walkersKernel_real_dist_le`,
  `SimpleGraph.walkersStationary_real_exists_dist_gt`,
  `SimpleGraph.geometricMarkovian_floodingTime_lower`,
  `SimpleGraph.unitGeometricMarkovian_floodingTime_lower`.
* `SimpleGraph.exists_geometricMarkovian_floodingTime_tight`,
  `SimpleGraph.exists_unitGeometricMarkovian_floodingTime_tight`,
  `SimpleGraph.geometricMarkovian_flooding_nontrivial_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Two-regime harmonic sum estimate for `geomExpansionRate` -/

section GeometricHarmonicSum

private lemma exp_one_lt_three_geom : Real.exp 1 < 3 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 5) (by omega)
  rw [abs_le] at h
  have hsum := h.2
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have h := Real.exp_bound (x := 1 / 2) (by norm_num) (n := 4) (by omega)
    rw [abs_le] at h
    have hsum := h.2
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  exact (Real.lt_log_iff_exp_lt two_pos).mpr hexp

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  exact (Real.log_lt_iff_lt_exp two_pos).mpr hexp

private lemma half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  rw [Real.log_inv] at hinv
  have hsub : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp; ring
  rw [hsub] at hinv
  have hdiv : x / 2 ≤ x / (1 + x) :=
    div_le_div_of_nonneg_left hx0 h1x_pos (by linarith)
  have hneg : -x / (1 + x) = -(x / (1 + x)) := by ring
  linarith

private lemma sum_inv_sqrt_le_two_sqrt (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  have hterm : ∀ i ∈ Finset.Icc 1 M,
      (1 : ℝ) / Real.sqrt (i : ℝ) ≤ 2 * (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) := by
    intro i hi
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    have hsqrt_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
    have hdiff_sq : (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) *
        (Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) = 1 := by
      have hring : (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) *
          (Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) =
          Real.sqrt (i : ℝ) ^ (2 : ℕ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ^ (2 : ℕ) := by ring
      rw [hring, Real.sq_sqrt hi_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hi1,
        Nat.cast_one]
      ring
    have hdiff_nn : 0 ≤ Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le i 1)))
    have hsum_le : Real.sqrt (i : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (i : ℝ) := by
      linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le i 1))]
    rw [div_le_iff₀ hsqrt_pos]
    have hprod := mul_le_mul_of_nonneg_left hsum_le hdiff_nn
    linarith
  have htel : ∀ K : ℕ,
      ∑ i ∈ Finset.Icc 1 K, 2 * (Real.sqrt (i : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) =
        2 * Real.sqrt (K : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  exact (Finset.sum_le_sum hterm).trans (htel M).le

private lemma small_log_log_sum_le {n : ℕ} {T : ℝ} (hT : 8 < T) :
    ∑ i ∈ (Finset.Icc 1 (n / 2)).filter (fun i ↦ i ≤ Nat.floor (T / 8)),
      1 / ((i : ℝ) * Real.log (1 + T / (i : ℝ))) ≤
      1 + 4 * Real.log (Real.log (8 * T)) := by
  set a₀ : ℕ := Nat.floor (T / 8)
  set K : ℕ := min (n / 2) a₀
  have hsubK : (Finset.Icc 1 (n / 2)).filter (fun i ↦ i ≤ a₀) = Finset.Icc 1 K := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, K, le_min_iff]
    tauto
  rw [hsubK]
  have hll_pos : 0 < Real.log (Real.log (8 * T)) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [exp_one_lt_three_geom]
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · rw [hK0]; simp; linarith
  · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hterm1 : 1 / ((1 : ℝ) * Real.log (1 + T / (1 : ℝ))) ≤ 1 := by
      rw [one_mul, div_one]
      refine div_le_one_of_le₀ ?_ (Real.log_nonneg (by linarith))
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [exp_one_lt_three_geom]
    let g : ℕ → ℝ := fun j ↦ Real.log (Real.log (8 * T / (j : ℝ)))
    have hterm_ge2 : ∀ i ∈ Finset.Icc 2 K,
        1 / ((i : ℝ) * Real.log (1 + T / (i : ℝ))) ≤ 4 * (g (i - 1) - g i) := by
      intro i hi
      obtain ⟨hi2, hiK⟩ := Finset.mem_Icc.mp hi
      have hi_a₀ : i ≤ a₀ := hiK.trans (min_le_right _ _)
      have hi_le_T8 : (i : ℝ) ≤ T / 8 :=
        (Nat.cast_le.mpr hi_a₀).trans (Nat.floor_le (by linarith))
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have him1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h8Ti_ge : (64 : ℝ) ≤ 8 * T / (i : ℝ) := by
        rw [le_div_iff₀ hi_pos]; linarith
      have hBi_gt : (3 : ℝ) < Real.log (8 * T / (i : ℝ)) := by
        rw [Real.lt_log_iff_exp_lt (by positivity)]
        have he3 : Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        have hpow : Real.exp 1 ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) :=
          pow_lt_pow_left₀ exp_one_lt_three_geom (Real.exp_pos 1).le (by omega)
        linarith [show (3 : ℝ) ^ (3 : ℕ) = 27 by norm_num]
      have hlog_k : Real.log (8 * T / (i : ℝ)) / 2 ≤ Real.log (1 + T / (i : ℝ)) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
          show Real.log (1 + T / (i : ℝ)) * 2 = Real.log ((1 + T / (i : ℝ)) ^ (2 : ℕ)) by
            rw [Real.log_pow]; push_cast; ring]
        refine Real.log_le_log (by positivity) ?_
        set x : ℝ := T / (8 * (i : ℝ))
        have hx1 : 1 ≤ x := by
          dsimp only [x]; rw [one_le_div (by positivity)]; linarith
        have hrew1 : 8 * T / (i : ℝ) = 64 * x := by dsimp only [x]; ring
        have hrew2 : T / (i : ℝ) = 8 * x := by dsimp only [x]; ring
        rw [hrew1, hrew2]
        nlinarith
      set B : ℝ := Real.log (8 * T / (i : ℝ))
      set A : ℝ := Real.log (8 * T / ((i - 1 : ℕ) : ℝ))
      have hAB_diff : A - B = Real.log ((i : ℝ) / ((i - 1 : ℕ) : ℝ)) := by
        simp only [A, B]
        have h8T_ne : (8 * T : ℝ) ≠ 0 := by linarith
        rw [Real.log_div h8T_ne him1_pos.ne', Real.log_div h8T_ne hi_pos.ne',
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
        rw [div_sub_one him1_pos.ne', div_le_one him1_pos,
          Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
        have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
        linarith
      have hA_pos : 0 < A := by
        have : (0 : ℝ) < 1 / (i : ℝ) := by positivity
        linarith
      have hlog_AB : (A - B) / A ≤ Real.log A - Real.log B := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < B) hA_pos)
        rw [Real.log_div (by linarith) hA_pos.ne', div_sub_one hA_pos.ne'] at h1
        have hneg : (B - A) / A = -((A - B) / A) := by ring
        linarith
      have hstep1 : 1 / ((i : ℝ) * Real.log (1 + T / (i : ℝ))) ≤ 2 / ((i : ℝ) * B) := by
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
                (div_le_div_of_nonneg_left (le_trans (by positivity) hAB_ge) hA_pos (by linarith))
                (by norm_num)
      exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hlog_AB (by norm_num)))
    have htel : ∀ M : ℕ, 1 ≤ M → ∑ i ∈ Finset.Icc 2 M, (g (i - 1) - g i) = g 1 - g M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have hgK_pos : 0 < g K := by
      dsimp only [g]
      have hKT : (K : ℝ) ≤ T / 8 :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have h64 : (64 : ℝ) ≤ 8 * T / (K : ℝ) := (le_div_iff₀ hK_pos).mpr (by linarith)
      apply Real.log_pos
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      linarith [exp_one_lt_three_geom]
    have hsum_ge2 : ∑ i ∈ Finset.Icc 2 K, 1 / ((i : ℝ) * Real.log (1 + T / (i : ℝ))) ≤
        4 * Real.log (Real.log (8 * T)) := by
      calc ∑ i ∈ Finset.Icc 2 K, 1 / ((i : ℝ) * Real.log (1 + T / (i : ℝ)))
          ≤ ∑ i ∈ Finset.Icc 2 K, 4 * (g (i - 1) - g i) := Finset.sum_le_sum hterm_ge2
        _ = 4 * (g 1 - g K) := by rw [← Finset.mul_sum, htel K hK1]
        _ ≤ 4 * g 1 := by linarith
        _ = 4 * Real.log (Real.log (8 * T)) := by simp [g]
    linarith

private lemma geom_large_regime_sum_le {n : ℕ} {δ R : ℝ} (hn2 : 2 ≤ n) (hδ : 0 < δ) (hR : 0 < R)
    {S₃ : Finset ℕ} (hS₃_sub : S₃ ⊆ Finset.Icc 1 (n / 2))
    (hS₃_gt : ∀ i ∈ S₃, Nat.floor (δ * R ^ (2 : ℕ) / 16384) < i) :
    ∑ i ∈ S₃, 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) ≤
      2097152 * (Real.sqrt ((n : ℝ) / δ) / R) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set T : ℝ := δ * R ^ (2 : ℕ) / 16384
  have hterm₃ : ∀ i ∈ S₃,
      1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) ≤
        (1048576 / (Real.sqrt δ * R)) * (1 / Real.sqrt (i : ℝ)) := by
    intro i hi
    have hai : Nat.floor T < i := hS₃_gt i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hS₃_sub hi)).1
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    have hT_lt_i : T < (i : ℝ) :=
      (Nat.lt_floor_add_one T).trans_le (by exact_mod_cast hai)
    have hrate : geomExpansionRate δ R i =
        Real.sqrt δ * R / (524288 * Real.sqrt (i : ℝ)) := geomExpansionRate_of_gt hT_lt_i
    have hx_le1 : geomExpansionRate δ R i ≤ 1 := by
      have hsqrt_i_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
      rw [hrate, div_le_one (mul_pos (by norm_num) hsqrt_i_pos)]
      have hsq : (Real.sqrt δ * R / 128) ^ (2 : ℕ) < (Real.sqrt (i : ℝ)) ^ (2 : ℕ) := by
        rw [Real.sq_sqrt hi_pos.le]
        calc (Real.sqrt δ * R / 128) ^ (2 : ℕ)
            = (Real.sqrt δ ^ (2 : ℕ)) * R ^ (2 : ℕ) / 16384 := by ring
          _ = T := by rw [Real.sq_sqrt hδ.le]
          _ < (i : ℝ) := hT_lt_i
      have hlt := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 128)] at hlt
      linarith
    have hx_pos : 0 < geomExpansionRate δ R i := geomExpansionRate_pos hδ hR hi1
    have hlog_ge := half_mul_le_log_one_add hx_pos.le hx_le1
    have hsqrt_ne : Real.sqrt (i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hi_pos).ne'
    have hdR_ne : Real.sqrt δ * R ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hδ) hR).ne'
    calc 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i))
        ≤ 1 / ((i : ℝ) * (geomExpansionRate δ R i / 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge hi_pos.le)
      _ = (1048576 / (Real.sqrt δ * R)) * (1 / Real.sqrt (i : ℝ)) := by
          rw [hrate]
          field_simp [hi_pos.ne', hsqrt_ne, hdR_ne]
          rw [Real.sq_sqrt hi_pos.le]
          ring
  calc ∑ i ∈ S₃, _
      ≤ ∑ i ∈ S₃, (1048576 / (Real.sqrt δ * R)) * (1 / Real.sqrt (i : ℝ)) :=
        Finset.sum_le_sum hterm₃
    _ ≤ ∑ i ∈ Finset.Icc 1 (n / 2),
          (1048576 / (Real.sqrt δ * R)) * (1 / Real.sqrt (i : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS₃_sub
          fun _ _ _ ↦ by positivity
    _ = (1048576 / (Real.sqrt δ * R)) *
          ∑ i ∈ Finset.Icc 1 (n / 2), (1 : ℝ) / Real.sqrt (i : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1048576 / (Real.sqrt δ * R)) * (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt _) (by positivity)
    _ ≤ (1048576 / (Real.sqrt δ * R)) * (2 * Real.sqrt (n : ℝ)) := by
        gcongr
        exact Nat.cast_le.mpr (Nat.div_le_self n 2)
    _ = 2097152 * (Real.sqrt ((n : ℝ) / δ) / R) := by
        rw [Real.sqrt_div hn_pos.le δ]
        field_simp [(Real.sqrt_pos.mpr hδ).ne', hR.ne']
        ring

/-- **Two-Regime Geometric Harmonic Sum Bound**: whenever `2 ≤ n`, `0 < δ`, `0 < R`, and
`262144 * log n ≤ δ * R^2`, `harmonicExpansionSum (geomExpansionRate δ R)` at `n / 2` is bounded
by `2100000 * (√(n / δ) / R + log (log (√δ * R)))`. -/
theorem harmonicExpansionSum_geomExpansionRate_le {n : ℕ} {δ R : ℝ} (hn2 : 2 ≤ n)
    (hδ : 0 < δ) (hR : 0 < R)
    (hR_log : 262144 * Real.log (n : ℝ) ≤ δ * R ^ (2 : ℕ)) :
    harmonicExpansionSum (geomExpansionRate δ R) (n / 2) ≤
      2100000 * (Real.sqrt ((n : ℝ) / δ) / R + Real.log (Real.log (Real.sqrt δ * R))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log two_pos (by exact_mod_cast hn2))
  have hdR_gt : (131072 : ℝ) < δ * R ^ (2 : ℕ) := by linarith
  set T : ℝ := δ * R ^ (2 : ℕ) / 16384
  have hT_gt : (8 : ℝ) < T := by dsimp only [T]; linarith
  have hsqrt_dR_gt : (360 : ℝ) < Real.sqrt δ * R := by
    have hsq : (360 : ℝ) ^ (2 : ℕ) < (Real.sqrt δ * R) ^ (2 : ℕ) := by
      calc (360 : ℝ) ^ (2 : ℕ) = 129600 := by norm_num
        _ < δ * R ^ (2 : ℕ) := by linarith
        _ = (Real.sqrt δ ^ (2 : ℕ)) * R ^ (2 : ℕ) := by rw [Real.sq_sqrt hδ.le]
        _ = (Real.sqrt δ * R) ^ (2 : ℕ) := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hlog_dR_gt : (5 : ℝ) < Real.log (Real.sqrt δ * R) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he5 : Real.exp 5 = Real.exp 1 ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : Real.exp 1 ^ (5 : ℕ) < (3 : ℝ) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ exp_one_lt_three_geom (Real.exp_pos 1).le (by omega)
    linarith [show (3 : ℝ) ^ (5 : ℕ) = 243 by norm_num]
  have hll_dR_gt : (1 : ℝ) < Real.log (Real.log (Real.sqrt δ * R)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [exp_one_lt_three_geom]
  set a : ℕ := Nat.floor T
  set a₀ : ℕ := Nat.floor (T / 8)
  let S₁ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ i ≤ a₀)
  let S₂ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ a₀ < i ∧ i ≤ a)
  let S₃ := (Finset.Icc 1 (n / 2)).filter (fun i ↦ ¬ i ≤ a₀ ∧ ¬ (a₀ < i ∧ i ≤ a))
  have hpart : Finset.Icc 1 (n / 2) = S₁ ∪ (S₂ ∪ S₃) := by
    ext i; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]; tauto
  have hd1 : Disjoint S₁ (S₂ ∪ S₃) := by
    rw [Finset.disjoint_left]; intro i h1 h23
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h1 h23; omega
  have hd2 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro i h2 h3
    simp only [S₂, S₃, Finset.mem_filter] at h2 h3; tauto
  have hS₁ : ∑ i ∈ S₁, 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) ≤
      9 * Real.log (Real.log (Real.sqrt δ * R)) := by
    have hcongr : ∀ i ∈ S₁, geomExpansionRate δ R i = T / (i : ℝ) := by
      intro i hi
      have hi_le : (i : ℝ) ≤ T := by
        have h1 : (i : ℝ) ≤ T / 8 :=
          (Nat.cast_le.mpr (Finset.mem_filter.mp hi).2).trans (Nat.floor_le (by linarith))
        linarith
      rw [geomExpansionRate_of_le hi_le]
      dsimp only [T]; ring
    have heq_sum : ∑ i ∈ S₁, 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) =
        ∑ i ∈ S₁, 1 / ((i : ℝ) * Real.log (1 + T / (i : ℝ))) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hcongr i hi]
    have h8T_le : Real.log (Real.log (8 * T)) ≤ 2 * Real.log (Real.log (Real.sqrt δ * R)) := by
      have h8T_sq : 8 * T ≤ (Real.sqrt δ * R) ^ (2 : ℕ) := by
        have : (Real.sqrt δ * R) ^ (2 : ℕ) = δ * R ^ (2 : ℕ) := by
          calc (Real.sqrt δ * R) ^ (2 : ℕ) = (Real.sqrt δ ^ (2 : ℕ)) * R ^ (2 : ℕ) := by ring
            _ = δ * R ^ (2 : ℕ) := by rw [Real.sq_sqrt hδ.le]
        dsimp only [T]; linarith
      have hlog1 : Real.log (8 * T) ≤ 2 * Real.log (Real.sqrt δ * R) := by
        calc Real.log (8 * T) ≤ Real.log ((Real.sqrt δ * R) ^ (2 : ℕ)) :=
              Real.log_le_log (by linarith) h8T_sq
          _ = 2 * Real.log (Real.sqrt δ * R) := by rw [Real.log_pow]; norm_num
      have hlog2 := Real.log_le_log (Real.log_pos (by linarith)) hlog1
      rw [Real.log_mul two_pos.ne' (by linarith)] at hlog2
      linarith [log_two_lt_three_quarters]
    rw [heq_sum]
    have hsm := small_log_log_sum_le (n := n) hT_gt
    linarith
  have hS₂ : ∑ i ∈ S₂, 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) ≤
      16 * Real.log (Real.log (Real.sqrt δ * R)) := by
    have hterm₂ : ∀ i ∈ S₂,
        1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) ≤ 16 / T := by
      intro i hi
      obtain ⟨hi_mem, hai, hia⟩ := Finset.mem_filter.mp hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
      have hi_le_T : (i : ℝ) ≤ T := (Nat.cast_le.mpr hia).trans (Nat.floor_le (by linarith))
      have hT8_lt_i : T / 8 < (i : ℝ) :=
        (Nat.lt_floor_add_one (T / 8)).trans_le (by exact_mod_cast hai)
      have hrate : geomExpansionRate δ R i = T / (i : ℝ) := by
        rw [geomExpansionRate_of_le hi_le_T]; dsimp only [T]; ring
      have h1_le_Ti : 1 ≤ T / (i : ℝ) := (one_le_div hi_pos).mpr hi_le_T
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 + geomExpansionRate δ R i) := by
        rw [hrate]
        exact half_lt_log_two.le.trans (Real.log_le_log two_pos (by linarith))
      calc 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i))
          ≤ 1 / ((T / 8) * (1 / 2)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul hT8_lt_i.le hlog_ge (by norm_num) hi_pos.le)
        _ = 16 / T := by ring
    have hS₂_card : (S₂.card : ℝ) ≤ T := by
      have hsub : S₂ ⊆ Finset.Icc 1 a := fun i hi ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,
          (Finset.mem_filter.mp hi).2.2⟩
      have hcard_le : S₂.card ≤ a := by
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1; exact le_trans h1 (by omega)
      exact (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le (by linarith))
    calc ∑ i ∈ S₂, _ ≤ ∑ _i ∈ S₂, (16 / T) := Finset.sum_le_sum hterm₂
      _ = (S₂.card : ℝ) * (16 / T) := by simp
      _ ≤ T * (16 / T) := mul_le_mul_of_nonneg_right hS₂_card (by positivity)
      _ = 16 := by field_simp
      _ ≤ 16 * Real.log (Real.log (Real.sqrt δ * R)) := by linarith
  have hS₃ : ∑ i ∈ S₃, 1 / ((i : ℝ) * Real.log (1 + geomExpansionRate δ R i)) ≤
      2097152 * (Real.sqrt ((n : ℝ) / δ) / R) :=
    geom_large_regime_sum_le hn2 hδ hR (Finset.filter_subset _ _) fun i hi ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi; exact show a < i by omega
  have hsqrt_ratio_nn : 0 ≤ Real.sqrt ((n : ℝ) / δ) / R := by positivity
  rw [harmonicExpansionSum_def, hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  linarith

end GeometricHarmonicSum

/-! ### 2. Stationary Geometric-MEG flooding upper bounds -/

section GeometricFloodingUpper

/-- **Stationary Geometric-MEG Flooding Upper Bound (Arbitrary Density `δ > 0`)**:
on `GridPoint K` with `K = ⌊√(|V| / δ) / ε⌋₊`, whenever `2 ≤ |V|`, `0 < δ`, `0 < ε`, `0 ≤ r`,
`12 * ε ≤ R ≤ √(|V| / δ)`, and `262144 * log |V| ≤ δ * R^2`, there exists an integer bound
`B ≤ 46200000 * (√(|V| / δ) / R + log (log (√δ * R)))` such that the stationary geometric-MEG
finishes flooding within `B` steps with probability at least `1 - ((|V| - 1 : ℕ) : ℝ) / |V| ^ 2`
(and hence at least `1 - 1 / |V|`). -/
theorem exists_geometricMarkovian_floodingTime_upper {V : Type*} [Fintype V]
    {δ ε r R : ℝ} (hn2 : 2 ≤ Fintype.card V) (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεR : 12 * ε ≤ R) (hRL : R ≤ Real.sqrt ((Fintype.card V : ℝ) / δ))
    (hR_log : 262144 * Real.log (Fintype.card V : ℝ) ≤ δ * R ^ (2 : ℕ)) :
    let K : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / ε)
    ∃ B : ℕ,
      (B : ℝ) ≤ 46200000 *
        (Real.sqrt ((Fintype.card V : ℝ) / δ) / R + Real.log (Real.log (Real.sqrt δ * R))) ∧
      1 - ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
        (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
          {ω : ℕ → (V → GridPoint K) |
            floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)} ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
          {ω : ℕ → (V → GridPoint K) |
            floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)} := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by linarith
  set K : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / δ) / ε)
  have hk_pos : ∀ i ∈ Finset.Icc 1 (n / 2), 0 < geomExpansionRate δ R i :=
    fun i hi ↦ geomExpansionRate_pos hδ hR_pos (Finset.mem_Icc.mp hi).1
  have hk_anti : ∀ i ∈ Finset.Icc 1 (n / 2),
      ∀ j ∈ Finset.Icc i (n / 2), geomExpansionRate δ R j ≤ geomExpansionRate δ R i :=
    fun i hi _ hj ↦ geomExpansionRate_anti hδ hR_pos
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  have hexp_prob := (walkersStationary_real_forall_isNodeExpander_ge (V := V)
    hn2 hδ hε hr hεR hRL hR_log).2
  have hmap_prob : 1 - 1 / (n : ℝ) ^ (2 : ℕ) ≤
      ((walkersStationary V K ε r).map (geometricSnapshot ε R)).real
        {G : SimpleGraph V |
          ∀ i ∈ Finset.Icc 1 (n / 2), G.IsNodeExpander (i : ℝ) (geomExpansionRate δ R i)} := by
    rw [map_measureReal_apply (measurable_geometricSnapshot ε R)
      (Set.toFinite _).measurableSet]
    exact hexp_prob
  have hq_lt1 : 1 / (n : ℝ) ^ (2 : ℕ) < 1 := by
    rw [div_lt_one (by positivity)]
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  obtain ⟨B, hB_le, hB_prob⟩ := exists_markovChainLaw_real_floodingTime_le_mul_harmonicExpansionSum
    hn2 (invariant_walkersKernel V K ε r) (measurable_geometricSnapshot ε R)
    hk_pos hk_anti hq_lt1 hmap_prob
  have hharm := harmonicExpansionSum_geomExpansionRate_le hn2 hδ hR_pos hR_log
  have hB_prob' : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)} := by
    simpa [div_eq_mul_inv] using hB_prob
  refine ⟨B, by linarith, hB_prob', ?_⟩
  have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hfrac : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤ 1 / (n : ℝ) := by
    calc ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ)
        ≤ (n : ℝ) / (n : ℝ) ^ (2 : ℕ) := div_le_div_of_nonneg_right hsub_le (by positivity)
      _ = 1 / (n : ℝ) := by field_simp
  linarith

/-- **Unit-Density Stationary Geometric-MEG Flooding Upper Bound (`δ = 1` on `[0, √|V|]^2`)**:
when `2 ≤ |V|`, `0 < ε`, `0 ≤ r`, `12 * ε ≤ R ≤ √|V|`, and `262144 * log |V| ≤ R^2`, on
`K = ⌊√|V| / ε⌋₊` there exists `B ≤ 46200000 * (√|V| / R + log (log R))` such that flooding
completes within `B` steps with probability at least `1 - ((|V| - 1 : ℕ) : ℝ) / |V| ^ 2` (and
hence at least `1 - 1 / |V|`). -/
theorem exists_unitGeometricMarkovian_floodingTime_upper {V : Type*} [Fintype V]
    {ε r R : ℝ} (hn2 : 2 ≤ Fintype.card V) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεR : 12 * ε ≤ R) (hRL : R ≤ Real.sqrt (Fintype.card V : ℝ))
    (hR_log : 262144 * Real.log (Fintype.card V : ℝ) ≤ R ^ (2 : ℕ)) :
    let K : ℕ := Nat.floor (Real.sqrt (Fintype.card V : ℝ) / ε)
    ∃ B : ℕ,
      (B : ℝ) ≤ 46200000 * (Real.sqrt (Fintype.card V : ℝ) / R + Real.log (Real.log R)) ∧
      1 - ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
        (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
          {ω : ℕ → (V → GridPoint K) |
            floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)} ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
          {ω : ℕ → (V → GridPoint K) |
            floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)} := by
  have h := exists_geometricMarkovian_floodingTime_upper (V := V) (δ := 1)
    hn2 zero_lt_one hε hr hεR (by simpa using hRL) (by simpa using hR_log)
  rw [div_one, Real.sqrt_one, one_mul] at h
  exact h

end GeometricFloodingUpper

/-! ### 3. Metric-speed lower bound and tight Geometric-MEG concentration -/

section GeometricFloodingLowerAndTight

/-- Almost-sure displacement bound along `walkersKernel`: for any probability initial law `ν`,
`0 ≤ r`, and horizon `T : ℕ`, every walker moves by Euclidean distance at most `r` at every step
`t < T` with probability `1`. -/
theorem markovChainLaw_walkersKernel_real_dist_le {V : Type*} [Fintype V] {K : ℕ}
    (ν : Measure (V → GridPoint K)) [IsProbabilityMeasure ν] (ε : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (T : ℕ) :
    (markovChainLaw ν (walkersKernel V K ε r)).real
      {ω : ℕ → (V → GridPoint K) |
        ∀ t < T, ∀ w : V,
          Dist.dist (gridEmbed ε (ω t w)) (gridEmbed ε (ω (t + 1) w)) ≤ r} = 1 := by
  let Good : Set (ℕ → (V → GridPoint K)) :=
    {ω | ∀ t < T, ∀ w : V, Dist.dist (gridEmbed ε (ω t w)) (gridEmbed ε (ω (t + 1) w)) ≤ r}
  let BadPair : Set ((V → GridPoint K) × (V → GridPoint K)) :=
    {p | ¬ ∀ w : V, Dist.dist (gridEmbed ε (p.1 w)) (gridEmbed ε (p.2 w)) ≤ r}
  have hsingle_null : ∀ t : ℕ,
      markovChainLaw ν (walkersKernel V K ε r)
        ((fun ω : ℕ → (V → GridPoint K) ↦ (ω t, ω (t + 1))) ⁻¹' BadPair) = 0 := by
    intro t
    have hmeas_pair : Measurable (fun ω : ℕ → (V → GridPoint K) ↦ (ω t, ω (t + 1))) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    rw [← Measure.map_apply hmeas_pair MeasurableSet.of_discrete,
      markovChainLaw_map_pair_succ, Measure.compProd_apply MeasurableSet.of_discrete]
    refine lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left MeasurableSet.of_discrete)
      |>.mpr (Filter.Eventually.of_forall fun P ↦ ?_)
    have hrow : ∀ Q : V → GridPoint K, Q ∈ Prod.mk P ⁻¹' BadPair →
        walkersKernel V K ε r P {Q} = 0 := by
      intro Q hQ
      by_contra hne
      exact hQ (dist_le_of_walkersKernel_ne_zero hr hne)
    dsimp only [Pi.zero_apply]
    let sB : Finset (V → GridPoint K) := (Set.toFinite (Prod.mk P ⁻¹' BadPair)).toFinset
    have hsB : Prod.mk P ⁻¹' BadPair = (sB : Set (V → GridPoint K)) :=
      (Set.Finite.coe_toFinset _).symm
    rw [hsB, ← MeasureTheory.sum_measure_singleton]
    exact Finset.sum_eq_zero fun Q hQ ↦ hrow Q ((Set.Finite.mem_toFinset _).mp hQ)
  have hcompl_sub : Goodᶜ ⊆
      ⋃ t ∈ Finset.range T,
        ((fun ω : ℕ → (V → GridPoint K) ↦ (ω t, ω (t + 1))) ⁻¹' BadPair) := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨t, htT, hw⟩ := hω
    exact Set.mem_biUnion (Finset.mem_range.mpr htT) (by simpa [BadPair] using hw)
  have hcompl_zero : markovChainLaw ν (walkersKernel V K ε r) Goodᶜ = 0 := by
    refine le_antisymm ((measure_mono hcompl_sub).trans ?_) zero_le
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp [hsingle_null]
  have hGood_meas : MeasurableSet Good := by
    have heq : Good = ⋂ t ∈ Finset.range T,
        ((fun ω : ℕ → (V → GridPoint K) ↦ (ω t, ω (t + 1))) ⁻¹' BadPairᶜ) := by
      ext ω
      simp [Good, BadPair]
    rw [heq]
    exact MeasurableSet.biInter (Finset.range _).countable_toSet fun t _ ↦
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))) MeasurableSet.of_discrete
  have hreal_compl := measureReal_compl (μ := markovChainLaw ν (walkersKernel V K ε r)) hGood_meas
  rw [probReal_univ, Measure.real, hcompl_zero, ENNReal.toReal_zero] at hreal_compl
  linarith

private lemma stationary_quarter_prob_ge {K : ℕ} (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 / 64 : ℝ) ≤
      (gridMoveStationary K ε r).real
        ((Finset.univ.filter fun x : GridPoint K ↦ 4 * x.1.1 ≤ K) : Set (GridPoint K)) ∧
    (1 / 64 : ℝ) ≤
      (gridMoveStationary K ε r).real
        ((Finset.univ.filter fun x : GridPoint K ↦ 3 * K ≤ 4 * x.1.1) : Set (GridPoint K)) := by
  let S_L : Finset (GridPoint K) := Finset.univ.filter fun x ↦ 4 * x.1.1 ≤ K
  let S_R : Finset (GridPoint K) := Finset.univ.filter fun x ↦ 3 * K ≤ 4 * x.1.1
  have hcard_L : (K + 1) ^ 2 ≤ 4 * S_L.card := by
    have hprod : S_L = (Finset.univ.filter fun i : Fin (K + 1) ↦ 4 * i.1 ≤ K) ×ˢ Finset.univ := by
      ext ⟨a, b⟩; simp [S_L]
    have h1d : K + 1 ≤ 4 * (Finset.univ.filter fun i : Fin (K + 1) ↦ 4 * i.1 ≤ K).card := by
      have himg : (Finset.Icc 0 (K / 4)).attach.image
          (fun j ↦ (⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩ : Fin (K + 1))) ⊆
          Finset.univ.filter fun i : Fin (K + 1) ↦ 4 * i.1 ≤ K := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have hj_le := (Finset.mem_Icc.mp j.2).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hcard_img : ((Finset.Icc 0 (K / 4)).attach.image
          (fun j ↦ (⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩ : Fin (K + 1)))).card =
          K / 4 + 1 := by
        rw [Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (Fin.mk.inj h),
          Finset.card_attach, Nat.card_Icc]
        omega
      have hge := hcard_img ▸ Finset.card_le_card himg
      omega
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc (K + 1) ^ 2 = (K + 1) * (K + 1) := sq (K + 1)
      _ ≤ (4 * (Finset.univ.filter fun i : Fin (K + 1) ↦ 4 * i.1 ≤ K).card) * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) h1d
      _ = 4 * ((Finset.univ.filter fun i : Fin (K + 1) ↦ 4 * i.1 ≤ K).card * (K + 1)) := by ring
  have hcard_R : (K + 1) ^ 2 ≤ 4 * S_R.card := by
    have hprod : S_R =
        (Finset.univ.filter fun i : Fin (K + 1) ↦ 3 * K ≤ 4 * i.1) ×ˢ Finset.univ := by
      ext ⟨a, b⟩; simp [S_R]
    have h1d : K + 1 ≤ 4 * (Finset.univ.filter fun i : Fin (K + 1) ↦ 3 * K ≤ 4 * i.1).card := by
      have himg : (Finset.Icc 0 (K / 4)).attach.image
          (fun j ↦ (⟨K - j.1, by omega⟩ : Fin (K + 1))) ⊆
          Finset.univ.filter fun i : Fin (K + 1) ↦ 3 * K ≤ 4 * i.1 := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have hj_le := (Finset.mem_Icc.mp j.2).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hcard_img : ((Finset.Icc 0 (K / 4)).attach.image
          (fun j ↦ (⟨K - j.1, by omega⟩ : Fin (K + 1)))).card = K / 4 + 1 := by
        rw [Finset.card_image_of_injective _ fun a b h ↦ by
            have ha := (Finset.mem_Icc.mp a.2).2
            have hb := (Finset.mem_Icc.mp b.2).2
            have hsub := Fin.mk.inj h
            exact Subtype.ext (by omega),
          Finset.card_attach, Nat.card_Icc]
        omega
      have hge := hcard_img ▸ Finset.card_le_card himg
      omega
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc (K + 1) ^ 2 = (K + 1) * (K + 1) := sq (K + 1)
      _ ≤ (4 * (Finset.univ.filter fun i : Fin (K + 1) ↦ 3 * K ≤ 4 * i.1).card) * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) h1d
      _ = 4 * ((Finset.univ.filter fun i : Fin (K + 1) ↦ 3 * K ≤ 4 * i.1).card * (K + 1)) := by
          ring
  have hbound : ∀ S : Finset (GridPoint K), (K + 1) ^ 2 ≤ 4 * S.card →
      (1 / 64 : ℝ) ≤ (gridMoveStationary K ε r).real (S : Set (GridPoint K)) := by
    intro S hS
    rw [← sum_measureReal_singleton]
    have hK_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by positivity
    have hSR : ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hS
    calc (1 / 64 : ℝ)
        ≤ (S.card : ℝ) * (1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64)]
          have hrew : (S.card : ℝ) * (1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ))) * 64 =
              (4 * (S.card : ℝ)) / (((K + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by ring
          rw [hrew, one_le_div hK_pos]
          exact hSR
      _ = ∑ _x ∈ S, (1 / (16 * ((K + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (gridMoveStationary K ε r).real {x} :=
          Finset.sum_le_sum fun x _ ↦ (gridMoveStationary_real_singleton_bounds ε hr x).1
  exact ⟨hbound S_L hcard_L, hbound S_R hcard_R⟩

private lemma two_mul_exp_neg_div_sixty_four_le {n : ℕ} (hn : 1024 ≤ n) :
    2 * Real.exp (-(n : ℝ) / 64) ≤ 1 / (n : ℝ) ^ (2 : ℕ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (n : ℝ) / 1024
  have hu1 : 1 ≤ u := (one_le_div (by norm_num)).mpr (by exact_mod_cast hn)
  have hn_eq : (n : ℝ) = (2 : ℝ) ^ (10 : ℕ) * u := by dsimp only [u]; ring
  have hlog_n : Real.log (n : ℝ) = 10 * Real.log 2 + Real.log u := by
    rw [hn_eq, Real.log_mul (by positivity) (by linarith), Real.log_pow]; norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 := log_two_lt_three_quarters
  have hexp_le : Real.log 2 - (n : ℝ) / 64 ≤ -(Real.log (n : ℝ) * 2) := by
    have hn64 : (n : ℝ) / 64 = 16 * u := by dsimp only [u]; ring
    rw [hlog_n, hn64]
    linarith
  calc 2 * Real.exp (-(n : ℝ) / 64)
      = Real.exp (Real.log 2) * Real.exp (-(n : ℝ) / 64) := by rw [Real.exp_log two_pos]
    _ = Real.exp (Real.log 2 - (n : ℝ) / 64) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(Real.log (n : ℝ) * 2)) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / (n : ℝ) ^ (2 : ℕ) := by
        rw [Real.exp_neg, ← Real.rpow_def_of_pos hn_pos]; norm_num [one_div]

private lemma empty_hit_prob_le {V : Type*} [Fintype V] {K : ℕ} (ε : ℝ) {r : ℝ}
    (S : Finset (GridPoint K))
    (hS : (1 / 64 : ℝ) ≤ (gridMoveStationary K ε r).real (S : Set (GridPoint K))) :
    (walkersStationary V K ε r).real {P : V → GridPoint K | ∀ v : V, P v ∉ S} ≤
      Real.exp (-(Fintype.card V : ℝ) / 64) := by
  let indS : GridPoint K → ℝ := fun x ↦ if x ∈ S then 1 else 0
  let X : V → (V → GridPoint K) → ℝ := fun v P ↦ indS (P v)
  have hind : iIndepFun X (walkersStationary V K ε r) := by
    rw [walkersStationary_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_meas : ∀ v ∈ (Finset.univ : Finset V),
      AEMeasurable (X v) (walkersStationary V K ε r) := by
    intro v _
    have hm1 : Measurable indS := Measurable.of_discrete
    have hm2 : Measurable (fun P : V → GridPoint K ↦ P v) := measurable_pi_apply v
    exact (hm1.comp hm2).aemeasurable
  have hX01 : ∀ v ∈ (Finset.univ : Finset V),
      ∀ᵐ P ∂(walkersStationary V K ε r), X v P ∈ Set.Icc (0 : ℝ) 1 :=
    fun v _ ↦ Filter.Eventually.of_forall fun P ↦ by
      dsimp only [X, indS]; split_ifs <;> constructor <;> norm_num
  have hint : ∀ v : V, ∫ P, X v P ∂(walkersStationary V K ε r) =
      (gridMoveStationary K ε r).real (S : Set (GridPoint K)) := fun v ↦ by
    have hmp : MeasurePreserving (Function.eval v) (walkersStationary V K ε r)
        (gridMoveStationary K ε r) := by
      rw [walkersStationary_def]
      exact MeasureTheory.measurePreserving_eval _ v
    have hind_eq : X v = ((Function.eval v) ⁻¹'
        (S : Set (GridPoint K))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext P; simp [X, indS, Set.indicator]
    rw [hind_eq, integral_indicator_const _
      ((measurable_pi_apply v) MeasurableSet.of_discrete), smul_eq_mul, mul_one,
      ← map_measureReal_apply (measurable_pi_apply v) MeasurableSet.of_discrete, hmp.map_eq]
  have hsub : {P : V → GridPoint K | ∀ v : V, P v ∉ S} ⊆
      {P : V → GridPoint K | ∑ v ∈ (Finset.univ : Finset V), X v P ≤ 0} := by
    intro P hP
    change ∑ v ∈ Finset.univ, X v P ≤ 0
    have hzero : ∀ v ∈ (Finset.univ : Finset V), X v P = 0 := fun v _ ↦ by
      simp [X, indS, hP v]
    rw [Finset.sum_eq_zero hzero]
  have hch := hind.measureReal_sum_le_zero_le_exp_neg hX_meas hX01
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch.trans ?_)
  refine Real.exp_le_exp.mpr ?_
  have hsum_int : ∑ v ∈ (Finset.univ : Finset V), ∫ P, X v P ∂(walkersStationary V K ε r) =
      (Fintype.card V : ℝ) * (gridMoveStationary K ε r).real (S : Set (GridPoint K)) := by
    simp only [hint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_int]
  have hprod := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (Fintype.card V))
  linarith

/-- Initial spatial spread under `walkersStationary`: whenever `1024 ≤ |V|`, `0 < ε`,
`0 ≤ r`, and `4 * ε ≤ √(|V| / δ)`, on `K = ⌊√(|V| / δ) / ε⌋₊` there exist two vertices at Euclidean
distance strictly greater than `√(|V| / δ) / 4` with probability at least `1 - 1 / |V| ^ 2`. -/
theorem walkersStationary_real_exists_dist_gt {V : Type*} [Fintype V]
    {δ ε r : ℝ} (hn : 1024 ≤ Fintype.card V) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεL : 4 * ε ≤ Real.sqrt ((Fintype.card V : ℝ) / δ)) :
    let K : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / ε)
    1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (walkersStationary V K ε r).real
        {P : V → GridPoint K |
          ∃ s u : V,
            Real.sqrt ((Fintype.card V : ℝ) / δ) / 4 <
              Dist.dist (gridEmbed ε (P s)) (gridEmbed ε (P u))} := by
  set n : ℕ := Fintype.card V
  set L₀ : ℝ := Real.sqrt ((n : ℝ) / δ)
  set K : ℕ := Nat.floor (L₀ / ε)
  have hKε_gt : 3 * L₀ / 4 < (K : ℝ) * ε := by
    have hlt : L₀ / ε < (K : ℝ) + 1 := Nat.lt_floor_add_one (L₀ / ε)
    have hmul := (div_lt_iff₀ hε).mp hlt
    linarith
  let S_L : Finset (GridPoint K) := Finset.univ.filter fun x ↦ 4 * x.1.1 ≤ K
  let S_R : Finset (GridPoint K) := Finset.univ.filter fun x ↦ 3 * K ≤ 4 * x.1.1
  obtain ⟨hpL, hpR⟩ := stationary_quarter_prob_ge (K := K) ε hr
  let Spread : Set (V → GridPoint K) :=
    {P | ∃ s u : V, L₀ / 4 < Dist.dist (gridEmbed ε (P s)) (gridEmbed ε (P u))}
  have hSpread_meas : MeasurableSet Spread := MeasurableSet.of_discrete
  have hcompl_sub : Spreadᶜ ⊆
      {P : V → GridPoint K | ∀ v : V, P v ∉ S_L} ∪
        {P : V → GridPoint K | ∀ v : V, P v ∉ S_R} := by
    intro P hP
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, not_not] at hnot
    obtain ⟨⟨s, hs⟩, ⟨u, hu⟩⟩ := hnot
    have hsK : 4 * (P s).1.1 ≤ K := (Finset.mem_filter.mp hs).2
    have huK : 3 * K ≤ 4 * (P u).1.1 := (Finset.mem_filter.mp hu).2
    have hdiff_nat : K ≤ 2 * ((P u).1.1 - (P s).1.1) := by omega
    have hsu : (P s).1.1 ≤ (P u).1.1 := by omega
    have hx_diff : (K : ℝ) * ε / 2 ≤ ((P u).1.1 : ℝ) * ε - ((P s).1.1 : ℝ) * ε := by
      have hR : (K : ℝ) ≤ 2 * (((P u).1.1 - (P s).1.1 : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
      rw [Nat.cast_sub hsu] at hR
      have := mul_le_mul_of_nonneg_right hR hε.le
      linarith
    have hdist_ge : ((P u).1.1 : ℝ) * ε - ((P s).1.1 : ℝ) * ε ≤
        Dist.dist (gridEmbed ε (P s)) (gridEmbed ε (P u)) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) _root_.dist_nonneg ?_
      rw [sq_dist_gridEmbed]
      have hsq_eq : (((P u).1.1 : ℝ) * ε - ((P s).1.1 : ℝ) * ε) ^ (2 : ℕ) =
          (((P s).1.1 : ℝ) * ε - ((P u).1.1 : ℝ) * ε) ^ (2 : ℕ) := by ring
      linarith [sq_nonneg (((P s).2.1 : ℝ) * ε - ((P u).2.1 : ℝ) * ε)]
    have hL₀_pos : 0 < L₀ := by linarith
    exact hP ⟨s, u, by linarith⟩
  have hcompl_le : (walkersStationary V K ε r).real Spreadᶜ ≤ 1 / (n : ℝ) ^ (2 : ℕ) := by
    calc (walkersStationary V K ε r).real Spreadᶜ
        ≤ (walkersStationary V K ε r).real
            ({P | ∀ v : V, P v ∉ S_L} ∪ {P | ∀ v : V, P v ∉ S_R}) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (walkersStationary V K ε r).real {P | ∀ v : V, P v ∉ S_L} +
            (walkersStationary V K ε r).real {P | ∀ v : V, P v ∉ S_R} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(n : ℝ) / 64) + Real.exp (-(n : ℝ) / 64) :=
          add_le_add (empty_hit_prob_le ε S_L hpL) (empty_hit_prob_le ε S_R hpR)
      _ = 2 * Real.exp (-(n : ℝ) / 64) := by ring
      _ ≤ 1 / (n : ℝ) ^ (2 : ℕ) := two_mul_exp_neg_div_sixty_four_le hn
  have hprob_compl := measureReal_compl (μ := walkersStationary V K ε r) hSpread_meas
  rw [probReal_univ] at hprob_compl
  linarith

/-- **Stationary Geometric-MEG Flooding Lower Bound (Arbitrary Density `δ > 0`)**:
whenever `1024 ≤ |V|`, `0 < ε`, `0 ≤ r`, `0 ≤ R`, `0 < R + 2 * r`, and
`4 * ε ≤ √(|V| / δ)`, on `K = ⌊√(|V| / δ) / ε⌋₊` the stationary geometric-MEG has
`floodingTime > ⌊√(|V| / δ) / (4 * (R + 2 * r))⌋₊` with probability at least `1 - 1 / |V| ^ 2`
(and hence at least `1 - 1 / |V|`). -/
theorem geometricMarkovian_floodingTime_lower {V : Type*} [Fintype V]
    {δ ε r R : ℝ} (hn : 1024 ≤ Fintype.card V) (hε : 0 < ε) (hr : 0 ≤ r)
    (hR : 0 ≤ R) (hRr : 0 < R + 2 * r)
    (hεL : 4 * ε ≤ Real.sqrt ((Fintype.card V : ℝ) / δ)) :
    let K : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / ε)
    let T₀ : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / (4 * (R + 2 * r)))
    1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} ∧
    1 - 1 / (Fintype.card V : ℝ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} := by
  set n : ℕ := Fintype.card V
  set L₀ : ℝ := Real.sqrt ((n : ℝ) / δ)
  set K : ℕ := Nat.floor (L₀ / ε)
  set T₀ : ℕ := Nat.floor (L₀ / (4 * (R + 2 * r)))
  let InitSpread : Set (ℕ → (V → GridPoint K)) :=
    (fun ω ↦ ω 0) ⁻¹'
      {P : V → GridPoint K |
        ∃ s u : V, L₀ / 4 < Dist.dist (gridEmbed ε (P s)) (gridEmbed ε (P u))}
  let MoveOk : Set (ℕ → (V → GridPoint K)) :=
    {ω | ∀ t < T₀, ∀ w : V, Dist.dist (gridEmbed ε (ω t w)) (gridEmbed ε (ω (t + 1) w)) ≤ r}
  have hInit_meas : MeasurableSet InitSpread :=
    (measurable_pi_apply 0) MeasurableSet.of_discrete
  have hMove_meas : MeasurableSet MoveOk := by
    let BadPair : Set ((V → GridPoint K) × (V → GridPoint K)) :=
      {p | ¬ ∀ w : V, Dist.dist (gridEmbed ε (p.1 w)) (gridEmbed ε (p.2 w)) ≤ r}
    have heq : MoveOk = ⋂ t ∈ Finset.range T₀,
        ((fun ω : ℕ → (V → GridPoint K) ↦ (ω t, ω (t + 1))) ⁻¹' BadPairᶜ) := by
      ext ω; simp [MoveOk, BadPair]
    rw [heq]
    exact MeasurableSet.biInter (Finset.range _).countable_toSet fun t _ ↦
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))) MeasurableSet.of_discrete
  have hInit_prob : 1 - 1 / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real InitSpread := by
    have h0 : (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        InitSpread =
        (walkersStationary V K ε r).real
          {P : V → GridPoint K |
            ∃ s u : V, L₀ / 4 < Dist.dist (gridEmbed ε (P s)) (gridEmbed ε (P u))} := by
      rw [Measure.real, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
        markovChainLaw_map_eval_zero, ← Measure.real]
    rw [h0]
    exact walkersStationary_real_exists_dist_gt hn hε hr hεL
  have hMove_prob : 1 - (0 : ℝ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real MoveOk := by
    rw [sub_zero, markovChainLaw_walkersKernel_real_dist_le _ ε hr T₀]
  have hinter := measureReal_inter_ge_one_sub_add hInit_meas hMove_meas hInit_prob hMove_prob
  rw [sub_zero] at hinter
  have hsub_target : InitSpread ∩ MoveOk ⊆
      {ω : ℕ → (V → GridPoint K) |
        (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} := by
    rintro ω ⟨⟨s, u, hdist0⟩, hmove⟩
    have hfl_le : (R + 2 * r) * (T₀ : ℝ) ≤ L₀ / 4 := by
      have h1 : (T₀ : ℝ) ≤ L₀ / (4 * (R + 2 * r)) := Nat.floor_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hRr.le
      have hrew : (R + 2 * r) * (L₀ / (4 * (R + 2 * r))) = L₀ / 4 := by
        field_simp [hRr.ne']
      linarith
    exact lt_floodingTime_of_dist_gt (pos := fun t w ↦ gridEmbed ε (ω t w)) hR
      hmove (fun t _ v w hadj ↦ ((geometricSnapshot_adj _ _ _ _ _).mp hadj).2)
      (lt_of_le_of_lt hfl_le hdist0)
  have hprob_sq : 1 - 1 / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} :=
    hinter.trans (measureReal_mono hsub_target (measure_ne_top _ _))
  refine ⟨hprob_sq, ?_⟩
  have hpow : 1 / (n : ℝ) ^ (2 : ℕ) ≤ 1 / (n : ℝ) := by
    refine div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (by omega)) ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  exact (sub_le_sub_left hpow 1).trans hprob_sq

/-- **Unit-Density Stationary Geometric-MEG Flooding Lower Bound (`δ = 1` on `[0, √|V|]^2`)**:
whenever `1024 ≤ |V|`, `0 < ε`, `0 ≤ r`, `0 ≤ R`, `0 < R + 2 * r`, and `4 * ε ≤ √|V|`, on
`K = ⌊√|V| / ε⌋₊` the stationary geometric-MEG satisfies
`floodingTime > ⌊√|V| / (4 * (R + 2 * r))⌋₊` with probability at least `1 - 1 / |V| ^ 2` (and
hence at least `1 - 1 / |V|`). -/
theorem unitGeometricMarkovian_floodingTime_lower {V : Type*} [Fintype V]
    {ε r R : ℝ} (hn : 1024 ≤ Fintype.card V) (hε : 0 < ε) (hr : 0 ≤ r)
    (hR : 0 ≤ R) (hRr : 0 < R + 2 * r)
    (hεL : 4 * ε ≤ Real.sqrt (Fintype.card V : ℝ)) :
    let K : ℕ := Nat.floor (Real.sqrt (Fintype.card V : ℝ) / ε)
    let T₀ : ℕ := Nat.floor (Real.sqrt (Fintype.card V : ℝ) / (4 * (R + 2 * r)))
    1 - 1 / (Fintype.card V : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} ∧
    1 - 1 / (Fintype.card V : ℝ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} := by
  have h := geometricMarkovian_floodingTime_lower (V := V) (δ := 1)
    hn hε hr hR hRr (by simpa using hεL)
  rw [div_one] at h
  exact h

/-- **Tight Two-Sided Stationary Geometric-MEG Flooding Concentration (`Θ(√(|V| / δ) / R)`)**:
when `2 ≤ |V|`, `0 < δ`, `0 < ε`, `0 ≤ r`, `12 * ε ≤ R ≤ √(|V| / δ)`,
`262144 * log |V| ≤ δ * R^2`, `r ≤ C_r * R`, and
`R * log (log (√δ * R)) ≤ C_R * √(|V| / δ)`, there exists
`B ≤ 46200000 * (1 + C_R) * (√(|V| / δ) / R)` such that simultaneously
`⌊√(|V| / δ) / (4 * (1 + 2 * C_r) * R)⌋₊ < floodingTime ≤ B` with probability at least
`1 - 1 / |V|`. -/
theorem exists_geometricMarkovian_floodingTime_tight {V : Type*} [Fintype V]
    {δ ε r R C_r C_R : ℝ} (hn2 : 2 ≤ Fintype.card V) (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεR : 12 * ε ≤ R) (hRL : R ≤ Real.sqrt ((Fintype.card V : ℝ) / δ))
    (hR_log : 262144 * Real.log (Fintype.card V : ℝ) ≤ δ * R ^ (2 : ℕ))
    (hr_le : r ≤ C_r * R)
    (hR_hi : R * Real.log (Real.log (Real.sqrt δ * R)) ≤
      C_R * Real.sqrt ((Fintype.card V : ℝ) / δ)) :
    let K : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / ε)
    let T_lo : ℕ := Nat.floor (Real.sqrt ((Fintype.card V : ℝ) / δ) / (4 * (1 + 2 * C_r) * R))
    ∃ B : ℕ,
      (B : ℝ) ≤ 46200000 * (1 + C_R) * (Real.sqrt ((Fintype.card V : ℝ) / δ) / R) ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
          ({ω : ℕ → (V → GridPoint K) |
              (T_lo : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} ∩
            {ω : ℕ → (V → GridPoint K) |
              floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)}) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by linarith
  have hn_1024 : 1024 ≤ n := by
    have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
      half_lt_log_two.trans_le (Real.log_le_log two_pos (by exact_mod_cast hn2))
    have hdR_le_n : δ * R ^ (2 : ℕ) ≤ (n : ℝ) := by
      have hsq : R ^ (2 : ℕ) ≤ (n : ℝ) / δ := by
        calc R ^ (2 : ℕ) ≤ Real.sqrt ((n : ℝ) / δ) ^ (2 : ℕ) :=
              pow_le_pow_left₀ hR_pos.le hRL 2
          _ = (n : ℝ) / δ := Real.sq_sqrt (div_nonneg hn_pos.le hδ.le)
      exact (le_div_iff₀' hδ).mp hsq
    have hnR : (131072 : ℝ) < (n : ℝ) := by linarith
    have : 1024 < n := by exact_mod_cast (show (1024 : ℝ) < (n : ℝ) by linarith)
    omega
  set K : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / δ) / ε)
  obtain ⟨B, hB_le, hB_prob_sq, _⟩ := exists_geometricMarkovian_floodingTime_upper (V := V)
    hn2 hδ hε hr hεR hRL hR_log
  have hll_le : Real.log (Real.log (Real.sqrt δ * R)) ≤
      C_R * (Real.sqrt ((n : ℝ) / δ) / R) := by
    rw [mul_div_assoc', le_div_iff₀ hR_pos, mul_comm]
    exact hR_hi
  have hB_bound : (B : ℝ) ≤ 46200000 * (1 + C_R) * (Real.sqrt ((n : ℝ) / δ) / R) := by
    linarith
  have hlo_prob_sq := (geometricMarkovian_floodingTime_lower (V := V)
    hn_1024 hε hr hR_pos.le (by linarith) (by linarith)).1
  set T₀ : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / δ) / (4 * (R + 2 * r)))
  set T_lo : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / δ) / (4 * (1 + 2 * C_r) * R))
  have hT_le : T_lo ≤ T₀ := by
    apply Nat.floor_mono
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith
  have hsub_lo :
      {ω : ℕ → (V → GridPoint K) |
        (T₀ : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} ⊆
      {ω : ℕ → (V → GridPoint K) |
        (T_lo : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} :=
    fun _ hω ↦ show (T_lo : ℕ∞) < _ from lt_of_le_of_lt (Nat.cast_le.mpr hT_le) hω
  have hTlo_prob_sq : 1 - 1 / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        {ω : ℕ → (V → GridPoint K) |
          (T_lo : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} :=
    hlo_prob_sq.trans (measureReal_mono hsub_lo (measure_ne_top _ _))
  have hinter : 1 - 1 / (n : ℝ) ^ (2 : ℕ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤
      (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
        ({ω : ℕ → (V → GridPoint K) |
            (T_lo : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} ∩
          {ω : ℕ → (V → GridPoint K) |
            floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)}) :=
    measureReal_inter_ge_one_sub_add
      (measurableSet_lt_floodingTime_comp (measurable_geometricSnapshot ε R) (T_lo : ℕ∞))
      (measurableSet_floodingTime_comp_le (measurable_geometricSnapshot ε R) (B : ℕ∞))
      hTlo_prob_sq hB_prob_sq
  have hsum_err : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 : ℕ) + 1 / (n : ℝ) ^ (2 : ℕ) =
      1 / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  exact ⟨B, hB_bound, by linarith⟩

/-- **Unit-Density Tight Stationary Geometric-MEG Flooding Concentration (`Θ(√|V| / R)`)**:
when `2 ≤ |V|`, `0 < ε`, `0 ≤ r`, `12 * ε ≤ R ≤ √|V|`, `262144 * log |V| ≤ R^2`,
`r ≤ C_r * R`, and `R * log (log R) ≤ C_R * √|V|`, on
`K = ⌊√|V| / ε⌋₊` there exists `B ≤ 46200000 * (1 + C_R) * (√|V| / R)` such that simultaneously
`⌊√|V| / (4 * (1 + 2 * C_r) * R)⌋₊ < floodingTime ≤ B` with probability at least `1 - 1 / |V|`.
-/
theorem exists_unitGeometricMarkovian_floodingTime_tight {V : Type*} [Fintype V]
    {ε r R C_r C_R : ℝ} (hn2 : 2 ≤ Fintype.card V) (hε : 0 < ε) (hr : 0 ≤ r)
    (hεR : 12 * ε ≤ R) (hRL : R ≤ Real.sqrt (Fintype.card V : ℝ))
    (hR_log : 262144 * Real.log (Fintype.card V : ℝ) ≤ R ^ (2 : ℕ))
    (hr_le : r ≤ C_r * R)
    (hR_hi : R * Real.log (Real.log R) ≤ C_R * Real.sqrt (Fintype.card V : ℝ)) :
    let K : ℕ := Nat.floor (Real.sqrt (Fintype.card V : ℝ) / ε)
    let T_lo : ℕ := Nat.floor (Real.sqrt (Fintype.card V : ℝ) / (4 * (1 + 2 * C_r) * R))
    ∃ B : ℕ,
      (B : ℝ) ≤ 46200000 * (1 + C_R) * (Real.sqrt (Fintype.card V : ℝ) / R) ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (markovChainLaw (walkersStationary V K ε r) (walkersKernel V K ε r)).real
          ({ω : ℕ → (V → GridPoint K) |
              (T_lo : ℕ∞) < floodingTime (fun t ↦ geometricSnapshot ε R (ω t))} ∩
            {ω : ℕ → (V → GridPoint K) |
              floodingTime (fun t ↦ geometricSnapshot ε R (ω t)) ≤ (B : ℕ∞)}) := by
  have h := exists_geometricMarkovian_floodingTime_tight (V := V) (δ := 1)
    hn2 zero_lt_one hε hr hεR (by simpa using hRL) (by simpa using hR_log)
    hr_le (by simpa using hR_hi)
  rw [div_one] at h
  exact h

/-- Concrete `[Nontrivial]` witness: on any nontrivial finite vertex type `V`, at `K = 0` and
`R = 1`, every geometric snapshot on `GridPoint 0` is the complete graph `⊤`, so stationary
geometric-MEG flooding completes in exact time `1` with probability `1`. -/
theorem geometricMarkovian_flooding_nontrivial_witness {V : Type*} [Fintype V] [Nontrivial V] :
    1 ≤ (markovChainLaw (walkersStationary V 0 1 0) (walkersKernel V 0 1 0)).real
      {ω : ℕ → (V → GridPoint 0) |
        floodingTime (fun t ↦ geometricSnapshot 1 1 (ω t)) = 1} := by
  have hsnap_top : ∀ P : V → GridPoint 0, geometricSnapshot 1 1 P = ⊤ := by
    intro P
    ext u v
    rw [geometricSnapshot_adj, top_adj]
    have hsub : P u = P v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    simp [hsub]
  have hset_univ :
      {ω : ℕ → (V → GridPoint 0) |
        floodingTime (fun t ↦ geometricSnapshot 1 1 (ω t)) = 1} = Set.univ := by
    ext ω
    simp [hsnap_top, floodingTime_top_of_nontrivial]
  rw [hset_univ, probReal_univ]

end GeometricFloodingLowerAndTight

end SimpleGraph
