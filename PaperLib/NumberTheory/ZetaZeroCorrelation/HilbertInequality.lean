/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Montgomery–Vaughan Weighted Hilbert Inequality and Conditional Prime-Power Sums

This module establishes Montgomery and Vaughan's weighted Hilbert inequality for logarithmic
frequencies `λ_m = log m` with spacing weights `n ‖u_n‖^2`, deduces the uniform mean-value theorem
for convergent Dirichlet series `∑' n, a_n n^{-i t}` over `[0, T]`, and proves under the Riemann
Hypothesis (`RiemannHypothesis`) the quantitative error bounds for Chebyshev's prime-power counting
functions `ψ(u)`, `θ(u)`, and the second-power von Mangoldt sum `∑_{1 ≤ n ≤ ⌊u⌋₊} Λ(n)^2`.

## Main declarations

* `RiemannZeta.PairCorrelation.exists_hilbert_log_inequality`: weighted Hilbert inequality
  `‖∑_{m ≠ n} u_m conj(u_n) / log(m / n)‖ ≤ C₀ ∑_{n=1}^N n ‖u_n‖^2`.
* `RiemannZeta.PairCorrelation.exists_dirichlet_series_mean_value_sub_le`: mean-value bound
  `|(∫_{0}^{T} ‖∑' n, a_n n^{-i t}‖^2 dt) - T ∑' n, ‖a_n‖^2| ≤ 2 C₀ ∑' n, n ‖a_n‖^2`.
* `RiemannZeta.PairCorrelation.chebyshev_psi_eq_sum_Icc`: `ψ(u) = ∑ n ∈ Icc 1 ⌊u⌋₊, Λ n`.
* `RiemannZeta.PairCorrelation.exists_chebyshev_psi_sub_le_of_riemannHypothesis`: conditional
  `|ψ(u) - u| ≤ C u^{1/2} (log (2 u))^2` (`u ≥ 1`) under `RiemannHypothesis`.
* `RiemannZeta.PairCorrelation.exists_chebyshev_theta_sub_le_of_riemannHypothesis`: conditional
  `|θ(u) - u| ≤ C u^{1/2} (log (2 u))^2` (`u ≥ 1`) under `RiemannHypothesis`.
* `RiemannZeta.PairCorrelation.exists_sum_vonMangoldt_sq_sub_le_of_riemannHypothesis`: conditional
  `|(∑_{1 ≤ n ≤ ⌊u⌋₊} Λ(n)^2) - (u log u - u)| ≤ C u^{1/2} (log (2 u))^3` (`u ≥ 1`) under RH.
-/

public section

open Filter Topology MeasureTheory Matrix
open scoped ComplexConjugate ArithmeticFunction

namespace RiemannZeta.PairCorrelation

/-! ## Elementary Row-Sum Estimates for Logarithmic Spacing -/

private lemma Icc_add_one_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_inv_sq_Icc_le (N : ℕ) : ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ M : ℕ, 1 ≤ M → ∑ h ∈ Finset.Icc 1 M, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · linarith [h N hN, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  intro M hM; induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [Icc_add_one_eq_insert (by omega), Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; rw [div_sub_div _ _ hm_pos.ne' (by positivity), one_mul, mul_one,
          add_sub_cancel_left]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      linarith [ih hm]

private lemma sum_inv_sq_le_of_subset {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.Icc 1 N) (c : ℝ)
    (hc : 0 ≤ c) (f : ℕ → ℝ) (hf : ∀ k ∈ S, f k ≤ c * ((1 : ℝ) / (k : ℝ) ^ 2)) :
    ∑ k ∈ S, f k ≤ 2 * c :=
  (Finset.sum_le_sum hf).trans ((Finset.mul_sum S _ c).symm.le.trans
    ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hS
      fun _ _ _ ↦ by positivity).trans (sum_inv_sq_Icc_le N)) hc).trans_eq (mul_comm c 2)))

private lemma inv_mul_sq_le_sub_inv {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b)
    (hba : x ≤ b - a) : x / b ^ 2 ≤ 1 / a - 1 / b := by
  have hb : 0 < b := ha.trans_le hab
  exact (div_le_div₀ (hx.trans hba) hba (mul_pos ha hb) (by nlinarith)).trans_eq
    (by field_simp [ha.ne', hb.ne'])

private lemma log_div_sq_symm {a b : ℝ} : (Real.log (a / b)) ^ 2 = (Real.log (b / a)) ^ 2 := by
  rw [show a / b = (b / a)⁻¹ from (inv_div b a).symm, Real.log_inv, neg_sq]

private lemma hilbert_row_mid_le (N s : ℕ) (hs : 1 ≤ s) :
    ∑ k ∈ ((Finset.Icc 1 N).erase s).filter (fun k ↦ s < 2 * k ∧ k < 2 * s),
        (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 ≤ 40 := by
  set M := ((Finset.Icc 1 N).erase s).filter (fun k ↦ s < 2 * k ∧ k < 2 * s)
  set f : ℕ → ℝ := fun k ↦
    (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  rw [(Finset.sum_filter_add_sum_filter_not M (· < s) f).symm]
  have hlt : ∑ k ∈ M.filter (· < s), f k ≤ 16 := by
    have hterm : ∀ k ∈ M.filter (· < s), f k ≤ 8 * ((1 : ℝ) / ((s - k : ℕ) : ℝ) ^ 2) :=
      fun k hk ↦ by
        have hkM := (Finset.mem_filter.mp hk).1; have hks : k < s := (Finset.mem_filter.mp hk).2
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr
          (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hkM).1).2).1
        have hs_lt_2k : (s : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hkM).2.1
        have h1 : 2 / ((s : ℝ) * (k : ℝ)) ≤ 4 / (s : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h2 : 1 / (k : ℝ) ^ 2 ≤ 4 / (s : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hsub_pos : (0 : ℝ) < ((s - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hks)
        have hlog_ge : ((s - k : ℕ) : ℝ) / (s : ℝ) ≤ Real.log ((s : ℝ) / (k : ℝ)) := by
          have h3 := Real.one_sub_inv_le_log_of_pos (div_pos hs_pos hk_pos); rw [inv_div] at h3
          have h4 : ((s - k : ℕ) : ℝ) / (s : ℝ) = 1 - (k : ℝ) / (s : ℝ) := by
            rw [Nat.cast_sub hks.le]; field_simp [hs_pos.ne']
          linarith
        have hden : (((s - k : ℕ) : ℝ) / (s : ℝ)) ^ 2 ≤ (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 := by
          rw [log_div_sq_symm]; exact pow_le_pow_left₀ (by positivity) hlog_ge 2
        exact (div_le_div₀ (by positivity)
          ((add_le_add h1 h2).trans_eq (show (4 : ℝ) / s ^ 2 + 4 / s ^ 2 = 8 / s ^ 2 by ring))
          (by positivity) hden).trans_eq (by field_simp [hs_pos.ne', hsub_pos.ne'])
    have hsub_set : (M.filter (· < s)).image (fun k ↦ s - k) ⊆ Finset.Icc 1 s := fun h hh ↦ by
      rcases Finset.mem_image.mp hh with ⟨k, hk, rfl⟩
      have := (Finset.mem_filter.mp hk).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_image (f := fun h : ℕ ↦ (1 : ℝ) / (h : ℝ) ^ 2)
      fun a ha b hb (hab : s - a = s - b) ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_set
      fun _ _ _ ↦ by positivity).trans (sum_inv_sq_Icc_le s)) (by norm_num)).trans_eq (by norm_num)
  have hgt : ∑ k ∈ M.filter (fun k ↦ ¬k < s), f k ≤ 24 := by
    have hterm : ∀ k ∈ M.filter (fun k ↦ ¬k < s), f k ≤ 12 * ((1 : ℝ) / ((k - s : ℕ) : ℝ) ^ 2) :=
      fun k hk ↦ by
        have hkM := (Finset.mem_filter.mp hk).1
        have hsk : s < k := by
          have := (Finset.mem_filter.mp hk).2
          have := (Finset.mem_erase.mp (Finset.mem_filter.mp hkM).1).1; omega
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk_lt_2s : (k : ℝ) < 2 * (s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hkM).2.2
        have hs_le_k : (s : ℝ) ≤ k := by exact_mod_cast hsk.le
        have h1 : 2 / ((s : ℝ) * (k : ℝ)) ≤ 2 / (s : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h2 : 1 / (k : ℝ) ^ 2 ≤ 1 / (s : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hsub_pos : (0 : ℝ) < ((k - s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hsk)
        have hlog_ge : ((k - s : ℕ) : ℝ) / (2 * (s : ℝ)) ≤ Real.log ((k : ℝ) / (s : ℝ)) := by
          have h3 := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hs_pos); rw [inv_div] at h3
          have h4 : 1 - (s : ℝ) / (k : ℝ) = ((k - s : ℕ) : ℝ) / (k : ℝ) := by
            rw [Nat.cast_sub hsk.le]; field_simp [hk_pos.ne']
          linarith [div_le_div_of_nonneg_left hsub_pos.le hk_pos hk_lt_2s.le]
        exact (div_le_div₀ (by positivity)
          ((add_le_add h1 h2).trans_eq (show (2 : ℝ) / s ^ 2 + 1 / s ^ 2 = 3 / s ^ 2 by ring))
          (by positivity) (pow_le_pow_left₀ (by positivity) hlog_ge 2)).trans_eq
          (by field_simp [hs_pos.ne', hsub_pos.ne']; ring)
    have hsub_set : (M.filter (fun k ↦ ¬k < s)).image (fun k ↦ k - s) ⊆ Finset.Icc 1 N := by
      intro h hh; rcases Finset.mem_image.mp hh with ⟨k, hk, rfl⟩
      have hkM := (Finset.mem_filter.mp hk).1; have := (Finset.mem_filter.mp hk).2
      have := (Finset.mem_erase.mp (Finset.mem_filter.mp hkM).1).1
      have := (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hkM).1).2).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_image (f := fun h : ℕ ↦ (1 : ℝ) / (h : ℝ) ^ 2)
      fun a ha b hb (hab : a - s = b - s) ↦ by
        have haM := (Finset.mem_filter.mp ha).1; have hbM := (Finset.mem_filter.mp hb).1
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have := (Finset.mem_erase.mp (Finset.mem_filter.mp haM).1).1
        have := (Finset.mem_erase.mp (Finset.mem_filter.mp hbM).1).1; omega]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_set
      fun _ _ _ ↦ by positivity).trans (sum_inv_sq_Icc_le N)) (by norm_num)).trans_eq (by norm_num)
  linarith

private lemma sum_inv_log_telesc_high (N s : ℕ) (hs : 1 ≤ s) :
    ∑ k ∈ Finset.Icc (2 * s + 1) N,
        (1 : ℝ) / ((k : ℝ) * (Real.log ((k : ℝ) / (s : ℝ))) ^ 2) ≤ 1 / Real.log 2 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ k ∈ Finset.Icc (2 * s + 1) N,
      (1 : ℝ) / ((k : ℝ) * (Real.log ((k : ℝ) / (s : ℝ))) ^ 2) ≤
        1 / Real.log (((k - 1 : ℕ) : ℝ) / (s : ℝ)) - 1 / Real.log ((k : ℝ) / (s : ℝ)) := by
    intro k hk; have hk_lo : 2 * s + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : 0 < Real.log (((k - 1 : ℕ) : ℝ) / (s : ℝ)) := hlog2.trans_le
      (Real.log_le_log zero_lt_two
        (by rw [le_div_iff₀ hs_pos]; exact_mod_cast (by omega : 2 * s ≤ k - 1)))
    have hab : Real.log (((k - 1 : ℕ) : ℝ) / (s : ℝ)) ≤ Real.log ((k : ℝ) / (s : ℝ)) :=
      Real.log_le_log (div_pos hkm1_pos hs_pos)
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k - 1 ≤ k)) hs_pos.le)
    have hba : 1 / (k : ℝ) ≤ Real.log ((k : ℝ) / (s : ℝ)) -
        Real.log (((k - 1 : ℕ) : ℝ) / (s : ℝ)) := by
      rw [← Real.log_div (div_pos hk_pos hs_pos).ne' (div_pos hkm1_pos hs_pos).ne',
        show ((k : ℝ) / (s : ℝ)) / (((k - 1 : ℕ) : ℝ) / (s : ℝ)) = (k : ℝ) / ((k - 1 : ℕ) : ℝ) by
          field_simp [hs_pos.ne']]
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm1_pos); rw [inv_div] at h1
      have h2 : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; field_simp [hk_pos.ne']; ring
      linarith
    rw [← div_div]; exact inv_mul_sq_le_sub_inv (by positivity) ha_pos hab hba
  have hteles : ∀ M : ℕ, 2 * s ≤ M → ∑ k ∈ Finset.Icc (2 * s + 1) M,
      (1 / Real.log (((k - 1 : ℕ) : ℝ) / (s : ℝ)) - 1 / Real.log ((k : ℝ) / (s : ℝ))) =
        1 / Real.log (((2 * s : ℕ) : ℝ) / (s : ℝ)) - 1 / Real.log ((M : ℝ) / (s : ℝ)) := by
    intro M hM; induction M with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hM with heq | hlt
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, heq.symm, sub_self]
      · rw [Icc_add_one_eq_insert (by omega), Finset.sum_insert (by simp),
          ih (by omega), Nat.add_sub_cancel]; ring
  by_cases hN : 2 * s + 1 ≤ N
  · refine (Finset.sum_le_sum hterm).trans ?_
    rw [hteles N (by omega),
      show (((2 * s : ℕ) : ℝ) / (s : ℝ)) = 2 by push_cast; field_simp [hs_pos.ne']]
    have hNdiv : (2 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos]; exact_mod_cast (by omega : 2 * s ≤ N)
    linarith [div_pos one_pos (hlog2.trans_le (Real.log_le_log zero_lt_two hNdiv))]
  · rw [Finset.Icc_eq_empty hN, Finset.sum_empty]; positivity

private lemma hilbert_row_high_le (N s : ℕ) (hs : 1 ≤ s) :
    ∑ k ∈ ((Finset.Icc 1 N).erase s).filter (fun k ↦ 2 * s ≤ k),
        (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 ≤
      3 / (Real.log 2) ^ 2 + 2 / Real.log 2 := by
  set H := ((Finset.Icc 1 N).erase s).filter (fun k ↦ 2 * s ≤ k)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs; have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [show ∑ k ∈ H, (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) /
      (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 =
    (∑ k ∈ H, (2 / (s : ℝ)) * (1 / ((k : ℝ) * (Real.log ((k : ℝ) / (s : ℝ))) ^ 2))) +
      ∑ k ∈ H, (1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hsq_part : ∑ k ∈ H, (1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 ≤
      2 / (Real.log 2) ^ 2 := by
    refine (sum_inv_sq_le_of_subset (fun k hk ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2)
      (1 / (Real.log 2) ^ 2) (by positivity) _ fun k hk ↦ ?_).trans_eq (by ring)
    have hlog : Real.log 2 ≤ Real.log ((k : ℝ) / (s : ℝ)) := Real.log_le_log zero_lt_two
      (by rw [le_div_iff₀ hs_pos]; exact_mod_cast (Finset.mem_filter.mp hk).2)
    rw [one_div_mul_one_div, div_div, mul_comm ((Real.log 2) ^ 2)]
    exact div_le_div_of_nonneg_left zero_le_one
      (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by have := (Finset.mem_filter.mp hk).2; omega)))
        (sq_pos_of_pos hlog2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlog 2) (sq_nonneg (k : ℝ)))
  have hlin_part : ∑ k ∈ H, (2 / (s : ℝ)) * (1 / ((k : ℝ) * (Real.log ((k : ℝ) / (s : ℝ))) ^ 2)) ≤
      1 / (Real.log 2) ^ 2 + 2 / Real.log 2 := by
    have hH_sub : H ⊆ insert (2 * s) (Finset.Icc (2 * s + 1) N) := fun k hk ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2).2
      have := (Finset.mem_filter.mp hk).2; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun _ _ _ ↦ by positivity).trans ?_
    rw [Finset.sum_insert (by simp), ← Finset.mul_sum]
    have hfirst : (2 / (s : ℝ)) *
        (1 / (((2 * s : ℕ) : ℝ) * (Real.log (((2 * s : ℕ) : ℝ) / (s : ℝ))) ^ 2)) ≤
        1 / (Real.log 2) ^ 2 := by
      rw [show (((2 * s : ℕ) : ℝ) / (s : ℝ)) = 2 by push_cast; field_simp [hs_pos.ne']]
      push_cast; rw [show (2 / (s : ℝ)) * (1 / (2 * (s : ℝ) * (Real.log 2) ^ 2)) =
        1 / ((s : ℝ) ^ 2 * (Real.log 2) ^ 2) by field_simp [hs_pos.ne']]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (le_mul_of_one_le_left (by positivity) (by nlinarith))
    exact (add_le_add hfirst (mul_le_mul (div_le_self zero_le_two hs1)
      (sum_inv_log_telesc_high N s hs) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      zero_le_two)).trans_eq (by ring)
  exact (add_le_add hlin_part hsq_part).trans_eq (by ring)

private lemma sum_inv_log_telesc_low (M s : ℕ) (hs : 4 ≤ s) (hM : 2 * M ≤ s) :
    ∑ k ∈ Finset.Icc 1 M,
        (1 : ℝ) / (2 * (k : ℝ) * (Real.log ((s : ℝ) / (k : ℝ))) ^ 2) ≤ 1 / Real.log (4 / 3) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      (1 : ℝ) / (2 * (k : ℝ) * (Real.log ((s : ℝ) / (k : ℝ))) ^ 2) ≤
        1 / Real.log ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) - 1 / Real.log ((s : ℝ) / (k : ℝ)) := by
    intro k hk; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h43 : (4 : ℝ) / 3 ≤ (s : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk1_pos]
      linarith [show (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 3 * (s : ℝ) by
        exact_mod_cast (by omega : 4 * (k + 1) ≤ 3 * s)]
    have ha_pos : 0 < Real.log ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
      hlog43.trans_le (Real.log_le_log (by norm_num) h43)
    have hab : Real.log ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ Real.log ((s : ℝ) / (k : ℝ)) :=
      Real.log_le_log (div_pos hs_pos hk1_pos)
        (div_le_div_of_nonneg_left hs_pos.le hk_pos (by exact_mod_cast Nat.le_succ k))
    have hba : 1 / (2 * (k : ℝ)) ≤ Real.log ((s : ℝ) / (k : ℝ)) -
        Real.log ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_div (div_pos hs_pos hk_pos).ne' (div_pos hs_pos hk1_pos).ne',
        show ((s : ℝ) / (k : ℝ)) / ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) by
          field_simp [hs_pos.ne']]
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos); rw [inv_div] at h1
      have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have h3 : 1 / (2 * (k : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hk1_pos
          (by exact_mod_cast (by omega : k + 1 ≤ 2 * k))
      linarith
    rw [show (1 : ℝ) / (2 * (k : ℝ) * (Real.log ((s : ℝ) / (k : ℝ))) ^ 2) =
      (1 / (2 * (k : ℝ))) / (Real.log ((s : ℝ) / (k : ℝ))) ^ 2 by ring]
    exact inv_mul_sq_le_sub_inv (by positivity) ha_pos hab hba
  have hteles : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m,
      (1 / Real.log ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) - 1 / Real.log ((s : ℝ) / (k : ℝ))) =
        1 / Real.log ((s : ℝ) / ((m + 1 : ℕ) : ℝ)) - 1 / Real.log ((s : ℝ) / (1 : ℝ)) := by
    intro m; induction m with
    | zero => simp
    | succ r ih => rw [Icc_add_one_eq_insert (by omega), Finset.sum_insert (by simp), ih]; ring
  rcases Nat.eq_zero_or_pos M with rfl | _
  · rw [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]; positivity
  · refine (Finset.sum_le_sum hterm).trans ?_; rw [hteles M]
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h43M : (4 : ℝ) / 3 ≤ (s : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hM1_pos]
      linarith [show (4 : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ 3 * (s : ℝ) by
        exact_mod_cast (by omega : 4 * (M + 1) ≤ 3 * s)]
    have h1 : 1 / Real.log ((s : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤ 1 / Real.log (4 / 3) :=
      div_le_div_of_nonneg_left zero_le_one hlog43 (Real.log_le_log (by norm_num) h43M)
    have hpos : 0 < 1 / Real.log ((s : ℝ) / (1 : ℝ)) := by
      rw [div_one]; exact div_pos one_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < s)))
    linarith

private lemma hilbert_row_low_le (N s : ℕ) (hs : 1 ≤ s) :
    ∑ k ∈ ((Finset.Icc 1 N).erase s).filter (fun k ↦ 2 * k ≤ s),
        (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 ≤
      3 / (Real.log 2) ^ 2 + 4 / Real.log (4 / 3) := by
  set L := ((Finset.Icc 1 N).erase s).filter (fun k ↦ 2 * k ≤ s)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs; have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  rw [show ∑ k ∈ L, (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) /
      (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 =
    (∑ k ∈ L, (4 / (s : ℝ)) * (1 / (2 * (k : ℝ) * (Real.log ((s : ℝ) / (k : ℝ))) ^ 2))) +
      ∑ k ∈ L, (1 / (k : ℝ) ^ 2) / (Real.log ((s : ℝ) / (k : ℝ))) ^ 2 by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [log_div_sq_symm]; ring]
  have hsq_part : ∑ k ∈ L, (1 / (k : ℝ) ^ 2) / (Real.log ((s : ℝ) / (k : ℝ))) ^ 2 ≤
      2 / (Real.log 2) ^ 2 := by
    refine (sum_inv_sq_le_of_subset (fun k hk ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2)
      (1 / (Real.log 2) ^ 2) (by positivity) _ fun k hk ↦ ?_).trans_eq (by ring)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr
      (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2).1
    have hlog : Real.log 2 ≤ Real.log ((s : ℝ) / (k : ℝ)) := Real.log_le_log zero_lt_two
      (by rw [le_div_iff₀ hk_pos]; exact_mod_cast (Finset.mem_filter.mp hk).2)
    rw [one_div_mul_one_div, div_div, mul_comm ((Real.log 2) ^ 2)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlog 2) (sq_nonneg (k : ℝ)))
  have h23 : 2 / (Real.log 2) ^ 2 + 1 / (Real.log 2) ^ 2 = 3 / (Real.log 2) ^ 2 := by ring
  by_cases hs4 : 4 ≤ s
  · set M : ℕ := min N (s / 2)
    have hL_sub : L ⊆ Finset.Icc 1 M := fun k hk ↦ by
      have hkI := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2
      have := (Finset.mem_filter.mp hk).2; exact Finset.mem_Icc.mpr ⟨hkI.1, le_min hkI.2 (by omega)⟩
    have hlin : ∑ k ∈ L,
        (4 / (s : ℝ)) * (1 / (2 * (k : ℝ) * (Real.log ((s : ℝ) / (k : ℝ))) ^ 2)) ≤
          4 / Real.log (4 / 3) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun _ _ _ ↦ by positivity).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul (div_le_self (by norm_num) hs1)
        (sum_inv_log_telesc_low M s hs4 (by have := min_le_right N (s / 2); omega))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)).trans_eq (by ring)
    have : (0 : ℝ) ≤ 1 / (Real.log 2) ^ 2 := by positivity
    exact (add_le_add hlin hsq_part).trans (by linarith)
  · have hL_sub : L ⊆ {1} := fun k hk ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).2).1
      have := (Finset.mem_filter.mp hk).2; simp only [Finset.mem_singleton]; omega
    have hlin : ∑ k ∈ L,
        (4 / (s : ℝ)) * (1 / (2 * (k : ℝ) * (Real.log ((s : ℝ) / (k : ℝ))) ^ 2)) ≤
          1 / (Real.log 2) ^ 2 := by
      rcases Finset.subset_singleton_iff.mp hL_sub with hL_empty | hL_eq
      · rw [hL_empty, Finset.sum_empty]; positivity
      · have hs2r : (2 : ℝ) ≤ s := by
          have h1mem : 1 ∈ L := hL_eq ▸ Finset.mem_singleton_self 1
          exact_mod_cast (show 2 ≤ s by have := (Finset.mem_filter.mp h1mem).2; omega)
        rw [hL_eq, Finset.sum_singleton]; push_cast; rw [div_one]
        rw [show (4 / (s : ℝ)) * (1 / (2 * 1 * (Real.log s) ^ 2)) =
          2 / ((s : ℝ) * (Real.log s) ^ 2) by ring]
        exact (div_le_div_of_nonneg_left zero_le_two (by positivity)
          (mul_le_mul hs2r (pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two hs2r) 2)
            (by positivity) hs_pos.le)).trans_eq (by ring)
    have : (0 : ℝ) ≤ 4 / Real.log (4 / 3) := by positivity
    exact (add_le_add hlin hsq_part).trans (by linarith)

private noncomputable def hilbertRowConst : ℝ :=
  40 + 6 / (Real.log 2) ^ 2 + 2 / Real.log 2 + 4 / Real.log (4 / 3)

private lemma hilbertRowConst_pos : 0 < hilbertRowConst := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  dsimp only [hilbertRowConst]; positivity

private lemma hilbert_row_weight_le (N s : ℕ) (hs : 1 ≤ s) :
    ∑ k ∈ (Finset.Icc 1 N).erase s,
        (2 / ((s : ℝ) * (k : ℝ)) + 1 / (k : ℝ) ^ 2) / (Real.log ((k : ℝ) / (s : ℝ))) ^ 2 ≤
      hilbertRowConst := by
  set E := (Finset.Icc 1 N).erase s
  have hunion : E = E.filter (fun k ↦ 2 * k ≤ s) ∪
      (E.filter (fun k ↦ s < 2 * k ∧ k < 2 * s) ∪ E.filter (fun k ↦ 2 * s ≤ k)) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hk ↦ if h1 : 2 * k ≤ s then Or.inl ⟨hk, h1⟩ else if h2 : 2 * s ≤ k then
      Or.inr (Or.inr ⟨hk, h2⟩) else Or.inr (Or.inl ⟨hk, by omega, by omega⟩),
      fun h ↦ h.elim And.left (Or.elim · And.left And.left)⟩
  conv_lhs => rw [hunion]
  rw [Finset.sum_union (Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
     Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩),
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), ← add_assoc]
  exact (add_le_add (add_le_add (hilbert_row_low_le N s hs) (hilbert_row_mid_le N s hs))
    (hilbert_row_high_le N s hs)).trans_eq (by dsimp only [hilbertRowConst]; ring)

/-! ## Spectral Proof of the Montgomery–Vaughan Weighted Hilbert Inequality -/

private noncomputable def hilbertLam {N : ℕ} (r : Fin N) : ℝ := Real.log (((r : ℕ) + 1 : ℕ) : ℝ)

private noncomputable def hilbertDel {N : ℕ} (r : Fin N) : ℝ := 1 / (((r : ℕ) + 1 : ℕ) : ℝ)

private noncomputable def hilbertSdel {N : ℕ} (r : Fin N) : ℝ :=
  1 / Real.sqrt (((r : ℕ) + 1 : ℕ) : ℝ)

private lemma hilbertSdel_pos {N : ℕ} (r : Fin N) : 0 < hilbertSdel r := by
  dsimp only [hilbertSdel]; positivity

private lemma hilbertSdel_sq {N : ℕ} (r : Fin N) : (hilbertSdel r) ^ 2 = hilbertDel r := by
  dsimp only [hilbertSdel, hilbertDel]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

private lemma hilbertLam_sub_eq_log_div {N : ℕ} (r s : Fin N) :
    hilbertLam r - hilbertLam s =
      Real.log ((((r : ℕ) + 1 : ℕ) : ℝ) / (((s : ℕ) + 1 : ℕ) : ℝ)) := by
  dsimp only [hilbertLam]; rw [Real.log_div (by positivity) (by positivity)]

private lemma hilbertLam_ne_of_ne {N : ℕ} {r s : Fin N} (h : r ≠ s) :
    hilbertLam r ≠ hilbertLam s := by
  dsimp only [hilbertLam]; intro heq
  have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) heq
  exact h (Fin.ext (Nat.add_right_cancel (by exact_mod_cast hinj)))

private noncomputable def hilbertMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun r s ↦
  if r = s then 0
  else Complex.I * (((hilbertSdel r * hilbertSdel s) / (hilbertLam r - hilbertLam s) : ℝ) : ℂ)

private lemma isHermitian_hilbertMatrix (N : ℕ) : (hilbertMatrix N).IsHermitian := by
  ext r s; simp only [conjTranspose_apply, hilbertMatrix]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp only [hrs, Ne.symm hrs, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    rw [show (hilbertSdel s * hilbertSdel r) / (hilbertLam s - hilbertLam r) =
      -((hilbertSdel r * hilbertSdel s) / (hilbertLam r - hilbertLam s)) by
      rw [show hilbertLam s - hilbertLam r = -(hilbertLam r - hilbertLam s) by ring,
        div_neg, mul_comm (hilbertSdel s)], Complex.ofReal_neg, neg_mul_neg]

private lemma sum_fin_eq_sum_Icc {N : ℕ} {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ r : Fin N, g ((r : ℕ) + 1) = ∑ m ∈ Finset.Icc 1 N, g m :=
  Finset.sum_bij (fun (r : Fin N) _ ↦ (r : ℕ) + 1)
    (fun r _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (Nat.add_right_cancel hab))
    (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hm; dsimp only; omega⟩) fun _ _ ↦ rfl

private lemma sum_fin_erase_eq_sum_Icc_erase {N : ℕ} {α : Type*} [AddCommMonoid α]
    (s : Fin N) (g : ℕ → α) :
    ∑ k ∈ Finset.univ.erase s, g ((k : ℕ) + 1) =
      ∑ m ∈ (Finset.Icc 1 N).erase ((s : ℕ) + 1), g m :=
  Finset.sum_bij (fun (k : Fin N) _ ↦ (k : ℕ) + 1)
    (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (Nat.add_right_cancel h)),
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (Nat.add_right_cancel hab))
    (fun m hm ↦ by
      have hm' := Finset.mem_erase.mp hm; have hmI := Finset.mem_Icc.mp hm'.2
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ hm'.1 ?_, Finset.mem_univ _⟩,
        by dsimp only; omega⟩
      have := congrArg Fin.val h; dsimp only at this; omega) fun _ _ ↦ rfl

private lemma fin_erase_sum_weight_le {N : ℕ} (s : Fin N) :
    ∑ k ∈ Finset.univ.erase s,
        (2 * hilbertDel s * hilbertDel k + (hilbertDel k) ^ 2) /
          (hilbertLam s - hilbertLam k) ^ 2 ≤ hilbertRowConst := by
  rw [Finset.sum_congr rfl fun k _ ↦ show (2 * hilbertDel s * hilbertDel k + (hilbertDel k) ^ 2) /
      (hilbertLam s - hilbertLam k) ^ 2 =
      (2 / ((((s : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 1 : ℕ) : ℝ)) + 1 / (((k : ℕ) + 1 : ℕ) : ℝ) ^ 2) /
        (Real.log ((((k : ℕ) + 1 : ℕ) : ℝ) / (((s : ℕ) + 1 : ℕ) : ℝ))) ^ 2 by
    rw [show (hilbertLam s - hilbertLam k) ^ 2 =
      (Real.log ((((k : ℕ) + 1 : ℕ) : ℝ) / (((s : ℕ) + 1 : ℕ) : ℝ))) ^ 2 by
      rw [show hilbertLam s - hilbertLam k = -(hilbertLam k - hilbertLam s) by ring,
        hilbertLam_sub_eq_log_div]; ring]
    dsimp only [hilbertDel]; congr 1; ring,
    sum_fin_erase_eq_sum_Icc_erase s (fun m ↦
      (2 / ((((s : ℕ) + 1 : ℕ) : ℝ) * (m : ℝ)) + 1 / (m : ℝ) ^ 2) /
        (Real.log ((m : ℝ) / (((s : ℕ) + 1 : ℕ) : ℝ))) ^ 2)]
  exact hilbert_row_weight_le N ((s : ℕ) + 1) (Nat.le_add_left 1 (s : ℕ))

private lemma partial_fraction_hilbertDel {N : ℕ} {s k : Fin N} (hsk : s ≠ k) :
    let γ : Fin N → ℝ :=
      fun u ↦ ∑ r ∈ Finset.univ.erase u, hilbertDel r / (hilbertLam r - hilbertLam u)
    ∑ r ∈ (Finset.univ.erase s).erase k,
        hilbertDel r / ((hilbertLam r - hilbertLam s) * (hilbertLam r - hilbertLam k)) =
      (γ s - γ k) / (hilbertLam s - hilbertLam k) +
        (hilbertDel s + hilbertDel k) / (hilbertLam s - hilbertLam k) ^ 2 := by
  intro γ
  have hlam_ne : hilbertLam s - hilbertLam k ≠ 0 := sub_ne_zero.mpr (hilbertLam_ne_of_ne hsk)
  have hpfrac : ∀ r ∈ (Finset.univ.erase s).erase k,
      hilbertDel r / ((hilbertLam r - hilbertLam s) * (hilbertLam r - hilbertLam k)) =
        (1 / (hilbertLam s - hilbertLam k)) * (hilbertDel r / (hilbertLam r - hilbertLam s) -
          hilbertDel r / (hilbertLam r - hilbertLam k)) := fun r hr ↦ by
    have h1 := sub_ne_zero.mpr
      (hilbertLam_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1)
    have h2 := sub_ne_zero.mpr (hilbertLam_ne_of_ne (Finset.mem_erase.mp hr).1)
    field_simp [hlam_ne, h1, h2]; ring
  rw [Finset.sum_congr rfl hpfrac, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum_s : ∑ r ∈ (Finset.univ.erase s).erase k, hilbertDel r / (hilbertLam r - hilbertLam s) =
      γ s + hilbertDel k / (hilbertLam s - hilbertLam k) := by
    have h1 := Finset.add_sum_erase (Finset.univ.erase s)
      (fun r ↦ hilbertDel r / (hilbertLam r - hilbertLam s))
      (Finset.mem_erase.mpr ⟨hsk.symm, Finset.mem_univ k⟩)
    dsimp only [γ]; rw [← h1, show hilbertLam k - hilbertLam s = -(hilbertLam s - hilbertLam k) by
      ring, div_neg]; ring
  have hsum_k : ∑ r ∈ (Finset.univ.erase s).erase k, hilbertDel r / (hilbertLam r - hilbertLam k) =
      γ k - hilbertDel s / (hilbertLam s - hilbertLam k) := by
    rw [show (Finset.univ.erase s).erase k = (Finset.univ.erase k).erase s by
      ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto]
    linarith [Finset.add_sum_erase (Finset.univ.erase k)
      (fun r ↦ hilbertDel r / (hilbertLam r - hilbertLam k))
      (Finset.mem_erase.mpr ⟨hsk, Finset.mem_univ s⟩)]
  rw [hsum_s, hsum_k]; field_simp [hlam_ne]; ring

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_erase_eq_ite {N : ℕ} {α : Type*} [AddCommMonoid α]
    (x : Fin N) (g : Fin N → α) :
    ∑ y ∈ Finset.univ.erase x, g y = ∑ y : Fin N, if y ≠ x then g y else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext y; simp [Finset.mem_erase]

private lemma sum_erase_comm {N : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin N → Fin N → α) :
    ∑ s : Fin N, ∑ k ∈ Finset.univ.erase s, f s k =
      ∑ k : Fin N, ∑ s ∈ Finset.univ.erase k, f s k := by
  refine (Finset.sum_congr rfl fun s _ ↦ sum_erase_eq_ite s _).trans
    ((Finset.sum_comm.trans ?_).trans (Finset.sum_congr rfl fun k _ ↦ (sum_erase_eq_ite k _).symm))
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s = k <;> simp [h, Ne.symm]

private lemma sum_erase_pair_comm {N : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin N → Fin N → Fin N → α) :
    ∑ r : Fin N, ∑ s ∈ Finset.univ.erase r, ∑ k ∈ Finset.univ.erase r, f r s k =
      ∑ s : Fin N, ∑ k : Fin N, ∑ r ∈ (Finset.univ.erase s).erase k, f r s k := by
  calc ∑ r : Fin N, ∑ s ∈ Finset.univ.erase r, ∑ k ∈ Finset.univ.erase r, f r s k
      = ∑ r : Fin N, ∑ s : Fin N, ∑ k : Fin N, if r ≠ s ∧ r ≠ k then f r s k else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ (sum_erase_eq_ite r _).trans
          (Finset.sum_congr rfl fun s _ ↦ ?_)
        by_cases hrs : s = r
        · subst hrs; simp
        · simp only [hrs, Ne, not_false_eq_true, ↓reduceIte, sum_erase_eq_ite r]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hrk : k = r <;> simp [Ne.symm hrs, hrk, Ne.symm]
    _ = ∑ s : Fin N, ∑ k : Fin N, ∑ r ∈ (Finset.univ.erase s).erase k, f r s k := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
          (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [← Finset.sum_filter]; congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]

private lemma re_sum_hilbertDel_add_le {N : ℕ} (b : Fin N → ℂ) :
    (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s,
        ((hilbertSdel s : ℂ) * b s) * star ((hilbertSdel k : ℂ) * b k) *
          (((hilbertDel s + hilbertDel k) / (hilbertLam s - hilbertLam k) ^ 2 : ℝ) : ℂ)).re ≤
      ∑ s : Fin N, ‖b s‖ ^ 2 * ∑ k ∈ Finset.univ.erase s,
        (hilbertDel s * hilbertDel k + (hilbertDel k) ^ 2) / (hilbertLam s - hilbertLam k) ^ 2 := by
  set c : Fin N → ℂ := fun s ↦ (hilbertSdel s : ℂ) * b s
  set W : Fin N → Fin N → ℝ := fun u v ↦
    (1 / 2 : ℝ) * (‖b u‖ ^ 2 * (hilbertDel u * hilbertDel v + (hilbertDel v) ^ 2) /
      (hilbertLam u - hilbertLam v) ^ 2)
  have h1 : (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s, c s * star (c k) *
      (((hilbertDel s + hilbertDel k) / (hilbertLam s - hilbertLam k) ^ 2 : ℝ) : ℂ)).re ≤
      ∑ s : Fin N, ∑ k ∈ Finset.univ.erase s, (W s k + W k s) := by
    rw [Complex.re_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Complex.re_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hd_nn : 0 ≤ (hilbertDel s + hilbertDel k) / (hilbertLam s - hilbertLam k) ^ 2 := by
      dsimp only [hilbertDel]; positivity
    refine ((Complex.re_le_norm _).trans_eq
      (by rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg hd_nn])).trans ?_
    have hcs : ∀ u : Fin N, ‖c u‖ = hilbertSdel u * ‖b u‖ := fun u ↦ by
      dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hilbertSdel_pos u).le]
    rw [hcs s, hcs k]; dsimp only [W]
    have hnum : (hilbertSdel s * ‖b s‖) * (hilbertSdel k * ‖b k‖) *
        (hilbertDel s + hilbertDel k) ≤
        (1 / 2 : ℝ) * (‖b s‖ ^ 2 * (hilbertDel s * hilbertDel k + (hilbertDel k) ^ 2)) +
        (1 / 2 : ℝ) * (‖b k‖ ^ 2 * (hilbertDel k * hilbertDel s + (hilbertDel s) ^ 2)) := by
      rw [← hilbertSdel_sq s, ← hilbertSdel_sq k]
      nlinarith [sq_nonneg (‖b s‖ * hilbertSdel s * hilbertSdel k - ‖b k‖ * (hilbertSdel s) ^ 2),
        sq_nonneg (‖b k‖ * hilbertSdel k * hilbertSdel s - ‖b s‖ * (hilbertSdel k) ^ 2)]
    exact ((mul_div_assoc _ _ _).symm.le.trans (div_le_div_of_nonneg_right hnum
      (sq_nonneg _))).trans_eq (by
        rw [show (hilbertLam k - hilbertLam s) ^ 2 = (hilbertLam s - hilbertLam k) ^ 2 by ring]
        ring)
  refine h1.trans ?_; simp_rw [Finset.sum_add_distrib]
  rw [sum_erase_comm (fun s k ↦ W k s), ← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only [W]; ring

private lemma abs_eigenvalues_hilbertMatrix_le (N : ℕ) (j : Fin N) :
    |(isHermitian_hilbertMatrix N).eigenvalues j| ≤ Real.sqrt hilbertRowConst := by
  set hH := isHermitian_hilbertMatrix N; set μ : ℝ := hH.eigenvalues j
  set b : Fin N → ℂ := ⇑(hH.eigenvectorBasis j)
  have hb_eig : hilbertMatrix N *ᵥ b = μ • b := hH.mulVec_eigenvectorBasis j
  have hb_ne : b ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero j)
  have hb_norm_pos : 0 < ∑ s : Fin N, ‖b s‖ ^ 2 := by
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hb_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hs₀))
      (Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖b s‖) (Finset.mem_univ s₀))
  set c : Fin N → ℂ := fun s ↦ (hilbertSdel s : ℂ) * b s
  set γ : Fin N → ℝ :=
    fun u ↦ ∑ r ∈ Finset.univ.erase u, hilbertDel r / (hilbertLam r - hilbertLam u)
  set K : Fin N → Fin N → ℝ := fun r s ↦ hilbertDel r / (hilbertLam r - hilbertLam s) ^ 2
  set L : Fin N → Fin N → Fin N → ℝ := fun r s k ↦
    hilbertDel r / ((hilbertLam r - hilbertLam s) * (hilbertLam r - hilbertLam k))
  have hrow : ∀ r : Fin N, Complex.I * (hilbertSdel r : ℂ) *
      (∑ s ∈ Finset.univ.erase r, c s / ((hilbertLam r - hilbertLam s : ℝ) : ℂ)) = (μ : ℂ) * b r :=
    fun r ↦ by
      have hr := congrFun hb_eig r
      simp only [mulVec, dotProduct, hilbertMatrix, Pi.smul_apply, Complex.real_smul] at hr
      rw [← hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [(Finset.mem_erase.mp hs).1.symm, ↓reduceIte, c]; push_cast; ring
  have hconj_row : ∀ s : Fin N,
      ∑ k ∈ Finset.univ.erase s, star (c k) / ((hilbertLam s - hilbertLam k : ℝ) : ℂ) =
        Complex.I * (μ : ℂ) * ((hilbertSdel s : ℂ))⁻¹ * star (b s) := fun s ↦ by
    have hs := congrArg (starRingEnd ℂ) (hrow s)
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_sum, map_div₀, ← Complex.star_def]
      at hs
    have hsdel_ne : ((hilbertSdel s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hilbertSdel_pos s).ne'
    calc ∑ k ∈ Finset.univ.erase s, star (c k) / ((hilbertLam s - hilbertLam k : ℝ) : ℂ)
        = Complex.I * ((hilbertSdel s : ℂ))⁻¹ * (-Complex.I * (hilbertSdel s : ℂ) *
            ∑ k ∈ Finset.univ.erase s, star (c k) / ((hilbertLam s - hilbertLam k : ℝ) : ℂ)) := by
          rw [← mul_assoc, ← mul_assoc, show Complex.I * ((hilbertSdel s : ℂ))⁻¹ * -Complex.I *
            (hilbertSdel s : ℂ) = (Complex.I * -Complex.I) *
            (((hilbertSdel s : ℂ))⁻¹ * (hilbertSdel s : ℂ)) by ring,
            inv_mul_cancel₀ hsdel_ne, show Complex.I * -Complex.I = (1 : ℂ) by simp, one_mul,
            one_mul]
      _ = Complex.I * (μ : ℂ) * ((hilbertSdel s : ℂ))⁻¹ * star (b s) := by rw [hs]; ring
  have hsq_expand : (((μ ^ 2 * ∑ r : Fin N, ‖b r‖ ^ 2 : ℝ)) : ℂ) =
      (∑ s : Fin N, ((‖c s‖ ^ 2 : ℝ) : ℂ) * ∑ r ∈ Finset.univ.erase s, (K r s : ℂ)) +
      ∑ s : Fin N, ∑ k ∈ Finset.univ.erase s, c s * star (c k) *
        ∑ r ∈ (Finset.univ.erase s).erase k, (L r s k : ℂ) := by
    have hterm_norm : ∀ r : Fin N, ((μ ^ 2 * ‖b r‖ ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ Finset.univ.erase r, ∑ k ∈ Finset.univ.erase r, c s * star (c k) * (L r s k : ℂ) :=
      fun r ↦ by
        have hr := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hrow r)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hilbertSdel_pos r).le, mul_pow, hilbertSdel_sq, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hr
        rw [← hr, Complex.ofReal_mul, ← mul_star_self_eq_norm_sq, Complex.star_def, map_sum,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [L]; simp only [map_div₀, Complex.conj_ofReal, ← Complex.star_def,
          Complex.ofReal_div, Complex.ofReal_mul]; ring
    rw [Finset.mul_sum, Complex.ofReal_sum]; simp_rw [hterm_norm]
    rw [sum_erase_pair_comm (fun r s k ↦ c s * star (c k) * (L r s k : ℂ))]
    have hsplit_k : ∀ s : Fin N,
        (∑ k : Fin N, ∑ r ∈ (Finset.univ.erase s).erase k, c s * star (c k) * (L r s k : ℂ)) =
        ((‖c s‖ ^ 2 : ℝ) : ℂ) * (∑ r ∈ Finset.univ.erase s, (K r s : ℂ)) +
        ∑ k ∈ Finset.univ.erase s, c s * star (c k) *
          ∑ r ∈ (Finset.univ.erase s).erase k, (L r s k : ℂ) := fun s ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]; congr 1
      · rw [Finset.erase_idem, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [K, L]; rw [mul_star_self_eq_norm_sq, ← sq (hilbertLam r - hilbertLam s)]
      · exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hsplit_k, Finset.sum_add_distrib]
  have hoff_pf : (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s, c s * star (c k) *
      ∑ r ∈ (Finset.univ.erase s).erase k, (L r s k : ℂ)) =
      (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s,
        c s * star (c k) * (((γ s - γ k) / (hilbertLam s - hilbertLam k) : ℝ) : ℂ)) +
      ∑ s : Fin N, ∑ k ∈ Finset.univ.erase s, c s * star (c k) *
        (((hilbertDel s + hilbertDel k) / (hilbertLam s - hilbertLam k) ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [L]
    rw [← Complex.ofReal_sum, partial_fraction_hilbertDel (Ne.symm (Finset.mem_erase.mp hk).1),
      Complex.ofReal_add, mul_add]
  have hgamma_re : (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s,
      c s * star (c k) * (((γ s - γ k) / (hilbertLam s - hilbertLam k) : ℝ) : ℂ)).re = 0 := by
    set A : ℂ := ∑ s : Fin N, (γ s : ℂ) * c s *
      ∑ k ∈ Finset.univ.erase s, star (c k) / ((hilbertLam s - hilbertLam k : ℝ) : ℂ)
    have hA_eq : A = Complex.I * (((∑ s : Fin N, μ * γ s * ‖b s‖ ^ 2) : ℝ) : ℂ) := by
      dsimp only [A]; simp_rw [hconj_row]; rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsdel_ne : ((hilbertSdel s : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hilbertSdel_pos s).ne'
      dsimp only [c]
      calc (γ s : ℂ) * ((hilbertSdel s : ℂ) * b s) *
            (Complex.I * (μ : ℂ) * ((hilbertSdel s : ℂ))⁻¹ * star (b s))
          = Complex.I * (μ : ℂ) * (γ s : ℂ) *
              ((hilbertSdel s : ℂ) * ((hilbertSdel s : ℂ))⁻¹) * (b s * star (b s)) := by ring
        _ = Complex.I * (((μ * γ s * ‖b s‖ ^ 2 : ℝ)) : ℂ) := by
            rw [mul_inv_cancel₀ hsdel_ne, mul_one, mul_star_self_eq_norm_sq]; push_cast; ring
    have hsum_eq : (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s,
        c s * star (c k) * (((γ s - γ k) / (hilbertLam s - hilbertLam k) : ℝ) : ℂ)) =
          A + star A := by
      have hsplit1 : (∑ s : Fin N, ∑ k ∈ Finset.univ.erase s,
          c s * star (c k) * (((γ s - γ k) / (hilbertLam s - hilbertLam k) : ℝ) : ℂ)) =
          A + ∑ s : Fin N, ∑ k ∈ Finset.univ.erase s,
            (γ k : ℂ) * star (c k) * (c s / ((hilbertLam k - hilbertLam s : ℝ) : ℂ)) := by
        dsimp only [A]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show hilbertLam k - hilbertLam s = -(hilbertLam s - hilbertLam k) by ring,
          Complex.ofReal_neg, div_neg]; push_cast; ring
      rw [hsplit1]; congr 1
      rw [sum_erase_comm (fun s k ↦
        (γ k : ℂ) * star (c k) * (c s / ((hilbertLam k - hilbertLam s : ℝ) : ℂ)))]
      dsimp only [A]; rw [Complex.star_def, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_star]
    rw [hsum_eq, Complex.add_re, Complex.star_def, Complex.conj_re, hA_eq, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre_eq := congrArg Complex.re (hsq_expand.trans (by rw [hoff_pf]))
  simp only [Complex.ofReal_re, Complex.add_re, hgamma_re, zero_add] at hre_eq
  have hdiag_re : (∑ s : Fin N, ((‖c s‖ ^ 2 : ℝ) : ℂ) * ∑ r ∈ Finset.univ.erase s, (K r s : ℂ)).re =
      ∑ s : Fin N, ‖b s‖ ^ 2 * ∑ k ∈ Finset.univ.erase s,
        (hilbertDel s * hilbertDel k) / (hilbertLam s - hilbertLam k) ^ 2 := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hcs : ‖c s‖ ^ 2 = hilbertDel s * ‖b s‖ ^ 2 := by
      dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hilbertSdel_pos s).le,
        mul_pow, hilbertSdel_sq]
    rw [hcs, mul_comm (hilbertDel s), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [K]; ring
  have hmu_sq_mul : μ ^ 2 * ∑ s : Fin N, ‖b s‖ ^ 2 ≤ hilbertRowConst * ∑ s : Fin N, ‖b s‖ ^ 2 := by
    rw [hre_eq, hdiag_re]; refine (add_le_add_right (re_sum_hilbertDel_add_le b) _).trans ?_
    rw [← Finset.sum_add_distrib, mul_comm hilbertRowConst, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_; rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_congr rfl fun _ _ ↦
      show _ + _ = (2 * hilbertDel s * _ + _ ^ 2) / _ by ring).le.trans (fin_erase_sum_weight_le s))
      (sq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_of_mul_le_mul_right hmu_sq_mul hb_norm_pos)

private lemma norm_star_dotProduct_mulVec_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {C₀ : ℝ}
    (heig : ∀ j : Fin N, |hH.eigenvalues j| ≤ C₀) (v : Fin N → ℂ) :
    ‖star v ⬝ᵥ (H *ᵥ v)‖ ≤ C₀ * ∑ j : Fin N, ‖v j‖ ^ 2 := by
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  set w : Fin N → ℂ := (star U) *ᵥ v
  have hstar_w : ∀ y : Fin N → ℂ, star w ⬝ᵥ y = star v ⬝ᵥ (U *ᵥ y) := fun y ↦ by
    dsimp only [w]; rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  have hw_norm : ∑ j : Fin N, ‖w j‖ ^ 2 = ∑ j : Fin N, ‖v j‖ ^ 2 := by
    have hdot : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      rw [hstar_w, Matrix.mulVec_mulVec, (Unitary.mem_iff.mp hH.eigenvectorUnitary.prop).2,
        Matrix.one_mulVec]
    have hnorm_dot : ∀ z : Fin N → ℂ, (star z ⬝ᵥ z).re = ∑ j : Fin N, ‖z j‖ ^ 2 := fun z ↦ by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [← hnorm_dot w, ← hnorm_dot v, hdot]
  have hH_quad : star v ⬝ᵥ (H *ᵥ v) =
      (((∑ j : Fin N, hH.eigenvalues j * ‖w j‖ ^ 2) : ℝ) : ℂ) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec; conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hstar_w]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_left_comm, mul_comm (star (w j)), mul_star_self_eq_norm_sq, Complex.ofReal_mul]
  rw [hH_quad, Complex.norm_real, Real.norm_eq_abs, ← hw_norm, Finset.mul_sum]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w j‖)])).trans
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig j) (sq_nonneg _))

/-- **Montgomery–Vaughan Weighted Hilbert Inequality for Logarithmic Frequencies**
(H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) **8**
(1974), 73–82): there exists an absolute constant `C₀ > 0` such that for every `N : ℕ` and every
sequence `u : ℕ → ℂ`,
`‖∑ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).erase m, u m * conj (u n) / log (m / n)‖ ≤
  C₀ * ∑ n ∈ Icc 1 N, n * ‖u n‖^2`. -/
theorem exists_hilbert_log_inequality :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) (u : ℕ → ℂ),
      ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          u m * starRingEnd ℂ (u n) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)‖ ≤
        C₀ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2 := by
  refine ⟨Real.sqrt hilbertRowConst, Real.sqrt_pos.mpr hilbertRowConst_pos, fun N u ↦ ?_⟩
  set v : Fin N → ℂ := fun r ↦
    ((Real.sqrt (((r : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * star (u ((r : ℕ) + 1))
  have hquad_eq : star v ⬝ᵥ (hilbertMatrix N *ᵥ v) =
      Complex.I * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
        u m * starRingEnd ℂ (u n) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ) := by
    have hfin_sum : star v ⬝ᵥ (hilbertMatrix N *ᵥ v) =
        ∑ r : Fin N, ∑ s ∈ Finset.univ.erase r,
          Complex.I * (u ((r : ℕ) + 1) * starRingEnd ℂ (u ((s : ℕ) + 1)) /
            (Real.log ((((r : ℕ) + 1 : ℕ) : ℝ) / (((s : ℕ) + 1 : ℕ) : ℝ)) : ℂ)) := by
      simp only [dotProduct, mulVec, Pi.star_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [hilbertMatrix, ↓reduceIte, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Ne.symm (Finset.mem_erase.mp hs).1, ↓reduceIte, v, star_mul', star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [hilbertLam_sub_eq_log_div]; dsimp only [hilbertSdel]
      have hsr : ∀ x : Fin N, ((Real.sqrt (((x : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
        fun _ ↦ Complex.ofReal_ne_zero.mpr (by positivity)
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one]
      field_simp [hsr r, hsr s]
    rw [hfin_sum, Finset.mul_sum, ← sum_fin_eq_sum_Icc (fun m ↦ Complex.I *
      ∑ n ∈ (Finset.Icc 1 N).erase m,
        u m * starRingEnd ℂ (u n) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
    exact sum_fin_erase_eq_sum_Icc_erase r (fun n ↦ Complex.I *
      (u ((r : ℕ) + 1) * starRingEnd ℂ (u n) /
        (Real.log ((((r : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) : ℂ)))
  have hv_norm : ∑ r : Fin N, ‖v r‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2 := by
    rw [← sum_fin_eq_sum_Icc (fun n ↦ (n : ℝ) * ‖u n‖ ^ 2)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [v]
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
  have hle := norm_star_dotProduct_mulVec_le (isHermitian_hilbertMatrix N)
    (abs_eigenvalues_hilbertMatrix_le N) v
  rwa [hquad_eq, norm_mul, Complex.norm_I, one_mul, hv_norm] at hle

/-! ## Mean-Value Theorem for Convergent Dirichlet Series -/

private lemma natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]; congr 1; ring

private lemma norm_natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [natCast_cpow_neg_mul_I hn, show -(t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I =
    (((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_mul_natCast_cpow_neg_mul_I {a : ℕ → ℂ} (ha0 : a 0 = 0) (n : ℕ) (t : ℝ) :
    ‖a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = ‖a n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha0]
  · rw [norm_mul, norm_natCast_cpow_neg_mul_I hn, mul_one]

private lemma continuous_natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun t : ℝ ↦ (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  rw [show (fun t : ℝ ↦ (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
    fun t : ℝ ↦ Complex.exp (-(t : ℂ) * (Real.log (n : ℝ) : ℂ) * Complex.I) from
    funext (natCast_cpow_neg_mul_I hn)]; fun_prop

private lemma integral_exp_log_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n) (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
        (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      Complex.I * (((m : ℂ) ^ (-(T : ℂ) * Complex.I) *
        star ((n : ℂ) ^ (-(T : ℂ) * Complex.I)) - 1) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) := by
  set ω : ℝ := Real.log ((m : ℝ) / (n : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hω_cne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h0 ↦ by
    dsimp only [ω] at h0; rw [Real.log_div hm_pos.ne' hn_pos.ne'] at h0
    have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr hm_pos) (Set.mem_Ioi.mpr hn_pos)
      (sub_eq_zero.mp h0)
    exact hmn (by exact_mod_cast hinj)
  have hfun : ∀ t : ℝ,
      (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        Complex.exp (-(t : ℂ) * (ω : ℂ) * Complex.I) := fun t ↦ by
    rw [natCast_cpow_neg_mul_I hm t, natCast_cpow_neg_mul_I hn t, Complex.star_def,
      ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1; dsimp only [ω]; rw [Real.log_div hm_pos.ne' hn_pos.ne', Complex.ofReal_sub]; ring
  simp_rw [hfun]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ Complex.I * Complex.exp (-(u : ℂ) * (ω : ℂ) * Complex.I) / (ω : ℂ))
        (Complex.exp (-(t : ℂ) * (ω : ℂ) * Complex.I)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * (ω : ℂ) * Complex.I)
        (-(ω : ℂ) * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.neg.mul_const (ω : ℂ)).mul_const Complex.I
    refine ((hlin.cexp.const_mul Complex.I).div_const (ω : ℂ)).congr_deriv ?_
    rw [show Complex.I * (Complex.exp (-(t : ℂ) * (ω : ℂ) * Complex.I) * (-(ω : ℂ) * Complex.I)) /
        (ω : ℂ) = (Complex.I * -Complex.I) * ((ω : ℂ) / (ω : ℂ)) *
        Complex.exp (-(t : ℂ) * (ω : ℂ) * Complex.I) by ring,
      show Complex.I * -Complex.I = (1 : ℂ) by simp, div_self hω_cne, one_mul, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]; ring

private lemma dirichlet_poly_mean_value_sub_le {C₀ : ℝ}
    (hHilb : ∀ (N : ℕ) (u : ℕ → ℂ),
      ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          u m * starRingEnd ℂ (u n) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)‖ ≤
        C₀ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2)
    (N : ℕ) (a : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0 : ℝ)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
      T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
      2 * C₀ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2 := by
  set D : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  set uT : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ (-(T : ℂ) * Complex.I)
  set P : ℕ → ℕ → ℝ → ℂ := fun m n t ↦ (a m * star (a n)) *
    ((m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)))
  have hcont_pair : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, Continuous (P m n) :=
    fun m hm n hn ↦ continuous_const.mul
      ((continuous_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hm).1).mul
        (continuous_star.comp (continuous_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1)))
  have hcast_int :
      (((∫ t in (0 : ℝ)..T, ‖D t‖ ^ 2) - T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 : ℝ) : ℂ) =
      Complex.I * ((∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
        uT m * starRingEnd ℂ (uT n) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ)) -
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          a m * starRingEnd ℂ (a n) / (Real.log ((m : ℝ) / (n : ℝ)) : ℂ))) := by
    have hint_cast : (((∫ t in (0 : ℝ)..T, ‖D t‖ ^ 2) : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..T, ∑ m ∈ Finset.Icc 1 N, (fun t ↦ ∑ n ∈ Finset.Icc 1 N, P m n t) t := by
      rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [(mul_star_self_eq_norm_sq (D t)).symm]; dsimp only [D, P]
      rw [Complex.star_def, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [map_mul, ← Complex.star_def]; ring
    rw [Complex.ofReal_sub, hint_cast,
      intervalIntegral.integral_finsetSum (f := fun m t ↦ ∑ n ∈ Finset.Icc 1 N, P m n t)
        (fun m hm ↦ (continuous_finsetSum _ fun n hn ↦ hcont_pair m hm n hn).intervalIntegrable
          _ _)]
    have hinner : ∀ m ∈ Finset.Icc 1 N, (∫ t in (0 : ℝ)..T, ∑ n ∈ Finset.Icc 1 N, P m n t) =
        ((T * ‖a m‖ ^ 2 : ℝ) : ℂ) + Complex.I * ∑ n ∈ (Finset.Icc 1 N).erase m,
          (uT m * starRingEnd ℂ (uT n) - a m * starRingEnd ℂ (a n)) /
            (Real.log ((m : ℝ) / (n : ℝ)) : ℂ) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [intervalIntegral.integral_finsetSum (f := P m)
        (fun n hn ↦ (hcont_pair m hm n hn).intervalIntegrable _ _), ← Finset.add_sum_erase _ _ hm]
      congr 1
      · dsimp only [P]
        simp_rw [show ∀ t : ℝ,
            (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((m : ℂ) ^ (-(t : ℂ) * Complex.I)) = 1 from
          fun t ↦ by rw [mul_star_self_eq_norm_sq, norm_natCast_cpow_neg_mul_I hm1, one_pow,
            Complex.ofReal_one], mul_one]
        rw [intervalIntegral.integral_const, sub_zero, mul_star_self_eq_norm_sq, Complex.real_smul,
          Complex.ofReal_mul]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_; dsimp only [P, uT]
        rw [intervalIntegral.integral_const_mul,
          integral_exp_log_div hm1 (Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2).1
            (Finset.mem_erase.mp hn).1.symm T]; simp only [Complex.star_def, map_mul]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Complex.ofReal_sum,
      ← Finset.mul_sum, add_sub_cancel_left, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_div _ _ _
  have hnorm := congrArg norm hcast_int
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] at hnorm; rw [hnorm]
  exact (norm_sub_le _ _).trans ((add_le_add (hHilb N uT) (hHilb N a)).trans_eq (by
    rw [show ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖uT n‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2 from Finset.sum_congr rfl fun n hn ↦ by
      dsimp only [uT]; rw [norm_mul, norm_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1, mul_one]]
    ring))

/-- **Mean-Value Theorem for Convergent Dirichlet Series**
(H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) **8**
(1974), 73–82): there exists an absolute constant `C₀ > 0` such that for every
sequence `a : ℕ → ℂ` with `a 0 = 0`, `Summable (fun n ↦ ‖a n‖)`, and
`Summable (fun n ↦ (n : ℝ) * ‖a n‖ ^ 2)`, and every `T : ℝ`,
`|(∫ t in 0..T, ‖∑' n, a n * n^{-i t}‖^2) - T * ∑' n, ‖a n‖^2| ≤ 2 C₀ * ∑' n, n * ‖a n‖^2`. -/
theorem exists_dirichlet_series_mean_value_sub_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a : ℕ → ℂ), a 0 = 0 →
      Summable (fun n : ℕ ↦ ‖a n‖) → Summable (fun n : ℕ ↦ (n : ℝ) * ‖a n‖ ^ 2) → ∀ T : ℝ,
        |(∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑' n : ℕ, ‖a n‖ ^ 2| ≤ 2 * C₀ * ∑' n : ℕ, (n : ℝ) * ‖a n‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hHilb⟩ := exists_hilbert_log_inequality
  refine ⟨C₀, hC₀, fun a ha0 hsum_a hsum_na T ↦ ?_⟩
  have hsum_sq : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
    hsum_na.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0]
      · exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr hn)
  set f : ℕ → ℝ → ℂ := fun n t ↦ a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hf_cont : ∀ n : ℕ, Continuous (f n) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show f 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [f, ha0]]; exact continuous_const
    · exact continuous_const.mul (continuous_natCast_cpow_neg_mul_I hn)
  have hf_norm : ∀ n t, ‖f n t‖ ≤ ‖a n‖ := fun n t ↦ (norm_mul_natCast_cpow_neg_mul_I ha0 n t).le
  set M : ℝ := ∑' n : ℕ, ‖a n‖
  have h_int_lim : Tendsto
      (fun N : ℕ ↦ ∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.range (N + 1), f n t‖ ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, f n t‖ ^ 2)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
      (Eventually.of_forall fun N ↦ Continuous.aestronglyMeasurable
        ((continuous_pow 2).comp (continuous_finsetSum _ fun n _ ↦ hf_cont n).norm))
      (Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun n _ ↦ hf_norm n t).trans
            (hsum_a.sum_le_tsum _ fun _ _ ↦ norm_nonneg _))) 2)
      intervalIntegrable_const (Filter.Eventually.of_forall fun t _ ↦
        ((((hsum_a.of_norm_bounded fun n ↦ hf_norm n t).hasSum.tendsto_sum_nat.comp
          (tendsto_add_atTop_nat 1)).norm).pow 2))
  refine le_of_tendsto_of_tendsto
    ((h_int_lim.sub
      ((hsum_sq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul T)).abs)
    ((hsum_na.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (2 * C₀))
    (Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  have hcons : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hrf : ∀ t : ℝ, ∑ n ∈ Finset.range (N + 1), f n t = ∑ n ∈ Finset.Icc 1 N, f n t :=
    fun t ↦ by rw [hcons, Finset.sum_insert (by simp)]; simp [f, ha0]
  simp_rw [hrf]; rw [hcons, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [ha0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    CharP.cast_eq_zero, zero_mul]
  exact dirichlet_poly_mean_value_sub_le hHilb N a T

/-! ## Conditional Prime-Power Error Bounds under the Riemann Hypothesis -/

private lemma sum_inv_Icc_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [Icc_add_one_eq_insert (by omega), Finset.sum_insert (by simp)]
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hr1_pos hr_pos)
      rw [inv_div, Real.log_div hr1_pos.ne' hr_pos.ne'] at h1
      have h2 : 1 - (r : ℝ) / ((r + 1 : ℕ) : ℝ) = 1 / ((r + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith [ih hr]

private lemma sum_zetaZerosInBox_sdiff_le {C₀ : ℝ}
    (hball : ∀ t : ℝ,
      ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4,
          RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤ C₀ * Real.log (|t| + 2))
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      2 * C₀ * Real.log ((k : ℝ) + 2) / (k : ℝ) := by
  set D := RiemannZeta.zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ)
  set Spos := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((k : ℝ) : ℂ) * Complex.I) 4
  set Sneg := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((-(k : ℝ) : ℝ) : ℂ) * Complex.I) 4
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hgt : ∀ ρ ∈ D, (k : ℝ) < |ρ.im| := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_sdiff.mp hρ).1
    by_contra hle; push Not at hle
    exact (Finset.mem_sdiff.mp hρ).2 (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
  have hterm : ∀ ρ ∈ D, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      (RiemannZeta.zetaZeroOrder ρ : ℝ) / (k : ℝ) := fun ρ hρ ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos
      ((hgt ρ hρ).le.trans (Complex.abs_im_le_norm ρ))
  have hcov : D ⊆ Spos ∪ Sneg := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him1⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_sdiff.mp hρ).1
    have him1' : |ρ.im| ≤ (k : ℝ) + 1 := him1.trans_eq (by push_cast; ring)
    have hgt' := hgt ρ hρ
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, Complex.one_re]) hζ
    have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
    have hmem_ball : ∀ t : ℝ, |ρ.im - t| ≤ 1 →
        ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4 := fun t ht ↦ by
      rw [RiemannZeta.mem_zetaZerosInClosedBall, Metric.mem_closedBall, dist_eq_norm]
      refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, hζ₁⟩
      have hre : |(ρ - ((2 : ℂ) + (t : ℂ) * Complex.I)).re| ≤ 2 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_self, add_zero, abs_le]; exact ⟨by linarith, by linarith⟩
      have him : |(ρ - ((2 : ℂ) + (t : ℂ) * Complex.I)).im| ≤ 1 := by
        simpa only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one,
          zero_add, add_zero] using ht
      linarith
    rcases le_or_gt 0 ρ.im with hnn | hneg
    · exact Finset.mem_union_left _ (hmem_ball k (by
        rw [abs_of_nonneg hnn] at hgt' him1'; rw [abs_le]; exact ⟨by linarith, by linarith⟩))
    · exact Finset.mem_union_right _ (hmem_ball (-(k : ℝ)) (by
        rw [abs_of_neg hneg] at hgt' him1'; rw [abs_le]; exact ⟨by linarith, by linarith⟩))
  have hsum_nat : ∑ ρ ∈ D, RiemannZeta.zetaZeroOrder ρ ≤
      (∑ ρ ∈ Spos, RiemannZeta.zetaZeroOrder ρ) + ∑ ρ ∈ Sneg, RiemannZeta.zetaZeroOrder ρ := by
    have := Finset.sum_union_inter (s₁ := Spos) (s₂ := Sneg) (f := RiemannZeta.zetaZeroOrder)
    have := Finset.sum_le_sum_of_subset (f := RiemannZeta.zetaZeroOrder) hcov; omega
  have hb1 := hball k; have hb2 := hball (-(k : ℝ))
  rw [abs_neg] at hb2; rw [abs_of_pos hk_pos] at hb1 hb2
  have hcast : ((∑ ρ ∈ D, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ Spos, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
        ((∑ ρ ∈ Sneg, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by exact_mod_cast hsum_nat
  rw [Nat.cast_sum] at hcast
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_div _ _ _).symm).trans
    (div_le_div_of_nonneg_right (by linarith) hk_pos.le)

private lemma exists_sum_zetaZeroOrder_div_norm_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T' : ℝ, 2 ≤ T' →
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        C₁ * (Real.log T') ^ 2 := by
  obtain ⟨C₀, hC₀, hball⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  set S₁ : ℝ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    rw [div_lt_iff₀ zero_lt_two, ← Real.exp_lt_exp, show Real.log 2 * 2 = Real.log 2 + Real.log 2
      by ring, Real.exp_add, Real.exp_log zero_lt_two]
    linarith [Real.exp_one_lt_d9]
  refine ⟨S₁ / (Real.log 2) ^ 2 + 24 * C₀ + 1, by positivity, fun T' hT' ↦ ?_⟩
  have hlogT'_ge : Real.log 2 ≤ Real.log T' := Real.log_le_log zero_lt_two hT'
  have hS₁_bd : S₁ ≤ (S₁ / (Real.log 2) ^ 2) * (Real.log T') ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlog2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlogT'_ge 2) hS₁_nn
  set K : ℕ := Nat.ceil T'
  have hT'_le_K : T' ≤ (K : ℝ) := Nat.le_ceil T'
  have hK_ge2 : 2 ≤ K := by exact_mod_cast (hT'.trans hT'_le_K)
  have hK_le : (K : ℝ) ≤ 2 * T' := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T')]
  have hbox_sub : RiemannZeta.zetaZerosInBox 0 T' ⊆ RiemannZeta.zetaZerosInBox 0 (K : ℝ) :=
    fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'_le_K⟩
  have hchain : ∀ n : ℕ, 1 ≤ n →
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (n : ℝ), (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        S₁ + ∑ k ∈ Finset.Icc 1 (n - 1), 2 * C₀ * Real.log ((k : ℝ) + 2) / (k : ℝ) := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [S₁]
      · have hsub_m : RiemannZeta.zetaZerosInBox 0 (m : ℝ) ⊆
            RiemannZeta.zetaZerosInBox 0 ((m + 1 : ℕ) : ℝ) := fun ρ hρ ↦ by
          obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
          exact RiemannZeta.mem_zetaZerosInBox.mpr
            ⟨hζ, hlo, hhi, him.trans (by exact_mod_cast Nat.le_succ m)⟩
        rw [← Finset.sum_sdiff hsub_m, Nat.add_sub_cancel,
          show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega)]
        linarith [ih hm, sum_zetaZerosInBox_sdiff_le hball hm]
  have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ 2 * T' := (Nat.cast_le.mpr (Nat.sub_le K 1)).trans hK_le
  have hharm : ∑ k ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (k : ℝ) ≤ 4 * Real.log T' :=
    (sum_inv_Icc_le_one_add_log (by omega)).trans
      ((add_le_add_right ((Real.log_le_log (Nat.cast_pos.mpr (by omega)) hKm1).trans
        (Real.log_mul zero_lt_two.ne' (by linarith)).le) 1).trans (by linarith))
  have hsum_slices : ∑ k ∈ Finset.Icc 1 (K - 1),
      2 * C₀ * Real.log ((k : ℝ) + 2) / (k : ℝ) ≤ 24 * C₀ * (Real.log T') ^ 2 := by
    have h1 : ∑ k ∈ Finset.Icc 1 (K - 1), 2 * C₀ * Real.log ((k : ℝ) + 2) / (k : ℝ) ≤
        (6 * C₀ * Real.log T') * ∑ k ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : (k : ℝ) ≤ (K : ℝ) - 1 := by
        have hcast : (k : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      have hcube : (k : ℝ) + 2 ≤ T' ^ (3 : ℕ) := by
        have : 0 ≤ (T' - 2) * (T' ^ 2 + 2 * T' + 2) := by positivity
        nlinarith
      have hlog_k : Real.log ((k : ℝ) + 2) ≤ 3 * Real.log T' :=
        (Real.log_le_log (by positivity) hcube).trans_eq (by rw [Real.log_pow]; ring)
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg k)
    have h6_nn : 0 ≤ 6 * C₀ * Real.log T' :=
      mul_nonneg (by positivity) (hlog2.le.trans hlogT'_ge)
    exact (h1.trans (mul_le_mul_of_nonneg_left hharm h6_nn)).trans_eq (by ring)
  have hpos_sq : 0 ≤ (Real.log T') ^ 2 := sq_nonneg _
  exact (((Finset.sum_le_sum_of_subset_of_nonneg hbox_sub fun _ _ _ ↦ by positivity).trans
    (hchain K (by omega))).trans (add_le_add hS₁_bd hsum_slices)).trans (by linarith)

/-- Chebyshev's prime-power function `ψ(u)` equals the finite sum
`∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Λ n`. -/
theorem chebyshev_psi_eq_sum_Icc (u : ℝ) :
    Chebyshev.psi u = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, show Finset.Icc 0 ⌊u⌋₊ = insert 0 (Finset.Icc 1 ⌊u⌋₊) by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

/-- **Conditional Chebyshev `ψ(u)` Bound under the Riemann Hypothesis**
(H. von Koch, *Sur la distribution des nombres premiers*, Acta Math. **24** (1901), 159–182):
assuming `RiemannHypothesis`, there exists an absolute constant `C > 0` such that for all
`u ≥ 1`, `|Chebyshev.psi u - u| ≤ C * u ^ (1 / 2 : ℝ) * (log (2 * u))^2`. -/
theorem exists_chebyshev_psi_sub_le_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      |Chebyshev.psi u - u| ≤ C * u ^ (1 / 2 : ℝ) * (Real.log (2 * u)) ^ 2 := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_zsum, hC_zsum, hzsum⟩ := exists_sum_zetaZeroOrder_div_norm_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_small : ℝ := ((Real.log 4 + 4) * 10 + 10) / (Real.log 2) ^ 2
  set C_big : ℝ := 4 * C_zsum + 3 * C_exp + (2 + 1 / (Real.log 2) ^ 2)
  have hC_small_nn : 0 ≤ C_small := by dsimp only [C_small]; positivity
  have hC_big_nn : 0 ≤ C_big := by dsimp only [C_big]; positivity
  refine ⟨C_small + C_big + 1, by positivity, fun x hx1 ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow]
  have hlog2x_ge : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log zero_lt_two (by linarith)
  have hlog2x_pos : 0 < Real.log (2 * x) := hlog2.trans_le hlog2x_ge
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  by_cases hx10 : x < 10
  · have hpsi_le : Chebyshev.psi x ≤ (Real.log 4 + 4) * 10 :=
      (Chebyshev.psi_le_const_mul_self (by linarith)).trans
        (mul_le_mul_of_nonneg_left hx10.le (by positivity))
    have habs : |Chebyshev.psi x - x| ≤ (Real.log 4 + 4) * 10 + 10 := by
      have := Chebyshev.psi_nonneg x; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hrhs : (Real.log 4 + 4) * 10 + 10 ≤ C_small * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
      dsimp only [C_small]; rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlog2)]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hlog2.le hlog2x_ge 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) hsqrt_ge1)) (by positivity)
    exact habs.trans (hrhs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)) (sq_nonneg _)))
  · push Not at hx10; set m : ℕ := ⌊x⌋₊
    have hm10 : 10 ≤ m := (Nat.le_floor_iff (by linarith)).mpr hx10
    have hm_r : (10 : ℝ) ≤ m := by exact_mod_cast hm10
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    set x₀ : ℝ := (m : ℝ) + 1 / 2
    have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
    have hx₀_le_2x : x₀ ≤ 2 * x := by dsimp only [x₀]; linarith
    have hx_sub_x₀ : |x - x₀| ≤ 1 := by
      have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      dsimp only [x₀]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hpsi_eq : Chebyshev.psi x₀ = Chebyshev.psi x := by
      have hfl : ⌊x₀⌋₊ = m := (Nat.floor_eq_iff (by positivity)).mpr
        ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      rw [Chebyshev.psi_eq_psi_coe_floor x₀, Chebyshev.psi_eq_psi_coe_floor x, hfl]
    set T : ℝ := Real.sqrt x₀
    have hT_ge2 : 2 ≤ T := by
      dsimp only [T]; rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by dsimp only [x₀]; norm_num; linarith)
    have hT1_le_m : T + 1 ≤ (m : ℝ) := by
      have hsq : T ^ 2 = (m : ℝ) + 1 / 2 := Real.sq_sqrt hx₀_pos.le
      nlinarith [Real.sqrt_nonneg x₀]
    obtain ⟨T', hT'lo, hT'hi, hexp_m⟩ := hexp T hT_ge2
    have hbd_m := hexp_m m (by omega) hT1_le_m
    set Z : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ
    have hsqrt_x₀ : Real.sqrt x₀ ≤ 2 * Real.sqrt x :=
      (Real.sqrt_le_sqrt hx₀_le_2x).trans ((Real.sqrt_mul zero_le_two x).le.trans
        (by gcongr; rw [Real.sqrt_le_left zero_le_two]; norm_num))
    have hZ_bd : ‖Z‖ ≤ 4 * C_zsum * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
      have hterm : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ ≤
            Real.sqrt x₀ * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := fun ρ hρ ↦ by
        obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        obtain ⟨_, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have hnot_triv : ¬∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
          rintro ⟨n, rfl⟩
          have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp [Complex.mul_re]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hlt1; linarith
        rw [norm_div, norm_mul, Complex.norm_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos, hRH ρ hζ hnot_triv hρ1, ← Real.sqrt_eq_rpow]
        ring_nf; exact le_rfl
      have hT'_le_2x : T' ≤ 2 * x := by
        have : Real.sqrt (2 * x) ≤ x := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
        linarith [Real.sqrt_le_sqrt hx₀_le_2x]
      have hlogT' : Real.log T' ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hT'_le_2x
      have hZ1 := ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
        (Finset.mul_sum _ _ _).symm
      have hZ2 := (mul_le_mul hsqrt_x₀ (hzsum T' (by linarith))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT' 2) hC_zsum.le) (by positivity))
      linarith [show 0 ≤ C_zsum * Real.sqrt x * (Real.log (2 * x)) ^ 2 by positivity]
    have hrem_bd : C_exp * (x₀ * (Real.log x₀) ^ 2 / T + Real.log x₀) ≤
        3 * C_exp * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
      have hdiv_T : x₀ / T = Real.sqrt x₀ := by
        dsimp only [T]
        rw [div_eq_iff (Real.sqrt_pos.mpr hx₀_pos).ne', ← sq, Real.sq_sqrt hx₀_pos.le]
      have hlogx₀ : Real.log x₀ ≤ Real.log (2 * x) := Real.log_le_log hx₀_pos hx₀_le_2x
      have h2 := mul_le_mul hsqrt_x₀ (pow_le_pow_left₀
        (Real.log_nonneg (by dsimp only [x₀]; linarith)) hlogx₀ 2) (sq_nonneg _) (by positivity)
      have hlog2x_ge1 : 1 ≤ Real.log (2 * x) :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
      have h3 : Real.log x₀ ≤ Real.sqrt x * (Real.log (2 * x)) ^ 2 :=
        (by linarith : Real.log x₀ ≤ 1 * Real.log (2 * x) * 1).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_ge1 hlog2x_pos.le)
            hlog2x_ge1 zero_le_one (by positivity)).trans_eq (by ring))
      rw [mul_div_right_comm, hdiv_T]; nlinarith
    have hpsi_x₀ : |Chebyshev.psi x₀ - x₀| ≤
        (4 * C_zsum + 3 * C_exp) * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
      have htri : ‖((Chebyshev.psi x₀ - x₀ : ℝ) : ℂ)‖ ≤
          ‖((Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z)‖ + ‖Z‖ := by
        simpa [Complex.ofReal_sub] using norm_sub_le ((Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z) Z
      rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith [hbd_m, hZ_bd, hrem_bd]
    have h1_bd : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hlog2)]
      exact (one_mul _).symm.le.trans (mul_le_mul hsqrt_ge1
        (pow_le_pow_left₀ hlog2.le hlog2x_ge 2) (sq_nonneg _) (Real.sqrt_nonneg x))
    have hpsi_x : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₀ - x₀| + |x - x₀| := by
      rw [← hpsi_eq, show Chebyshev.psi x₀ - x = (Chebyshev.psi x₀ - x₀) - (x - x₀) by ring]
      exact abs_sub _ _
    have hbig_le : |Chebyshev.psi x - x| ≤ C_big * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
      have : 0 ≤ Real.sqrt x * (Real.log (2 * x)) ^ 2 := by positivity
      refine (hpsi_x.trans (add_le_add hpsi_x₀ hx_sub_x₀)).trans ?_; dsimp only [C_big]; linarith
    exact hbig_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)) (sq_nonneg _))

/-- **Conditional Chebyshev `θ(u)` Bound under the Riemann Hypothesis**:
assuming `RiemannHypothesis`, there exists an absolute constant `C > 0` such that for all
`u ≥ 1`, `|Chebyshev.theta u - u| ≤ C * u ^ (1 / 2 : ℝ) * (log (2 * u))^2`. -/
theorem exists_chebyshev_theta_sub_le_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      |Chebyshev.theta u - u| ≤ C * u ^ (1 / 2 : ℝ) * (Real.log (2 * u)) ^ 2 := by
  obtain ⟨C_psi, hC_psi, hpsi⟩ := exists_chebyshev_psi_sub_le_of_riemannHypothesis hRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C_psi + 2 / Real.log 2, by positivity, fun x hx ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow]
  have hpsi_x : |Chebyshev.psi x - x| ≤ C_psi * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
    rw [Real.sqrt_eq_rpow]; exact hpsi x hx
  have hlogx_le : Real.log x ≤ (1 / Real.log 2) * (Real.log (2 * x)) ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2, sq]
    exact mul_le_mul (Real.log_le_log (by positivity) (by linarith))
      (Real.log_le_log zero_lt_two (by linarith)) hlog2.le (Real.log_nonneg (by linarith))
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    rw [show Chebyshev.theta x - x =
      (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) by ring]; exact abs_sub _ _
  calc |Chebyshev.theta x - x|
      ≤ C_psi * Real.sqrt x * (Real.log (2 * x)) ^ 2 + 2 * Real.sqrt x * Real.log x :=
        htri.trans (add_le_add hpsi_x (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx))
    _ ≤ C_psi * Real.sqrt x * (Real.log (2 * x)) ^ 2 +
          2 * Real.sqrt x * ((1 / Real.log 2) * (Real.log (2 * x)) ^ 2) := by gcongr
    _ = (C_psi + 2 / Real.log 2) * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by ring

private lemma sum_log_mul_vonMangoldt_eq {x : ℝ} :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) * Λ n =
      Real.log x * Chebyshev.psi x - ∫ t in Set.Ioc 1 x, t⁻¹ * Chebyshev.psi t := by
  have hint_inv : IntegrableOn (deriv Real.log) (Set.Icc 1 x) :=
    ((ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
      simp only [id_eq]; linarith [ht.1]).integrableOn_Icc).congr_fun
      (fun t _ ↦ (Real.deriv_log t).symm) measurableSet_Icc
  have hab := sum_mul_eq_sub_integral_mul₀ (c := fun n ↦ Λ n) (f := Real.log)
    ArithmeticFunction.map_zero x (fun t ht ↦ Real.differentiableAt_log (by linarith [ht.1]))
    hint_inv
  have hIcc0 : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, Real.log (k : ℝ) * Λ k =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (k : ℝ) * Λ k := by
    rw [show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    simp
  rw [← hIcc0, hab, ← Chebyshev.psi_eq_sum_Icc x]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
    rw [Real.deriv_log, Chebyshev.psi_eq_sum_Icc t]

/-- **Conditional Second-Power von Mangoldt Asymptotic under the Riemann Hypothesis**:
assuming `RiemannHypothesis`, there exists an absolute constant `C > 0` such that for all `u ≥ 1`,
`|(∑ n ∈ Icc 1 ⌊u⌋₊, (Λ n)^2) - (u * log u - u)| ≤ C * u ^ (1 / 2 : ℝ) * (log (2 * u))^3`. -/
theorem exists_sum_vonMangoldt_sq_sub_le_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u →
      |(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2) -
          (u * Real.log u - u)| ≤
        C * u ^ (1 / 2 : ℝ) * (Real.log (2 * u)) ^ 3 := by
  obtain ⟨C_psi, hC_psi, hpsi₀⟩ := exists_chebyshev_psi_sub_le_of_riemannHypothesis hRH
  have hpsi : ∀ t : ℝ, 1 ≤ t →
      |Chebyshev.psi t - t| ≤ C_psi * Real.sqrt t * (Real.log (2 * t)) ^ 2 := fun t ht ↦ by
    rw [Real.sqrt_eq_rpow]; exact hpsi₀ t ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(1 + 2 / Real.log 2) * C_psi + 2 / Real.log 2 + 1 / (Real.log 2) ^ 3 + 1,
    by positivity, fun x hx ↦ ?_⟩
  rw [← Real.sqrt_eq_rpow]
  have hlog2x_ge : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log zero_lt_two (by linarith)
  have hlog2x_pos : 0 < Real.log (2 * x) := hlog2.trans_le hlog2x_ge
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogx_le : Real.log x ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsq_le_cube : (Real.log (2 * x)) ^ 2 ≤ (1 / Real.log 2) * (Real.log (2 * x)) ^ 3 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2]
    exact (mul_le_mul_of_nonneg_left hlog2x_ge (sq_nonneg _)).trans_eq (by ring)
  have hprime_pow_diff :
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n) ^ 2) - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) * Λ n| ≤
        (2 / Real.log 2) * Real.sqrt x * (Real.log (2 * x)) ^ 3 := by
    have hterm_nn : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 0 ≤ Real.log (n : ℝ) * Λ n - (Λ n) ^ 2 := fun n _ ↦ by
      rw [sq, ← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr ArithmeticFunction.vonMangoldt_le_log)
        ArithmeticFunction.vonMangoldt_nonneg
    have hterm_le : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        Real.log (n : ℝ) * Λ n - (Λ n) ^ 2 ≤ Real.log x * (if ¬n.Prime then Λ n else 0) :=
      fun n hn ↦ by
        by_cases hp : n.Prime
        · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sq]
        · simp only [hp, not_false_eq_true, ↓reduceIte]
          have hn_le : (n : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
          exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1) hn_le)
            ArithmeticFunction.vonMangoldt_nonneg)
    rw [abs_sub_comm, ← Finset.sum_sub_distrib, abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
    have hlog_sq_le : (Real.log x) ^ 2 ≤ (1 / Real.log 2) * (Real.log (2 * x)) ^ 3 :=
      (pow_le_pow_left₀ hlogx_nn hlogx_le 2).trans hsq_le_cube
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log (n : ℝ) * Λ n - (Λ n) ^ 2)
        ≤ Real.log x * (Chebyshev.psi x - Chebyshev.theta x) :=
          (Finset.sum_le_sum hterm_le).trans_eq (by
            rw [← Finset.mul_sum, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter,
              show Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ by ext n; simp; omega])
      _ ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 :=
          (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx) hlogx_nn).trans_eq (by ring)
      _ ≤ (2 / Real.log 2) * Real.sqrt x * (Real.log (2 * x)) ^ 3 :=
          (by gcongr : _ ≤ 2 * Real.sqrt x * (_ * _)).trans_eq (by ring)
  have habel_err :
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) * Λ n) - (x * Real.log x - x)| ≤
        ((1 + 2 / Real.log 2) * C_psi + 1 / (Real.log 2) ^ 3) *
          Real.sqrt x * (Real.log (2 * x)) ^ 3 := by
    have hint_psi : IntegrableOn (fun t : ℝ ↦ t⁻¹ * Chebyshev.psi t) (Set.Ioc 1 x) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, Λ k) (Set.Icc 1 x) :=
        integrableOn_mul_sum_Icc (fun k ↦ Λ k) zero_le_one
          ((ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
            simp only [id_eq]; linarith [ht.1]).integrableOn_Icc)
      exact (h1.congr_fun (fun t _ ↦ by rw [Chebyshev.psi_eq_sum_Icc]) measurableSet_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hsub_int : (∫ t in Set.Ioc 1 x, t⁻¹ * Chebyshev.psi t) - (x - 1) =
        ∫ t in Set.Ioc 1 x, t⁻¹ * (Chebyshev.psi t - t) := by
      rw [← show ∫ t in Set.Ioc 1 x, (1 : ℝ) = x - 1 by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hx],
        ← integral_sub hint_psi (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [mul_sub, inv_mul_cancel₀ (by linarith [ht.1] : t ≠ 0)]
    have hid_sub : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) * Λ n) - (x * Real.log x - x) =
        Real.log x * (Chebyshev.psi x - x) -
          (∫ t in Set.Ioc 1 x, t⁻¹ * (Chebyshev.psi t - t)) + 1 := by
      rw [sum_log_mul_vonMangoldt_eq]; linarith
    have hint_err_bd : |∫ t in Set.Ioc 1 x, t⁻¹ * (Chebyshev.psi t - t)| ≤
        (2 / Real.log 2) * C_psi * Real.sqrt x * (Real.log (2 * x)) ^ 3 := by
      have hcont_isqrt : ContinuousOn (fun t : ℝ ↦ 1 / Real.sqrt t) (Set.Icc 1 x) :=
        continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
          (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
      have hint_isqrt : ∫ t in Set.Ioc 1 x, 1 / Real.sqrt t = 2 * Real.sqrt x - 2 := by
        rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hx] at ht; have ht_pos : 0 < t := by linarith [ht.1]
            exact ((Real.hasDerivAt_sqrt ht_pos.ne').const_mul 2).congr_deriv
              (by field_simp [(Real.sqrt_pos.mpr ht_pos).ne']))
          (hcont_isqrt.intervalIntegrable_of_Icc hx), Real.sqrt_one, mul_one]
      have hae_bd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 x)),
          ‖t⁻¹ * (Chebyshev.psi t - t)‖ ≤ C_psi * (Real.log (2 * x)) ^ 2 * (1 / Real.sqrt t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
        have hsqrt_div : t⁻¹ * Real.sqrt t = 1 / Real.sqrt t := by
          rw [inv_mul_eq_div, div_eq_div_iff ht_pos.ne' (Real.sqrt_pos.mpr ht_pos).ne', one_mul,
            ← sq, Real.sq_sqrt ht_pos.le]
        have hlogt : (Real.log (2 * t)) ^ 2 ≤ (Real.log (2 * x)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1]))
            (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])) 2
        exact ((mul_le_mul_of_nonneg_left (hpsi t ht.1.le) (inv_nonneg.mpr ht_pos.le)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogt
            (by positivity : 0 ≤ C_psi * Real.sqrt t)) (inv_nonneg.mpr ht_pos.le))).trans_eq
          (by rw [← hsqrt_div]; ring)
      rw [← Real.norm_eq_abs]
      exact (((norm_integral_le_of_norm_le
        ((hcont_isqrt.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
        hae_bd).trans_eq (by rw [integral_const_mul, hint_isqrt])).trans
        (by nlinarith [sq_nonneg (Real.log (2 * x))] :
          _ ≤ 2 * C_psi * Real.sqrt x * (Real.log (2 * x)) ^ 2)).trans
        ((mul_le_mul_of_nonneg_left hsq_le_cube (by positivity)).trans_eq (by ring))
    have hterm1 : |Real.log x * (Chebyshev.psi x - x)| ≤
        C_psi * Real.sqrt x * (Real.log (2 * x)) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hlogx_nn]
      exact (mul_le_mul hlogx_le (hpsi x hx) (abs_nonneg _) hlog2x_pos.le).trans_eq (by ring)
    have h1_le : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 3) * Real.sqrt x * (Real.log (2 * x)) ^ 3 := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div, one_le_div (pow_pos hlog2 3)]
      exact (one_mul _).symm.le.trans (mul_le_mul hsqrt_ge1
        (pow_le_pow_left₀ hlog2.le hlog2x_ge 3) (pow_nonneg hlog2.le 3) (Real.sqrt_nonneg x))
    rw [hid_sub]
    have := abs_sub (Real.log x * (Chebyshev.psi x - x))
      (∫ t in Set.Ioc 1 x, t⁻¹ * (Chebyshev.psi t - t))
    exact ((abs_add_le _ (1 : ℝ)).trans (by rw [abs_one]; linarith)).trans
      ((add_le_add (add_le_add hterm1 hint_err_bd) h1_le).trans_eq (by ring))
  rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n) ^ 2) - (x * Real.log x - x) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n) ^ 2) - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) * Λ n) +
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) * Λ n) - (x * Real.log x - x)) by ring]
  have : 0 ≤ Real.sqrt x * (Real.log (2 * x)) ^ 3 := by positivity
  exact (abs_add_le _ _).trans ((add_le_add hprime_pow_diff habel_err).trans (by linarith))

end RiemannZeta.PairCorrelation

end
