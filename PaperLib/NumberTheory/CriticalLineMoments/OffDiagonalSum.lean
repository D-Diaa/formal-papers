/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.GaussianCutoff

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Off-Diagonal Oscillatory Integral and Double-Sum Estimate

This module bounds the time-integrated off-diagonal Dirichlet series terms arising in the
Gaussian-Mellin second-moment decomposition of $\lvert \zeta(1/2 + it) \rvert^2$:

1. Integration by parts on $\int_{10}^T (n/m)^{it} \Phi(2\pi mn / t)\,dt$ for $1 \le m < n$,
   exploiting nonnegativity and monotonicity of $t \mapsto \Phi(2\pi mn / t)$ to avoid any
   logarithmic loss in the cutoff derivative integral.
2. Splitting $1 \le m < n$ into far off-diagonal ($n \ge 2m$) and near-diagonal ($m < n < 2m$)
   regimes to establish the $O(T^{1/2}\log T)$ double-sum bound and interchange summation with
   integration over $[10, T]$.

## Main declarations

- `RiemannZeta.offDiagonalCutoffTerm`: individual off-diagonal $(p.1 < p.2)$ smoothed Dirichlet
  term at height $t$.
- `RiemannZeta.continuousOn_tsum_offDiagonalCutoffTerm`: continuity of the off-diagonal double
  sum on $[10, \infty)$.
- `RiemannZeta.exists_norm_integral_tsum_offDiagonalCutoffTerm_le`: $O(T^{1/2}\log T)$ bound on
  the $[10, T]$ integral of `∑' p, offDiagonalCutoffTerm p t`.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open PaperLib.RiemannZeta (gaussianCutoff hasDerivAt_gaussianCutoff_re
  gaussianCutoff_eq_ofReal_re re_gaussianCutoff_nonneg exists_re_gaussianCutoff_le)

namespace RiemannZeta

/-! ### 1. Oscillatory Integration by Parts for Monotone Cutoff Weights -/

private lemma norm_oscillatory_cutoff_integral_le {C_Φ : ℝ}
    (hΦ_bd : ∀ u : ℝ, 0 < u → (gaussianCutoff u).re ≤ C_Φ * min 1 (u ^ (-2 : ℝ)))
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) {T : ℝ} (hT : 10 ≤ T) :
    ‖∫ t in (10 : ℝ)..T,
        (((n : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          gaussianCutoff (2 * Real.pi * ((m : ℝ) * (n : ℝ)) / t)‖ ≤
      2 * C_Φ * min 1 ((T / ((m : ℝ) * (n : ℝ))) ^ 2) / Real.log ((n : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmn_gt1 : 1 < (n : ℝ) / (m : ℝ) := (one_lt_div hm_pos).mpr (Nat.cast_lt.mpr hmn)
  set ω : ℝ := Real.log ((n : ℝ) / (m : ℝ))
  have hω_pos : 0 < ω := Real.log_pos hmn_gt1
  have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_pos.ne')
  set K : ℝ := 2 * Real.pi * ((m : ℝ) * (n : ℝ))
  have hK_pos : 0 < K := by positivity
  let g : ℝ → ℝ := fun t ↦ (gaussianCutoff (K / t)).re
  let g' : ℝ → ℝ := fun t ↦ (2 * √Real.pi * t)⁻¹ * Real.exp (-(Real.log (K / t) ^ 2 / 4))
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have hu_pos : 0 < K / t := div_pos hK_pos ht
    have hd_u : HasDerivAt (fun s : ℝ ↦ K / s) (-(K / t ^ 2)) t := by
      simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv ht.ne').const_mul K
    have hd_comp := (hasDerivAt_gaussianCutoff_re hu_pos).comp t hd_u
    refine hd_comp.congr_deriv ?_
    dsimp only [g']
    field_simp [ht.ne', hK_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hg_cont : ContinuousOn g (Set.uIcc 10 T) := by
    rw [Set.uIcc_of_le hT]
    exact fun t ht ↦ (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.uIcc 10 T) := by
    rw [Set.uIcc_of_le hT]
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun t (ht : t ∈ Set.Icc 10 T) ↦ ?_)
      (Real.continuous_exp.comp_continuousOn ?_)
    · have : 0 < t := by linarith [ht.1]
      positivity
    · refine (((Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
        fun t (ht : t ∈ Set.Icc 10 T) ↦ ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t))
        fun t (ht : t ∈ Set.Icc 10 T) ↦ ?_).pow 2).div_const 4).neg
      have : 0 < t := by linarith [ht.1]
      exact (div_pos hK_pos this).ne'
  have hint_congr : (∫ t in (10 : ℝ)..T,
      (((n : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) * gaussianCutoff (K / t)) =
      ∫ t in (10 : ℝ)..T,
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (g t : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    rw [← gaussianCutoff_eq_ofReal_re (div_pos hK_pos ht_pos)]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hm_pos).ne'),
      ← Complex.ofReal_log (div_pos hn_pos hm_pos).le]
    congr 1; dsimp only [ω]; ring
  rw [hint_congr]
  let P : ℝ → ℂ := fun t ↦
    (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) * (g t : ℂ)
  have hP_deriv : ∀ t ∈ Set.uIcc (10 : ℝ) T,
      HasDerivAt P
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (g t : ℂ) +
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) *
            (g' t : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))
    have hd_e : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) / (Complex.I * (ω : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
      refine (hd_lin.cexp.div_const (Complex.I * (ω : ℂ))).congr_deriv ?_
      field_simp [hIω_ne, Complex.ofReal_ne_zero.mpr hω_pos.ne']
    exact hd_e.mul (hg_deriv t ht_pos).ofReal_comp
  have hint_f : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (g t : ℂ)) volume 10 T :=
    ((by fun_prop : Continuous _).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hg_cont)).intervalIntegrable
  have hint_rem : IntervalIntegrable
      (fun t : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) *
        (g' t : ℂ)) volume 10 T :=
    ((by fun_prop : Continuous _).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hg'_cont)).intervalIntegrable
  have hftc_P := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint_f.add hint_rem)
  rw [intervalIntegral.integral_add hint_f hint_rem] at hftc_P
  have hibp : (∫ t in (10 : ℝ)..T,
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (g t : ℂ)) =
      P T - P 10 - ∫ t in (10 : ℝ)..T,
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) *
          (g' t : ℂ) := by
    linear_combination hftc_P
  rw [hibp]
  have hnorm_e : ∀ t : ℝ, ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = (((ω * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_Iω : ‖Complex.I * (ω : ℂ)‖ = ω := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
  have hgT_nn : 0 ≤ g T := re_gaussianCutoff_nonneg (div_pos hK_pos (by linarith))
  have hg10_nn : 0 ≤ g 10 := re_gaussianCutoff_nonneg (div_pos hK_pos (by norm_num))
  have hPT : ‖P T‖ = g T / ω := by
    dsimp only [P]; rw [norm_mul, norm_div, hnorm_e, hnorm_Iω, Complex.norm_real,
      Real.norm_of_nonneg hgT_nn]; ring
  have hP10 : ‖P 10‖ = g 10 / ω := by
    dsimp only [P]; rw [norm_mul, norm_div, hnorm_e, hnorm_Iω, Complex.norm_real,
      Real.norm_of_nonneg hg10_nn]; ring
  have hrem_norm : ‖∫ t in (10 : ℝ)..T,
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) * (g' t : ℂ)‖ ≤
      (g T - g 10) / ω := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t : ℝ ↦
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) * (g' t : ℂ))
      hT (Eventually.of_forall fun t ht ↦ by
        have hg'_nn : 0 ≤ g' t := by
          have : 0 < t := by linarith [ht.1]
          dsimp only [g']; positivity
        rw [norm_mul, norm_div, hnorm_e, hnorm_Iω, Complex.norm_real,
          Real.norm_of_nonneg hg'_nn]
        exact le_of_eq (by ring : 1 / ω * g' t = g' t / ω))
      ((hg'_cont.div_const ω).intervalIntegrable (μ := volume))
    have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by rw [Set.uIcc_of_le hT] at ht; exact hg_deriv t (by linarith [ht.1]))
      hg'_cont.intervalIntegrable
    rw [intervalIntegral.integral_div, hftc_g] at hle
    exact hle
  have hgT_le : g T ≤ C_Φ * min 1 ((T / ((m : ℝ) * (n : ℝ))) ^ 2) := by
    have hC_nn : 0 ≤ C_Φ := by
      have := (re_gaussianCutoff_nonneg zero_lt_one).trans (hΦ_bd 1 zero_lt_one)
      rw [Real.one_rpow, min_self, mul_one] at this; exact this
    have huT_pos : 0 < K / T := div_pos hK_pos (by linarith)
    have h1 := hΦ_bd (K / T) huT_pos
    have hmin_le : min 1 ((K / T) ^ (-2 : ℝ)) ≤ min 1 ((T / ((m : ℝ) * (n : ℝ))) ^ 2) := by
      refine min_le_min_left 1 ?_
      have hinv_eq : (K / T) ^ (-2 : ℝ) = (T / K) ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg huT_pos.le,
          Real.rpow_natCast, ← inv_pow, inv_div]
      rw [hinv_eq]
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hTK : T / K ≤ T / ((m : ℝ) * (n : ℝ)) := by
        dsimp only [K]
        exact div_le_div_of_nonneg_left (by linarith) (mul_pos hm_pos hn_pos)
          (le_mul_of_one_le_left (mul_pos hm_pos hn_pos).le h2pi_ge1)
      exact pow_le_pow_left₀ (by positivity) hTK 2
    exact h1.trans (mul_le_mul_of_nonneg_left hmin_le hC_nn)
  have htri : ‖P T - P 10 - ∫ t in (10 : ℝ)..T,
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) * (g' t : ℂ)‖ ≤
      ‖P T‖ + ‖P 10‖ + ‖∫ t in (10 : ℝ)..T,
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) * (g' t : ℂ)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  calc ‖P T - P 10 - ∫ t in (10 : ℝ)..T,
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))) * (g' t : ℂ)‖
      ≤ g T / ω + g 10 / ω + (g T - g 10) / ω := by
        linarith [htri, hPT, hP10, hrem_norm]
    _ = (2 * g T) / ω := by ring
    _ ≤ (2 * (C_Φ * min 1 ((T / ((m : ℝ) * (n : ℝ))) ^ 2))) / ω :=
        div_le_div_of_nonneg_right (by linarith) hω_pos.le
    _ = 2 * C_Φ * min 1 ((T / ((m : ℝ) * (n : ℝ))) ^ 2) / ω := by ring

/-! ### 2. Finite Harmonic, Inverse-Square-Root, and Power-Tail Sum Bounds -/

private lemma sum_range_inv_succ_le (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
      have hk_pos_r : (0 : ℝ) < k := by linarith
      have hmax_k : max (k : ℝ) 1 = (k : ℝ) := max_eq_left hk1
      have hmax_succ : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        push_cast; exact max_eq_left (by linarith)
      rw [hmax_k] at ih
      rw [hmax_succ]
      have hstep : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos_r)
        rw [inv_div, Real.log_div (by positivity) hk_pos_r.ne'] at h1
        have hsub : 1 - (k : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := by
          field_simp; ring
        linarith
      linarith

private lemma sum_range_rpow_neg_half_le (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hstep : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * (√((k : ℝ) + 1) - √(k : ℝ)) := by
      have hrw : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (√((k : ℝ) + 1))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      rw [hrw]
      have hdiff : (√((k : ℝ) + 1) - √(k : ℝ)) * (√((k : ℝ) + 1) + √(k : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1), Real.sq_sqrt hk_nn]
      have hsum_le : √((k : ℝ) + 1) + √(k : ℝ) ≤ 2 * √((k : ℝ) + 1) := by
        linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ k + 1)]
      have hpos : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [Real.sqrt_nonneg k]
    linarith

private lemma sum_range_add_rpow_neg_le {p : ℝ} (hp : 1 < p) {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((K + 1 + j : ℕ) : ℝ) ^ (-p)) ≤
      (1 / (p - 1)) * (K : ℝ) ^ (1 - p) := by
  have hterm_le : ∀ j < N,
      ((K + 1 + j : ℕ) : ℝ) ^ (-p) ≤
        ∫ x in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), x ^ (-p) := by
    intro j _
    have hab : ((K + j : ℕ) : ℝ) ≤ ((K + (j + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hconst : ((K + 1 + j : ℕ) : ℝ) ^ (-p) =
        ∫ _ in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), ((K + 1 + j : ℕ) : ℝ) ^ (-p) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have h1 : ((K + (j + 1) : ℕ) : ℝ) - ((K + j : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [h1, one_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun x hx ↦ ?_
    · refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab] at hx
      have : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
      simp only [id_eq]; exact ne_of_gt (by linarith [hx.1])
    · have hx_pos : 0 < x := by
        have : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
        linarith [hx.1]
      have hx_le : x ≤ ((K + 1 + j : ℕ) : ℝ) := by
        have heq : K + 1 + j = K + (j + 1) := by omega
        rw [heq]; exact hx.2
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
  have hsum_int : (∑ j ∈ Finset.range N,
      ∫ x in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), x ^ (-p)) =
      ∫ x in (K : ℝ)..((K + N : ℕ) : ℝ), x ^ (-p) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ ((K + j : ℕ) : ℝ)) (n := N) (f := fun x : ℝ ↦ x ^ (-p)) (μ := volume)
      fun j _ ↦ by
        refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ _)] at hx
        have : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
        simp only [id_eq]; exact ne_of_gt (by linarith [hx.1])
    simpa using hadj
  have heval : (∫ x in (K : ℝ)..((K + N : ℕ) : ℝ), x ^ (-p)) ≤
      (1 / (p - 1)) * (K : ℝ) ^ (1 - p) := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right K N)] at h0
      have : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      linarith [h0.1]⟩)]
    have h1p : -p + 1 = 1 - p := by ring
    rw [h1p]
    have hneg : 1 - p < 0 := by linarith
    have hKN_nn : 0 ≤ (((K + N : ℕ) : ℝ)) ^ (1 - p) := by positivity
    rw [div_eq_mul_inv, show (1 - p)⁻¹ = -(1 / (p - 1)) by rw [← neg_sub p 1, inv_neg, one_div]]
    nlinarith [one_div_pos.mpr (sub_pos.mpr hp)]
  exact (Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_range.mp hj)).trans
    (hsum_int.trans_le heval)

private lemma sum_range_ite_ge_rpow_neg_le {p : ℝ} (hp : 1 < p) {K : ℕ} (hK : 1 ≤ K) (B : ℕ) :
    (∑ k ∈ Finset.range B, if K ≤ k then ((k : ℝ) + 1) ^ (-p) else 0) ≤
      (1 / (p - 1)) * (K : ℝ) ^ (1 - p) := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range B).filter (K ≤ ·) ⊆ (Finset.range B).image (K + ·) := by
    intro k hk
    obtain ⟨hkB, hKk⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkB
    exact Finset.mem_image.mpr ⟨k - K, Finset.mem_range.mpr (by omega), by omega⟩
  have himg : (∑ k ∈ (Finset.range B).image (K + ·), ((k : ℝ) + 1) ^ (-p)) =
      ∑ j ∈ Finset.range B, ((K + 1 + j : ℕ) : ℝ) ^ (-p) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : ((K + j : ℕ) : ℝ) + 1 = ((K + 1 + j : ℕ) : ℝ) := by push_cast; ring
    rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (himg.trans_le (sum_range_add_rpow_neg_le hp hK B))

/-! ### 3. Far Off-Diagonal and Near-Diagonal Finite Double-Sum Bounds -/

private lemma inner_far_offDiagonal_le {T : ℝ} (hT : 10 ≤ T) (B m : ℕ) :
    (∑ n ∈ Finset.range B,
      if 2 * (m + 1) ≤ n + 1 then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
    (1 / Real.log 2) *
      ((if m < ⌊T⌋₊ then 2 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) +
        (if m ≤ ⌊√T⌋₊ then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
          else 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht_pos : 0 < T := by linarith
  set M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast Nat.succ_pos m
  have hlog_step : ∀ n ∈ Finset.range B,
      (if 2 * M ≤ n + 1 then
        ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / (M : ℝ))
      else 0) ≤
      (1 / Real.log 2) *
        (if 2 * M ≤ n + 1 then
          ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)
        else 0) := by
    intro n _
    split_ifs with h2M
    · have hdiv2 : (2 : ℝ) ≤ ((n : ℝ) + 1) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]; exact_mod_cast h2M
      have hlog_ge : Real.log 2 ≤ Real.log (((n : ℝ) + 1) / (M : ℝ)) :=
        Real.log_le_log two_pos hdiv2
      calc ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2) /
            Real.log (((n : ℝ) + 1) / (M : ℝ))
          = (((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)) *
              (Real.log (((n : ℝ) + 1) / (M : ℝ)))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)) *
              (Real.log 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hlog2 hlog_ge) (by positivity)
        _ = (1 / Real.log 2) *
              (((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)) := by ring
    · simp
  have hsum_log : (∑ n ∈ Finset.range B,
      if 2 * M ≤ n + 1 then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
      (1 / Real.log 2) * ∑ n ∈ Finset.range B,
        if 2 * M ≤ n + 1 then
          ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hm_eq : ((m : ℝ) + 1) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [hm_eq]
    exact hlog_step n hn
  refine hsum_log.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let K_M : ℕ := max (2 * M - 1) ⌊T / (M : ℝ)⌋₊
  have hKM_ge1 : 1 ≤ K_M := le_trans (by omega : 1 ≤ 2 * M - 1) (le_max_left _ _)
  have hsplit_n : ∀ n : ℕ,
      (if 2 * M ≤ n + 1 then
        ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)
      else 0) ≤
      (if n < ⌊T / (M : ℝ)⌋₊ then
        (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0) +
      (if K_M ≤ n then
        T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0) := by
    intro n
    split_ifs with h1 h2 h3 h3
    · have hmul_rpow : ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) =
          (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow hM_pos.le (by positivity)
      have hle1 : ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2) ≤
          (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [hmul_rpow]; exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
      exact hle1.trans (le_add_of_nonneg_right (by positivity))
    · have hmul_rpow : ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) =
          (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow hM_pos.le (by positivity)
      rw [add_zero, hmul_rpow]
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    · rw [zero_add]
      have hmin : min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2) ≤
          T ^ 2 * (M : ℝ) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ) := by
        refine (min_le_right _ _).trans_eq ?_
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hM_pos.le,
          Real.rpow_neg hn1.le, Real.rpow_natCast, Real.rpow_natCast]
        field_simp [hM_pos.ne', hn1.ne']
      calc ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((T / ((M : ℝ) * ((n : ℝ) + 1))) ^ 2)
          ≤ ((M : ℝ) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              (T ^ 2 * (M : ℝ) ^ (-2 : ℝ) * ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = T ^ 2 * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-2 : ℝ)) *
              (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
            rw [Real.mul_rpow hM_pos.le (by positivity)]; ring
        _ = T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hM_pos, ← Real.rpow_add (by positivity)]; norm_num
    · exfalso
      have h2M_sub : 2 * M - 1 ≤ n := by omega
      exact h3 (max_le h2M_sub (not_lt.mp h2))
    all_goals positivity
  refine (Finset.sum_le_sum fun n _ ↦ hsplit_n n).trans ?_
  rw [Finset.sum_add_distrib]
  have hpart1 : (∑ n ∈ Finset.range B,
      if n < ⌊T / (M : ℝ)⌋₊ then
        (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0) ≤
      if m < ⌊T⌋₊ then 2 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0 := by
    split_ifs with hmT
    · have hsub : (∑ n ∈ Finset.range B,
          if n < ⌊T / (M : ℝ)⌋₊ then
            (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0) ≤
          ∑ n ∈ Finset.range ⌊T / (M : ℝ)⌋₊,
            (M : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
          fun _ _ _ ↦ by positivity
      refine hsub.trans ?_
      rw [← Finset.mul_sum]
      have hsqrt_le : √(⌊T / (M : ℝ)⌋₊ : ℝ) ≤ (T / (M : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
      calc (M : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ n ∈ Finset.range ⌊T / (M : ℝ)⌋₊, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
          ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * √(⌊T / (M : ℝ)⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_range_rpow_neg_half_le _) (by positivity)
        _ ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (T / (M : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * T ^ (1 / 2 : ℝ) * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Real.div_rpow ht_pos.le hM_pos.le, div_eq_mul_inv (T ^ (1 / 2 : ℝ)),
              ← Real.rpow_neg hM_pos.le]; ring
        _ = 2 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
            rw [← Real.rpow_add hM_pos, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
              Real.rpow_neg_one]; push_cast [M]; rfl
    · have hMT : T < (M : ℝ) := by
        have := Nat.lt_floor_add_one T
        have : (⌊T⌋₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_succ (not_lt.mp hmT)
        linarith
      have hfl0 : ⌊T / (M : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr ((div_lt_one hM_pos).mpr hMT)
      simp [hfl0]
  have hpart2 : (∑ n ∈ Finset.range B,
      if K_M ≤ n then
        T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0) ≤
      if m ≤ ⌊√T⌋₊ then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
        else 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) := by
    have hfac : (∑ n ∈ Finset.range B,
        if K_M ≤ n then
          T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0) =
        (T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ))) *
          ∑ n ∈ Finset.range B, if K_M ≤ n then ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    rw [hfac]
    have htail := sum_range_ite_ge_rpow_neg_le (by norm_num : (1 : ℝ) < 5 / 2) hKM_ge1 B
    rw [show (1 : ℝ) / (5 / 2 - 1) = 2 / 3 by norm_num,
      show (1 : ℝ) - 5 / 2 = -(3 / 2) by norm_num] at htail
    have hstep0 := mul_le_mul_of_nonneg_left htail
      (by positivity : 0 ≤ T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ)))
    split_ifs with hm_sq
    · have hKM_lb : T / (2 * (M : ℝ)) ≤ (K_M : ℝ) := by
        have h1 : T / (M : ℝ) < (⌊T / (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (⌊T / (M : ℝ)⌋₊ : ℝ) ≤ (K_M : ℝ) := by exact_mod_cast le_max_right _ _
        have h3 : (1 : ℝ) ≤ (K_M : ℝ) := Nat.one_le_cast.mpr hKM_ge1
        have hdiv2 : T / (2 * (M : ℝ)) = (T / (M : ℝ)) / 2 := by ring
        rw [hdiv2]; linarith
      have hKM_rpow : (K_M : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          (2 : ℝ) ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) * (M : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hKM_lb
          (by norm_num : -(3 / 2 : ℝ) ≤ 0)
        refine h1.trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          Real.mul_rpow two_pos.le hM_pos.le]
        ring
      have h2_32 : (2 / 3 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        norm_num at this; linarith
      have hT_alg : T ^ 2 * T ^ (-(3 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add ht_pos]; norm_num
      have hM_alg : (M : ℝ) ^ (-(5 / 2 : ℝ)) * (M : ℝ) ^ (3 / 2 : ℝ) = ((m : ℝ) + 1)⁻¹ := by
        rw [← Real.rpow_add hM_pos, show -(5 / 2 : ℝ) + 3 / 2 = -1 by norm_num,
          Real.rpow_neg_one]; push_cast [M]; rfl
      calc (T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ))) *
            (∑ n ∈ Finset.range B, if K_M ≤ n then ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0)
          ≤ (T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ))) *
              ((2 / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) *
                (M : ℝ) ^ (3 / 2 : ℝ))) :=
            hstep0.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hKM_rpow (by norm_num)) (by positivity))
        _ = ((2 / 3) * (2 : ℝ) ^ (3 / 2 : ℝ)) *
              ((T ^ 2 * T ^ (-(3 / 2 : ℝ))) *
                ((M : ℝ) ^ (-(5 / 2 : ℝ)) * (M : ℝ) ^ (3 / 2 : ℝ))) := by ring
        _ = ((2 / 3) * (2 : ℝ) ^ (3 / 2 : ℝ)) * (T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹) := by
            rw [hT_alg, hM_alg]
        _ ≤ 4 * (T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹) :=
            mul_le_mul_of_nonneg_right h2_32 (by positivity)
        _ = 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ := by ring
    · have hM_le_KM : (M : ℝ) ≤ (K_M : ℝ) := by
        exact_mod_cast le_trans (by omega : M ≤ 2 * M - 1) (le_max_left _ _)
      have hKM_rpow : (K_M : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (M : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hM_pos hM_le_KM (by norm_num)
      have hM_alg : (M : ℝ) ^ (-(5 / 2 : ℝ)) * (M : ℝ) ^ (-(3 / 2 : ℝ)) =
          ((m : ℝ) + 1) ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hM_pos, show -(5 / 2 : ℝ) + -(3 / 2) = -4 by norm_num]
        push_cast [M]; rfl
      calc (T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ))) *
            (∑ n ∈ Finset.range B, if K_M ≤ n then ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0)
          ≤ (T ^ 2 * (M : ℝ) ^ (-(5 / 2 : ℝ))) * ((2 / 3) * (M : ℝ) ^ (-(3 / 2 : ℝ))) :=
            hstep0.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hKM_rpow (by norm_num)) (by positivity))
        _ = (2 / 3) * T ^ 2 * ((M : ℝ) ^ (-(5 / 2 : ℝ)) * (M : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = (2 / 3) * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) := by rw [hM_alg]
        _ ≤ 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  exact add_le_add hpart1 hpart2

private lemma sum_far_offDiagonal_le {T : ℝ} (hT : 10 ≤ T) (B : ℕ) :
    (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
      if 2 * (m + 1) ≤ n + 1 then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
    (16 / Real.log 2) * (T ^ (1 / 2 : ℝ) * Real.log T) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  have hsqrt_ge3 : 3 ≤ √T := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_add1_le_T : √T + 1 ≤ T := by nlinarith [Real.sq_sqrt ht_pos.le, hsqrt_ge3]
  refine (Finset.sum_le_sum fun m _ ↦ inner_far_offDiagonal_le hT B m).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  -- Split second `ite` into `m ≤ ⌊√T⌋₊` and `⌊√T⌋₊ + 1 ≤ m`
  have hite_split : (∑ m ∈ Finset.range B,
      if m ≤ ⌊√T⌋₊ then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
      else 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ)) =
      (∑ m ∈ Finset.range B,
        if m < ⌊√T⌋₊ + 1 then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) +
      (∑ m ∈ Finset.range B,
        if ⌊√T⌋₊ + 1 ≤ m then 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m ≤ ⌊√T⌋₊
    · have h1 : m < ⌊√T⌋₊ + 1 := Nat.lt_succ_of_le hm
      have h2 : ¬ (⌊√T⌋₊ + 1 ≤ m) := not_le_of_gt h1
      simp [hm, h1, h2]
    · have h1 : ¬ (m < ⌊√T⌋₊ + 1) := fun h ↦ hm (Nat.le_of_lt_succ h)
      have h2 : ⌊√T⌋₊ + 1 ≤ m := by omega
      simp [hm, h1, h2]
  rw [hite_split]
  have hm1_le : (∑ m ∈ Finset.range B,
      if m < ⌊T⌋₊ then 2 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
      4 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    have hsub : (∑ m ∈ Finset.range B,
        if m < ⌊T⌋₊ then 2 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
        ∑ m ∈ Finset.range ⌊T⌋₊, 2 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
    refine hsub.trans ?_
    rw [← Finset.mul_sum]
    have hmax_le : max (⌊T⌋₊ : ℝ) 1 ≤ T := max_le (Nat.floor_le ht_pos.le) (by linarith)
    have hlog_le : 1 + Real.log (max (⌊T⌋₊ : ℝ) 1) ≤ 2 * Real.log T := by
      have := Real.log_le_log (by positivity) hmax_le
      linarith
    calc 2 * T ^ (1 / 2 : ℝ) * ∑ m ∈ Finset.range ⌊T⌋₊, ((m : ℝ) + 1)⁻¹
        ≤ 2 * T ^ (1 / 2 : ℝ) * (1 + Real.log (max (⌊T⌋₊ : ℝ) 1)) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_succ_le _) (by positivity)
      _ ≤ 2 * T ^ (1 / 2 : ℝ) * (2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring
  have hm2_le : (∑ m ∈ Finset.range B,
      if m < ⌊√T⌋₊ + 1 then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
      8 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    have hsub : (∑ m ∈ Finset.range B,
        if m < ⌊√T⌋₊ + 1 then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
        ∑ m ∈ Finset.range (⌊√T⌋₊ + 1), 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
    refine hsub.trans ?_
    rw [← Finset.mul_sum]
    have hmax_le : max ((⌊√T⌋₊ + 1 : ℕ) : ℝ) 1 ≤ T := by
      refine max_le ?_ (by linarith)
      push_cast
      linarith [Nat.floor_le (Real.sqrt_nonneg T)]
    have hlog_le : 1 + Real.log (max ((⌊√T⌋₊ + 1 : ℕ) : ℝ) 1) ≤ 2 * Real.log T := by
      have := Real.log_le_log (by positivity) hmax_le
      linarith
    calc 4 * T ^ (1 / 2 : ℝ) * ∑ m ∈ Finset.range (⌊√T⌋₊ + 1), ((m : ℝ) + 1)⁻¹
        ≤ 4 * T ^ (1 / 2 : ℝ) * (1 + Real.log (max ((⌊√T⌋₊ + 1 : ℕ) : ℝ) 1)) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_succ_le _) (by positivity)
      _ ≤ 4 * T ^ (1 / 2 : ℝ) * (2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 8 * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring
  have hm3_le : (∑ m ∈ Finset.range B,
      if ⌊√T⌋₊ + 1 ≤ m then 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) ≤
      4 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    let K_T : ℕ := ⌊√T⌋₊ + 1
    have hKT_ge1 : 1 ≤ K_T := by omega
    have hfac : (∑ m ∈ Finset.range B,
        if K_T ≤ m then 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) =
        4 * T ^ 2 * ∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    rw [hfac]
    have htail := sum_range_ite_ge_rpow_neg_le (by norm_num : (1 : ℝ) < 4) hKT_ge1 B
    rw [show (1 : ℝ) / (4 - 1) = 1 / 3 by norm_num,
      show (1 : ℝ) - 4 = -3 by norm_num] at htail
    have hKT_lb : T ^ (1 / 2 : ℝ) ≤ (K_T : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have := (Nat.lt_floor_add_one √T).le
      exact_mod_cast this
    have hKT_rpow : (K_T : ℝ) ^ (-3 : ℝ) ≤ T ^ (-(3 / 2 : ℝ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hKT_lb (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hT_alg : T ^ 2 * T ^ (-(3 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add ht_pos]; norm_num
    calc 4 * T ^ 2 * (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0)
        ≤ 4 * T ^ 2 * ((1 / 3) * T ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (htail.trans (mul_le_mul_of_nonneg_left hKT_rpow (by norm_num))) (by positivity)
      _ = (4 / 3) * (T ^ 2 * T ^ (-(3 / 2 : ℝ))) := by ring
      _ = (4 / 3) * T ^ (1 / 2 : ℝ) := by rw [hT_alg]
      _ ≤ 4 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
          nlinarith [Real.rpow_nonneg ht_pos.le (1 / 2 : ℝ)]
  calc (1 / Real.log 2) *
        ((∑ x ∈ Finset.range B,
            if x < ⌊T⌋₊ then 2 * T ^ (1 / 2 : ℝ) * ((x : ℝ) + 1)⁻¹ else 0) +
          ((∑ m ∈ Finset.range B,
              if m < ⌊√T⌋₊ + 1 then 4 * T ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) +
            ∑ m ∈ Finset.range B,
              if ⌊√T⌋₊ + 1 ≤ m then 4 * T ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) else 0))
      ≤ (1 / Real.log 2) * (16 * (T ^ (1 / 2 : ℝ) * Real.log T)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (16 / Real.log 2) * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring

private lemma inner_near_diagonal_le {T : ℝ} (hT : 10 ≤ T) (B m : ℕ) :
    (∑ n ∈ Finset.range B,
      if m < n ∧ n + 1 < 2 * (m + 1) then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
    2 * min 1 ((T / (((m : ℝ) + 1) ^ 2)) ^ 2) * (1 + Real.log ((m : ℝ) + 1)) := by
  have ht_pos : 0 < T := by linarith
  set M : ℝ := (m : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hpt : ∀ n : ℕ, m < n ∧ n + 1 < 2 * (m + 1) →
      (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * min 1 ((T / (M * ((n : ℝ) + 1))) ^ 2) /
        Real.log (((n : ℝ) + 1) / M) ≤
      2 * min 1 ((T / (M ^ 2)) ^ 2) * (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹ := by
    intro n ⟨hmn, hn2M⟩
    have hMn : M ≤ (n : ℝ) + 1 := by
      dsimp only [M]; exact_mod_cast Nat.le_of_lt (Nat.succ_lt_succ hmn)
    have hM2_le : M ^ 2 ≤ M * ((n : ℝ) + 1) := by nlinarith
    have hrpow_le : (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) ≤ M⁻¹ := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hM2_le (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le, Nat.cast_ofNat,
        show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
    have hmin_le : min 1 ((T / (M * ((n : ℝ) + 1))) ^ 2) ≤ min 1 ((T / (M ^ 2)) ^ 2) := by
      refine min_le_min_left 1 (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact div_le_div_of_nonneg_left ht_pos.le (by positivity) hM2_le
    set r : ℝ := ((n - (m + 1) : ℕ) : ℝ) + 1
    have hr_pos : 0 < r := by positivity
    have hr_eq : (n : ℝ) + 1 - M = r := by
      have hnat : n + 1 = (m + 1) + ((n - (m + 1)) + 1) := by omega
      have hc : (n : ℝ) + 1 = ((m : ℝ) + 1) + (((n - (m + 1) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hnat
      dsimp only [r, M]; linarith
    have hn_le_2M : (n : ℝ) + 1 ≤ 2 * M := by dsimp only [M]; exact_mod_cast hn2M.le
    have hlog_lb : r / (2 * M) ≤ Real.log (((n : ℝ) + 1) / M) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hM_pos)
      rw [inv_div] at h1
      have hsub : 1 - M / ((n : ℝ) + 1) = r / ((n : ℝ) + 1) := by
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn_ne]; linarith [hr_eq]
      rw [hsub] at h1
      exact (div_le_div_of_nonneg_left hr_pos.le (by positivity) hn_le_2M).trans h1
    have hinv_log : (Real.log (((n : ℝ) + 1) / M))⁻¹ ≤ 2 * M * r⁻¹ := by
      refine (inv_anti₀ (by positivity) hlog_lb).trans_eq ?_
      rw [inv_div, div_eq_mul_inv]
    calc (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * min 1 ((T / (M * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / M)
        = ((M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * (Real.log (((n : ℝ) + 1) / M))⁻¹) *
            min 1 ((T / (M * ((n : ℝ) + 1))) ^ 2) := by rw [div_eq_mul_inv]; ring
      _ ≤ (M⁻¹ * (2 * M * r⁻¹)) * min 1 ((T / (M ^ 2)) ^ 2) :=
          mul_le_mul (mul_le_mul hrpow_le hinv_log
            (inv_nonneg.mpr (Real.log_nonneg ((one_le_div hM_pos).mpr hMn))) (by positivity))
            hmin_le (by positivity) (by positivity)
      _ = 2 * min 1 ((T / (M ^ 2)) ^ 2) * r⁻¹ := by field_simp [hM_pos.ne']
  have hstep1 : (∑ n ∈ Finset.range B,
      if m < n ∧ n + 1 < 2 * (m + 1) then
        (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * min 1 ((T / (M * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / M)
      else 0) ≤
      (2 * min 1 ((T / (M ^ 2)) ^ 2)) *
        ∑ n ∈ Finset.range B,
          if m < n ∧ n + 1 < 2 * (m + 1) then (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    split_ifs with h
    · exact (hpt n h).trans_eq (by ring)
    · simp
  refine hstep1.trans ?_
  have hsum_j : (∑ n ∈ Finset.range B,
      if m < n ∧ n + 1 < 2 * (m + 1) then (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹ else 0) ≤
      ∑ j ∈ Finset.range m, ((j : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1)) ⊆
        (Finset.range m).image ((m + 1) + ·) := by
      intro n hn
      obtain ⟨_, hmn, hn2M⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_image.mpr ⟨n - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel_left]
  have hlog_M : 1 + Real.log (max (m : ℝ) 1) ≤ 1 + Real.log M := by
    have : max (m : ℝ) 1 ≤ M := max_le (by dsimp only [M]; linarith) (by dsimp only [M]; linarith)
    linarith [Real.log_le_log (by positivity) this]
  exact mul_le_mul_of_nonneg_left
    (hsum_j.trans ((sum_range_inv_succ_le m).trans hlog_M)) (by positivity)

private lemma sum_near_diagonal_le {T : ℝ} (hT : 10 ≤ T) (B : ℕ) :
    (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
      if m < n ∧ n + 1 < 2 * (m + 1) then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((T / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
    12 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
  have ht_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  have hsqrt_ge3 : 3 ≤ √T := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_add1_le_T : √T + 1 ≤ T := by nlinarith [Real.sq_sqrt ht_pos.le, hsqrt_ge3]
  refine (Finset.sum_le_sum fun m _ ↦ inner_near_diagonal_le hT B m).trans ?_
  let K_T : ℕ := ⌊√T⌋₊ + 1
  have hKT_ge1 : 1 ≤ K_T := by omega
  have hsplit_m : ∀ m : ℕ,
      2 * min 1 ((T / (((m : ℝ) + 1) ^ 2)) ^ 2) * (1 + Real.log ((m : ℝ) + 1)) ≤
      (if m < K_T then 4 * Real.log T else 0) +
      (if K_T ≤ m then
        4 * T ^ 2 * Real.log T * ((m : ℝ) + 1) ^ (-4 : ℝ) +
          2 * T ^ (3 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) := by
    intro m
    set M : ℝ := (m : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    by_cases hm : m < K_T
    · have hnot : ¬ (K_T ≤ m) := not_le_of_gt hm
      simp only [hm, hnot, ↓reduceIte, add_zero]
      have hm_le : m ≤ ⌊√T⌋₊ := Nat.le_of_lt_succ hm
      have hM_le_T : M ≤ T := by
        have h1 : (m : ℝ) ≤ (⌊√T⌋₊ : ℝ) := Nat.cast_le.mpr hm_le
        have h2 : (⌊√T⌋₊ : ℝ) ≤ √T := Nat.floor_le (Real.sqrt_nonneg T)
        dsimp only [M]; linarith
      have hlogM : 1 + Real.log M ≤ 2 * Real.log T := by
        linarith [Real.log_le_log hM_pos hM_le_T]
      have hmin1 : min 1 ((T / (M ^ 2)) ^ 2) ≤ 1 := min_le_left _ _
      nlinarith [Real.log_nonneg (by dsimp only [M]; linarith : (1 : ℝ) ≤ M)]
    · have hge : K_T ≤ m := not_lt.mp hm
      simp only [hm, hge, ↓reduceIte, zero_add]
      have hmin_rpow : min 1 ((T / (M ^ 2)) ^ 2) ≤ T ^ 2 * M ^ (-4 : ℝ) := by
        refine (min_le_right _ _).trans_eq ?_
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hM_pos.le,
          Real.rpow_natCast]
        field_simp [hM_pos.ne']
      have hlogM_ub : 1 + Real.log M ≤ 2 * Real.log T + T ^ (-(1 / 2 : ℝ)) * M := by
        have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr ht_pos
        have hlog_eq : Real.log M = Real.log √T + Real.log (M / √T) := by
          rw [← Real.log_mul hsqrt_pos.ne' (div_pos hM_pos hsqrt_pos).ne',
            mul_div_cancel₀ _ hsqrt_pos.ne']
        have hlog_sq : Real.log √T = (1 / 2) * Real.log T := by
          rw [Real.log_sqrt ht_pos.le]; ring
        have hlog_div : Real.log (M / √T) ≤ T ^ (-(1 / 2 : ℝ)) * M := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hM_pos hsqrt_pos)
          have h2 : M / √T = T ^ (-(1 / 2 : ℝ)) * M := by
            rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le, mul_comm]
          linarith
        linarith
      calc 2 * min 1 ((T / (M ^ 2)) ^ 2) * (1 + Real.log M)
          ≤ 2 * (T ^ 2 * M ^ (-4 : ℝ)) * (2 * Real.log T + T ^ (-(1 / 2 : ℝ)) * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmin_rpow zero_le_two) hlogM_ub
              (by linarith [Real.log_nonneg (by dsimp only [M]; linarith : (1 : ℝ) ≤ M)])
              (by positivity)
        _ = 4 * T ^ 2 * Real.log T * M ^ (-4 : ℝ) +
              2 * (T ^ 2 * T ^ (-(1 / 2 : ℝ))) * (M ^ (1 : ℝ) * M ^ (-4 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 4 * T ^ 2 * Real.log T * M ^ (-4 : ℝ) +
              2 * T ^ (3 / 2 : ℝ) * M ^ (-3 : ℝ) := by
            rw [← Real.rpow_natCast T 2, ← Real.rpow_add ht_pos,
              ← Real.rpow_add hM_pos]; norm_num
  refine (Finset.sum_le_sum fun m _ ↦ hsplit_m m).trans ?_
  rw [Finset.sum_add_distrib]
  have hp1 : (∑ m ∈ Finset.range B, if m < K_T then 4 * Real.log T else 0) ≤
      8 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    have hsub : (∑ m ∈ Finset.range B, if m < K_T then 4 * Real.log T else 0) ≤
        ∑ _ ∈ Finset.range K_T, 4 * Real.log T := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
    refine hsub.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hKT_le : (K_T : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
      have h1 : (⌊√T⌋₊ : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg T)
      have h2 : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      dsimp only [K_T]; push_cast; linarith
    calc (K_T : ℝ) * (4 * Real.log T)
        ≤ (2 * T ^ (1 / 2 : ℝ)) * (4 * Real.log T) :=
          mul_le_mul_of_nonneg_right hKT_le (by positivity)
      _ = 8 * (T ^ (1 / 2 : ℝ) * Real.log T) := by ring
  have hp2 : (∑ m ∈ Finset.range B,
      if K_T ≤ m then
        4 * T ^ 2 * Real.log T * ((m : ℝ) + 1) ^ (-4 : ℝ) +
          2 * T ^ (3 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) ≤
      4 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    have hrew : (∑ m ∈ Finset.range B,
        if K_T ≤ m then
          4 * T ^ 2 * Real.log T * ((m : ℝ) + 1) ^ (-4 : ℝ) +
            2 * T ^ (3 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) =
        (4 * T ^ 2 * Real.log T) *
          (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) +
        (2 * T ^ (3 / 2 : ℝ)) *
          (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    rw [hrew]
    have hKT_lb : T ^ (1 / 2 : ℝ) ≤ (K_T : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact_mod_cast (Nat.lt_floor_add_one √T).le
    have htail4 := sum_range_ite_ge_rpow_neg_le (by norm_num : (1 : ℝ) < 4) hKT_ge1 B
    rw [show (1 : ℝ) / (4 - 1) = 1 / 3 by norm_num, show (1 : ℝ) - 4 = -3 by norm_num] at htail4
    have hKT_3 : (K_T : ℝ) ^ (-3 : ℝ) ≤ T ^ (-(3 / 2 : ℝ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hKT_lb (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have htail3 := sum_range_ite_ge_rpow_neg_le (by norm_num : (1 : ℝ) < 3) hKT_ge1 B
    rw [show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num, show (1 : ℝ) - 3 = -2 by norm_num] at htail3
    have hKT_2 : (K_T : ℝ) ^ (-2 : ℝ) ≤ T ^ (-1 : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hKT_lb (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have h4_bound : (4 * T ^ 2 * Real.log T) *
        (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) ≤
        2 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
      have hT_alg : T ^ 2 * T ^ (-(3 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast T 2, ← Real.rpow_add ht_pos]; norm_num
      calc (4 * T ^ 2 * Real.log T) *
            (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0)
          ≤ (4 * T ^ 2 * Real.log T) * ((1 / 3) * T ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (htail4.trans (mul_le_mul_of_nonneg_left hKT_3 (by norm_num))) (by positivity)
        _ = (4 / 3) * ((T ^ 2 * T ^ (-(3 / 2 : ℝ))) * Real.log T) := by ring
        _ = (4 / 3) * (T ^ (1 / 2 : ℝ) * Real.log T) := by rw [hT_alg]
        _ ≤ 2 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
            nlinarith [mul_nonneg (Real.rpow_nonneg ht_pos.le (1 / 2 : ℝ))
              (zero_le_one.trans hlogT_ge1)]
    have h3_bound : (2 * T ^ (3 / 2 : ℝ)) *
        (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) ≤
        2 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
      have hT_alg : T ^ (3 / 2 : ℝ) * T ^ (-1 : ℝ) = T ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      calc (2 * T ^ (3 / 2 : ℝ)) *
            (∑ m ∈ Finset.range B, if K_T ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0)
          ≤ (2 * T ^ (3 / 2 : ℝ)) * ((1 / 2) * T ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (htail3.trans (mul_le_mul_of_nonneg_left hKT_2 (by norm_num))) (by positivity)
        _ = T ^ (3 / 2 : ℝ) * T ^ (-1 : ℝ) := by ring
        _ = T ^ (1 / 2 : ℝ) := hT_alg
        _ ≤ 2 * (T ^ (1 / 2 : ℝ) * Real.log T) := by
            nlinarith [Real.rpow_nonneg ht_pos.le (1 / 2 : ℝ)]
    linarith
  linarith

/-! ### 4. Off-Diagonal Smoothed Dirichlet Series and Time-Integral Interchange -/

/-- Individual off-diagonal $(p.1 < p.2)$ Gaussian-Mellin smoothed Dirichlet term at height $t$. -/
noncomputable def offDiagonalCutoffTerm (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  if p.1 < p.2 then
    (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
      gaussianCutoff (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t)
  else 0

/-- Definitional expansion of `RiemannZeta.offDiagonalCutoffTerm`. -/
theorem offDiagonalCutoffTerm_def (p : ℕ × ℕ) (t : ℝ) :
    offDiagonalCutoffTerm p t =
      if p.1 < p.2 then
        (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          gaussianCutoff (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t)
      else 0 :=
  rfl

private lemma summable_prod_rpow_neg_five_halves :
    Summable (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  refine summable_of_sum_le (fun _ ↦ by positivity) (c := 4) fun u ↦ ?_
  let B : ℕ := u.sup (fun p ↦ max p.1 p.2) + 1
  have hu_sub : u ⊆ Finset.range B ×ˢ Finset.range B := by
    intro p hp
    have hle : max p.1 p.2 ≤ u.sup (fun q ↦ max q.1 q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [B]; omega),
      Finset.mem_range.mpr (by dsimp only [B]; omega)⟩
  have h1d : (∑ m ∈ Finset.range B, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) ≤ 2 := by
    have hsplit : (∑ m ∈ Finset.range B, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) ≤
        1 + ∑ m ∈ Finset.range B, if 1 ≤ m then ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0 := by
      have hpt : ∀ m : ℕ, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤
          (if m = 0 then (1 : ℝ) else 0) +
            (if 1 ≤ m then ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0) := by
        intro m; rcases m with _ | m <;> simp
      refine (Finset.sum_le_sum fun m _ ↦ hpt m).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      split_ifs <;> linarith
    have htail := sum_range_ite_ge_rpow_neg_le (by norm_num : (1 : ℝ) < 5 / 2) le_rfl B
    rw [Nat.cast_one, Real.one_rpow] at htail
    linarith
  have hprod : (∑ p ∈ Finset.range B ×ˢ Finset.range B,
      ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) =
      (∑ m ∈ Finset.range B, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) ^ 2 := by
    rw [Finset.sum_product, sq]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  calc (∑ p ∈ u, ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ)))
      ≤ ∑ p ∈ Finset.range B ×ˢ Finset.range B,
          ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun _ _ _ ↦ by positivity
    _ = (∑ m ∈ Finset.range B, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) ^ 2 := hprod
    _ ≤ 2 ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h1d 2
    _ = 4 := by norm_num

private lemma norm_offDiagonalCutoffTerm_le_on_Icc {C_Φ : ℝ} (hC_Φ : 0 < C_Φ)
    (hΦ_bd : ∀ u : ℝ, 0 < u → (gaussianCutoff u).re ≤ C_Φ * min 1 (u ^ (-2 : ℝ)))
    {T : ℝ} (p : ℕ × ℕ) {t : ℝ} (ht : t ∈ Set.Icc (10 : ℝ) T) :
    ‖offDiagonalCutoffTerm p t‖ ≤
      (C_Φ * T ^ 2 / (4 * Real.pi ^ 2)) *
        (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  have ht_pos : 0 < t := by linarith [ht.1]
  rw [offDiagonalCutoffTerm_def]
  split_ifs with hp
  · set m1 : ℝ := (p.1 : ℝ) + 1
    set n1 : ℝ := (p.2 : ℝ) + 1
    have hm1 : 0 < m1 := by positivity
    have hn1 : 0 < n1 := by positivity
    set u : ℝ := 2 * Real.pi * (m1 * n1) / t
    have hu_pos : 0 < u := by positivity
    have hosc_norm : ‖((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn1 hm1),
        show ((t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hosc_norm, mul_one, gaussianCutoff_eq_ofReal_re hu_pos, Complex.norm_real,
      Real.norm_of_nonneg (re_gaussianCutoff_nonneg hu_pos)]
    have hΦ_u : (gaussianCutoff u).re ≤ C_Φ * u ^ (-2 : ℝ) :=
      (hΦ_bd u hu_pos).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_Φ.le)
    have halg : (m1 * n1) ^ (-(1 / 2 : ℝ)) * (C_Φ * u ^ (-2 : ℝ)) =
        (C_Φ * t ^ 2 / (4 * Real.pi ^ 2)) *
          (m1 ^ (-(5 / 2 : ℝ)) * n1 ^ (-(5 / 2 : ℝ))) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        Real.rpow_natCast, Real.mul_rpow hm1.le hn1.le]
      have hm_r : m1 ^ (-(5 / 2 : ℝ)) = m1 ^ (-(1 / 2 : ℝ)) * (m1 ^ (2 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast m1 2, ← Real.rpow_neg hm1.le, ← Real.rpow_add hm1]; norm_num
      have hn_r : n1 ^ (-(5 / 2 : ℝ)) = n1 ^ (-(1 / 2 : ℝ)) * (n1 ^ (2 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast n1 2, ← Real.rpow_neg hn1.le, ← Real.rpow_add hn1]; norm_num
      rw [hm_r, hn_r]
      dsimp only [u]
      field_simp [hm1.ne', hn1.ne', Real.pi_ne_zero, ht_pos.ne']; ring
    have ht_le : C_Φ * t ^ 2 / (4 * Real.pi ^ 2) ≤ C_Φ * T ^ 2 / (4 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 2) hC_Φ.le) (by positivity)
    calc (m1 * n1) ^ (-(1 / 2 : ℝ)) * (gaussianCutoff u).re
        ≤ (m1 * n1) ^ (-(1 / 2 : ℝ)) * (C_Φ * u ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hΦ_u (by positivity)
      _ = (C_Φ * t ^ 2 / (4 * Real.pi ^ 2)) *
            (m1 ^ (-(5 / 2 : ℝ)) * n1 ^ (-(5 / 2 : ℝ))) := halg
      _ ≤ (C_Φ * T ^ 2 / (4 * Real.pi ^ 2)) *
            (m1 ^ (-(5 / 2 : ℝ)) * n1 ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
  · rw [norm_zero]; exact mul_nonneg (by positivity) (by positivity)

private lemma continuousOn_offDiagonalCutoffTerm (p : ℕ × ℕ) {T : ℝ} :
    ContinuousOn (offDiagonalCutoffTerm p) (Set.Icc (10 : ℝ) T) := by
  by_cases hp : p.1 < p.2
  · have hfun : offDiagonalCutoffTerm p = fun t : ℝ ↦
        (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
          gaussianCutoff (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t) := by
      ext t; simp [offDiagonalCutoffTerm_def, hp]
    rw [hfun]
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hdiv_pos : 0 < ((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) := by positivity
    have hosc_eq : (fun s : ℝ ↦
        ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)) =
        fun s : ℝ ↦ Complex.exp
          ((Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℂ) * ((s : ℂ) * Complex.I)) := by
      ext s
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
        ← Complex.ofReal_log hdiv_pos.le]
    have hc_osc : ContinuousAt (fun s : ℝ ↦
        ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)) t := by
      rw [hosc_eq]; exact (by fun_prop : Continuous _).continuousAt
    have hu_pos : 0 < 2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t := by positivity
    have hc_re : ContinuousAt (fun u : ℝ ↦ (gaussianCutoff u).re)
        (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t) :=
      (hasDerivAt_gaussianCutoff_re hu_pos).continuousAt
    have hc_gc : ContinuousAt gaussianCutoff
        (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t) := by
      refine (Complex.continuous_ofReal.continuousAt.comp hc_re).congr ?_
      filter_upwards [Ioi_mem_nhds hu_pos] with u hu
      exact (gaussianCutoff_eq_ofReal_re hu).symm
    have hc_arg : ContinuousAt
        (fun s : ℝ ↦ 2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / s) t :=
      continuousAt_const.div continuousAt_id ht_pos.ne'
    exact ((continuousAt_const.mul hc_osc).mul (hc_gc.comp hc_arg)).continuousWithinAt
  · have hfun : offDiagonalCutoffTerm p = 0 := by ext t; simp [offDiagonalCutoffTerm_def, hp]
    rw [hfun]; exact continuousOn_const

/-- Continuity of `fun t ↦ ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t` on `[10, ∞)`. -/
theorem continuousOn_tsum_offDiagonalCutoffTerm :
    ContinuousOn (fun t : ℝ ↦ ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t) (Set.Ici (10 : ℝ)) := by
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := exists_re_gaussianCutoff_le (by norm_num : (0 : ℝ) ≤ 2)
  intro t₀ ht₀
  have hcont_Icc : ContinuousOn (fun t : ℝ ↦ ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t)
      (Set.Icc (10 : ℝ) (t₀ + 1)) :=
    continuousOn_tsum (fun p ↦ continuousOn_offDiagonalCutoffTerm p)
      (summable_prod_rpow_neg_five_halves.mul_left
        (C_Φ * (t₀ + 1) ^ 2 / (4 * Real.pi ^ 2)))
      fun p t ht ↦ norm_offDiagonalCutoffTerm_le_on_Icc hC_Φ hΦ_bd p ht
  have hmem : Set.Icc (10 : ℝ) (t₀ + 1) ∈ 𝓝[Set.Ici 10] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (t₀ + 1), isOpen_Iio, show t₀ < t₀ + 1 by linarith, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- `O(T ^ (1/2) * log T)` bound on the `[10, T]` integral of the off-diagonal double sum
`∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t` for `T ≥ 10`. -/
theorem exists_norm_integral_tsum_offDiagonalCutoffTerm_le :
    ∃ C_off : ℝ, 0 < C_off ∧ ∀ T : ℝ, 10 ≤ T →
      ‖∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t‖ ≤
        C_off * (T ^ (1 / 2 : ℝ) * Real.log T) := by
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := exists_re_gaussianCutoff_le (by norm_num : (0 : ℝ) ≤ 2)
  let C_off : ℝ := 2 * C_Φ * (16 / Real.log 2 + 12)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C_off, by positivity, fun T hT ↦ ?_⟩
  -- Swap `∫ t in 10..T` and `∑' p : ℕ × ℕ` via `integral_tsum_of_summable_integral_norm`
  let μ : Measure ℝ := volume.restrict (Set.Ioc 10 T)
  have hp_int : ∀ p : ℕ × ℕ, Integrable (offDiagonalCutoffTerm p) μ := fun p ↦
    (continuousOn_offDiagonalCutoffTerm p (T := T)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  let M_T : ℝ := C_Φ * T ^ 2 / (4 * Real.pi ^ 2)
  have hsum_int_norm : Summable (fun p : ℕ × ℕ ↦ ∫ t, ‖offDiagonalCutoffTerm p t‖ ∂μ) := by
    refine (summable_prod_rpow_neg_five_halves.mul_left (M_T * (T - 10))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle := setIntegral_mono_on (hp_int p).norm (integrableOn_const (hs := by simp))
      measurableSet_Ioc fun t ht ↦ norm_offDiagonalCutoffTerm_le_on_Icc hC_Φ hΦ_bd p
        (Set.Ioc_subset_Icc_self ht)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have hswap : (∫ t in (10 : ℝ)..T, ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t) =
      ∑' p : ℕ × ℕ, ∫ t in (10 : ℝ)..T, offDiagonalCutoffTerm p t := by
    rw [intervalIntegral.integral_of_le hT]
    have h := (MeasureTheory.integral_tsum_of_summable_integral_norm hp_int hsum_int_norm).symm
    exact h.trans (tsum_congr fun p ↦ (intervalIntegral.integral_of_le hT).symm)
  rw [hswap]
  -- Bound every finite sum `∑ p ∈ u, ‖∫ t in 10..T, offDiagonalCutoffTerm p t‖`
  have hfin_le : ∀ u : Finset (ℕ × ℕ),
      (∑ p ∈ u, ‖∫ t in (10 : ℝ)..T, offDiagonalCutoffTerm p t‖) ≤
        C_off * (T ^ (1 / 2 : ℝ) * Real.log T) := by
    intro u
    let B : ℕ := u.sup (fun p ↦ max p.1 p.2) + 1
    have hu_sub : u ⊆ Finset.range B ×ˢ Finset.range B := by
      intro p hp
      have hle : max p.1 p.2 ≤ u.sup (fun q ↦ max q.1 q.2) :=
        Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [B]; omega),
        Finset.mem_range.mpr (by dsimp only [B]; omega)⟩
    have hterm_ibp : ∀ p : ℕ × ℕ,
        ‖∫ t in (10 : ℝ)..T, offDiagonalCutoffTerm p t‖ ≤
          2 * C_Φ *
            ((if 2 * (p.1 + 1) ≤ p.2 + 1 then
                (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                  min 1 ((T / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
                  Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
              else 0) +
             (if p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1) then
                (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                  min 1 ((T / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
                  Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
              else 0)) := by
      intro p
      by_cases hp : p.1 < p.2
      · have heq : (∫ t in (10 : ℝ)..T, offDiagonalCutoffTerm p t) =
            (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ∫ t in (10 : ℝ)..T,
                ((((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
                  gaussianCutoff (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t _ ↦ by
            simp [offDiagonalCutoffTerm_def, hp, mul_assoc]
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hibp := norm_oscillatory_cutoff_integral_le hΦ_bd
          (m := p.1 + 1) (n := p.2 + 1) (by omega) (Nat.succ_lt_succ hp) hT
        simp only [Nat.cast_add, Nat.cast_one] at hibp
        have hmul := mul_le_mul_of_nonneg_left hibp
          (by positivity : 0 ≤ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)))
        by_cases h2 : 2 * (p.1 + 1) ≤ p.2 + 1
        · have hn2 : ¬ (p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1)) := fun h ↦ not_lt_of_ge h2 h.2
          simp only [h2, hn2, ↓reduceIte, add_zero]
          exact hmul.trans_eq (by ring)
        · have hy2 : p.2 + 1 < 2 * (p.1 + 1) := not_le.mp h2
          simp only [h2, hp, hy2, and_self, ↓reduceIte, zero_add]
          exact hmul.trans_eq (by ring)
      · have hn1 : ¬ (2 * (p.1 + 1) ≤ p.2 + 1) := by omega
        have hn2 : ¬ (p.1 < p.2 ∧ p.2 + 1 < 2 * (p.1 + 1)) := fun h ↦ hp h.1
        have hzero : (∫ t in (10 : ℝ)..T, offDiagonalCutoffTerm p t) = 0 := by
          simp [offDiagonalCutoffTerm_def, hp]
        simp [hzero, hn1, hn2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun _ _ _ ↦ norm_nonneg _).trans ?_
    refine (Finset.sum_le_sum fun p _ ↦ hterm_ibp p).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    have hfar := sum_far_offDiagonal_le hT B
    have hnear := sum_near_diagonal_le hT B
    calc 2 * C_Φ *
          ((∑ x ∈ Finset.range B, ∑ y ∈ Finset.range B,
              if 2 * (x + 1) ≤ y + 1 then
                (((x : ℝ) + 1) * ((y : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                  min 1 ((T / (((x : ℝ) + 1) * ((y : ℝ) + 1))) ^ 2) /
                  Real.log (((y : ℝ) + 1) / ((x : ℝ) + 1))
              else 0) +
            ∑ x ∈ Finset.range B, ∑ y ∈ Finset.range B,
              if x < y ∧ y + 1 < 2 * (x + 1) then
                (((x : ℝ) + 1) * ((y : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                  min 1 ((T / (((x : ℝ) + 1) * ((y : ℝ) + 1))) ^ 2) /
                  Real.log (((y : ℝ) + 1) / ((x : ℝ) + 1))
              else 0)
        ≤ 2 * C_Φ * ((16 / Real.log 2) * (T ^ (1 / 2 : ℝ) * Real.log T) +
            12 * (T ^ (1 / 2 : ℝ) * Real.log T)) :=
          mul_le_mul_of_nonneg_left (add_le_add hfar hnear) (by positivity)
      _ = C_off * (T ^ (1 / 2 : ℝ) * Real.log T) := by dsimp only [C_off]; ring
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖∫ t in (10 : ℝ)..T, offDiagonalCutoffTerm p t‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_le
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin_le)

end RiemannZeta
