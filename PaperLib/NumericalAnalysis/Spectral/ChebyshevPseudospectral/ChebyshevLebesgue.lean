/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Spectral.ChebyshevPseudospectral.ChebyshevDiffMatrix

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Logarithmic Lebesgue-Constant Bounds for Chebyshev--Gauss--Lobatto Interpolation

This module establishes the sharp Ehlich--Zeller--Brutman logarithmic upper bounds on the
Lebesgue constant $\Lambda_N$ of the $(N + 1)$ Chebyshev--Gauss--Lobatto (Clenshaw--Curtis)
nodes $x_j = \cos(j\pi / N)$ ($0 \le j \le N$) on $[-1, 1]$, refining the coarse logarithmic
bound in `PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant`, together
with exact small-degree evaluations and the logarithmic near-best uniform polynomial
approximation estimate for `Polynomial.Chebyshev.clenshawCurtisProjector`.

## Main results

* `PaperLib.NumericalAnalysis.Spectral.lebesgueConstant_chebyshev_zero`: exact evaluation
  $\Lambda_0 = 1$.
* `PaperLib.NumericalAnalysis.Spectral.lebesgueConstant_chebyshev_one`: exact evaluation
  $\Lambda_1 = 1$.
* `PaperLib.NumericalAnalysis.Spectral.lebesgueConstant_chebyshev_two`: exact evaluation
  $\Lambda_2 = \frac{5}{4}$.
* `PaperLib.NumericalAnalysis.Spectral.lebesgueConstant_chebyshev_logGrowth_of_pos`: sharp
  Ehlich--Zeller--Brutman bound $\Lambda_N \le \frac{2}{\pi} \log N + 1$ for $N \ge 1$.
* `PaperLib.NumericalAnalysis.Spectral.lebesgueConstant_chebyshev_logGrowth`: uniform bound
  $\Lambda_N \le \frac{2}{\pi} \log(N + 1) + 1$ for all $N \in \mathbb{N}$.
* `PaperLib.NumericalAnalysis.Spectral.norm_sub_chebyshevInterp_le_logGrowth`: explicit
  logarithmic near-best uniform approximation bound
  $\|f - L_N^{\mathrm{CC}} f\|_\infty \le (2 + \frac{2}{\pi}\log(N + 1)) E_N(f)$.

All results are proved under standard Lean axioms.

## References

* H. Ehlich and K. Zeller, *Auswertung der Normen von Interpolationsoperatoren*,
  Mathematische Annalen 164 (1966), 105--112.
* L. Brutman, *On the Lebesgue function for polynomial interpolation*,
  SIAM Journal on Numerical Analysis 15 (1978), 694--704.
* T. J. Rivlin, *Chebyshev Polynomials: From Approximation Theory to Algebra and Number Theory*
  (1990), 2nd ed., John Wiley & Sons, New York, Chapter 1, ISBN 0-471-62896-4.
* L. N. Trefethen, *Approximation Theory and Approximation Practice* (2013), SIAM, Philadelphia, PA,
  Chapter 15, ISBN 978-1-61197-239-9.
-/

public section

namespace PaperLib.NumericalAnalysis.Spectral

open scoped Polynomial
open Polynomial
open NumericalAnalysis.TensorRichardsonSpectral
  (chebyshevGaussLobattoNodes chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond)
open NumericalAnalysis.BarycentricChebyshev
  (chebyshevEndpointWeight chebyshevEndpointWeight_def chebyshevEndpointWeight_pos
    chebyshevNodeSecond_def chebyshevNodeSecond_rev)

/-! ### 1. Trigonometric and Harmonic Auxiliary Estimates -/

private noncomputable def cotGrid (N m : ℕ) (t : ℝ) : ℝ :=
  Real.cot (((m : ℝ) + t) * Real.pi / (2 * (N : ℝ)))

private lemma cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  simp [Real.cot_eq_cos_div_sin, div_neg]

private lemma cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  simp [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma cot_le_cot_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.cot y ≤ Real.cot x := by
  have hy_pi : y < Real.pi := lt_of_le_of_lt hy (half_lt_self Real.pi_pos)
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (lt_of_le_of_lt hxy hy_pi)
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (hx.trans_le hxy) hy_pi
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hx.le hy_pi.le hxy
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy⟩
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsy hsx]
  nlinarith

private lemma cotGrid_nonneg {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm : m < N) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ cotGrid N m t := by
  have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 1 ≤ N by omega)
  have hu_pos : 0 < ((m : ℝ) + t) * Real.pi / (2 * (N : ℝ)) := by positivity
  have hu_lt : ((m : ℝ) + t) * Real.pi / (2 * (N : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  dsimp only [cotGrid]
  rw [Real.cot_eq_cos_div_sin]
  exact (div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩)
    (Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos]))).le

private lemma sin_pi_mul_le_four_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Real.sin (δ * Real.pi) ≤ 4 * δ * (1 - δ) := by
  let t : ℝ := δ - 1 / 2
  by_cases hmid : |t| ≤ 3 / 10
  · rw [show Real.sin (δ * Real.pi) = 1 - 2 * Real.sin (Real.pi * |t| / 2) ^ 2 by
        rw [show δ * Real.pi = t * Real.pi + Real.pi / 2 by dsimp [t]; ring,
          Real.sin_add_pi_div_two, ← Real.cos_abs (t * Real.pi), abs_mul,
          abs_of_pos Real.pi_pos, mul_comm |t| Real.pi]
        conv_lhs =>
          rw [show Real.pi * |t| = 2 * (Real.pi * |t| / 2) by ring, Real.cos_two_mul_eq_one_sub],
      show 4 * δ * (1 - δ) = 1 - 4 * t ^ 2 by dsimp [t]; ring]
    suffices 2 * t ^ 2 ≤ Real.sin (Real.pi * |t| / 2) ^ 2 by linarith
    by_cases ht0 : t = 0
    · simp [ht0]
    · let u : ℝ := Real.pi * |t| / 2
      have hu_pos : 0 < u := by have := abs_pos.mpr ht0; dsimp [u]; positivity
      have hu_lt : u < 1 / 2 := by have := Real.pi_lt_d2; dsimp [u]; nlinarith [abs_nonneg t]
      have hu_ge : (23 / 16 : ℝ) * |t| ≤ Real.sin u := by
        have := Real.sin_gt_sub_cube hu_pos
        have := Real.pi_gt_three
        have : (23 / 24 : ℝ) * u ≤ u - u ^ 3 / 6 := by nlinarith [sq_nonneg u]
        have : (23 / 16 : ℝ) * |t| ≤ (23 / 24 : ℝ) * u := by dsimp [u]; nlinarith [abs_nonneg t]
        linarith
      exact (show 2 * t ^ 2 ≤ ((23 / 16 : ℝ) * |t|) ^ 2 by
        rw [mul_pow, sq_abs]; nlinarith [sq_nonneg t]).trans
        (pow_le_pow_left₀ (by positivity) hu_ge 2)
  · push Not at hmid
    have := Real.pi_lt_d2
    rcases le_or_gt δ (1 / 2) with hle | hgt
    · have : δ ≤ 1 / 5 := by dsimp [t] at hmid; rw [abs_of_nonpos (by linarith)] at hmid; linarith
      nlinarith [Real.sin_le (by positivity : 0 ≤ δ * Real.pi)]
    · have : 4 / 5 ≤ δ := by dsimp [t] at hmid; rw [abs_of_pos (by linarith)] at hmid; linarith
      rw [show Real.sin (δ * Real.pi) = Real.sin ((1 - δ) * Real.pi) by
        rw [show (1 - δ) * Real.pi = Real.pi - δ * Real.pi by ring, Real.sin_pi_sub]]
      nlinarith [Real.sin_le (by nlinarith [Real.pi_pos] : 0 ≤ (1 - δ) * Real.pi)]

private lemma cot_le_inv_sub_third {u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi / 2) :
    Real.cot u ≤ 1 / u - u / 3 := by
  have hu2 : u < 1.575 := by nlinarith [Real.pi_lt_d2]
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hu0 (lt_of_le_of_lt hupi (half_lt_self Real.pi_pos))
  have hsin_lb := (Real.sin_gt_sub_cube hu0).le
  have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    have hsq := pow_le_pow_left₀ (by nlinarith [sq_nonneg u])
      (Real.sin_gt_sub_cube (by positivity : 0 < u / 2)).le 2
    rw [show Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 by
      conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul_eq_one_sub]]
    nlinarith [sq_nonneg (u ^ 3)]
  have hpoly : 3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) ≤ (3 - u ^ 2) * (u - u ^ 3 / 6) := by
    linarith [pow_nonneg hu0.le 5, show (3 - u ^ 2) * (u - u ^ 3 / 6) -
      3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) = u ^ 5 / 24 by ring]
  have h3u : 0 ≤ 3 - u ^ 2 := by nlinarith
  have hcross : 3 * u * Real.cos u ≤ (3 - u ^ 2) * Real.sin u := by
    have h1 : 3 * u * Real.cos u ≤ 3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) := by nlinarith
    have h2 : (3 - u ^ 2) * (u - u ^ 3 / 6) ≤ (3 - u ^ 2) * Real.sin u := by nlinarith
    linarith
  rw [Real.cot_eq_cos_div_sin, show 1 / u - u / 3 = (3 - u ^ 2) / (3 * u) by field_simp [hu0.ne'],
    div_le_div_iff₀ hsin_pos (by positivity)]
  nlinarith

private lemma inv_sub_half_le_log_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) - 1 / 2) ≤ Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  set u : ℝ := 1 / (2 * (m : ℝ) - 1) with hu_def
  have hu_pos : 0 < u := by rw [hu_def]; exact one_div_pos.mpr (by linarith)
  have hu_le : u ≤ 1 / 3 := by rw [hu_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hexp_ub : Real.exp (2 * u) ≤ 1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3 := by
    have hb := Real.exp_bound (by rw [abs_of_nonneg (by positivity)]; linarith : |2 * u| ≤ 1)
      (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, abs_of_nonneg (by positivity : 0 ≤ 2 * u)] at hb
    linarith [le_of_abs_le hb]
  have hrat : 1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3 ≤ (m : ℝ) / ((m : ℝ) - 1) := by
    rw [le_div_iff₀ hm1_pos]
    have hu_id : u * (2 * (m : ℝ) - 1) = 1 := by rw [hu_def]; exact one_div_mul_cancel (by linarith)
    have hmul : 2 * u * ((1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * ((m : ℝ) - 1)) ≤
        2 * u * (m : ℝ) := by
      rw [show 2 * u * ((1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * ((m : ℝ) - 1)) =
        (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (u * (2 * (m : ℝ) - 1) - u) by ring,
        show 2 * u * (m : ℝ) = u * (2 * (m : ℝ) - 1) + u by ring, hu_id]
      have : 0 ≤ (2 / 9) * u ^ 3 + (16 / 9) * u ^ 4 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      linarith [show (1 + u) - (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (1 - u) =
        (2 / 9) * u ^ 3 + (16 / 9) * u ^ 4 by ring]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hlog := (Real.le_log_iff_exp_le (by positivity)).mpr (hexp_ub.trans hrat)
  rw [Real.log_div (by linarith) hm1_pos.ne'] at hlog
  linarith [show 1 / ((m : ℝ) - 1 / 2) = 2 * u by rw [hu_def]; field_simp]

private lemma sum_inv_add_half_Icc_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Icc 2 (n - 1), 1 / ((r : ℝ) + 1 / 2) ≤ Real.log (n : ℝ) - Real.log 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ (k - 1) + 1), show (k - 1) + 1 = k by omega]
    have hstep := inv_sub_half_le_log_sub (m := k + 1) (by omega)
    rw [← show (1 : ℝ) / ((k : ℝ) + 1 / 2) = 1 / (((k + 1 : ℕ) : ℝ) - 1 / 2) by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring] at hstep
    linarith

private lemma sum_odd_range_real (n : ℕ) :
    ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma cotGrid_le {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    cotGrid n r t ≤
      (2 * (n : ℝ)) / (((r : ℝ) + t) * Real.pi) - ((r : ℝ) + t) * Real.pi / (6 * (n : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let u : ℝ := ((r : ℝ) + t) * Real.pi / (2 * (n : ℝ))
  have hupi : u ≤ Real.pi / 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    nlinarith
  dsimp only [cotGrid]
  linarith [cot_le_inv_sub_third (by dsimp [u]; positivity : 0 < u) hupi,
    show 1 / u = (2 * (n : ℝ)) / (((r : ℝ) + t) * Real.pi) by dsimp [u]; rw [one_div_div],
    show u / 3 = ((r : ℝ) + t) * Real.pi / (6 * (n : ℝ)) by dsimp [u]; ring]

private lemma sum_recip_shifted_half_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) ≤
      4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2) := by
  have hico2 : Finset.Ico 2 n = Finset.Icc 2 (n - 1) := by
    rw [show n = n - 1 + 1 by omega]
    exact Finset.Ico_succ_right_eq_Icc 2 (n - 1)
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 1 < n), Finset.sum_insert (by simp),
    show ∑ r ∈ Finset.Ico (1 + 1) n, (2 / ((r : ℝ) + 1 / 2)) =
      2 * ∑ r ∈ Finset.Icc 2 (n - 1), 1 / ((r : ℝ) + 1 / 2) by
      rw [← hico2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have := sum_inv_add_half_Icc_two_le hn
  rw [show (2 : ℝ) / (((1 : ℕ) : ℝ) + 1 / 2) = 4 / 3 by norm_num]
  linarith

private lemma sum_recip_shifted_endpoints_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) ≤
      9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2) := by
  have hico2 : Finset.Ico 2 n = Finset.Icc 2 (n - 1) := by
    rw [show n = n - 1 + 1 by omega]
    exact Finset.Ico_succ_right_eq_Icc 2 (n - 1)
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 1 < n), Finset.sum_insert (by simp)]
  have htel : ∑ r ∈ Finset.Ico 2 n, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
      1 - 1 / ((n : ℝ) - 1) := by
    clear * - hn
    induction n, hn using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring
  have hpt : ∀ r ∈ Finset.Ico 2 n, 1 / (r : ℝ) + 1 / ((r : ℝ) + 1) ≤
      2 * (1 / ((r : ℝ) + 1 / 2)) + (1 / 4) * (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
    intro r hr
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hr).1
    have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
    rw [show 1 / (r : ℝ) + 1 / ((r : ℝ) + 1) = (2 * (r : ℝ) + 1) / ((r : ℝ) * ((r : ℝ) + 1)) by
          field_simp [(by positivity : (r : ℝ) ≠ 0), (by positivity : (r : ℝ) + 1 ≠ 0)]; ring,
      show 2 * (1 / ((r : ℝ) + 1 / 2)) + (1 / 4) * (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
          (8 * ((r : ℝ) - 1) * (r : ℝ) + ((r : ℝ) + 1 / 2)) /
          (4 * ((r : ℝ) + 1 / 2) * ((r : ℝ) - 1) * (r : ℝ)) by
          field_simp [hr1_pos.ne', (by positivity : (r : ℝ) ≠ 0),
            (by positivity : (r : ℝ) + 1 / 2 ≠ 0)]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((r : ℝ) - 1)]
  have htail := (Finset.sum_le_sum hpt).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel, hico2])
  have hsum2 := sum_inv_add_half_Icc_two_le hn
  have hinv_pos : 0 < ((n : ℝ) - 1)⁻¹ :=
    inv_pos.mpr (by have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)
  norm_num at htail hsum2 ⊢
  linarith

private lemma sum_recip_shifted_pair_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
      9 / 5 - (28 / 15) * (δ * (1 - δ)) + 2 * (Real.log (n : ℝ) - Real.log 2) := by
  set q : ℝ := δ * (1 - δ) with hq_def
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 4 := by nlinarith [sq_nonneg (δ - 1 / 2)]
  have hconv : ∀ r ∈ Finset.Ico 1 n, 1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)) ≤
      (1 - 4 * q) * (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) + 4 * q * (2 / ((r : ℝ) + 1 / 2)) := by
    intro r hr
    have hr1 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hr).1
    set A : ℝ := (r : ℝ) * ((r : ℝ) + 1)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    rw [show 1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)) = (2 * (r : ℝ) + 1) / (A + q) by
          dsimp [A]
          rw [hq_def, div_add_div _ _ (by positivity) (by positivity)]
          congr 1 <;> ring,
      show (1 - 4 * q) * (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) + 4 * q * (2 / ((r : ℝ) + 1 / 2)) =
          (2 * (r : ℝ) + 1) * ((1 - 4 * q) / A + 4 * q / (A + 1 / 4)) by
          dsimp [A]
          field_simp [hr1.ne', (by positivity : (r : ℝ) + 1 ≠ 0),
            (by positivity : (r : ℝ) + 1 / 2 ≠ 0)]; ring,
      div_eq_mul_inv (2 * (r : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_add_div _ _ hA_pos.ne' (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ (1 / 4) * q * (1 - 4 * q) by nlinarith,
      show ((1 - 4 * q) * (A + 1 / 4) + 4 * q * A) * (A + q) - 1 * (A * (A + 1 / 4)) =
        (1 / 4) * q * (1 - 4 * q) by ring]
  have h1 := (Finset.sum_le_sum hconv).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have h_end := sum_recip_shifted_endpoints_le hn
  have h_half := sum_recip_shifted_half_le hn
  have h2 : (1 - 4 * q) * (∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1))) +
      4 * q * ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) ≤
      (1 - 4 * q) * (9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2)) +
        4 * q * (4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2)) := by
    gcongr; linarith only [hq_le]
  linarith only [h1, h2, show (1 - 4 * q) * (9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2)) +
    4 * q * (4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2)) =
    9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2) by ring]

private lemma sin_mul_cot_remainder_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sin (δ * Real.pi) *
      (1 / (Real.pi * (δ * (1 - δ))) + (9 / 5 - (28 / 15) * (δ * (1 - δ))) / Real.pi -
        Real.pi / 12) ≤
      16 / (3 * Real.pi) - Real.pi / 12 := by
  set q : ℝ := δ * (1 - δ) with hq_def
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 4 := by nlinarith [sq_nonneg (δ - 1 / 2)]
  have hpi := Real.pi_pos
  have hpi_lt := Real.pi_lt_d2
  have hbr_pos : 0 < 1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12 := by
    have h1 : 4 / Real.pi ≤ 1 / (Real.pi * q) := by
      rw [div_le_div_iff₀ hpi (by positivity)]; nlinarith
    have h2 : Real.pi / 12 < 4 / Real.pi := by
      rw [div_lt_div_iff₀ (by norm_num) hpi]; nlinarith
    have h3 : 0 < (9 / 5 - (28 / 15) * q) / Real.pi := div_pos (by linarith only [hq_le]) hpi
    linarith only [h1, h2, h3]
  have hsin4 : Real.sin (δ * Real.pi) ≤ 4 * q := by
    rw [hq_def]; nlinarith [sin_pi_mul_le_four_mul hδ0.le hδ1.le]
  have h1 : Real.sin (δ * Real.pi) *
      (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) ≤
      (4 * q) * (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) := by
    gcongr
  have h2 : (4 * q) * (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) =
      16 / (3 * Real.pi) - Real.pi / 12 -
        ((1 / 4 - q) / (15 * Real.pi)) * (80 - 5 * Real.pi ^ 2 - 112 * q) := by
    field_simp [hpi.ne', hq_pos.ne']; ring
  linarith only [h1, h2,
    mul_nonneg (div_nonneg (by linarith only [hq_le] : 0 ≤ 1 / 4 - q)
      (by positivity : 0 ≤ 15 * Real.pi))
      (by nlinarith : 0 ≤ 80 - 5 * Real.pi ^ 2 - 112 * q)]

private lemma cot_split_bound {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sin (δ * Real.pi) / (2 * (n : ℝ)) *
      ∑ r ∈ Finset.range n, (cotGrid n r δ + cotGrid n r (1 - δ)) ≤
      (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  set s : ℝ := Real.sin (δ * Real.pi) / (2 * (n : ℝ))
  set q : ℝ := δ * (1 - δ)
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left hpi hδ1)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  -- Step 1: Bound the cotangent sum termwise via `cot u ≤ 1/u - u/3` and peel off `r = 0`.
  have hsum_all : s * ∑ r ∈ Finset.range n, (cotGrid n r δ + cotGrid n r (1 - δ)) ≤
      Real.sin (δ * Real.pi) / (Real.pi * q) + (s * (2 * (n : ℝ) / Real.pi) *
        ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)))) -
      (Real.pi / 12) * Real.sin (δ * Real.pi) := by
    have h1 : ∑ r ∈ Finset.range n, (cotGrid n r δ + cotGrid n r (1 - δ)) ≤
        (∑ r ∈ Finset.range n, (2 * (n : ℝ) / Real.pi) *
          (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)))) -
        ∑ r ∈ Finset.range n, (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have ha_r := cotGrid_le hn1 (Finset.mem_range.mp hr) hδ0 hδ1
      have hb_r := cotGrid_le hn1 (Finset.mem_range.mp hr) h1δ (by linarith)
      have hrew : (2 * (n : ℝ)) / (((r : ℝ) + δ) * Real.pi) +
          (2 * (n : ℝ)) / (((r : ℝ) + (1 - δ)) * Real.pi) =
          (2 * (n : ℝ) / Real.pi) * (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) := by
        field_simp [hnR.ne', hpi.ne', (by positivity : (r : ℝ) + δ ≠ 0),
          (by positivity : (r : ℝ) + (1 - δ) ≠ 0)]
      linarith [show ((r : ℝ) + δ) * Real.pi / (6 * (n : ℝ)) +
        ((r : ℝ) + (1 - δ)) * Real.pi / (6 * (n : ℝ)) =
        (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) by ring]
    have h2 : ∑ r ∈ Finset.range n, (2 * (n : ℝ) / Real.pi) *
        (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) =
        (2 * (n : ℝ) / Real.pi) * (1 / δ + 1 / (1 - δ)) + (2 * (n : ℝ) / Real.pi) *
          ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) := by
      rw [← Finset.mul_sum, Finset.range_eq_Ico,
        ← Finset.insert_Ico_add_one_left_eq_Ico hn1, Finset.sum_insert (by simp), Nat.zero_add]
      simp only [Nat.cast_zero, zero_add]; ring
    have hterm0 : s * (2 * (n : ℝ) / Real.pi) * (1 / δ + 1 / (1 - δ)) =
        Real.sin (δ * Real.pi) / (Real.pi * q) := by
      dsimp [s, q]; field_simp [hnR.ne', hpi.ne', hδ0.ne', h1δ.ne']; ring
    have hneg : s * (Real.pi / (6 * (n : ℝ))) * ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) =
        (Real.pi / 12) * Real.sin (δ * Real.pi) := by
      rw [sum_odd_range_real]; dsimp [s]; field_simp [hnR.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [h2, ← Finset.mul_sum] at hmul
    linarith only [hmul, hterm0, hneg]
  -- Step 2: Estimate the `Ico 1 n` reciprocal sum against `log n - log 2`.
  have hmid_le : s * (2 * (n : ℝ) / Real.pi) *
      ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
      Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
      (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2) := by
    rw [show s * (2 * (n : ℝ) / Real.pi) = Real.sin (δ * Real.pi) / Real.pi by
      dsimp [s]; field_simp [hnR.ne']]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) - Real.log 2 :=
      sub_nonneg.mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have h1 := mul_le_mul_of_nonneg_left (sum_recip_shifted_pair_le hn hδ0 hδ1)
      (div_nonneg hsin_pos.le hpi.le)
    have h2 : (Real.sin (δ * Real.pi) * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) ≤
        (1 * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) := by
      have := Real.sin_le_one (δ * Real.pi); gcongr
    linarith only [h1, h2, show Real.sin (δ * Real.pi) / Real.pi *
        (9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2)) =
      Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
        (Real.sin (δ * Real.pi) * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) by ring,
      show (1 * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) =
        (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2) by ring]
  -- Step 3: Apply the remainder bound and check `16/(3π) - π/12 - (2/π) log 2 ≤ 1`.
  have hsin_ub := sin_mul_cot_remainder_le hδ0 hδ1
  have hconst_le : 16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2 ≤ 1 := by
    have := Real.pi_gt_d2
    have := Real.log_two_gt_d9
    exact le_of_mul_le_mul_left (by
      rw [show 12 * Real.pi * (16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2) =
        64 - Real.pi ^ 2 - 24 * Real.log 2 by field_simp [hpi.ne']; ring]
      nlinarith) (by positivity)
  linarith only [hsum_all, hmid_le, hsin_ub, hconst_le,
    show Real.sin (δ * Real.pi) / (Real.pi * q) +
      (Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
        (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2)) - (Real.pi / 12) * Real.sin (δ * Real.pi) =
      (2 / Real.pi) * Real.log (n : ℝ) + (Real.sin (δ * Real.pi) *
        (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) -
        (2 / Real.pi) * Real.log 2) by ring]

/-! ### 2. Cotangent Representation and Half-Interval Reduction -/

private lemma eval_basis_clenshawCurtis_abs_cot {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_half : θ ≤ Real.pi / 2)
    (hne : ∀ i : Fin (N + 1), θ ≠ (i : ℝ) * Real.pi / (N : ℝ)) (k : Fin (N + 1)) :
    |(Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ)| =
      chebyshevEndpointWeight N k * |Real.sin ((N : ℝ) * θ)| / (2 * (N : ℝ)) *
        |Real.cot ((θ - (k : ℝ) * Real.pi / (N : ℝ)) / 2) +
         Real.cot ((θ + (k : ℝ) * Real.pi / (N : ℝ)) / 2)| := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let θk : ℝ := (k : ℝ) * Real.pi / (N : ℝ)
  let α := (θ - θk) / 2
  let β := (θ + θk) / 2
  have hθkpi : θk ≤ Real.pi := by
    dsimp [θk]; rw [div_le_iff₀ hNR]
    have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
    nlinarith [Real.pi_pos]
  have hθk0 : 0 ≤ θk := by dsimp [θk]; positivity
  have hα_ne : α ≠ 0 := fun h0 ↦ hne k (by dsimp [α, θk] at h0 ⊢; linarith)
  have hα_lt : |α| < Real.pi / 2 := abs_lt.mpr
    ⟨by dsimp [α]; linarith, by dsimp [α]; linarith [Real.pi_pos, hθk0]⟩
  have hsinα : Real.sin α ≠ 0 := by
    rcases lt_trichotomy α 0 with hneg | heq | hpos
    · have h1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -α)
        (by linarith [abs_lt.mp hα_lt])
      rw [Real.sin_neg] at h1; linarith
    · exact absurd heq hα_ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hα_lt])).ne'
  have hsinβ : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [β]; linarith [hθk0])
      (by dsimp [β]; linarith)).ne'
  have hmul := Polynomial.Chebyshev.mul_eval_basis_clenshawCurtisNode_cos hN k θ
  rw [← chebyshevEndpointWeight_def N k] at hmul
  change (Real.cos θ - chebyshevGaussLobattoNodes N k) *
      (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ) = _ at hmul
  rw [show Real.cos θ - chebyshevGaussLobattoNodes N k = -2 * Real.sin α * Real.sin β by
    rw [show chebyshevGaussLobattoNodes N k = Real.cos ((k : ℝ) * Real.pi / (N : ℝ)) from
        Polynomial.Chebyshev.clenshawCurtisNode_eq_cos N k,
      show θ = β + α by dsimp [α, β]; ring,
      show (k : ℝ) * Real.pi / (N : ℝ) = β - α by dsimp [α, β, θk]; ring,
      Real.cos_add, Real.cos_sub]; ring] at hmul
  have hbasis : (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ) =
      (-1 : ℝ) ^ k.1 * chebyshevEndpointWeight N k *
        Real.sin ((N : ℝ) * θ) / (2 * (N : ℝ)) * (Real.cot α + Real.cot β) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      show Real.cos α / Real.sin α + Real.cos β / Real.sin β =
        Real.sin θ / (Real.sin α * Real.sin β) by
        rw [show θ = α + β by dsimp [α, β]; ring, Real.sin_add]
        field_simp [hsinα, hsinβ]; ring]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hsinα) hsinβ)
    rw [hmul]; field_simp [hsinα, hsinβ, hNR.ne']
  rw [hbasis, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (chebyshevEndpointWeight_pos N k), abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]

private lemma clenshawCurtis_basis_term_le {N jNat : ℕ} (hN : 1 ≤ N) (h2j : 2 * jNat ≤ N - 1)
    {θ δ : ℝ} (hθ_pos : 0 < θ) (hθ_half : θ ≤ Real.pi / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθ_eq : θ = ((jNat : ℝ) + δ) * Real.pi / (N : ℝ))
    (hne : ∀ i : Fin (N + 1), θ ≠ (i : ℝ) * Real.pi / (N : ℝ)) (k : Fin (N + 1)) :
    |(Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ)| ≤
      Real.sin (δ * Real.pi) / (2 * (N : ℝ)) *
        if k.1 ≤ jNat then
          chebyshevEndpointWeight N k * (cotGrid N (jNat - k.1) δ + cotGrid N (jNat + k.1) δ)
        else chebyshevEndpointWeight N k * (cotGrid N (k.1 - jNat - 1) (1 - δ) +
          if jNat + k.1 < N then 0 else cotGrid N (2 * N - jNat - k.1 - 1) (1 - δ)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hsin_nθ : |Real.sin ((N : ℝ) * θ)| = Real.sin (δ * Real.pi) := by
    rw [show (N : ℝ) * θ = δ * Real.pi + ((jNat : ℤ) : ℝ) * Real.pi by
          rw [hθ_eq]; push_cast; field_simp [hNR.ne']; ring,
      Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, mul_one,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_left Real.pi_pos hδ1))]
  have hsinδ_nn : 0 ≤ Real.sin (δ * Real.pi) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos hδ1)).le
  rw [eval_basis_clenshawCurtis_abs_cot hN hθ_pos hθ_half hne k, hsin_nθ]
  have hpref : Real.sin (δ * Real.pi) / (2 * (N : ℝ)) * chebyshevEndpointWeight N k =
      chebyshevEndpointWeight N k * Real.sin (δ * Real.pi) / (2 * (N : ℝ)) := by ring
  have hpref_nn : 0 ≤ chebyshevEndpointWeight N k * Real.sin (δ * Real.pi) / (2 * (N : ℝ)) :=
    div_nonneg (mul_nonneg (chebyshevEndpointWeight_pos N k).le hsinδ_nn) (by positivity)
  split_ifs with hkj hjk_lt
  · rw [show (θ - (k : ℝ) * Real.pi / (N : ℝ)) / 2 =
          (((jNat - k.1 : ℕ) : ℝ) + δ) * Real.pi / (2 * (N : ℝ)) by
          rw [hθ_eq, Nat.cast_sub hkj]; field_simp [hNR.ne']; ring,
      show (θ + (k : ℝ) * Real.pi / (N : ℝ)) / 2 =
          (((jNat + k.1 : ℕ) : ℝ) + δ) * Real.pi / (2 * (N : ℝ)) by
          rw [hθ_eq, Nat.cast_add]; field_simp [hNR.ne']; ring]
    have hc1 := cotGrid_nonneg hN (m := jNat - k.1) (by omega) hδ0 hδ1
    have hc2 := cotGrid_nonneg hN (m := jNat + k.1) (by omega) hδ0 hδ1
    dsimp only [cotGrid] at hc1 hc2 ⊢
    rw [abs_of_nonneg (add_nonneg hc1 hc2), ← mul_assoc, hpref]
  · have ha : (θ - (k : ℝ) * Real.pi / (N : ℝ)) / 2 =
        -((((k.1 - jNat - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (N : ℝ))) := by
      rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ k.1 - jNat), Nat.cast_sub (by omega : jNat ≤ k.1),
        Nat.cast_one]; field_simp [hNR.ne']; ring
    have hb : (θ + (k : ℝ) * Real.pi / (N : ℝ)) / 2 =
        (((jNat + k.1 : ℕ) : ℝ) + δ) * Real.pi / (2 * (N : ℝ)) := by
      rw [hθ_eq, Nat.cast_add]; field_simp [hNR.ne']; ring
    have hcota := cotGrid_nonneg hN (m := k.1 - jNat - 1) (by omega) h1δ (by linarith)
    have hcotb := cotGrid_nonneg hN (m := jNat + k.1) (by omega) hδ0 hδ1
    have hle_cot : cotGrid N (jNat + k.1) δ ≤ cotGrid N (k.1 - jNat - 1) (1 - δ) := by
      refine cot_le_cot_of_le (by positivity) ?_ ?_
      · have : ((k.1 - jNat - 1 : ℕ) : ℝ) + (1 - δ) ≤ ((jNat + k.1 : ℕ) : ℝ) + δ := by
          rw [Nat.cast_sub (by omega : 1 ≤ k.1 - jNat), Nat.cast_sub (by omega : jNat ≤ k.1),
            Nat.cast_add, Nat.cast_one]; linarith
        gcongr
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((jNat + k.1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast (show jNat + k.1 + 1 ≤ N by omega)
        nlinarith [Real.pi_pos]
    rw [ha, hb, cot_neg, add_zero, ← mul_assoc, hpref]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hpref_nn <;>
      dsimp only [cotGrid] at hcota hcotb hle_cot ⊢ <;> linarith
  · have ha : (θ - (k : ℝ) * Real.pi / (N : ℝ)) / 2 =
        -((((k.1 - jNat - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (N : ℝ))) := by
      rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ k.1 - jNat), Nat.cast_sub (by omega : jNat ≤ k.1),
        Nat.cast_one]; field_simp [hNR.ne']; ring
    have hb : (θ + (k : ℝ) * Real.pi / (N : ℝ)) / 2 = Real.pi -
        ((((2 * N - jNat - k.1 - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (N : ℝ))) := by
      rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ 2 * N - jNat - k.1),
        Nat.cast_sub (by omega : k.1 ≤ 2 * N - jNat), Nat.cast_sub (by omega : jNat ≤ 2 * N),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; field_simp [hNR.ne']; ring
    have hcota := cotGrid_nonneg hN (m := k.1 - jNat - 1) (by omega) h1δ (by linarith)
    have hcotb := cotGrid_nonneg hN (m := 2 * N - jNat - k.1 - 1) (by omega) h1δ (by linarith)
    rw [ha, hb, cot_neg, cot_pi_sub]
    dsimp [cotGrid] at hcota hcotb ⊢
    rw [show ∀ x y : ℝ, -x + -y = -(x + y) from fun _ _ ↦ by ring,
      abs_neg, abs_of_nonneg (add_nonneg hcota hcotb), ← mul_assoc, hpref]

private lemma sum_clenshawCurtis_cot_left_le {N jNat : ℕ} (hN : 2 ≤ N) (h2j : 2 * jNat ≤ N - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ jNat),
      chebyshevEndpointWeight N k * (cotGrid N (jNat - k.1) δ + cotGrid N (jNat + k.1) δ) ≤
      ∑ r ∈ Finset.range N, cotGrid N r δ := by
  have hN1 : 1 ≤ N := by omega
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = N then 1 / 2 else 1
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  rw [show ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ jNat),
        chebyshevEndpointWeight N k * (cotGrid N (jNat - k.1) δ + cotGrid N (jNat + k.1) δ) =
      ∑ k ∈ Finset.Icc 0 jNat, w k * (cotGrid N (jNat - k) δ + cotGrid N (jNat + k) δ) from
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hk).2⟩, rfl⟩)
      (fun k _ ↦ by rw [chebyshevEndpointWeight_def])]
  by_cases hj0 : jNat = 0
  · rw [hj0]; simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, add_zero]
    rw [show w 0 * (cotGrid N 0 δ + cotGrid N 0 δ) = cotGrid N 0 δ by simp [w]; ring]
    exact Finset.single_le_sum (fun r hr ↦ cotGrid_nonneg hN1 (Finset.mem_range.mp hr) hδ0 hδ1)
      (Finset.mem_range.mpr (by omega))
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le jNat), Finset.sum_insert (by simp),
      Nat.zero_add,
      show w 0 * (cotGrid N (jNat - 0) δ + cotGrid N (jNat + 0) δ) = cotGrid N jNat δ by
        simp [w]; ring]
    have hmid : ∑ k ∈ Finset.Icc 1 jNat, w k * (cotGrid N (jNat - k) δ + cotGrid N (jNat + k) δ) ≤
        (∑ r ∈ Finset.Ico 0 jNat, cotGrid N r δ) +
          ∑ r ∈ Finset.Ico (jNat + 1) (2 * jNat + 1), cotGrid N r δ := by
      have hs_l : ∑ r ∈ Finset.Ico 0 jNat, cotGrid N r δ =
          ∑ k ∈ Finset.Icc 1 jNat, cotGrid N (jNat - k) δ :=
        (Finset.sum_bij (fun k _ ↦ jNat - k)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
          (fun a ha b hb h ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun r hr ↦ ⟨jNat - r, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Ico] at hr; omega⟩)
          (fun _ _ ↦ rfl)).symm
      have hs_r : ∑ r ∈ Finset.Ico (jNat + 1) (2 * jNat + 1), cotGrid N r δ =
          ∑ k ∈ Finset.Icc 1 jNat, cotGrid N (jNat + k) δ :=
        (Finset.sum_bij (fun k _ ↦ jNat + k)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun r hr ↦ ⟨r - jNat, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Ico] at hr; omega⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hs_l, hs_r, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact mul_le_of_le_one_left (add_nonneg (cotGrid_nonneg hN1 (by omega) hδ0 hδ1)
          (cotGrid_nonneg hN1 (by omega) hδ0 hδ1)) (hw_le k)
    have hmerge : (∑ r ∈ Finset.Ico 0 jNat, cotGrid N r δ) + cotGrid N jNat δ +
        (∑ r ∈ Finset.Ico (jNat + 1) (2 * jNat + 1), cotGrid N r δ) =
        ∑ r ∈ Finset.range (2 * jNat + 1), cotGrid N r δ := by
      have hcon := Finset.sum_Ico_consecutive (fun r ↦ cotGrid N r δ)
        (Nat.zero_le jNat) (by omega : jNat ≤ 2 * jNat + 1)
      rw [Finset.range_eq_Ico, ← hcon,
        ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : jNat < 2 * jNat + 1),
        Finset.sum_insert (by simp)]
      ring
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : 2 * jNat + 1 ≤ N))
      fun r hr _ ↦ cotGrid_nonneg hN1 (Finset.mem_range.mp hr) hδ0 hδ1
    linarith

private lemma sum_clenshawCurtis_cot_right_le {N jNat : ℕ} (hN : 2 ≤ N) (h2j : 2 * jNat ≤ N - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ ¬ k.1 ≤ jNat),
      chebyshevEndpointWeight N k * (cotGrid N (k.1 - jNat - 1) (1 - δ) +
        if jNat + k.1 < N then 0 else cotGrid N (2 * N - jNat - k.1 - 1) (1 - δ)) ≤
      ∑ r ∈ Finset.range N, cotGrid N r (1 - δ) := by
  have hN1 : 1 ≤ N := by omega
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = N then 1 / 2 else 1
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  rw [show ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ ¬ k.1 ≤ jNat),
        chebyshevEndpointWeight N k * (cotGrid N (k.1 - jNat - 1) (1 - δ) +
          if jNat + k.1 < N then 0 else cotGrid N (2 * N - jNat - k.1 - 1) (1 - δ)) =
      ∑ k ∈ Finset.Ico (jNat + 1) (N + 1), w k * (cotGrid N (k - jNat - 1) (1 - δ) +
        if jNat + k < N then 0 else cotGrid N (2 * N - jNat - k - 1) (1 - δ)) from
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_Ico.mp hk).1; dsimp; omega⟩, rfl⟩)
      (fun k _ ↦ by rw [chebyshevEndpointWeight_def]),
    Finset.sum_Ico_succ_top (by omega : jNat + 1 ≤ N),
    show w N * (cotGrid N (N - jNat - 1) (1 - δ) +
        if jNat + N < N then 0 else cotGrid N (2 * N - jNat - N - 1) (1 - δ)) =
      cotGrid N (N - jNat - 1) (1 - δ) by
      rw [show w N = 1 / 2 by simp [w], ite_eq_right_iff.mpr (by omega),
        show 2 * N - jNat - N - 1 = N - jNat - 1 by omega]; ring]
  have hmid : ∑ k ∈ Finset.Ico (jNat + 1) N, w k * (cotGrid N (k - jNat - 1) (1 - δ) +
        if jNat + k < N then 0 else cotGrid N (2 * N - jNat - k - 1) (1 - δ)) ≤
      (∑ r ∈ Finset.Ico 0 (N - jNat - 1), cotGrid N r (1 - δ)) +
      ∑ r ∈ Finset.Ico (N - jNat) N, cotGrid N r (1 - δ) := by
    have hle1 : ∑ k ∈ Finset.Ico (jNat + 1) N, w k * (cotGrid N (k - jNat - 1) (1 - δ) +
          if jNat + k < N then 0 else cotGrid N (2 * N - jNat - k - 1) (1 - δ)) ≤
        (∑ k ∈ Finset.Ico (jNat + 1) N, cotGrid N (k - jNat - 1) (1 - δ)) +
        ∑ k ∈ Finset.Ico (jNat + 1) N,
          if jNat + k < N then 0 else cotGrid N (2 * N - jNat - k - 1) (1 - δ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      refine mul_le_of_le_one_left (add_nonneg (cotGrid_nonneg hN1 (by omega) h1δ (by linarith))
        (by
          split_ifs
          · exact le_rfl
          · exact cotGrid_nonneg hN1 (by omega) h1δ (by linarith))) (hw_le k)
    have hcut : ∑ k ∈ Finset.Ico (jNat + 1) N,
          (if jNat + k < N then 0 else cotGrid N (2 * N - jNat - k - 1) (1 - δ)) =
        ∑ k ∈ Finset.Ico (N - jNat) N, cotGrid N (2 * N - jNat - k - 1) (1 - δ) := by
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left (by omega : jNat + 1 ≤ N - jNat))
        fun k hk hn ↦ by
          simp only [Finset.mem_Ico] at hk hn
          exact ite_eq_left_iff.mpr (by omega)]
      exact Finset.sum_congr rfl fun k hk ↦
        ite_eq_right_iff.mpr fun hlt ↦ by simp only [Finset.mem_Ico] at hk; omega
    rw [hcut,
      show ∑ k ∈ Finset.Ico (jNat + 1) N, cotGrid N (k - jNat - 1) (1 - δ) =
        ∑ r ∈ Finset.Ico 0 (N - jNat - 1), cotGrid N r (1 - δ) from
        Finset.sum_bij (fun k _ ↦ k - jNat - 1)
          (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
          (fun a ha b hb h ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
          (fun r hr ↦ ⟨r + jNat + 1, by simp only [Finset.mem_Ico] at hr ⊢; omega, by omega⟩)
          fun _ _ ↦ rfl,
      show ∑ k ∈ Finset.Ico (N - jNat) N, cotGrid N (2 * N - jNat - k - 1) (1 - δ) =
        ∑ r ∈ Finset.Ico (N - jNat) N, cotGrid N r (1 - δ) from
        Finset.sum_bij (fun k _ ↦ 2 * N - jNat - k - 1)
          (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
          (fun a ha b hb h ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
          (fun r hr ↦ ⟨2 * N - jNat - r - 1, by simp only [Finset.mem_Ico] at hr ⊢; omega,
            by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl] at hle1
    exact hle1
  have hmerge : (∑ r ∈ Finset.Ico 0 (N - jNat - 1), cotGrid N r (1 - δ)) +
      cotGrid N (N - jNat - 1) (1 - δ) +
      (∑ r ∈ Finset.Ico (N - jNat) N, cotGrid N r (1 - δ)) =
      ∑ r ∈ Finset.range N, cotGrid N r (1 - δ) := by
    have hcon := Finset.sum_Ico_consecutive (fun r ↦ cotGrid N r (1 - δ))
      (Nat.zero_le (N - jNat - 1)) (by omega : N - jNat - 1 ≤ N)
    rw [Finset.range_eq_Ico, ← hcon,
      ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : N - jNat - 1 < N),
      Finset.sum_insert (by simp), show N - jNat - 1 + 1 = N - jNat by omega]
    ring
  linarith

private lemma lebesgueFunction_clenshawCurtis_half_le {N : ℕ} (hN2 : 2 ≤ N) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_half : θ ≤ Real.pi / 2)
    (hne : ∀ i : Fin (N + 1), θ ≠ (i : ℝ) * Real.pi / (N : ℝ)) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes N)
      ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ ≤
    (2 / Real.pi) * Real.log (N : ℝ) + 1 := by
  have hN : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Step 1: Locate `θ` between nodes `jNat` and `jNat + 1` with fractional offset `δ ∈ (0, 1)`.
  let jNat : ℕ := Nat.floor (θ * (N : ℝ) / Real.pi)
  have hj_le_r : (jNat : ℝ) ≤ θ * (N : ℝ) / Real.pi := Nat.floor_le (by positivity)
  have hlt_s : θ * (N : ℝ) / Real.pi < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2j : 2 * jNat ≤ N - 1 := by
    have hjh : (jNat : ℝ) ≤ (N : ℝ) / 2 :=
      hj_le_r.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_half hNR.le)
        Real.pi_pos.le).trans_eq (by field_simp [Real.pi_ne_zero]))
    have h2le : 2 * jNat ≤ N := by
      exact_mod_cast (show ((2 * jNat : ℕ) : ℝ) ≤ N by push_cast; linarith)
    by_cases heq : 2 * jNat = N
    · exfalso
      have hjR : (jNat : ℝ) = (N : ℝ) / 2 := by
        have : ((2 * jNat : ℕ) : ℝ) = (N : ℝ) := Nat.cast_inj.mpr heq; push_cast at this; linarith
      have hθe : θ = Real.pi / 2 := by
        have : (N : ℝ) / 2 ≤ θ * (N : ℝ) / Real.pi := by linarith
        rw [le_div_iff₀ Real.pi_pos] at this; nlinarith [Real.pi_pos]
      exact hne ⟨jNat, by omega⟩ (by dsimp; rw [hθe, hjR]; field_simp [hNR.ne'])
    · omega
  let δ : ℝ := θ * (N : ℝ) / Real.pi - (jNat : ℝ)
  have hδ0 : 0 < δ := lt_of_le_of_ne (by dsimp [δ]; linarith) fun h0 ↦ hne ⟨jNat, by omega⟩ (by
    have : θ * (N : ℝ) / Real.pi = (jNat : ℝ) := by dsimp [δ] at h0; linarith
    rw [div_eq_iff Real.pi_pos.ne'] at this; dsimp; field_simp [hNR.ne']; linarith)
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hθ_eq : θ = ((jNat : ℝ) + δ) * Real.pi / (N : ℝ) := by
    dsimp [δ]; field_simp [Real.pi_pos.ne', hNR.ne']; ring
  have hsinδ_nn : 0 ≤ Real.sin (δ * Real.pi) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos hδ1)).le
  -- Step 2: Split the Lebesgue function across `k ≤ jNat` and `jNat < k` and bound each sum.
  have hterm := clenshawCurtis_basis_term_le hN h2j hθ_pos hθ_half hδ0 hδ1 hθ_eq hne
  have hleft := sum_clenshawCurtis_cot_left_le hN2 h2j hδ0 hδ1
  have hright := sum_clenshawCurtis_cot_right_le hN2 h2j hδ0 hδ1
  rw [Lagrange.lebesgueFunction_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (N + 1) ↦ k.1 ≤ jNat)]
  have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ jNat),
      |(Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ)| ≤
      Real.sin (δ * Real.pi) / (2 * (N : ℝ)) * ∑ r ∈ Finset.range N, cotGrid N r δ :=
    (Finset.sum_le_sum fun k hk ↦ by
      have h1 := hterm k
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h] at h1).trans
      ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left hleft (div_nonneg hsinδ_nn (by positivity))))
  have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ ¬ k.1 ≤ jNat),
      |(Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ)| ≤
      Real.sin (δ * Real.pi) / (2 * (N : ℝ)) * ∑ r ∈ Finset.range N, cotGrid N r (1 - δ) :=
    (Finset.sum_le_sum fun k hk ↦ by
      have h1 := hterm k
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hk).2] at h1).trans
      ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left hright (div_nonneg hsinδ_nn (by positivity))))
  -- Step 3: Apply the analytic cotangent-sum bound.
  have htot := add_le_add hs1 hs2
  rw [← mul_add, ← Finset.sum_add_distrib] at htot
  exact htot.trans (cot_split_bound hN2 hδ0 hδ1)

private lemma eval_basis_clenshawCurtisNode_rev {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) (k : Fin (N + 1)) :
    (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k.rev).eval
      (Real.cos (Real.pi - θ)) =
      (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).eval (Real.cos θ) := by
  have hrev_node : ∀ j : Fin (N + 1),
      chebyshevGaussLobattoNodes N j.rev = -chebyshevGaussLobattoNodes N j := fun j ↦ by
    rw [chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond, chebyshevNodeSecond_rev hN]
  let p : ℝ[X] := (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).comp (-Polynomial.X)
  have hp_deg : p.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 := Polynomial.natDegree_comp_le
      (p := Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k) (q := -Polynomial.X)
    have h2 : (Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k).natDegree = N := by
      simpa using Lagrange.natDegree_basis
        (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn (Finset.mem_univ k)
    have h3 : (-Polynomial.X : ℝ[X]).natDegree = 1 := by simp
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (by nlinarith))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
  have hp_eq : p = Lagrange.basis Finset.univ (chebyshevGaussLobattoNodes N) k.rev := by
    rw [Lagrange.eq_interpolate (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn hp_deg]
    dsimp [Lagrange.interpolate]
    rw [Finset.sum_eq_single k.rev]
    · simp only [p, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hrev_node,
        neg_neg, Lagrange.eval_basis_self
          (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn (Finset.mem_univ k),
        Polynomial.C_1, one_mul]
    · intro i _ hik
      have hne : k ≠ i.rev := fun h ↦ hik (by rw [h, Fin.rev_rev])
      simp only [p, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← hrev_node i,
        Lagrange.eval_basis_of_ne hne (Finset.mem_univ i.rev), map_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  simpa [p, Real.cos_pi_sub] using (congrArg (Polynomial.eval (Real.cos (Real.pi - θ))) hp_eq).symm

private lemma lebesgueFunction_clenshawCurtis_cos_pi_sub {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes N)
      ⟨Real.cos (Real.pi - θ), Real.neg_one_le_cos _, Real.cos_le_one _⟩ =
    Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes N)
      ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ := by
  rw [Lagrange.lebesgueFunction_apply, Lagrange.lebesgueFunction_apply]
  exact Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩)
    fun k _ ↦ by dsimp only; rw [← eval_basis_clenshawCurtisNode_rev hN θ k.rev, Fin.rev_rev]

/-! ### 3. Exact Small-Degree Evaluations, Sharp Bounds, and Near-Best Approximation -/

private lemma lebesgueFunction_chebyshev_one_eq (t : Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 1) t = 1 := by
  rw [Lagrange.lebesgueFunction_apply, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1),
    chebyshevGaussLobattoNodes_eq_chebyshevNodeSecond]
  simp only [Lagrange.basisDivisor, chebyshevNodeSecond_def, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, div_one, Real.cos_zero, Real.cos_pi,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have ht1 : -1 ≤ t.1 := t.2.1
  have ht2 : t.1 ≤ 1 := t.2.2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

private lemma lebesgueFunction_chebyshev_two_eq (t : Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 2) t =
      |t.1 * (t.1 + 1) / 2| + |1 - t.1 ^ 2| + |t.1 * (t.1 - 1) / 2| := by
  have hx0 : chebyshevGaussLobattoNodes 2 0 = 1 :=
    Polynomial.Chebyshev.clenshawCurtisNode_zero 2
  have hx1 : chebyshevGaussLobattoNodes 2 1 = 0 := by
    change Polynomial.Chebyshev.clenshawCurtisNode 2 1 = 0
    rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
    simp [Real.cos_pi_div_two]
  have hx2 : chebyshevGaussLobattoNodes 2 2 = -1 := by
    change Polynomial.Chebyshev.clenshawCurtisNode 2 2 = -1
    rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
    have hpi : ((2 : Fin 3) : ℝ) * Real.pi / (2 : ℕ) = Real.pi := by
      simp only [Fin.val_two, Nat.cast_ofNat]; ring
    rw [hpi, Real.cos_pi]
  rw [Lagrange.lebesgueFunction_apply, Fin.sum_univ_three]
  simp only [Lagrange.basis,
    show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
    show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, hx0, hx1, hx2]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- **Exact evaluation at $N = 0$**: for the single Chebyshev--Gauss--Lobatto node $x_0 = 1$,
the Lebesgue constant satisfies $\Lambda_0 = 1$. -/
theorem lebesgueConstant_chebyshev_zero :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes 0) = 1 := by
  rw [Lagrange.lebesgueConstant_def]
  have hfun : ∀ t : Set.Icc (-1 : ℝ) 1,
      Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 0) t = 1 := fun t ↦ by
    rw [Lagrange.lebesgueFunction_apply, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      Finset.sum_singleton, Lagrange.basis_singleton]
    simp
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, hfun t, abs_one]
  · have hle := ContinuousMap.norm_coe_le_norm
      (Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 0)) ⟨0, by norm_num⟩
    rwa [hfun, Real.norm_eq_abs, abs_one] at hle

/-- **Exact evaluation at $N = 1$**: on the two Chebyshev--Gauss--Lobatto nodes $\{1, -1\}$,
the Lebesgue constant satisfies $\Lambda_1 = 1$. -/
theorem lebesgueConstant_chebyshev_one :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes 1) = 1 := by
  rw [Lagrange.lebesgueConstant_def]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, lebesgueFunction_chebyshev_one_eq t, abs_one]
  · have hle := ContinuousMap.norm_coe_le_norm
      (Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 1)) ⟨0, by norm_num⟩
    rwa [lebesgueFunction_chebyshev_one_eq, Real.norm_eq_abs, abs_one] at hle

/-- **Exact evaluation at $N = 2$**: on the three Chebyshev--Gauss--Lobatto nodes $\{1, 0, -1\}$,
the Lebesgue constant satisfies $\Lambda_2 = \frac{5}{4}$. -/
theorem lebesgueConstant_chebyshev_two :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes 2) = 5 / 4 := by
  rw [Lagrange.lebesgueConstant_def]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      rw [Lagrange.lebesgueFunction_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      lebesgueFunction_chebyshev_two_eq t]
    have ht1 : -1 ≤ t.1 := t.2.1
    have ht2 : t.1 ≤ 1 := t.2.2
    have hmid : 0 ≤ 1 - t.1 ^ 2 := by nlinarith
    rw [abs_of_nonneg hmid]
    rcases le_total t.1 0 with hneg | hpos
    · rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (t.1 + 1 / 2)]
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (t.1 - 1 / 2)]
  · let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    have hval : Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 2) x₀ = 5 / 4 := by
      rw [lebesgueFunction_chebyshev_two_eq x₀]
      norm_num [x₀]
    have hle := ContinuousMap.norm_coe_le_norm
      (Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes 2)) x₀
    rwa [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hle

/-- **Sharper logarithmic Lebesgue-constant bound** for $N \ge 1$:
$\Lambda_N \le \frac{2}{\pi} \log N + 1$. -/
theorem lebesgueConstant_chebyshev_logGrowth_of_pos {N : ℕ} (hN : 1 ≤ N) :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes N) ≤
      (2 / Real.pi) * Real.log (N : ℝ) + 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [lebesgueConstant_chebyshev_one]; simp
  have hN2' : 2 ≤ N := Nat.succ_le_of_lt hN2
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN); positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    rw [Lagrange.lebesgueFunction_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    show t = ⟨Real.cos (Real.arccos t.1), Real.neg_one_le_cos _, Real.cos_le_one _⟩ from
      Subtype.ext (Real.cos_arccos t.2.1 t.2.2).symm]
  set θ := Real.arccos t.1
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg t.1
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi t.1
  by_cases hnode : ∃ i : Fin (N + 1), θ = (i : ℝ) * Real.pi / (N : ℝ)
  · obtain ⟨i, hi⟩ := hnode
    have hle : Lagrange.lebesgueFunction (-1) 1 (chebyshevGaussLobattoNodes N)
        ⟨chebyshevGaussLobattoNodes N i,
          Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N i⟩ ≤ 1 := by
      rw [Lagrange.lebesgueFunction_apply, Finset.sum_eq_single i]
      · rw [Lagrange.eval_basis_self (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn
          (Finset.mem_univ i), abs_one]
      · intro j _ hji; rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), abs_zero]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    have hcoeff : 0 ≤ (2 / Real.pi) * Real.log (N : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN))
    have hpt : (⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ : Set.Icc (-1 : ℝ) 1) =
        ⟨chebyshevGaussLobattoNodes N i,
          Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N i⟩ :=
      Subtype.ext (show Real.cos θ = chebyshevGaussLobattoNodes N i by
        rw [hi, ← Polynomial.Chebyshev.clenshawCurtisNode_eq_cos N i])
    rw [hpt]
    exact hle.trans (by linarith)
  push Not at hnode
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · exact lebesgueFunction_clenshawCurtis_half_le hN2'
      (lt_of_le_of_ne hθ0 fun h0 ↦ hnode 0 (by simp [← h0])) hle hnode
  · have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne hθpi fun hp ↦
      hnode (Fin.last N) (by simp [Fin.last, hp, hNR.ne'])
    rw [← lebesgueFunction_clenshawCurtis_cos_pi_sub hN θ]
    refine lebesgueFunction_clenshawCurtis_half_le hN2' (by linarith) (by linarith)
      fun i hi ↦ hnode i.rev ?_
    rw [show (i.rev : ℕ) = N - i.1 by simp [Fin.val_rev],
      Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
    have hi' : (i : ℝ) * Real.pi / (N : ℝ) = Real.pi - θ := hi.symm
    field_simp [hNR.ne'] at hi' ⊢
    linarith

/-- **Logarithmic Lebesgue-constant growth bound**: for every $N \in \mathbb{N}$,
$\Lambda_N \le \frac{2}{\pi} \log(N + 1) + 1$. -/
theorem lebesgueConstant_chebyshev_logGrowth (N : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes N) ≤
      (2 / Real.pi) * Real.log ((N : ℝ) + 1) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [lebesgueConstant_chebyshev_zero]; simp
  · refine (lebesgueConstant_chebyshev_logGrowth_of_pos hN).trans ?_
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)
    have : 0 < Real.pi := Real.pi_pos
    gcongr

/-- **Explicit logarithmic near-best approximation bound**: for all $N \in \mathbb{N}$ and
$f \in C([-1, 1], \mathbb{R})$,
$\|f - L_N^{\mathrm{CC}} f\|_\infty \le \left(2 + \frac{2}{\pi}\log(N + 1)\right) E_N(f)$. -/
theorem norm_sub_chebyshevInterp_le_logGrowth (N : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖f - Polynomial.Chebyshev.clenshawCurtisProjector N f‖ ≤
      (2 + (2 / Real.pi) * Real.log ((N : ℝ) + 1)) *
        Polynomial.bestUniformError (-1) 1 N f := by
  rw [Polynomial.Chebyshev.clenshawCurtisProjector_def]
  exact (Lagrange.norm_sub_nodalProjector_le (Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N)
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N) f).trans <|
    mul_le_mul_of_nonneg_right (by linarith [lebesgueConstant_chebyshev_logGrowth N])
      (Polynomial.bestUniformError_nonneg (-1) 1 N f)

-- Non-vacuity and sharpness sanity check at `N = 2`.
example :
    0 < (1 / (2 * Real.pi)) * Real.log 2 ∧
    (1 / (2 * Real.pi)) * Real.log 2 ≤
      Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes 2) ∧
    (5 / 4 : ℝ) ≤ Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes 2) ∧
    Lagrange.lebesgueConstant (-1) 1 (chebyshevGaussLobattoNodes 2) ≤
      (2 / Real.pi) * Real.log 2 + 1 := by
  refine ⟨by positivity, ?_, lebesgueConstant_chebyshev_two.ge,
    lebesgueConstant_chebyshev_logGrowth_of_pos (N := 2) (by decide) |>.trans_eq (by norm_num)⟩
  simpa using Polynomial.Chebyshev.log_le_lebesgueConstant_clenshawCurtisNode (n := 2) (by decide)

end PaperLib.NumericalAnalysis.Spectral

end
