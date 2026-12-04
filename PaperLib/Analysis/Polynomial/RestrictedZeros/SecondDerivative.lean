/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.RestrictedZeros.Defs

import PaperLib.Algebra.Polynomial.NodalDerivative
import PaperLib.Analysis.Polynomial.RestrictedZeros.WeightedTuran

/-!
# Babenko–Pichugov Sharp Second-Derivative Uniform Inequality

Babenko–Pichugov's sharp second-derivative reverse Markov inequality on `[-1, 1]` for degree-`n`
complex polynomials all of whose zeros lie in `[-1, 1]` (`Polynomial.unitIntervalZeroClass n`),
together with exact extremal attainment at `(X + 1) ^ n` for `1 ≤ n ≤ 5` and at `(1 - X ^ 2) ^ 3`
for `n = 6`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Analysis.Polynomial.babenkoPichugov_second_derivative_lpNorm_top_ge`:
  `‖P''‖_{L^∞[-1, 1]} ≥ min n (n * (n - 1) / 4) * ‖P‖_{L^∞[-1, 1]}` for `1 ≤ n` and
  `P ∈ unitIntervalZeroClass n`.
* `PaperLib.Analysis.Polynomial.babenkoPichugov_second_derivative_X_add_one_pow_eq`:
  exact equality for `(X + 1) ^ n` when `1 ≤ n ≤ 5`.
* `PaperLib.Analysis.Polynomial.babenkoPichugov_second_derivative_one_sub_X_sq_cube_eq`:
  membership of `(1 - X ^ 2) ^ 3 ∈ unitIntervalZeroClass 6` and exact equality at `n = 6`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapter 3,
  ISBN 0-07-100276-6.
* [R. Beals, *Analysis: An Introduction*][beals2004] (2004), Cambridge University Press, ISBN
  0521600472.

## Tags

polynomial, restricted zeros, second derivative, reverse Markov inequality, Turán inequality
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal Polynomial

namespace PaperLib.Analysis.Polynomial

/-! ### Private Scaling, Endpoint, and Interior Ratio Helpers -/

private lemma lpNorm_C_mul_map_real (c : ℂ) (Q : ℝ[X]) (p : ℝ≥0∞) (μ : Measure ℝ) :
    lpNorm (fun x : ℝ ↦ (C c * Q.map (algebraMap ℝ ℂ)).eval (x : ℂ)) p μ =
      ‖c‖ * lpNorm (fun x : ℝ ↦ Q.eval x) p μ := by
  have hfun : (fun x : ℝ ↦ (C c * Q.map (algebraMap ℝ ℂ)).eval (x : ℂ)) =
      c • fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ) := by
    ext x
    change (C c * Q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = c * ((Q.eval x : ℝ) : ℂ)
    rw [eval_mul, eval_C, eval_map, ← Complex.coe_algebraMap, eval₂_hom, Complex.coe_algebraMap]
  have hreal : lpNorm (fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ)) p μ =
      lpNorm (fun x : ℝ ↦ Q.eval x) p μ := by
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ ((Q.eval x : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.comp Q.continuous).aestronglyMeasurable
    have hf : AEStronglyMeasurable (fun x : ℝ ↦ Q.eval x) μ :=
      Q.continuous.aestronglyMeasurable
    rw [← lpNorm_norm hg, show (fun x : ℝ ↦ ‖((Q.eval x : ℝ) : ℂ)‖) =
      fun x : ℝ ↦ ‖Q.eval x‖ from funext fun x ↦ Complex.norm_real _, lpNorm_norm hf]
  rw [hfun, lpNorm_const_smul, hreal, coe_nnNorm]

private lemma second_derivative_endpoint_ge {n : ℕ} (u : Fin n → ℝ)
    (hu : ∀ k : Fin n, (1 / 2 : ℝ) ≤ u k) :
    (n : ℝ) * (n - 1) / 4 ≤ |(∑ k : Fin n, u k) ^ 2 - ∑ k : Fin n, u k ^ 2| := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn
  · have h0 : (n : ℝ) * (n - 1) / 4 = 0 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num
    rw [h0]
    exact abs_nonneg _
  · have hsum_prod : (∑ k : Fin n, u k) ^ 2 - ∑ k : Fin n, u k ^ 2 =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, u j * u k := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ j : Fin n, ∑ k : Fin n, u j * u k =
          u j ^ 2 + ∑ k ∈ Finset.univ.erase j, u j * u k := fun j ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sq]
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    have hterm : ∀ j : Fin n, ∀ k ∈ Finset.univ.erase j, (1 / 4 : ℝ) ≤ u j * u k := by
      intro j k _
      have hj : 0 ≤ u j := le_trans (by norm_num) (hu j)
      calc
        (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ u j * u k := mul_le_mul (hu j) (hu k) (by norm_num) hj
    have hsum_ge : (n : ℝ) * (n - 1) / 4 ≤
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, u j * u k := by
      calc
        (n : ℝ) * (n - 1) / 4 = ∑ _j : Fin n, ∑ _k ∈ Finset.univ.erase _j, (1 / 4 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          ring
        _ ≤ ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, u j * u k :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦ hterm j k hk
    rw [hsum_prod]
    exact hsum_ge.trans (le_abs_self _)

private lemma second_derivative_endpoint_ratio_ge {n : ℕ} {x₀ : ℝ} (hx₀ : x₀ = -1 ∨ x₀ = 1)
    {r : Fin n → ℝ} (hr : ∀ k, r k ∈ Set.Icc (-1 : ℝ) 1) (hne : ∀ k, x₀ - r k ≠ 0) :
    (n : ℝ) * (n - 1) / 4 ≤
      |(∑ k : Fin n, (x₀ - r k)⁻¹) ^ 2 - ∑ k : Fin n, (x₀ - r k)⁻¹ ^ 2| := by
  let u : Fin n → ℝ := fun k ↦ (x₀ - r k)⁻¹
  have hx₀_sq : x₀ ^ 2 = 1 := by rcases hx₀ with rfl | rfl <;> norm_num
  have hhalf : ∀ k : Fin n, (1 / 2 : ℝ) ≤ x₀ * u k := by
    intro k
    have hpos : 0 < 1 - x₀ * r k := by
      rcases hx₀ with rfl | rfl
      · have hne' : -1 - r k ≠ 0 := hne k
        rcases lt_or_eq_of_le (hr k).1 with hlt | heq
        · linarith
        · exact absurd (by linarith) hne'
      · have hne' : 1 - r k ≠ 0 := hne k
        rcases lt_or_eq_of_le (hr k).2 with hlt | heq
        · linarith
        · exact absurd (by linarith) hne'
    have hle2 : 1 - x₀ * r k ≤ 2 := by
      rcases hx₀ with rfl | rfl <;> linarith [(hr k).1, (hr k).2]
    have hinv : (1 / 2 : ℝ) ≤ (1 - x₀ * r k)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hpos hle2
    have heq : x₀ * u k = (1 - x₀ * r k)⁻¹ := by
      have hmul : x₀ * (x₀ - r k) = 1 - x₀ * r k := by linear_combination hx₀_sq
      have hx₀_inv : x₀⁻¹ = x₀ := by rcases hx₀ with rfl | rfl <;> norm_num
      dsimp only [u]
      rw [← hmul, mul_inv, hx₀_inv, mul_comm]
    linarith
  have hge := second_derivative_endpoint_ge (fun k ↦ x₀ * u k) hhalf
  have hsq : (∑ k : Fin n, x₀ * u k) ^ 2 - ∑ k : Fin n, (x₀ * u k) ^ 2 =
      (∑ k : Fin n, u k) ^ 2 - ∑ k : Fin n, u k ^ 2 := by
    simp_rw [← Finset.mul_sum, mul_pow, ← Finset.mul_sum, hx₀_sq, one_mul]
  rwa [hsq] at hge

private lemma eval_derivative_eq_zero_of_isMaxOn_abs_Ioo {Q : ℝ[X]} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hQ_ne : Q.eval x₀ ≠ 0)
    (hmax : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ |Q.eval x₀|) :
    Q.derivative.eval x₀ = 0 := by
  have hlocal : IsLocalMax (fun x ↦ |Q.eval x|) x₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun x hx ↦
      hmax x (Set.Ioo_subset_Icc_self hx)
  rcases lt_or_gt_of_ne hQ_ne with hneg | hpos
  · have hlocal_min : IsLocalMin (fun x ↦ Q.eval x) x₀ := by
      have hpre := Q.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
      filter_upwards [hlocal, hpre] with x hx_abs hx_neg
      rw [abs_of_neg hx_neg, abs_of_neg hneg] at hx_abs
      linarith
    exact hlocal_min.hasDerivAt_eq_zero (Q.hasDerivAt x₀)
  · have hlocal_max : IsLocalMax (fun x ↦ Q.eval x) x₀ := by
      have hpre := Q.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
      filter_upwards [hlocal, hpre] with x hx_abs hx_pos
      rw [abs_of_pos hx_pos, abs_of_pos hpos] at hx_abs
      exact hx_abs
    exact hlocal_max.hasDerivAt_eq_zero (Q.hasDerivAt x₀)

private lemma inv_sub_sq_add_weighted_ge {x₀ r : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hne : x₀ - r ≠ 0) :
    1 / (1 - x₀ ^ 2) ≤ (x₀ - r)⁻¹ ^ 2 + (2 * x₀ / (1 - x₀ ^ 2)) * (x₀ - r)⁻¹ := by
  let u : ℝ := (x₀ - r)⁻¹
  have h1p : 0 < 1 + x₀ := by linarith [hx₀.1]
  have h1m : 0 < 1 - x₀ := by linarith [hx₀.2]
  have h1x₀ : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have hfac : 0 ≤ (u + 1 / (1 - x₀)) * (u - 1 / (1 + x₀)) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hne).symm with hlt | hgt
    · have h1 : 1 / (1 + x₀) ≤ u := by
        have hpos1 : 0 < x₀ - r := by linarith
        have hle1 : x₀ - r ≤ 1 + x₀ := by linarith [hr.1]
        simpa only [u, one_div] using one_div_le_one_div_of_le hpos1 hle1
      have h2 : 0 ≤ u + 1 / (1 - x₀) := by positivity
      exact mul_nonneg h2 (sub_nonneg.mpr h1)
    · have h1 : u ≤ -1 / (1 - x₀) := by
        have hpos1 : 0 < r - x₀ := by linarith
        have hle1 : r - x₀ ≤ 1 - x₀ := by linarith [hr.2]
        have hle_inv := one_div_le_one_div_of_le hpos1 hle1
        have hu_eq : u = -(r - x₀)⁻¹ := by
          dsimp only [u]
          rw [show x₀ - r = -(r - x₀) by ring, inv_neg]
        rw [hu_eq, neg_div, ← one_div]
        exact neg_le_neg (by simpa only [one_div] using hle_inv)
      have h2 : u - 1 / (1 + x₀) ≤ 0 := by
        have hneg1 : -1 / (1 - x₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) h1m.le
        have hpos_inv : 0 < 1 / (1 + x₀) := one_div_pos.mpr h1p
        linarith
      have h3 : u + 1 / (1 - x₀) ≤ 0 := by linarith [show -1 / (1 - x₀) + 1 / (1 - x₀) = 0 by ring]
      exact mul_nonneg_of_nonpos_of_nonpos h3 h2
  have hid : (u + 1 / (1 - x₀)) * (u - 1 / (1 + x₀)) =
      u ^ 2 + (2 * x₀ / (1 - x₀ ^ 2)) * u - 1 / (1 - x₀ ^ 2) := by
    field_simp [h1p.ne', h1m.ne', h1x₀.ne']
    ring
  linarith [hfac, hid]

private lemma second_derivative_monic_real_ge {n : ℕ} (Q : ℝ[X]) {r : Fin n → ℝ}
    (hr : ∀ k, r k ∈ Set.Icc (-1 : ℝ) 1) (hQ : Q = ∏ k : Fin n, (X - C (r k) : ℝ[X])) :
    min (n : ℝ) ((n : ℝ) * (n - 1) / 4) *
        lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ Q.derivative.derivative.eval x) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  -- Step 1: Attain the uniform norm at `x₀ ∈ [-1, 1]` and verify `Q(x₀) ≠ 0`.
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcontQ : ContinuousOn (fun x : ℝ ↦ Q.eval x) (Set.Icc (-1 : ℝ) 1) :=
    Q.continuous.continuousOn
  have hcontQ'' : ContinuousOn (fun x : ℝ ↦ Q.derivative.derivative.eval x) (Set.Icc (-1 : ℝ) 1) :=
    Q.derivative.derivative.continuous.continuousOn
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_Icc_norm_eq_lpNorm_top hab hcontQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_sub_C_ne_zero (r k)
  have hQ_pos : 0 < ‖Q.eval x₀‖ := by
    have hQ_pos' := lpNorm_eval_Icc_pos hab ENNReal.top_ne_zero
      (show Q.map (algebraMap ℝ ℂ) ≠ 0 from
        (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hQ0)
    have hscale := lpNorm_C_mul_map_real 1 Q ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
    simp only [map_one, one_mul, norm_one] at hscale
    rwa [hx₀_eq, ← hscale]
  have hx₀_ne_r : ∀ k : Fin n, x₀ - r k ≠ 0 := by
    intro k hk
    have h0 : Q.eval x₀ = 0 := by
      rw [hQ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [sub_eq_zero.mp hk])
    rw [h0, norm_zero] at hQ_pos
    exact lt_irrefl 0 hQ_pos
  have hQ_eval_ne : Q.eval x₀ ≠ 0 := norm_pos_iff.mp hQ_pos
  -- Step 2: Express `Q'(x₀)/Q(x₀)` and `Q''(x₀)/Q(x₀)` via `Lagrange.nodal`.
  have hQ_nodal : Q = Lagrange.nodal Finset.univ r := by rw [hQ, Lagrange.nodal_eq]
  have hx₀_nodal : ∀ k ∈ (Finset.univ : Finset (Fin n)), x₀ ≠ r k := fun k _ h ↦
    hx₀_ne_r k (sub_eq_zero.mpr h)
  let u : Fin n → ℝ := fun k ↦ (x₀ - r k)⁻¹
  have hlog1 : Q.derivative.eval x₀ / Q.eval x₀ = ∑ k : Fin n, u k := by
    rw [hQ_nodal, eval_derivative_nodal_div_eval Finset.univ r hx₀_nodal]
    simp only [u, one_div]
  have hlog2 : Q.derivative.derivative.eval x₀ / Q.eval x₀ =
      (∑ k : Fin n, u k) ^ 2 - ∑ k : Fin n, u k ^ 2 := by
    have h := eval_second_derivative_nodal_div_eval Finset.univ r hx₀_nodal
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_comp, one_div] at h
    rw [hQ_nodal]
    simpa only [u, pow_two, mul_inv] using h
  -- Step 3: Lower-bound `|Q''(x₀)/Q(x₀)|` at endpoints `x₀ = ±1` and interior critical points.
  have hbound_x₀ : min (n : ℝ) ((n : ℝ) * (n - 1) / 4) ≤
      |Q.derivative.derivative.eval x₀ / Q.eval x₀| := by
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx_gt
    · rw [hlog2]
      exact (min_le_right _ _).trans
        (second_derivative_endpoint_ratio_ge (Or.inl rfl) hr hx₀_ne_r)
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx_lt
      · rw [hlog2]
        exact (min_le_right _ _).trans
          (second_derivative_endpoint_ratio_ge (Or.inr rfl) hr hx₀_ne_r)
      · have hmax : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ |Q.eval x₀| := by
          intro x hx
          have hle := norm_le_lpNorm_restrict_Icc_top hab hcontQ hx
          rwa [← hx₀_eq, Real.norm_eq_abs, Real.norm_eq_abs] at hle
        have hQ'_0 : Q.derivative.eval x₀ = 0 :=
          eval_derivative_eq_zero_of_isMaxOn_abs_Ioo ⟨hx_gt, hx_lt⟩ hQ_eval_ne hmax
        have hsum_u0 : ∑ k : Fin n, u k = 0 := by rw [← hlog1, hQ'_0, zero_div]
        have h1x₀ : 0 < 1 - x₀ ^ 2 := by nlinarith [hx_gt, hx_lt]
        have hsum_sq : (n : ℝ) / (1 - x₀ ^ 2) ≤ ∑ k : Fin n, u k ^ 2 := by
          calc
            (n : ℝ) / (1 - x₀ ^ 2) = ∑ _k : Fin n, (1 / (1 - x₀ ^ 2)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            _ ≤ ∑ k : Fin n, (u k ^ 2 + (2 * x₀ / (1 - x₀ ^ 2)) * u k) :=
              Finset.sum_le_sum fun k _ ↦
                inv_sub_sq_add_weighted_ge ⟨hx_gt, hx_lt⟩ (hr k) (hx₀_ne_r k)
            _ = ∑ k : Fin n, u k ^ 2 + (2 * x₀ / (1 - x₀ ^ 2)) * ∑ k : Fin n, u k := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ = ∑ k : Fin n, u k ^ 2 := by rw [hsum_u0, mul_zero, add_zero]
        have hn_le : (n : ℝ) ≤ (n : ℝ) / (1 - x₀ ^ 2) :=
          (le_div_iff₀ h1x₀).mpr (mul_le_of_le_one_right (Nat.cast_nonneg n)
            (by nlinarith [sq_nonneg x₀]))
        rw [hlog2, hsum_u0, zero_pow two_ne_zero, zero_sub, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg (u k))]
        exact (min_le_left _ _).trans (hn_le.trans hsum_sq)
  -- Step 4: Multiply through by `|Q(x₀)| = ‖Q‖_{L^∞[-1, 1]}`.
  have h_top : |Q.derivative.derivative.eval x₀| ≤
      lpNorm (fun x : ℝ ↦ Q.derivative.derivative.eval x) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    simpa only [Real.norm_eq_abs] using norm_le_lpNorm_restrict_Icc_top hab hcontQ'' hx₀
  rw [abs_div, le_div_iff₀ (by simpa only [Real.norm_eq_abs] using hQ_pos)] at hbound_x₀
  rw [← hx₀_eq, Real.norm_eq_abs]
  exact hbound_x₀.trans h_top

/-! ### Main Theorems -/

/-- **Babenko–Pichugov Sharp Second-Derivative Uniform Inequality**: for every $n \ge 1$ and
$P \in \Pi_n$,
$\|P''\|_{L^\infty[-1, 1]} \ge \min\{n,\, n(n - 1)/4\}\,\|P\|_{L^\infty[-1, 1]}$. -/
theorem babenkoPichugov_second_derivative_lpNorm_top_ge {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) :
    min (n : ℝ) ((n : ℝ) * (n - 1) / 4) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ P.derivative.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rcases eq_or_lt_of_le hn with rfl | _
  · simp [lpNorm_nonneg]
  · obtain ⟨c, r, _, hr, rfl⟩ := exists_fin_roots_of_mem_unitIntervalZeroClass hP
    let Q : ℝ[X] := ∏ k : Fin n, (X - C (r k) : ℝ[X])
    have hQ : Q = ∏ k : Fin n, (X - C (r k) : ℝ[X]) := rfl
    rw [lpNorm_C_mul_map_real]
    have hderiv2 : (C c * Q.map (algebraMap ℝ ℂ)).derivative.derivative =
        C c * Q.derivative.derivative.map (algebraMap ℝ ℂ) := by
      simp [derivative_map]
    rw [hderiv2, lpNorm_C_mul_map_real]
    calc
      min (n : ℝ) ((n : ℝ) * (n - 1) / 4) *
          (‖c‖ * lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)))
        = ‖c‖ * (min (n : ℝ) ((n : ℝ) * (n - 1) / 4) *
            lpNorm (fun x : ℝ ↦ Q.eval x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by ring
      _ ≤ ‖c‖ * lpNorm (fun x : ℝ ↦ Q.derivative.derivative.eval x) ⊤
            (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
          mul_le_mul_of_nonneg_left (second_derivative_monic_real_ge Q hr hQ) (norm_nonneg c)

/-- Exact equality in `PaperLib.Analysis.Polynomial.babenkoPichugov_second_derivative_lpNorm_top_ge`
for $(X + 1)^n$ when $1 \le n \le 5$. -/
theorem babenkoPichugov_second_derivative_X_add_one_pow_eq {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).derivative.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      min (n : ℝ) ((n : ℝ) * (n - 1) / 4) *
        lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmin : min (n : ℝ) ((n : ℝ) * (n - 1) / 4) = (n : ℝ) * (n - 1) / 4 := by
    refine min_eq_right ?_
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn5' : (n : ℝ) ≤ 5 := by exact_mod_cast hn5
    nlinarith
  rw [hmin, lpNorm_X_add_one_pow_top_eq n]
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp
  · have h2d : ((X + 1 : ℂ[X]) ^ n).derivative.derivative =
        C ((n : ℂ) * ((n : ℂ) - 1)) * (X + 1 : ℂ[X]) ^ (n - 2) := by
      have h1 : ((X + 1 : ℂ[X]) ^ n).derivative = C (n : ℂ) * (X + 1 : ℂ[X]) ^ (n - 1) := by
        rw [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one,
          C_eq_natCast]
      rw [h1, derivative_C_mul, derivative_pow, derivative_add, derivative_X,
        derivative_one, add_zero, mul_one, C_eq_natCast, show n - 1 - 1 = n - 2 by omega,
        Nat.cast_sub (by omega), Nat.cast_one]
      simp only [map_mul, map_sub, map_one, ← C_eq_natCast]
      ring
    have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnm1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hnorm_eval : ∀ x : ℝ, -1 ≤ x →
        ‖((X + 1 : ℂ[X]) ^ n).derivative.derivative.eval (x : ℂ)‖ =
          (n : ℝ) * ((n : ℝ) - 1) * (x + 1) ^ (n - 2) := by
      intro x hx
      have hx1 : 0 ≤ x + 1 := by linarith
      rw [h2d]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one,
        ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_natCast,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hn_nn, abs_of_nonneg hnm1_nn, abs_of_nonneg hx1]
    have hab : (-1 : ℝ) < 1 := by norm_num
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).derivative.derivative.eval (x : ℂ))
        (Set.Icc (-1 : ℝ) 1) :=
      (((X + 1 : ℂ[X]) ^ n).derivative.derivative.continuous.comp
        Complex.continuous_ofReal).continuousOn
    rw [lpNorm_restrict_Icc_top_eq_sSup hab hcont]
    have hrhs : (n : ℝ) * (n - 1) / 4 * (2 : ℝ) ^ n = (n : ℝ) * (n - 1) * (2 : ℝ) ^ (n - 2) := by
      conv_lhs => rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ 2 by
        rw [← pow_add, show n - 2 + 2 = n by omega]]
      ring
    rw [hrhs]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hnorm_eval x hx.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _)
        (mul_nonneg hn_nn hnm1_nn)
    · refine le_csSup (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
          ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      dsimp only
      rw [hnorm_eval 1 (by norm_num)]
      norm_num

/-- Exact equality in `PaperLib.Analysis.Polynomial.babenkoPichugov_second_derivative_lpNorm_top_ge`
at $n = 6$ for $(1 - X^2)^3 \in \Pi_6$. -/
theorem babenkoPichugov_second_derivative_one_sub_X_sq_cube_eq :
    ((1 - X ^ 2 : ℂ[X]) ^ 3) ∈ unitIntervalZeroClass 6 ∧
      lpNorm (fun x : ℝ ↦ ((1 - X ^ 2 : ℂ[X]) ^ 3).derivative.derivative.eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
        min (6 : ℝ) ((6 : ℝ) * (6 - 1) / 4) *
          lpNorm (fun x : ℝ ↦ ((1 - X ^ 2 : ℂ[X]) ^ 3).eval (x : ℂ)) ⊤
            (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  -- Step 1: Verify `(1 - X ^ 2) ^ 3 ∈ Π_6` and compute its second derivative.
  have hmonic : (X ^ 2 - C (1 : ℂ)).Monic := monic_X_pow_sub_C 1 (by norm_num)
  have h_neg : (1 - X ^ 2 : ℂ[X]) ^ 3 = -((X ^ 2 - C (1 : ℂ)) ^ 3) := by
    simp only [map_one]
    ring
  have hne : ((1 - X ^ 2 : ℂ[X]) ^ 3) ≠ 0 := by
    rw [h_neg, neg_ne_zero]
    exact (hmonic.pow 3).ne_zero
  have hQ_mem : ((1 - X ^ 2 : ℂ[X]) ^ 3) ∈ unitIntervalZeroClass 6 := by
    refine ⟨?_, ?_⟩
    · rw [h_neg, degree_neg, degree_pow, degree_X_pow_sub_C (by norm_num) 1]
      rfl
    · intro z hz
      rw [mem_rootSet_of_ne hne, coe_aeval_eq_eval, eval_pow, eval_sub, eval_one, eval_pow, eval_X,
        pow_eq_zero_iff (by norm_num), sub_eq_zero, eq_comm, sq_eq_one_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
      · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by simp⟩
  refine ⟨hQ_mem, ?_⟩
  -- Step 2: Evaluate `‖(1 - X ^ 2) ^ 3‖_{L^∞[-1, 1]} = 1`.
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hmin : min (6 : ℝ) ((6 : ℝ) * (6 - 1) / 4) = 6 := by norm_num
  rw [hmin]
  have hP_norm : lpNorm (fun x : ℝ ↦ ((1 - X ^ 2 : ℂ[X]) ^ 3).eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = 1 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ((1 - X ^ 2 : ℂ[X]) ^ 3).eval (x : ℂ))
        (Set.Icc (-1 : ℝ) 1) :=
      (((1 - X ^ 2 : ℂ[X]) ^ 3).continuous.comp Complex.continuous_ofReal).continuousOn
    rw [lpNorm_restrict_Icc_top_eq_sSup hab hcont]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [eval_pow, eval_sub, eval_one, eval_X, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      have h1 : |1 - x ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [hx.1, hx.2])]
        nlinarith [sq_nonneg x]
      exact pow_le_one₀ (abs_nonneg _) h1
    · refine le_csSup (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
          ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  -- Step 3: Compute `P''(x) = 6(1 - x ^ 2)(5 x ^ 2 - 1)` and evaluate `‖P''‖_{L^∞[-1, 1]} = 6`.
  have hP''_eq : ((1 - X ^ 2 : ℂ[X]) ^ 3).derivative.derivative =
      C (6 : ℂ) * (1 - X ^ 2) * (C (5 : ℂ) * X ^ 2 - 1) := by
    have hd1 : ((1 - X ^ 2 : ℂ[X]) ^ 3).derivative = -C (6 : ℂ) * X * (1 - X ^ 2) ^ 2 := by
      rw [derivative_pow, derivative_sub, derivative_one, derivative_X_pow]
      simp only [Nat.cast_ofNat, C_ofNat]
      ring
    rw [hd1, derivative_mul, derivative_mul, derivative_neg, derivative_C, neg_zero, zero_mul,
      zero_add, derivative_X, mul_one, derivative_pow, derivative_sub, derivative_one,
      derivative_X_pow]
    simp only [Nat.cast_ofNat, C_ofNat]
    ring
  have hcont2 : ContinuousOn
      (fun x : ℝ ↦ ((1 - X ^ 2 : ℂ[X]) ^ 3).derivative.derivative.eval (x : ℂ))
      (Set.Icc (-1 : ℝ) 1) :=
    (((1 - X ^ 2 : ℂ[X]) ^ 3).derivative.derivative.continuous.comp
      Complex.continuous_ofReal).continuousOn
  rw [hP_norm, mul_one, lpNorm_restrict_Icc_top_eq_sSup hab hcont2]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hP''_eq]
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hpoly_up : 6 * (1 - x ^ 2) * (5 * x ^ 2 - 1) ≤ 6 := by
      nlinarith [sq_nonneg (x ^ 2 - 3 / 5), show (6 : ℝ) - 6 * (1 - x ^ 2) * (5 * x ^ 2 - 1) =
        30 * (x ^ 2 - 3 / 5) ^ 2 + 6 / 5 by ring]
    have hpoly_lo : -6 ≤ 6 * (1 - x ^ 2) * (5 * x ^ 2 - 1) := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - x ^ 2 by linarith) hx0]
    exact ⟨hpoly_lo, hpoly_up⟩
  · refine le_csSup (isCompact_Icc.image_of_continuousOn hcont2.norm).bddAbove
        ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hP''_eq]
    simp

end PaperLib.Analysis.Polynomial
