module

public import PaperLib.NumericalAnalysis.Approximation.Leja.CircleSet

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Real/Complex Nodal Identities and Trig-Normalized Nodal Bounds

Reusable infrastructure for unit-circle preimage nodal derivative conversion and trig-normalized
real nodal lower bounds on Leja circle sets:

* Real/complex nodal polynomial and derivative-norm conversion identities for unit-circle
  preimages (`Leja.nodalPoly_unit_circle_preimage_eq`,
  `Leja.norm_nodal_unit_circle_preimage_eval`,
  `Leja.norm_nodal_deriv_unit_circle_preimage`,
  `Leja.sum_inv_re_sub_mul_deriv_unit_circle_preimage`).
* `Leja.normNodal`: trig-normalized real nodal polynomial (`Leja.normNodal_cos_eq`) and
  double-angle lower bounds (`Leja.normNodal_double_angle_lower_bounds`).
-/

public section

open scoped Polynomial

namespace Leja

/-! ### 1. Real/complex nodal polynomial and derivative conversion -/

private lemma quadratic_factor_unit_circle {w : ℂ} (hw : ‖w‖ = 1) :
    (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (starRingEnd ℂ w)) =
      Polynomial.X ^ 2 - Polynomial.C ((2 * w.re : ℝ) : ℂ) * Polynomial.X + 1 := by
  have hsum : w + starRingEnd ℂ w = ((2 * w.re : ℝ) : ℂ) := by
    rw [Complex.add_conj, mul_comm]
  have hmul : w * starRingEnd ℂ w = 1 := by rw [Complex.mul_conj', hw]; norm_num
  have hC : Polynomial.C w + Polynomial.C (starRingEnd ℂ w) =
      Polynomial.C ((2 * w.re : ℝ) : ℂ) := by rw [← map_add, hsum]
  have hCm : Polynomial.C w * Polynomial.C (starRingEnd ℂ w) = (1 : ℂ[X]) := by
    rw [← map_mul, hmul, map_one]
  linear_combination -Polynomial.X * hC + hCm

/-- For any real nodal set `P ⊆ [-1, 1]` containing `±1` and its unit-circle preimage `Z`,
`(X^2 - 1) ∏_{w ∈ Z} (X - w) = ∏_{y ∈ P} (X^2 - 2y X + 1)`. -/
theorem nodalPoly_unit_circle_preimage_eq {P : Finset ℝ}
    (hP_one : (1 : ℝ) ∈ P) (hP_neg_one : (-1 : ℝ) ∈ P)
    (hP_Icc : ∀ y ∈ P, y ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ w : ℂ, w ∈ Z ↔ ‖w‖ = 1 ∧ w.re ∈ P) :
    (Polynomial.X ^ 2 - 1) * ∏ w ∈ Z, (Polynomial.X - Polynomial.C w) =
      ∏ y ∈ P, (Polynomial.X ^ 2 - Polynomial.C ((2 * y : ℝ) : ℂ) * Polynomial.X + 1) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := Complex.re) (t := P)
    fun w hw ↦ ((hZ w).mp hw).2]
  have hsub : ({1, -1} : Finset ℝ) ⊆ P := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  rw [← Finset.prod_sdiff hsub]
  conv_rhs => rw [← Finset.prod_sdiff hsub]
  have hfib1 : Z.filter (fun w ↦ w.re = (1 : ℝ)) = {1} := by
    ext w; simp only [Finset.mem_filter, hZ, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hwn, _⟩, hwre⟩ ↦ ?_, fun h ↦ by subst h; simp [hP_one]⟩
    have him : w.im = 0 := by
      have := Complex.normSq_eq_norm_sq w; rw [Complex.normSq_apply, hwn, hwre] at this; nlinarith
    exact Complex.ext (by simpa using hwre) (by simpa using him)
  have hfibm1 : Z.filter (fun w ↦ w.re = (-1 : ℝ)) = {-1} := by
    ext w; simp only [Finset.mem_filter, hZ, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hwn, _⟩, hwre⟩ ↦ ?_, fun h ↦ by subst h; simp [hP_neg_one]⟩
    have him : w.im = 0 := by
      have := Complex.normSq_eq_norm_sq w; rw [Complex.normSq_apply, hwn, hwre] at this; nlinarith
    exact Complex.ext (by simpa using hwre) (by simpa using him)
  have hpm : (Polynomial.X ^ 2 - 1) *
      ∏ y ∈ ({1, -1} : Finset ℝ), ∏ w ∈ Z.filter (fun w ↦ w.re = y),
        (Polynomial.X - Polynomial.C w) =
      ∏ y ∈ ({1, -1} : Finset ℝ),
        (Polynomial.X ^ 2 - Polynomial.C ((2 * y : ℝ) : ℂ) * Polynomial.X + 1) := by
    rw [Finset.prod_pair (by norm_num), Finset.prod_pair (by norm_num), hfib1, hfibm1,
      Finset.prod_singleton, Finset.prod_singleton]
    simp only [map_one, map_neg, mul_one, mul_neg, Complex.ofReal_ofNat, Complex.ofReal_neg,
      map_ofNat]
    ring
  have hmid : ∏ y ∈ P \ {1, -1}, ∏ w ∈ Z.filter (fun w ↦ w.re = y),
        (Polynomial.X - Polynomial.C w) =
      ∏ y ∈ P \ {1, -1},
        (Polynomial.X ^ 2 - Polynomial.C ((2 * y : ℝ) : ℂ) * Polynomial.X + 1) := by
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
    have hyI := hP_Icc y hy.1
    set t : ℝ := Real.sqrt (1 - y ^ 2)
    have ht_sq : t ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hyI.1, hyI.2])
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by
      rcases lt_or_eq_of_le (abs_le.mpr hyI) with h | h
      · nlinarith [sq_abs y, abs_nonneg y]
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with rfl | rfl <;> simp at hy)
    set w₀ : ℂ := ⟨y, t⟩
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp [w₀]
      rw [← sq, ← sq, ht_sq]; norm_num
    have hw₀_ne : w₀ ≠ starRingEnd ℂ w₀ := fun heq ↦ by
      have := congrArg Complex.im heq; simp [w₀] at this; linarith
    have hfib : Z.filter (fun w ↦ w.re = y) = {w₀, starRingEnd ℂ w₀} := by
      ext w; simp only [Finset.mem_filter, hZ, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hwn, _⟩, hwre⟩ ↦ ?_, fun h ↦ ?_⟩
      · have himsq : w.im ^ 2 = t ^ 2 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply, hwn, hwre] at this; nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp himsq with him | him
        · exact Or.inl (Complex.ext hwre him)
        · exact Or.inr (Complex.ext hwre (by simp [w₀, him]))
      · rcases h with rfl | rfl
        · exact ⟨⟨hw₀_norm, hy.1⟩, rfl⟩
        · exact ⟨⟨by simp [hw₀_norm], by simpa [w₀] using hy.1⟩, by simp [w₀]⟩
    rw [hfib, Finset.prod_pair hw₀_ne, quadratic_factor_unit_circle hw₀_norm]
  rw [mul_left_comm, hmid, hpm]

/-- Evaluating the unit-circle preimage nodal polynomial identity on the unit circle gives
`‖(z - star z) ∏_{w ∈ Z} (z - w)‖ = 2^P.card |∏_{y ∈ P} (z.re - y)|`. -/
theorem norm_nodal_unit_circle_preimage_eval {P : Finset ℝ}
    (hP_one : (1 : ℝ) ∈ P) (hP_neg_one : (-1 : ℝ) ∈ P)
    (hP_Icc : ∀ y ∈ P, y ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ w : ℂ, w ∈ Z ↔ ‖w‖ = 1 ∧ w.re ∈ P)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(z - starRingEnd ℂ z) * ∏ w ∈ Z, (z - w)‖ =
      (2 : ℝ) ^ P.card * |∏ y ∈ P, (z.re - y)| := by
  have hev := congrArg (Polynomial.eval z)
    (nodalPoly_unit_circle_preimage_eq hP_one hP_neg_one hP_Icc hZ)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_add] at hev
  have hz_quad : ∀ y : ℝ, z ^ 2 - ((2 * y : ℝ) : ℂ) * z + 1 =
      2 * z * ((z.re - y : ℝ) : ℂ) := fun y ↦ by
    have hmul : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj', hz]; norm_num
    have hsum : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast; linear_combination -hmul + z * hsum
  have hz2 : z ^ 2 - 1 = z * (z - starRingEnd ℂ z) := by
    have hmul : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj', hz]; norm_num
    linear_combination hmul
  rw [hz2, Finset.prod_congr rfl fun y _ ↦ hz_quad y, Finset.prod_mul_distrib,
    Finset.prod_const, ← Complex.ofReal_prod, mul_assoc] at hev
  have hnorm := congrArg norm hev
  rw [norm_mul, hz, one_mul] at hnorm
  rw [hnorm, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, hz, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- At every `w ∈ Z`, the complex nodal derivative norm equals `2^(P.card - 2)` (for `w = ±1`)
or `2^(P.card - 1)` (for `w ≠ ±1`) times the real nodal derivative norm at `w.re`. -/
theorem norm_nodal_deriv_unit_circle_preimage {P : Finset ℝ}
    (hP_one : (1 : ℝ) ∈ P) (hP_neg_one : (-1 : ℝ) ∈ P)
    (hP_Icc : ∀ y ∈ P, y ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ w : ℂ, w ∈ Z ↔ ‖w‖ = 1 ∧ w.re ∈ P)
    {w : ℂ} (hw : w ∈ Z) :
    ‖∏ u ∈ Z.erase w, (w - u)‖ =
      (if w = 1 ∨ w = -1 then (2 : ℝ) ^ (P.card - 2) else (2 : ℝ) ^ (P.card - 1)) *
        |∏ t ∈ P.erase w.re, (w.re - t)| := by
  classical
  have hpoly := nodalPoly_unit_circle_preimage_eq hP_one hP_neg_one hP_Icc hZ
  have hwn : ‖w‖ = 1 := ((hZ w).mp hw).1
  have hwP : w.re ∈ P := ((hZ w).mp hw).2
  have hP2 : 2 ≤ P.card := by
    have hsub : ({1, -1} : Finset ℝ) ⊆ P := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    simpa [Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)] using Finset.card_le_card hsub
  have hz_quad : ∀ t : ℝ, w ^ 2 - ((2 * t : ℝ) : ℂ) * w + 1 =
      2 * w * ((w.re - t : ℝ) : ℂ) := fun t ↦ by
    have hmul : w * starRingEnd ℂ w = 1 := by rw [Complex.mul_conj', hwn]; norm_num
    have hsum : w + starRingEnd ℂ w = 2 * (w.re : ℂ) := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast; linear_combination -hmul + w * hsum
  split_ifs with hpm
  · rcases hpm with rfl | rfl
    · have hfac : (Polynomial.X - 1) ^ 2 *
          ((Polynomial.X + 1) * ∏ u ∈ Z.erase 1, (Polynomial.X - Polynomial.C u)) =
          (Polynomial.X - 1) ^ 2 *
            ∏ t ∈ P.erase 1,
              (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) := by
        calc _ = (Polynomial.X ^ 2 - 1) *
              ((Polynomial.X - Polynomial.C (1 : ℂ)) *
                ∏ u ∈ Z.erase 1, (Polynomial.X - Polynomial.C u)) := by simp only [map_one]; ring
          _ = (Polynomial.X ^ 2 - 1) * ∏ u ∈ Z, (Polynomial.X - Polynomial.C u) := by
              rw [Finset.mul_prod_erase Z (fun u ↦ Polynomial.X - Polynomial.C u) hw]
          _ = ∏ t ∈ P, (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) :=
              hpoly
          _ = (Polynomial.X ^ 2 - Polynomial.C ((2 * (1 : ℝ) : ℝ) : ℂ) * Polynomial.X + 1) *
                ∏ t ∈ P.erase 1,
                  (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) := by
              rw [Finset.mul_prod_erase P
                (fun t ↦ Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1)
                hP_one]
          _ = _ := by simp only [mul_one, Complex.ofReal_ofNat, map_ofNat]; ring
      have hne : ((Polynomial.X : ℂ[X]) - 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (1 : ℂ))
      have hcancel := mul_left_cancel₀ hne hfac
      have hev := congrArg (Polynomial.eval (1 : ℂ)) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow] at hev
      rw [Finset.prod_congr rfl fun t _ ↦ hz_quad t, Finset.prod_mul_distrib, Finset.prod_const,
        ← Complex.ofReal_prod] at hev
      have hnorm := congrArg norm hev
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, one_add_one_eq_two,
        Complex.norm_ofNat, Complex.one_re, mul_one,
        Finset.card_erase_of_mem hP_one] at hnorm
      have hpow : (2 : ℝ) ^ (P.card - 1) = 2 * (2 : ℝ) ^ (P.card - 2) := by
        rw [show P.card - 1 = (P.card - 2) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc] at hnorm; simp only [Complex.one_re]; linarith
    · have hfac : (Polynomial.X + 1) ^ 2 *
          ((Polynomial.X - 1) * ∏ u ∈ Z.erase (-1), (Polynomial.X - Polynomial.C u)) =
          (Polynomial.X + 1) ^ 2 *
            ∏ t ∈ P.erase (-1),
              (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) := by
        calc _ = (Polynomial.X ^ 2 - 1) *
              ((Polynomial.X - Polynomial.C (-1 : ℂ)) *
                ∏ u ∈ Z.erase (-1), (Polynomial.X - Polynomial.C u)) := by simp [map_neg]; ring
          _ = (Polynomial.X ^ 2 - 1) * ∏ u ∈ Z, (Polynomial.X - Polynomial.C u) := by
              rw [Finset.mul_prod_erase Z (fun u ↦ Polynomial.X - Polynomial.C u) hw]
          _ = ∏ t ∈ P, (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) :=
              hpoly
          _ = (Polynomial.X ^ 2 - Polynomial.C ((2 * (-1 : ℝ) : ℝ) : ℂ) * Polynomial.X + 1) *
                ∏ t ∈ P.erase (-1),
                  (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) := by
              rw [Finset.mul_prod_erase P
                (fun t ↦ Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1)
                hP_neg_one]
          _ = _ := by simp only [mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_ofNat,
              map_neg, map_ofNat]; ring
      have hne : ((Polynomial.X : ℂ[X]) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (by
          rw [show (Polynomial.X : ℂ[X]) + 1 = Polynomial.X - Polynomial.C (-1 : ℂ) by simp]
          exact Polynomial.X_sub_C_ne_zero _)
      have hcancel := mul_left_cancel₀ hne hfac
      have hev := congrArg (Polynomial.eval (-1 : ℂ)) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add] at hev
      rw [Finset.prod_congr rfl fun t _ ↦ hz_quad t, Finset.prod_mul_distrib, Finset.prod_const,
        ← Complex.ofReal_prod] at hev
      have hnorm := congrArg norm hev
      rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring] at hnorm
      simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, Complex.neg_re, Complex.one_re, norm_one, mul_one,
        Finset.card_erase_of_mem hP_neg_one] at hnorm
      have hpow : (2 : ℝ) ^ (P.card - 1) = 2 * (2 : ℝ) ^ (P.card - 2) := by
        rw [show P.card - 1 = (P.card - 2) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc] at hnorm; simp only [Complex.neg_re, Complex.one_re]; linarith
  · have hw_ne_conj : w ≠ starRingEnd ℂ w := fun heq ↦ by
      have him : w.im = 0 := by have := congrArg Complex.im heq; simp at this; linarith
      have hre2 : w.re ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq w; rw [Complex.normSq_apply, hwn, him] at this; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : w.re ^ 2 = (1 : ℝ) ^ 2) with h | h
      · exact hpm (Or.inl (Complex.ext (by simpa using h) (by simpa using him)))
      · exact hpm (Or.inr (Complex.ext (by simpa using h) (by simpa using him)))
    have hfac : (Polynomial.X - Polynomial.C w) *
        ((Polynomial.X ^ 2 - 1) * ∏ u ∈ Z.erase w, (Polynomial.X - Polynomial.C u)) =
        (Polynomial.X - Polynomial.C w) *
          ((Polynomial.X - Polynomial.C (starRingEnd ℂ w)) *
            ∏ t ∈ P.erase w.re,
              (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1)) := by
      calc _ = (Polynomial.X ^ 2 - 1) *
            ((Polynomial.X - Polynomial.C w) *
              ∏ u ∈ Z.erase w, (Polynomial.X - Polynomial.C u)) := by ring
        _ = (Polynomial.X ^ 2 - 1) * ∏ u ∈ Z, (Polynomial.X - Polynomial.C u) := by
            rw [Finset.mul_prod_erase Z (fun u ↦ Polynomial.X - Polynomial.C u) hw]
        _ = ∏ t ∈ P, (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) :=
            hpoly
        _ = (Polynomial.X ^ 2 - Polynomial.C ((2 * w.re : ℝ) : ℂ) * Polynomial.X + 1) *
              ∏ t ∈ P.erase w.re,
                (Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) := by
            rw [Finset.mul_prod_erase P
              (fun t ↦ Polynomial.X ^ 2 - Polynomial.C ((2 * t : ℝ) : ℂ) * Polynomial.X + 1) hwP]
        _ = _ := by rw [← quadratic_factor_unit_circle hwn]; ring
    have hcancel := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero w) hfac
    have hev := congrArg (Polynomial.eval w) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_add] at hev
    have hw2 : w ^ 2 - 1 = w * (w - starRingEnd ℂ w) := by
      have hmul : w * starRingEnd ℂ w = 1 := by rw [Complex.mul_conj', hwn]; norm_num
      linear_combination hmul
    rw [hw2, Finset.prod_congr rfl fun t _ ↦ hz_quad t, Finset.prod_mul_distrib, Finset.prod_const,
      ← Complex.ofReal_prod] at hev
    have hnorm := congrArg norm hev
    rw [mul_assoc, norm_mul, hwn, one_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul,
      Complex.norm_ofNat, hwn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Finset.card_erase_of_mem hwP] at hnorm
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw_ne_conj)) hnorm

/-- Summing `(|w.re - x| * ‖ω'_Z(w)‖)⁻¹` over a unit-circle preimage `Z` converts to
`2^{-(P.card - 2)}` times the corresponding real sum over `P`. -/
theorem sum_inv_re_sub_mul_deriv_unit_circle_preimage {P : Finset ℝ}
    (hP_one : (1 : ℝ) ∈ P) (hP_neg_one : (-1 : ℝ) ∈ P)
    (hP_Icc : ∀ y ∈ P, y ∈ Set.Icc (-1 : ℝ) 1)
    {Z : Finset ℂ} (hZ : ∀ w : ℂ, w ∈ Z ↔ ‖w‖ = 1 ∧ w.re ∈ P) (x : ℝ) :
    ∑ w ∈ Z, (|w.re - x| * ‖∏ u ∈ Z.erase w, (w - u)‖)⁻¹ =
      ((2 : ℝ) ^ (P.card - 2))⁻¹ *
        ∑ y ∈ P, (|y - x| * |∏ t ∈ P.erase y, (y - t)|)⁻¹ := by
  classical
  have hP2 : 2 ≤ P.card := by
    have hsub : ({1, -1} : Finset ℝ) ⊆ P := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    simpa [Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)] using Finset.card_le_card hsub
  rw [← Finset.sum_fiberwise_of_maps_to (g := Complex.re) (t := P)
    fun w hw ↦ ((hZ w).mp hw).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  by_cases h12 : y = 1 ∨ y = -1
  · have hfib : Z.filter (fun w ↦ w.re = y) = {(y : ℂ)} := by
      ext w; simp only [Finset.mem_filter, hZ, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hwn, _⟩, hwre⟩ ↦ ?_, fun h ↦ ?_⟩
      · have him : w.im = 0 := by
          have := Complex.normSq_eq_norm_sq w; rw [Complex.normSq_apply, hwn, hwre] at this
          rcases h12 with rfl | rfl <;> nlinarith
        exact Complex.ext (by simpa using hwre) (by simpa using him)
      · subst h; rcases h12 with rfl | rfl <;> simp [hP_one, hP_neg_one]
    have hyZ : (y : ℂ) ∈ Z :=
      (hZ (y : ℂ)).mpr (by rcases h12 with rfl | rfl <;> simp [hP_one, hP_neg_one])
    have hd := norm_nodal_deriv_unit_circle_preimage hP_one hP_neg_one hP_Icc hZ hyZ
    have hpm : (y : ℂ) = 1 ∨ (y : ℂ) = -1 := by rcases h12 with rfl | rfl <;> simp
    rw [ite_eq_left hpm, Complex.ofReal_re] at hd
    rw [hfib, Finset.sum_singleton, Complex.ofReal_re, hd]
    rw [mul_left_comm, mul_inv]
  · have hyI := hP_Icc y hy
    set t : ℝ := Real.sqrt (1 - y ^ 2)
    have ht_sq : t ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hyI.1, hyI.2])
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by
      rcases lt_or_eq_of_le (abs_le.mpr hyI) with h | h
      · nlinarith [sq_abs y, abs_nonneg y]
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with rfl | rfl <;> simp at h12)
    set w₀ : ℂ := ⟨y, t⟩
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp [w₀]
      rw [← sq, ← sq, ht_sq]; norm_num
    have hw₀_ne : w₀ ≠ starRingEnd ℂ w₀ := fun heq ↦ by
      have := congrArg Complex.im heq; simp [w₀] at this; linarith
    have hw₀_Z : w₀ ∈ Z := (hZ w₀).mpr ⟨hw₀_norm, hy⟩
    have hsw₀_Z : starRingEnd ℂ w₀ ∈ Z :=
      (hZ (starRingEnd ℂ w₀)).mpr ⟨by simp [hw₀_norm], by simpa [w₀] using hy⟩
    have hnot1 : ¬ (w₀ = 1 ∨ w₀ = -1) := fun h ↦ h12 (by
      rcases h with h | h <;> have := congrArg Complex.re h <;> simp [w₀] at this <;> simp [this])
    have hnot2 : ¬ (starRingEnd ℂ w₀ = 1 ∨ starRingEnd ℂ w₀ = -1) := fun h ↦ h12 (by
      rcases h with h | h <;> have := congrArg Complex.re h <;> simp [w₀] at this <;> simp [this])
    have hfib : Z.filter (fun w ↦ w.re = y) = {w₀, starRingEnd ℂ w₀} := by
      ext w; simp only [Finset.mem_filter, hZ, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hwn, _⟩, hwre⟩ ↦ ?_, fun h ↦ ?_⟩
      · have himsq : w.im ^ 2 = t ^ 2 := by
          have := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply, hwn, hwre] at this; nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp himsq with him | him
        · exact Or.inl (Complex.ext hwre him)
        · exact Or.inr (Complex.ext hwre (by simp [w₀, him]))
      · rcases h with rfl | rfl
        · exact ⟨⟨hw₀_norm, hy⟩, rfl⟩
        · exact ⟨⟨by simp [hw₀_norm], by simpa [w₀] using hy⟩, by simp [w₀]⟩
    have hd1 := norm_nodal_deriv_unit_circle_preimage hP_one hP_neg_one hP_Icc hZ hw₀_Z
    have hd2 := norm_nodal_deriv_unit_circle_preimage hP_one hP_neg_one hP_Icc hZ hsw₀_Z
    rw [ite_eq_right hnot1] at hd1; rw [ite_eq_right hnot2, Complex.conj_re] at hd2
    rw [hfib, Finset.sum_pair hw₀_ne, Complex.conj_re, hd1, hd2]
    change (|y - x| * ((2 : ℝ) ^ (P.card - 1) * |∏ u ∈ P.erase y, (y - u)|))⁻¹ +
        (|y - x| * ((2 : ℝ) ^ (P.card - 1) * |∏ u ∈ P.erase y, (y - u)|))⁻¹ =
      ((2 : ℝ) ^ (P.card - 2))⁻¹ * (|y - x| * |∏ u ∈ P.erase y, (y - u)|)⁻¹
    have hpow : (2 : ℝ) ^ (P.card - 1) = 2 * (2 : ℝ) ^ (P.card - 2) := by
      rw [show P.card - 1 = (P.card - 2) + 1 by omega, pow_succ']
    rw [hpow, show |y - x| * (2 * (2 : ℝ) ^ (P.card - 2) * |∏ u ∈ P.erase y, (y - u)|) =
      2 * ((2 : ℝ) ^ (P.card - 2) * (|y - x| * |∏ u ∈ P.erase y, (y - u)|)) by ring,
      mul_inv, mul_inv]
    ring

/-! ### 2. Trig-normalized nodal polynomial and double-angle lower bounds -/

/-- The trig-normalized real nodal polynomial magnitude
$2^{2^s + l - 1 - \sigma_1(l)} \left|\prod_{y \in P} (x - y)\right|$ at level `(s, l)`. -/
noncomputable def normNodal (s l : ℕ) (P : Finset ℝ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) * |∏ y ∈ P, (x - y)|

/-- Definitional unfolding of `Leja.normNodal`. -/
theorem normNodal_def (s l : ℕ) (P : Finset ℝ) (x : ℝ) :
    normNodal s l P x =
      (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) * |∏ y ∈ P, (x - y)| := by rfl

/-- `Leja.normNodal` is always nonnegative. -/
theorem normNodal_nonneg (s l : ℕ) (P : Finset ℝ) (x : ℝ) : 0 ≤ normNodal s l P x := by
  rw [normNodal_def]; positivity

private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have h : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I,
      show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  rw [h, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_quad_exp_I_sub_conj {α : ℝ} {c : ℂ} (hc : ‖c‖ = 1) :
    ‖(Complex.exp ((α : ℂ) * Complex.I) - c) *
      (Complex.exp ((α : ℂ) * Complex.I) - starRingEnd ℂ c)‖ =
      2 * |Real.cos α - c.re| := by
  set z : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hzmul : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hcmul : c * starRingEnd ℂ c = 1 := by rw [Complex.mul_conj', hc]; norm_num
  have hzsum : z + starRingEnd ℂ z = 2 * (Real.cos α : ℂ) := by
    rw [Complex.add_conj, show z.re = Real.cos α from Complex.exp_ofReal_mul_I_re α,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcsum : c + starRingEnd ℂ c = 2 * (c.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hfac : (z - c) * (z - starRingEnd ℂ c) = z * (2 * ((Real.cos α : ℂ) - (c.re : ℂ))) := by
    linear_combination hcmul - hzmul + z * hzsum - z * hcsum
  rw [show (Real.cos α : ℂ) - (c.re : ℂ) = ((Real.cos α - c.re : ℝ) : ℂ) by push_cast; rfl] at hfac
  rw [hfac, norm_mul, hz, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]

private lemma abs_sin_two_pow_mul (s : ℕ) (θ : ℝ) :
    |Real.sin ((2 ^ s : ℕ) * θ)| =
      (2 : ℝ) ^ s * |Real.sin θ| * ∏ j ∈ Finset.range s, |Real.cos ((2 ^ j : ℕ) * θ)| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show ((2 ^ (s + 1) : ℕ) : ℝ) * θ = 2 * (((2 ^ s : ℕ) : ℝ) * θ) by
        rw [pow_succ']; push_cast; ring,
      Real.sin_two_mul, abs_mul, abs_mul, abs_two, ih, Finset.prod_range_succ, pow_succ']
    ring

/-- Trigonometric formula for `normNodal`: at `x = cos θ`, `normNodal s l P (cos θ)` equals
`|sin θ * sin(2^s θ)| * ∏_{k ∈ Finset.equivBitIndices l} |cos(2^k θ) - (c k).re|`. -/
theorem normNodal_cos_eq {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z)
    {c : ℕ → ℂ}
    (hprod : ∏ w ∈ Z, (Polynomial.X - Polynomial.C w) =
      (Polynomial.X ^ (2 ^ (s + 1)) - 1) *
        ∏ k ∈ Finset.equivBitIndices l,
          ((Polynomial.X ^ (2 ^ k) - Polynomial.C (c k)) *
            (Polynomial.X ^ (2 ^ k) - Polynomial.C (starRingEnd ℂ (c k)))))
    (hc_norm : ∀ k ∈ Finset.equivBitIndices l, ‖c k‖ = 1) (θ : ℝ) :
    normNodal s l (Z.image Complex.re) (Real.cos θ) =
      |Real.sin θ * Real.sin ((2 ^ s : ℕ) * θ)| *
        ∏ k ∈ Finset.equivBitIndices l, |Real.cos ((2 ^ k : ℕ) * θ) - (c k).re| := by
  set P := Z.image Complex.re
  have hP_card : P.card = 2 ^ s + 1 + l := isLejaCircleSet_re_card hZ
  have hP_one : (1 : ℝ) ∈ P := Finset.mem_image.mpr ⟨1, isLejaCircleSet_one_mem hZ, by simp⟩
  have hP_neg_one : (-1 : ℝ) ∈ P :=
    Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hZ, by simp⟩
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hzre : z.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  have hA := norm_nodal_unit_circle_preimage_eval hP_one hP_neg_one
    (fun y hy ↦ isLejaCircleSet_re_mem_Icc hZ hy) (isLejaCircleSet_mem_iff_re hZ) hz
  rw [hzre] at hA
  have hev := congrArg (Polynomial.eval z) hprod
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one] at hev
  have hzm : ‖z - starRingEnd ℂ z‖ = 2 * |Real.sin θ| := by
    have hz2 : z ^ 2 - 1 = z * (z - starRingEnd ℂ z) := by
      have hmul : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj', hz]; norm_num
      linear_combination hmul
    have hnorm := congrArg norm hz2
    rw [norm_mul, hz, one_mul] at hnorm
    rw [← hnorm, show z ^ 2 = Complex.exp ((2 * θ : ℝ) * Complex.I) by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    exact norm_exp_two_mul_I_sub_one θ
  have hzpow : ‖z ^ 2 ^ (s + 1) - 1‖ = 2 * |Real.sin ((2 ^ s : ℕ) * θ)| := by
    rw [show z ^ 2 ^ (s + 1) = Complex.exp ((2 * (((2 ^ s : ℕ) : ℝ) * θ) : ℝ) * Complex.I) by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; rw [pow_succ']; push_cast; ring]
    exact norm_exp_two_mul_I_sub_one _
  have hfac : ‖∏ k ∈ Finset.equivBitIndices l,
      ((z ^ 2 ^ k - c k) * (z ^ 2 ^ k - starRingEnd ℂ (c k)))‖ =
      (2 : ℝ) ^ l.popcount *
        ∏ k ∈ Finset.equivBitIndices l, |Real.cos ((2 ^ k : ℕ) * θ) - (c k).re| := by
    rw [norm_prod, Nat.popcount_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [show z ^ 2 ^ k = Complex.exp ((((2 ^ k : ℕ) : ℝ) * θ : ℝ) * Complex.I) by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    exact norm_quad_exp_I_sub_conj (hc_norm k hk)
  rw [norm_mul, hzm, hev, norm_mul, hzpow, hfac] at hA
  have hle : 1 + l.popcount ≤ 2 ^ s + l := by
    have := Nat.one_le_two_pow (n := s)
    have := Nat.popcount_le_self l; omega
  have hpow_split : (2 : ℝ) ^ P.card =
      (2 : ℝ) ^ (l.popcount + 2) * (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) := by
    rw [← pow_add, hP_card]; congr 1; omega
  rw [hpow_split, mul_assoc ((2 : ℝ) ^ (l.popcount + 2)), ← normNodal_def] at hA
  have h2pow : (2 : ℝ) ^ (l.popcount + 2) ≠ 0 := by positivity
  have hA' : (2 : ℝ) ^ (l.popcount + 2) *
      (|Real.sin θ * Real.sin ((2 ^ s : ℕ) * θ)| *
        ∏ k ∈ Finset.equivBitIndices l, |Real.cos ((2 ^ k : ℕ) * θ) - (c k).re|) =
      (2 : ℝ) ^ (l.popcount + 2) * normNodal s l P (Real.cos θ) := by
    rw [abs_mul, pow_succ, pow_succ]
    rw [pow_succ, pow_succ] at hA
    linear_combination hA
  exact (mul_left_cancel₀ h2pow hA').symm

/-- Double-angle lower bounds at the odd-offset point `b`: for `IsLejaCircleSet s l Z` with
`Odd l` and `Zp = (Z.erase b).erase (star b)`, both `normNodal s (l - 1) P_prev b.re` and
`|2 * b.re| * normNodal s (l - 1) P_prev b.re` admit dyadic lower bounds. -/
theorem normNodal_double_angle_lower_bounds {s l : ℕ} {Z Zp : Finset ℂ}
    (hZ : IsLejaCircleSet s l Z) (hl : Odd l)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hb_norm : ‖b‖ = 1) (hb_top : b ^ 2 ^ s = η)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hZp : IsLejaCircleSet s (l - 1) Zp)
    (hZp_prod : ∏ w ∈ Zp, (Polynomial.X - Polynomial.C w) =
      (Polynomial.X ^ (2 ^ (s + 1)) - 1) *
        ∏ k ∈ Finset.equivBitIndices (l - 1),
          ((Polynomial.X ^ (2 ^ k) - Polynomial.C (c k)) *
            (Polynomial.X ^ (2 ^ k) - Polynomial.C (starRingEnd ℂ (c k)))))
    (hc_norm : ∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1) :
    (2 : ℝ) ^ ((l.popcount : ℤ) - 1 - (s : ℤ)) ≤
      normNodal s (l - 1) (Zp.image Complex.re) b.re ∧
    (2 : ℝ) ^ ((l.popcount : ℤ) - (s : ℤ)) ≤
      |2 * b.re| * normNodal s (l - 1) (Zp.image Complex.re) b.re := by
  have hl_lt : l < 2 ^ s := ((isLejaCircleSet_def s l Z).mp hZ).1
  have hlp_lt : l - 1 < 2 ^ s := ((isLejaCircleSet_def s (l - 1) Zp).mp hZp).1
  have hbit_lt : ∀ (n k : ℕ), n < 2 ^ s → k ∈ Finset.equivBitIndices n → k < s :=
    fun n k hn hk ↦ by
      by_contra hge; push Not at hge
      have h1 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      have h2 : 2 ^ k ≤ n :=
        Nat.two_pow_le_of_mem_bitIndices (by simpa [Finset.equivBitIndices_apply] using hk)
      omega
  obtain ⟨m, rfl⟩ := hl
  have h0_mem : 0 ∈ Finset.equivBitIndices (2 * m + 1) := by
    simp [Finset.equivBitIndices_apply, List.mem_toFinset]
  have h0_not : 0 ∉ Finset.equivBitIndices (2 * m + 1 - 1) := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega]
    simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.bitIndices_two_mul,
      List.mem_map, not_exists, not_and]
    intro k _; omega
  have hs1 : 1 ≤ s := by have := hbit_lt _ _ hl_lt h0_mem; omega
  have hm1 : 1 ≤ (2 * m + 1).popcount := by
    rw [Nat.popcount_two_mul_add_one]; omega
  have hcard_sub : (Finset.equivBitIndices (2 * m + 1 - 1)).card =
      (2 * m + 1).popcount - 1 := by
    rw [show 2 * m + 1 - 1 = 2 * m by omega, ← Nat.popcount_def, Nat.popcount_two_mul,
      Nat.popcount_two_mul_add_one]; omega
  set θ : ℝ := b.arg
  have hb_exp : b = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I b; rw [hb_norm, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  rw [hb_exp] at hb_top hb_rel ⊢
  rw [Complex.exp_ofReal_mul_I_re, normNodal_cos_eq hZp hZp_prod hc_norm θ]
  have hsin_top : |Real.sin ((2 ^ s : ℕ) * θ)| = 1 := by
    have hce : Complex.exp ((((2 ^ s : ℕ) : ℝ) * θ : ℝ) * Complex.I) = η := by
      rw [← hb_top, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have him := congrArg Complex.im hce
    rw [Complex.exp_ofReal_mul_I_im] at him
    rcases hη with rfl | rfl <;> rw [him] <;> simp
  have hcos_k : ∀ k ∈ Finset.equivBitIndices (2 * m + 1 - 1),
      |Real.cos ((2 ^ k : ℕ) * θ) - (c k).re| = 2 * |Real.cos ((2 ^ k : ℕ) * θ)| := fun k hk ↦ by
    have hce : Complex.exp ((((2 ^ k : ℕ) : ℝ) * θ : ℝ) * Complex.I) = -c k := by
      rw [← hb_rel k hk, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hre := congrArg Complex.re hce
    rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re] at hre
    rw [show Real.cos ((2 ^ k : ℕ) * θ) - (c k).re = 2 * Real.cos ((2 ^ k : ℕ) * θ) by linarith,
      abs_mul, abs_two]
  have hprod_k : ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1),
      |Real.cos ((2 ^ k : ℕ) * θ) - (c k).re| =
      (2 : ℝ) ^ ((2 * m + 1).popcount - 1) *
        ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)| := by
    rw [Finset.prod_congr rfl hcos_k, Finset.prod_mul_distrib, Finset.prod_const, hcard_sub]
  rw [abs_mul, hsin_top, mul_one, hprod_k]
  have hsub : Finset.equivBitIndices (2 * m + 1 - 1) ⊆ Finset.range s := fun k hk ↦
    Finset.mem_range.mpr (hbit_lt _ _ hlp_lt hk)
  have hda := abs_sin_two_pow_mul s θ
  rw [hsin_top] at hda
  have hle_prod : ∀ S : Finset ℕ, S ⊆ Finset.range s →
      ∏ j ∈ Finset.range s, |Real.cos ((2 ^ j : ℕ) * θ)| ≤
        ∏ j ∈ S, |Real.cos ((2 ^ j : ℕ) * θ)| := fun S hS ↦ by
    rw [← Finset.prod_sdiff hS]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _
  have hbd1 : (1 : ℝ) ≤ (2 : ℝ) ^ s * |Real.sin θ| *
      ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)| :=
    hda.le.trans (mul_le_mul_of_nonneg_left (hle_prod _ hsub) (by positivity))
  have hsub0 : insert 0 (Finset.equivBitIndices (2 * m + 1 - 1)) ⊆ Finset.range s :=
    Finset.insert_subset (Finset.mem_range.mpr hs1) hsub
  have hbd2 : (1 : ℝ) ≤ (2 : ℝ) ^ s * |Real.sin θ| *
      (|Real.cos θ| *
        ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)|) := by
    calc (1 : ℝ) = (2 : ℝ) ^ s * |Real.sin θ| *
          ∏ j ∈ Finset.range s, |Real.cos ((2 ^ j : ℕ) * θ)| := hda
      _ ≤ (2 : ℝ) ^ s * |Real.sin θ| *
          ∏ j ∈ insert 0 (Finset.equivBitIndices (2 * m + 1 - 1)), |Real.cos ((2 ^ j : ℕ) * θ)| :=
          mul_le_mul_of_nonneg_left (hle_prod _ hsub0) (by positivity)
      _ = _ := by rw [Finset.prod_insert h0_not]; simp
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  constructor
  · have hzpow : (2 : ℝ) ^ (((2 * m + 1).popcount : ℤ) - 1 - (s : ℤ)) =
        (2 : ℝ) ^ ((2 * m + 1).popcount - 1) / (2 : ℝ) ^ s := by
      rw [← zpow_natCast (2 : ℝ) ((2 * m + 1).popcount - 1), ← zpow_natCast (2 : ℝ) s,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [hzpow, div_le_iff₀ h2s_pos]
    calc (2 : ℝ) ^ ((2 * m + 1).popcount - 1)
        = (2 : ℝ) ^ ((2 * m + 1).popcount - 1) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ ((2 * m + 1).popcount - 1) *
          ((2 : ℝ) ^ s * |Real.sin θ| *
            ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)|) := by
          gcongr
      _ = |Real.sin θ| * ((2 : ℝ) ^ ((2 * m + 1).popcount - 1) *
            ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)|) *
            (2 : ℝ) ^ s := by ring
  · have hzpow : (2 : ℝ) ^ (((2 * m + 1).popcount : ℤ) - (s : ℤ)) =
        2 * (2 : ℝ) ^ ((2 * m + 1).popcount - 1) / (2 : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hm1,
        ← zpow_natCast (2 : ℝ) ((2 * m + 1).popcount),
        ← zpow_natCast (2 : ℝ) s, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hzpow, div_le_iff₀ h2s_pos, abs_mul, abs_two]
    calc 2 * (2 : ℝ) ^ ((2 * m + 1).popcount - 1)
        = 2 * (2 : ℝ) ^ ((2 * m + 1).popcount - 1) * 1 := (mul_one _).symm
      _ ≤ 2 * (2 : ℝ) ^ ((2 * m + 1).popcount - 1) *
          ((2 : ℝ) ^ s * |Real.sin θ| *
            (|Real.cos θ| *
              ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)|)) := by
          gcongr
      _ = 2 * |Real.cos θ| * (|Real.sin θ| * ((2 : ℝ) ^ ((2 * m + 1).popcount - 1) *
            ∏ k ∈ Finset.equivBitIndices (2 * m + 1 - 1), |Real.cos ((2 ^ k : ℕ) * θ)|)) *
            (2 : ℝ) ^ s := by ring

end Leja

end
