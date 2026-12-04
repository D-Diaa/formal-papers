module

public import PaperLib.Analysis.SpecialFunctions.OlverHypergeometric.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Pfaff and Euler Transformations, Higher Derivatives, and Gauss's ODE for `Complex.olverGaussHG`

This module develops the global transformational and differential calculus of Olver's regularized
Gauss hypergeometric function `Complex.olverGaussHG a b c w` (`₂𝐅₁(a, b; c; w)`) across the cut
complex plane `ℂ \ [1, ∞) = {w : ℂ | 1 - w ∈ Complex.slitPlane}` for arbitrary complex parameters
`a b c : ℂ`:

1. **Cut-plane Möbius involution and Pfaff / Euler transformations**: invariance of the cut plane
   `{w : ℂ | 1 - w ∈ Complex.slitPlane}` under `w ↦ w / (w - 1)`
   (`Complex.one_sub_div_sub_one_mem_slitPlane`), Pfaff's two linear fractional transformations
   (`Complex.olverGaussHG_pfaff_left`, `Complex.olverGaussHG_pfaff_right`), Euler's power
   transformation (`Complex.olverGaussHG_euler`), and the elementary binomial reductions when
   `c = b` or `c = a` (`Complex.olverGaussHG_eq_self_right`, `Complex.olverGaussHG_eq_self_left`).
2. **First and `n`-th derivative identities**: first-order differentiation on the cut plane
   (`Complex.deriv_olverGaussHG`, `Complex.hasDerivAt_olverGaussHG`) and the four classical `n`-th
   derivative formulas corresponding to DLMF 15.5.2 (`Complex.iteratedDeriv_olverGaussHG`),
   DLMF 15.5.4 (`Complex.hasDerivAt_cpow_mul_olverGaussHG`,
   `Complex.iteratedDeriv_cpow_mul_olverGaussHG`), DLMF 15.5.6
   (`Complex.hasDerivAt_one_sub_cpow_mul_olverGaussHG`,
   `Complex.iteratedDeriv_one_sub_cpow_mul_olverGaussHG`), and DLMF 15.5.9
   (`Complex.hasDerivAt_cpow_mul_one_sub_cpow_mul_olverGaussHG`,
   `Complex.iteratedDeriv_cpow_mul_one_sub_cpow_mul_olverGaussHG`).
3. **Gauss's hypergeometric differential equation**: global satisfaction of
   `w * (1 - w) * f''(w) + (c - (a + b + 1) * w) * f'(w) - a * b * f(w) = 0` throughout
   `{w : ℂ | 1 - w ∈ Complex.slitPlane}` for all `a b c : ℂ` (`Complex.olverGaussHG_ode`).
4. **Concrete non-integer evaluations outside the open unit disk**: closed-form evaluations at
   half-integer parameters at `w = -1` and `w = 2 * Complex.I`
   (`Complex.olverGaussHG_three_halves_half_half_neg_one`,
   `Complex.iteratedDeriv_two_cpow_mul_one_sub_cpow_olverGaussHG_two_mul_I`).

## Main declarations

* `Complex.one_sub_div_sub_one_mem_slitPlane`, `Complex.olverGaussHG_pfaff_left`,
  `Complex.olverGaussHG_pfaff_right`, `Complex.olverGaussHG_euler`,
  `Complex.olverGaussHG_eq_self_right`, `Complex.olverGaussHG_eq_self_left`.
* `Complex.deriv_olverGaussHG`, `Complex.hasDerivAt_olverGaussHG`,
  `Complex.iteratedDeriv_olverGaussHG`.
* `Complex.hasDerivAt_cpow_mul_olverGaussHG`, `Complex.iteratedDeriv_cpow_mul_olverGaussHG`,
  `Complex.hasDerivAt_one_sub_cpow_mul_olverGaussHG`,
  `Complex.iteratedDeriv_one_sub_cpow_mul_olverGaussHG`,
  `Complex.hasDerivAt_cpow_mul_one_sub_cpow_mul_olverGaussHG`,
  `Complex.iteratedDeriv_cpow_mul_one_sub_cpow_mul_olverGaussHG`.
* `Complex.olverGaussHG_ode`.
* `Complex.olverGaussHG_three_halves_half_half_neg_one`,
  `Complex.iteratedDeriv_two_cpow_mul_one_sub_cpow_olverGaussHG_two_mul_I`.
-/

public section

noncomputable section

namespace Complex

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### 1. Cut-Plane Möbius Involution and Pfaff / Euler Transformations -/

private lemma inv_mem_slitPlane_iff {z : ℂ} :
    z⁻¹ ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hns : 0 < normSq z := normSq_pos.mpr hz
    simp only [mem_slitPlane_iff, inv_re, inv_im, div_pos_iff_of_pos_right hns, ne_eq,
      div_eq_zero_iff, hns.ne', or_false, neg_eq_zero]

private lemma sub_one_ne_zero_of_one_sub_mem_slitPlane {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    w - 1 ≠ 0 := by
  intro h
  exact slitPlane_ne_zero hw (by linear_combination -h)

private lemma one_sub_div_sub_one_eq_inv {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    1 - w / (w - 1) = (1 - w)⁻¹ := by
  have hw1 : w - 1 ≠ 0 := sub_one_ne_zero_of_one_sub_mem_slitPlane hw
  have h1w : 1 - w ≠ 0 := slitPlane_ne_zero hw
  field_simp [hw1, h1w]
  ring

private lemma mobius_involution {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    (w / (w - 1)) / (w / (w - 1) - 1) = w := by
  have hw1 : w - 1 ≠ 0 := sub_one_ne_zero_of_one_sub_mem_slitPlane hw
  have hsub : w / (w - 1) - 1 = -(1 - w)⁻¹ := by
    linear_combination -one_sub_div_sub_one_eq_inv hw
  have hsub_ne : w / (w - 1) - 1 ≠ 0 := by
    rw [hsub]
    exact neg_ne_zero.mpr (inv_ne_zero (slitPlane_ne_zero hw))
  field_simp [hw1, hsub_ne]
  ring

/-- The linear fractional involution `w ↦ w / (w - 1)` preserves the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}`. -/
theorem one_sub_div_sub_one_mem_slitPlane {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    1 - w / (w - 1) ∈ Complex.slitPlane := by
  rw [one_sub_div_sub_one_eq_inv hw, inv_mem_slitPlane_iff]
  exact hw

private def pfaffLeftRHS (a b c w : ℂ) : ℂ :=
  (1 - w) ^ (-a) * olverGaussHG a (c - b) c (w / (w - 1))

private lemma analyticOnNhd_pfaffLeftRHS (a b c : ℂ) :
    AnalyticOnNhd ℂ (pfaffLeftRHS a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  have hpow : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - w) ^ (-a))
      {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
    (analyticOnNhd_const.sub analyticOnNhd_id).cpow analyticOnNhd_const fun _ hw ↦ hw
  have hmob : AnalyticOnNhd ℂ (fun w : ℂ ↦ w / (w - 1))
      {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
    analyticOnNhd_id.div (analyticOnNhd_id.sub analyticOnNhd_const)
      fun _ hw ↦ sub_one_ne_zero_of_one_sub_mem_slitPlane hw
  have hcomp : AnalyticOnNhd ℂ (fun w : ℂ ↦ olverGaussHG a (c - b) c (w / (w - 1)))
      {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
    (analyticOnNhd_olverGaussHG a (c - b) c).comp hmob fun _ hw ↦
      one_sub_div_sub_one_mem_slitPlane hw
  exact hpow.mul hcomp

private lemma olverGaussHG_pfaff_left_strip {a b c w : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = pfaffLeftRHS a b c w := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | 1 - z ∈ Complex.slitPlane} := by simp
  refine (analyticOnNhd_olverGaussHG a b c).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_pfaffLeftRHS a b c) isPreconnected_one_sub_mem_slitPlane h0 ?_ hw
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / 2)] with u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hre_1u : 1 / 2 < (1 - u).re := by
    have hle := Complex.re_le_norm u
    simp only [sub_re, one_re]
    linarith
  have hu_slit : 1 - u ∈ Complex.slitPlane := mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hu1_norm : 1 / 2 < ‖u - 1‖ := by
    rw [norm_sub_rev]
    exact hre_1u.trans_le (Complex.re_le_norm (1 - u))
  have hu1_ne : u - 1 ≠ 0 := sub_one_ne_zero_of_one_sub_mem_slitPlane hu_slit
  set z : ℂ := u / (u - 1)
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_div, div_lt_one (by positivity)]
    linarith
  have hz_slit : 1 - z ∈ Complex.slitPlane := one_sub_div_sub_one_mem_slitPlane hu_slit
  have hccb_re : 0 < (c - (c - b)).re := by simpa [sub_sub_cancel] using hb
  rw [olverGaussHG_eq_euler_integral hb hcb hu_slit, pfaffLeftRHS,
    olverGaussHG_eq_euler_integral hcb hccb_re hz_slit,
    olverEulerIntegral_def, olverEulerIntegral_def]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * u) ^ (-a))
    (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  have hint :
      (∫ s in (0 : ℝ)..1,
        ((1 - s : ℝ) : ℂ) ^ (b - 1) * (1 - ((1 - s : ℝ) : ℂ)) ^ (c - b - 1) *
          (1 - ((1 - s : ℝ) : ℂ) * u) ^ (-a)) =
      (1 - u) ^ (-a) * ∫ s in (0 : ℝ)..1,
        (s : ℂ) ^ (c - b - 1) * (1 - (s : ℂ)) ^ (c - (c - b) - 1) * (1 - (s : ℂ) * z) ^ (-a) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hsz_norm : ‖(s : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz_norm
    have hre_sz : 0 < (1 - (s : ℂ) * z).re := by
      have hle := Complex.re_le_norm ((s : ℂ) * z)
      simp only [sub_re, one_re]
      linarith
    have hprod : 1 - ((1 - s : ℝ) : ℂ) * u = (1 - u) * (1 - (s : ℂ) * z) := by
      dsimp only [z]
      push_cast
      field_simp [hu1_ne]
      ring
    rw [hprod, TauCeti.mul_cpow_of_re_pos (by linarith) hre_sz (-a),
      show ((1 - s : ℝ) : ℂ) = 1 - (s : ℂ) by push_cast; ring,
      show (1 : ℂ) - (1 - (s : ℂ)) = (s : ℂ) by ring,
      show b - 1 = c - (c - b) - 1 by ring]
    ring
  rw [hint, sub_sub_cancel]
  ring

private lemma mul_one_sub_cpow_neg_add_one {a w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    w * (1 - w) ^ (-(a + 1)) = -(w / (w - 1)) * (1 - w) ^ (-a) := by
  have h1w : 1 - w ≠ 0 := slitPlane_ne_zero hw
  have hw1 : w - 1 ≠ 0 := sub_one_ne_zero_of_one_sub_mem_slitPlane hw
  rw [show -(a + 1) = -a + (-1 : ℂ) by ring, cpow_add _ _ h1w, cpow_neg_one]
  field_simp [h1w, hw1]
  ring

private lemma pfaffLeftRHS_shift_b (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    pfaffLeftRHS a b c w =
      pfaffLeftRHS a (b + 1) c w - a * w * pfaffLeftRHS (a + 1) (b + 1) (c + 1) w := by
  set z : ℂ := w / (w - 1)
  have hz : 1 - z ∈ Complex.slitPlane := one_sub_div_sub_one_mem_slitPlane hw
  have hshift := olverGaussHG_shift_b a (c - b - 1) c hz
  rw [show c - b - 1 + 1 = c - b by ring] at hshift
  simp only [pfaffLeftRHS, show c - (b + 1) = c - b - 1 by ring,
    show c + 1 - (b + 1) = c - b by ring]
  calc (1 - w) ^ (-a) * olverGaussHG a (c - b) c z
      = (1 - w) ^ (-a) * (olverGaussHG a (c - b - 1) c z +
          a * z * olverGaussHG (a + 1) (c - b) (c + 1) z) := by
        congr 1; linear_combination -hshift
    _ = (1 - w) ^ (-a) * olverGaussHG a (c - b - 1) c z -
          a * (w * (1 - w) ^ (-(a + 1))) * olverGaussHG (a + 1) (c - b) (c + 1) z := by
        rw [mul_one_sub_cpow_neg_add_one hw]; ring
    _ = _ := by ring

private lemma pfaffLeftRHS_shift_c (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    pfaffLeftRHS a b c w =
      c * pfaffLeftRHS a b (c + 1) w +
        a * b * w * pfaffLeftRHS (a + 1) (b + 1) (c + 2) w := by
  set z : ℂ := w / (w - 1)
  have hz : 1 - z ∈ Complex.slitPlane := one_sub_div_sub_one_mem_slitPlane hw
  have hc_rel := olverGaussHG_shift_c a (c - b) c hz
  have hb_rel := olverGaussHG_shift_b a (c - b) (c + 1) hz
  rw [show c + 1 + 1 = c + 2 by ring] at hb_rel
  have hcomb : olverGaussHG a (c - b) c z =
      c * olverGaussHG a (c - b + 1) (c + 1) z -
        a * b * z * olverGaussHG (a + 1) (c - b + 1) (c + 2) z := by
    linear_combination hc_rel + c * hb_rel
  simp only [pfaffLeftRHS, show c + 1 - b = c - b + 1 by ring,
    show c + 2 - (b + 1) = c - b + 1 by ring]
  calc (1 - w) ^ (-a) * olverGaussHG a (c - b) c z
      = (1 - w) ^ (-a) * (c * olverGaussHG a (c - b + 1) (c + 1) z -
          a * b * z * olverGaussHG (a + 1) (c - b + 1) (c + 2) z) := by rw [hcomb]
    _ = c * ((1 - w) ^ (-a) * olverGaussHG a (c - b + 1) (c + 1) z) +
          a * b * (w * (1 - w) ^ (-(a + 1))) * olverGaussHG (a + 1) (c - b + 1) (c + 2) z := by
        rw [mul_one_sub_cpow_neg_add_one hw]; ring
    _ = _ := by ring

private lemma olverGaussHG_pfaff_left_zero_shift (M : ℕ) {a b c w : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re + M) (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = pfaffLeftRHS a b c w := by
  induction M generalizing a b c with
  | zero =>
    exact olverGaussHG_pfaff_left_strip hb (by simpa using hcb) hw
  | succ M ih =>
    rw [olverGaussHG_shift_c a b c hw, pfaffLeftRHS_shift_c a b c hw,
      ih hb (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith),
      ih (by simp only [add_re, one_re]; linarith)
        (by simp only [sub_re, add_re, one_re, re_ofNat, Nat.cast_succ] at hcb ⊢; linarith)]

private lemma olverGaussHG_pfaff_left_shift (N M : ℕ) {a b c w : ℂ}
    (hb : 0 < b.re + N) (hcb : 0 < (c - b).re - N + M) (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = pfaffLeftRHS a b c w := by
  induction N generalizing a b c with
  | zero =>
    exact olverGaussHG_pfaff_left_zero_shift M (by simpa using hb) (by simpa using hcb) hw
  | succ N ih =>
    rw [olverGaussHG_shift_b a b c hw, pfaffLeftRHS_shift_b a b c hw,
      ih (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith),
      ih (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)]

/-- **Pfaff's first linear transformation** for `Complex.olverGaussHG` on the cut plane: for all
`a b c : ℂ` and `w : ℂ` with `1 - w ∈ Complex.slitPlane`,
`₂𝐅₁(a, b; c; w) = (1 - w) ^ (-a) * ₂𝐅₁(a, c - b; c; w / (w - 1))`. -/
theorem olverGaussHG_pfaff_left (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = (1 - w) ^ (-a) * olverGaussHG a (c - b) c (w / (w - 1)) := by
  let N : ℕ := Nat.ceil (1 - b.re) + 1
  let M : ℕ := Nat.ceil (1 - (c - b - (N : ℂ)).re) + 1
  have hN_ge : 1 - b.re ≤ (Nat.ceil (1 - b.re) : ℝ) := Nat.le_ceil (1 - b.re)
  have hM_ge : 1 - (c - b - (N : ℂ)).re ≤ (Nat.ceil (1 - (c - b - (N : ℂ)).re) : ℝ) :=
    Nat.le_ceil (1 - (c - b - (N : ℂ)).re)
  have hb : 0 < b.re + (N : ℝ) := by push_cast [N]; linarith
  have hcb : 0 < (c - b).re - (N : ℝ) + (M : ℝ) := by
    dsimp only [M]
    simp only [sub_re, natCast_re, Nat.cast_add, Nat.cast_one] at hM_ge ⊢
    linarith
  exact olverGaussHG_pfaff_left_shift N M hb hcb hw

/-- **Pfaff's second linear transformation** for `Complex.olverGaussHG` on the cut plane: for all
`a b c : ℂ` and `w : ℂ` with `1 - w ∈ Complex.slitPlane`,
`₂𝐅₁(a, b; c; w) = (1 - w) ^ (-b) * ₂𝐅₁(c - a, b; c; w / (w - 1))`. -/
theorem olverGaussHG_pfaff_right (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = (1 - w) ^ (-b) * olverGaussHG (c - a) b c (w / (w - 1)) := by
  rw [olverGaussHG_symm a b c hw, olverGaussHG_pfaff_left b a c hw,
    olverGaussHG_symm b (c - a) c (one_sub_div_sub_one_mem_slitPlane hw)]

/-- **Euler's transformation** for `Complex.olverGaussHG` on the cut plane: for all `a b c : ℂ`
and `w : ℂ` with `1 - w ∈ Complex.slitPlane`,
`₂𝐅₁(a, b; c; w) = (1 - w) ^ (c - a - b) * ₂𝐅₁(c - a, c - b; c; w)`. -/
theorem olverGaussHG_euler (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = (1 - w) ^ (c - a - b) * olverGaussHG (c - a) (c - b) c w := by
  have hz : 1 - w / (w - 1) ∈ Complex.slitPlane := one_sub_div_sub_one_mem_slitPlane hw
  rw [olverGaussHG_pfaff_left a b c hw, olverGaussHG_pfaff_right a (c - b) c hz,
    mobius_involution hw, one_sub_div_sub_one_eq_inv hw,
    inv_cpow (1 - w) (-(c - b)) (slitPlane_arg_ne_pi hw),
    ← cpow_neg, neg_neg, ← mul_assoc, ← cpow_add _ _ (slitPlane_ne_zero hw),
    show -a + (c - b) = c - a - b by ring]

/-- Binomial reduction of `Complex.olverGaussHG` when `c = b`: for all `a b : ℂ` and `w : ℂ` with
`1 - w ∈ Complex.slitPlane`, `₂𝐅₁(a, b; b; w) = (Complex.Gamma b)⁻¹ * (1 - w) ^ (-a)`. -/
theorem olverGaussHG_eq_self_right (a b : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b b w = (Complex.Gamma b)⁻¹ * (1 - w) ^ (-a) := by
  rw [olverGaussHG_pfaff_left a b b hw, sub_self, olverGaussHG_zero_right, mul_comm]

/-- Binomial reduction of `Complex.olverGaussHG` when `c = a`: for all `a b : ℂ` and `w : ℂ` with
`1 - w ∈ Complex.slitPlane`, `₂𝐅₁(a, b; a; w) = (Complex.Gamma a)⁻¹ * (1 - w) ^ (-b)`. -/
theorem olverGaussHG_eq_self_left (a b : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b a w = (Complex.Gamma a)⁻¹ * (1 - w) ^ (-b) := by
  rw [olverGaussHG_symm a b a hw, olverGaussHG_eq_self_right b a hw]

/-! ### 2. First and `n`-th Derivative Identities (DLMF 15.5.2, 15.5.4, 15.5.6, 15.5.9) -/

private lemma mul_succ_coeff_regularizedGaussHGFunSeries (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (n + 1) =
      a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries,
    Hypergeometric.ascPochhammer_eval_succ_left n a,
    Hypergeometric.ascPochhammer_eval_succ_left n b,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show c + ((n : ℂ) + 1) = c + 1 + (n : ℂ) by ring]
  calc ((n : ℂ) + 1) * ((a * (ascPochhammer ℂ n).eval (a + 1) *
          (b * (ascPochhammer ℂ n).eval (b + 1))) /
          (((n : ℂ) + 1) * (n ! : ℂ) * Gamma (c + 1 + (n : ℂ))))
      = (((n : ℂ) + 1) * (a * b * ((ascPochhammer ℂ n).eval (a + 1) *
          (ascPochhammer ℂ n).eval (b + 1)))) /
          (((n : ℂ) + 1) * ((n ! : ℂ) * Gamma (c + 1 + (n : ℂ)))) := by
        rw [← mul_div_assoc]; congr 1 <;> ring
    _ = a * b * (((ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1)) /
          ((n ! : ℂ) * Gamma (c + 1 + (n : ℂ)))) := by
        rw [mul_div_mul_left _ _ hn1, mul_div_assoc]

private lemma deriv_regularizedGaussHGFun_of_norm_lt_one (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    deriv (regularizedGaussHGFun a b c) w =
      a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
  set R : ℝ := (‖w‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hwR : w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  have hmemR : (R : ℂ) ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hR0.le]
      exact ENNReal.ofReal_lt_one.mpr hR1)
  have hu : Summable fun n : ℕ ↦ ‖(regularizedGaussHGFunSeries a b c).coeff n * (R : ℂ) ^ n‖ := by
    refine ((regularizedGaussHGFunSeries a b c).summable_norm_apply hmemR).congr fun n ↦ ?_
    simp [regularizedGaussHGFunSeries, regularizedHGFunSeries, mul_comm]
  have hfun : regularizedGaussHGFun a b c =
      fun z : ℂ ↦ ∑' n : ℕ, (regularizedGaussHGFunSeries a b c).coeff n * z ^ n := by
    ext z
    simp [regularizedGaussHGFun, regularizedGaussHGFunSeries, regularizedHGFunSeries,
      FormalMultilinearSeries.sum, mul_comm]
  have hd := hasSum_deriv_of_summable_norm hu
    (F := fun n z ↦ (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
    (U := Metric.ball (0 : ℂ) R)
    (fun n ↦ ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hR0.le]
      gcongr)
    hwR
  rw [← hfun] at hd
  have hd_shift := (hasSum_nat_add_iff' 1).mpr hd
  have h0 : ∑ i ∈ range 1, deriv (fun z ↦ (regularizedGaussHGFunSeries a b c).coeff i * z ^ i) w =
      0 := by simp
  rw [h0, sub_zero] at hd_shift
  have hmem_w : w ∈ Metric.eball (0 : ℂ)
      (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).radius :=
    Metric.eball_subset_eball
      (radius_regularizedGaussHGFunSeries_ge_one (a + 1) (b + 1) (c + 1)) (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        exact ENNReal.ofReal_lt_one.mpr hw)
  have hrhs : HasSum
      (fun n : ℕ ↦ a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n * w ^ n)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w) := by
    refine (((regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).hasSum hmem_w).mul_left
      (a * b)).congr_fun fun n ↦ ?_
    simp [regularizedGaussHGFunSeries, regularizedHGFunSeries, mul_assoc, mul_left_comm, mul_comm]
  refine hd_shift.unique (hrhs.congr_fun fun n ↦ ?_)
  simp only [deriv_const_mul_field', deriv_pow_field, Nat.add_sub_cancel]
  rw [Nat.cast_succ, ← mul_assoc ((regularizedGaussHGFunSeries a b c).coeff (n + 1)),
    mul_comm ((regularizedGaussHGFunSeries a b c).coeff (n + 1)) ((n : ℂ) + 1),
    mul_succ_coeff_regularizedGaussHGFunSeries]

/-- **First complex derivative of `Complex.olverGaussHG`** on the cut plane: for all `a b c : ℂ`
and `w : ℂ` with `1 - w ∈ Complex.slitPlane`,
`deriv (olverGaussHG a b c) w = a * b * olverGaussHG (a + 1) (b + 1) (c + 1) w`. -/
theorem deriv_olverGaussHG (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    deriv (olverGaussHG a b c) w = a * b * olverGaussHG (a + 1) (b + 1) (c + 1) w := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | 1 - z ∈ Complex.slitPlane} := by simp
  have hderiv_an : AnalyticOnNhd ℂ (deriv (olverGaussHG a b c))
      {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    (analyticOnNhd_olverGaussHG a b c).deriv
  have hrhs_an : AnalyticOnNhd ℂ (fun z ↦ a * b * olverGaussHG (a + 1) (b + 1) (c + 1) z)
      {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    analyticOnNhd_const.mul (analyticOnNhd_olverGaussHG (a + 1) (b + 1) (c + 1))
  refine hderiv_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an
    isPreconnected_one_sub_mem_slitPlane h0 ?_ hw
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have heq : olverGaussHG a b c =ᶠ[𝓝 z] regularizedGaussHGFun a b c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
    exact olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  rw [heq.deriv_eq, deriv_regularizedGaussHGFun_of_norm_lt_one a b c hz_norm,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one (a + 1) (b + 1) (c + 1) hz_norm]

/-- `HasDerivAt` form of the first complex derivative of `Complex.olverGaussHG` on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}`. -/
theorem hasDerivAt_olverGaussHG (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    HasDerivAt (olverGaussHG a b c) (a * b * olverGaussHG (a + 1) (b + 1) (c + 1) w) w := by
  rw [← deriv_olverGaussHG a b c hw]
  exact (analyticOnNhd_olverGaussHG a b c w hw).differentiableAt.hasDerivAt

/-- **Pure parameter-shift `n`-th derivative formula** for `Complex.olverGaussHG` on the cut plane:
for all `n : ℕ`, `a b c : ℂ`, and `w : ℂ` with `1 - w ∈ Complex.slitPlane`,
`iteratedDeriv n (olverGaussHG a b c) w = (a)_n * (b)_n * ₂𝐅₁(a + n, b + n; c + n; w)`. -/
theorem iteratedDeriv_olverGaussHG (n : ℕ) (a b c : ℂ) {w : ℂ}
    (hw : 1 - w ∈ Complex.slitPlane) :
    iteratedDeriv n (olverGaussHG a b c) w =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        olverGaussHG (a + n) (b + n) (c + n) w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n (olverGaussHG a b c) =ᶠ[𝓝 w]
        fun z ↦ (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
          olverGaussHG (a + n) (b + n) (c + n) z := by
      filter_upwards [isOpen_one_sub_mem_slitPlane.mem_nhds hw] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, heq.deriv_eq,
      ((hasDerivAt_olverGaussHG (a + n) (b + n) (c + n) hw).const_mul
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b)).deriv,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_succ]
    ring_nf

/-- First-order lower-parameter step-down derivative formula on the doubly cut plane
`w ∈ Complex.slitPlane` and `1 - w ∈ Complex.slitPlane`:
`d/dw (w ^ (c - 1) * ₂𝐅₁(a, b; c; w)) = w ^ (c - 2) * ₂𝐅₁(a, b; c - 1; w)`. -/
theorem hasDerivAt_cpow_mul_olverGaussHG (a b c : ℂ) {w : ℂ}
    (hw0 : w ∈ Complex.slitPlane) (hw1 : 1 - w ∈ Complex.slitPlane) :
    HasDerivAt (fun z ↦ z ^ (c - 1) * olverGaussHG a b c z)
      (w ^ (c - 2) * olverGaussHG a b (c - 1) w) w := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (c - 1)) ((c - 1) * w ^ (c - 2)) w :=
    ((hasDerivAt_id w).cpow_const hw0).congr_deriv (by simp only [id_eq]; ring_nf)
  refine (hpow.mul (hasDerivAt_olverGaussHG a b c hw1)).congr_deriv ?_
  have hw_ne : w ≠ 0 := slitPlane_ne_zero hw0
  have hcpow : w ^ (c - 1) = w ^ (c - 2) * w := by
    rw [show c - 1 = (c - 2) + 1 by ring, cpow_add _ _ hw_ne, cpow_one]
  have hshift := olverGaussHG_shift_c a b (c - 1) hw1
  rw [show c - 1 + 1 = c by ring, show c - 1 + 2 = c + 1 by ring] at hshift
  rw [hcpow, hshift]
  ring

/-- **Lower-parameter step-down `n`-th derivative formula** for `Complex.olverGaussHG` on the
doubly cut plane `w ∈ Complex.slitPlane` and `1 - w ∈ Complex.slitPlane`:
`iteratedDeriv n (fun z ↦ z ^ (c - 1) * ₂𝐅₁(a, b; c; z)) w =`
`w ^ (c - n - 1) * ₂𝐅₁(a, b; c - n; w)`. -/
theorem iteratedDeriv_cpow_mul_olverGaussHG (n : ℕ) (a b c : ℂ) {w : ℂ}
    (hw0 : w ∈ Complex.slitPlane) (hw1 : 1 - w ∈ Complex.slitPlane) :
    iteratedDeriv n (fun z ↦ z ^ (c - 1) * olverGaussHG a b c z) w =
      w ^ (c - n - 1) * olverGaussHG a b (c - n) w := by
  have hopen : IsOpen {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} :=
    isOpen_slitPlane.inter isOpen_one_sub_mem_slitPlane
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n (fun z ↦ z ^ (c - 1) * olverGaussHG a b c z) =ᶠ[𝓝 w]
        fun z ↦ z ^ (c - n - 1) * olverGaussHG a b (c - n) z := by
      filter_upwards [hopen.mem_nhds ⟨hw0, hw1⟩] with z hz
      exact ih hz.1 hz.2
    rw [iteratedDeriv_succ, heq.deriv_eq,
      (hasDerivAt_cpow_mul_olverGaussHG a b (c - n) hw0 hw1).deriv, Nat.cast_succ]
    ring_nf

private lemma one_sub_cpow_mul_olverGaussHG_eq (a b c : ℂ) {w : ℂ}
    (hw : 1 - w ∈ Complex.slitPlane) :
    (1 - w) ^ (a + b - c) * olverGaussHG a b c w = olverGaussHG (c - a) (c - b) c w := by
  rw [olverGaussHG_euler a b c hw, ← mul_assoc, ← cpow_add _ _ (slitPlane_ne_zero hw),
    show (a + b - c) + (c - a - b) = 0 by ring, cpow_zero, one_mul]

/-- First-order lower-parameter step-up derivative formula via `(1 - w) ^ (a + b - c)` on the cut
plane `1 - w ∈ Complex.slitPlane`:
`d/dw ((1 - w) ^ (a + b - c) * ₂𝐅₁(a, b; c; w)) =`
`(c - a) * (c - b) * (1 - w) ^ (a + b - c - 1) * ₂𝐅₁(a, b; c + 1; w)`. -/
theorem hasDerivAt_one_sub_cpow_mul_olverGaussHG (a b c : ℂ) {w : ℂ}
    (hw : 1 - w ∈ Complex.slitPlane) :
    HasDerivAt (fun z ↦ (1 - z) ^ (a + b - c) * olverGaussHG a b c z)
      ((c - a) * (c - b) * (1 - w) ^ (a + b - c - 1) * olverGaussHG a b (c + 1) w) w := by
  have heq : (fun z ↦ (1 - z) ^ (a + b - c) * olverGaussHG a b c z) =ᶠ[𝓝 w]
      olverGaussHG (c - a) (c - b) c := by
    filter_upwards [isOpen_one_sub_mem_slitPlane.mem_nhds hw] with z hz
    exact one_sub_cpow_mul_olverGaussHG_eq a b c hz
  refine ((hasDerivAt_olverGaussHG (c - a) (c - b) c hw).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [olverGaussHG_euler (c - a + 1) (c - b + 1) (c + 1) hw,
    show c + 1 - (c - a + 1) - (c - b + 1) = a + b - c - 1 by ring,
    show c + 1 - (c - a + 1) = a by ring,
    show c + 1 - (c - b + 1) = b by ring]
  ring

/-- **Lower-parameter step-up `n`-th derivative formula** via `(1 - w) ^ (a + b - c)` on the cut
plane `1 - w ∈ Complex.slitPlane`:
`iteratedDeriv n (fun z ↦ (1 - z) ^ (a + b - c) * ₂𝐅₁(a, b; c; z)) w =`
`(c - a)_n * (c - b)_n * (1 - w) ^ (a + b - c - n) * ₂𝐅₁(a, b; c + n; w)`. -/
theorem iteratedDeriv_one_sub_cpow_mul_olverGaussHG (n : ℕ) (a b c : ℂ) {w : ℂ}
    (hw : 1 - w ∈ Complex.slitPlane) :
    iteratedDeriv n (fun z ↦ (1 - z) ^ (a + b - c) * olverGaussHG a b c z) w =
      (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) *
        (1 - w) ^ (a + b - c - n) * olverGaussHG a b (c + n) w := by
  have heq : (fun z ↦ (1 - z) ^ (a + b - c) * olverGaussHG a b c z) =ᶠ[𝓝 w]
      olverGaussHG (c - a) (c - b) c := by
    filter_upwards [isOpen_one_sub_mem_slitPlane.mem_nhds hw] with z hz
    exact one_sub_cpow_mul_olverGaussHG_eq a b c hz
  rw [heq.iteratedDeriv_eq, iteratedDeriv_olverGaussHG n (c - a) (c - b) c hw,
    olverGaussHG_euler (c - a + n) (c - b + n) (c + n) hw,
    show c + (n : ℂ) - (c - a + (n : ℂ)) - (c - b + (n : ℂ)) = a + b - c - (n : ℂ) by ring,
    show c + (n : ℂ) - (c - a + (n : ℂ)) = a by ring,
    show c + (n : ℂ) - (c - b + (n : ℂ)) = b by ring]
  ring

/-- First-order simultaneous step-down derivative formula on the doubly cut plane
`w ∈ Complex.slitPlane` and `1 - w ∈ Complex.slitPlane`:
`d/dw (w ^ (c - 1) * (1 - w) ^ (a + b - c) * ₂𝐅₁(a, b; c; w)) =`
`w ^ (c - 2) * (1 - w) ^ (a + b - c - 1) * ₂𝐅₁(a - 1, b - 1; c - 1; w)`. -/
theorem hasDerivAt_cpow_mul_one_sub_cpow_mul_olverGaussHG (a b c : ℂ) {w : ℂ}
    (hw0 : w ∈ Complex.slitPlane) (hw1 : 1 - w ∈ Complex.slitPlane) :
    HasDerivAt (fun z ↦ z ^ (c - 1) * (1 - z) ^ (a + b - c) * olverGaussHG a b c z)
      (w ^ (c - 2) * (1 - w) ^ (a + b - c - 1) * olverGaussHG (a - 1) (b - 1) (c - 1) w) w := by
  have heq : (fun z ↦ z ^ (c - 1) * (1 - z) ^ (a + b - c) * olverGaussHG a b c z) =ᶠ[𝓝 w]
      fun z ↦ z ^ (c - 1) * olverGaussHG (c - a) (c - b) c z := by
    filter_upwards [isOpen_one_sub_mem_slitPlane.mem_nhds hw1] with z hz
    rw [mul_assoc, one_sub_cpow_mul_olverGaussHG_eq a b c hz]
  refine ((hasDerivAt_cpow_mul_olverGaussHG (c - a) (c - b) c hw0 hw1).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [olverGaussHG_euler (c - a) (c - b) (c - 1) hw1,
    show c - 1 - (c - a) - (c - b) = a + b - c - 1 by ring,
    show c - 1 - (c - a) = a - 1 by ring,
    show c - 1 - (c - b) = b - 1 by ring, ← mul_assoc]

/-- **Simultaneous step-down `n`-th derivative formula** for `Complex.olverGaussHG` on the doubly
cut plane `w ∈ Complex.slitPlane` and `1 - w ∈ Complex.slitPlane`:
`iteratedDeriv n (fun z ↦ z ^ (c - 1) * (1 - z) ^ (a + b - c) * ₂𝐅₁(a, b; c; z)) w =`
`w ^ (c - n - 1) * (1 - w) ^ (a + b - c - n) * ₂𝐅₁(a - n, b - n; c - n; w)`. -/
theorem iteratedDeriv_cpow_mul_one_sub_cpow_mul_olverGaussHG (n : ℕ) (a b c : ℂ) {w : ℂ}
    (hw0 : w ∈ Complex.slitPlane) (hw1 : 1 - w ∈ Complex.slitPlane) :
    iteratedDeriv n (fun z ↦ z ^ (c - 1) * (1 - z) ^ (a + b - c) * olverGaussHG a b c z) w =
      w ^ (c - n - 1) * (1 - w) ^ (a + b - c - n) * olverGaussHG (a - n) (b - n) (c - n) w := by
  have heq : (fun z ↦ z ^ (c - 1) * (1 - z) ^ (a + b - c) * olverGaussHG a b c z) =ᶠ[𝓝 w]
      fun z ↦ z ^ (c - 1) * olverGaussHG (c - a) (c - b) c z := by
    filter_upwards [isOpen_one_sub_mem_slitPlane.mem_nhds hw1] with z hz
    rw [mul_assoc, one_sub_cpow_mul_olverGaussHG_eq a b c hz]
  rw [heq.iteratedDeriv_eq, iteratedDeriv_cpow_mul_olverGaussHG n (c - a) (c - b) c hw0 hw1,
    olverGaussHG_euler (c - a) (c - b) (c - n) hw1,
    show c - (n : ℂ) - (c - a) - (c - b) = a + b - c - (n : ℂ) by ring,
    show c - (n : ℂ) - (c - a) = a - (n : ℂ) by ring,
    show c - (n : ℂ) - (c - b) = b - (n : ℂ) by ring, ← mul_assoc]

/-! ### 3. Gauss's Hypergeometric Differential Equation -/

/-- **Gauss's second-order hypergeometric differential equation** for `Complex.olverGaussHG`
across the entire cut plane `{w : ℂ | 1 - w ∈ Complex.slitPlane}`: for all `a b c : ℂ` (including
nonpositive integer values of `c`) and `w : ℂ` with `1 - w ∈ Complex.slitPlane`,
`w * (1 - w) * f''(w) + (c - (a + b + 1) * w) * f'(w) - a * b * f(w) = 0`. -/
theorem olverGaussHG_ode (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    w * (1 - w) * deriv (deriv (olverGaussHG a b c)) w +
      (c - (a + b + 1) * w) * deriv (olverGaussHG a b c) w -
      a * b * olverGaussHG a b c w = 0 := by
  let f : ℂ → ℂ := olverGaussHG a b c
  let L : ℂ → ℂ := fun z ↦
    z * (1 - z) * deriv (deriv f) z + (c - (a + b + 1) * z) * deriv f z - a * b * f z
  have hf_an : AnalyticOnNhd ℂ f {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    analyticOnNhd_olverGaussHG a b c
  have hL_an : AnalyticOnNhd ℂ L {z : ℂ | 1 - z ∈ Complex.slitPlane} := by
    refine (((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
      hf_an.deriv.deriv).add
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul
        hf_an.deriv)).sub (analyticOnNhd_const.mul hf_an)
  have hhalf_0 : (1 / 2 : ℂ) ∈ Complex.slitPlane := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  have hhalf_1 : 1 - (1 / 2 : ℂ) ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    exact hhalf_0
  have hopen : IsOpen {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} :=
    isOpen_slitPlane.inter isOpen_one_sub_mem_slitPlane
  refine hL_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_one_sub_mem_slitPlane hhalf_1 ?_ hw
  filter_upwards [hopen.mem_nhds ⟨hhalf_0, hhalf_1⟩] with z ⟨hz0, hz1⟩
  let g : ℂ → ℂ := olverGaussHG (a + 1) (b + 1) (c + 1)
  have hd_step : HasDerivAt
      (fun u ↦ u ^ c * (1 - u) ^ (a + b - c + 1) * g u)
      (z ^ (c - 1) * (1 - z) ^ (a + b - c) * f z) z := by
    simpa only [f, g, add_sub_cancel_right,
      show a + 1 + (b + 1) - (c + 1) = a + b - c + 1 by ring,
      show c + 1 - 2 = c - 1 by ring,
      show a + b - c + 1 - 1 = a + b - c by ring] using
      hasDerivAt_cpow_mul_one_sub_cpow_mul_olverGaussHG (a + 1) (b + 1) (c + 1) hz0 hz1
  have hz_pow : HasDerivAt (fun u : ℂ ↦ u ^ c) (c * z ^ (c - 1)) z :=
    ((hasDerivAt_id z).cpow_const hz0).congr_deriv (by simp only [id_eq]; ring_nf)
  have h1z_lin : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z :=
    (hasDerivAt_id z).const_sub (1 : ℂ)
  have h1z_pow : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (a + b - c + 1))
      (-(a + b - c + 1) * (1 - z) ^ (a + b - c)) z :=
    (h1z_lin.cpow_const hz1).congr_deriv (by ring_nf)
  have hg_deriv : HasDerivAt g (deriv g z) z :=
    (analyticOnNhd_olverGaussHG (a + 1) (b + 1) (c + 1) z hz1).differentiableAt.hasDerivAt
  have hd_prod : HasDerivAt (fun u ↦ u ^ c * (1 - u) ^ (a + b - c + 1) * g u)
      ((c * z ^ (c - 1) * (1 - z) ^ (a + b - c + 1) +
          z ^ c * (-(a + b - c + 1) * (1 - z) ^ (a + b - c))) * g z +
        z ^ c * (1 - z) ^ (a + b - c + 1) * deriv g z) z :=
    ((hz_pow.mul h1z_pow).mul hg_deriv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hz_ne : z ≠ 0 := slitPlane_ne_zero hz0
  have h1z_ne : 1 - z ≠ 0 := slitPlane_ne_zero hz1
  have hzc : z ^ c = z ^ (c - 1) * z := by
    conv_lhs => rw [show c = (c - 1) + 1 by ring, cpow_add _ _ hz_ne, cpow_one]
  have h1zc : (1 - z) ^ (a + b - c + 1) = (1 - z) ^ (a + b - c) * (1 - z) := by
    rw [cpow_add _ _ h1z_ne, cpow_one]
  have hunique := hd_prod.unique hd_step
  rw [hzc, h1zc] at hunique
  have hfac_eq :
      (z ^ (c - 1) * (1 - z) ^ (a + b - c)) *
        (z * (1 - z) * deriv g z + (c - (a + b + 1) * z) * g z) =
      (z ^ (c - 1) * (1 - z) ^ (a + b - c)) * f z := by
    linear_combination hunique
  have hfac_ne : z ^ (c - 1) * (1 - z) ^ (a + b - c) ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hz_ne)) (cpow_ne_zero_iff.mpr (Or.inl h1z_ne))
  have hg_ode := mul_left_cancel₀ hfac_ne hfac_eq
  have hdf_nhd : deriv f =ᶠ[𝓝 z] fun u ↦ a * b * g u := by
    filter_upwards [isOpen_one_sub_mem_slitPlane.mem_nhds hz1] with u hu
    exact deriv_olverGaussHG a b c hu
  have hdf_z : deriv f z = a * b * g z := deriv_olverGaussHG a b c hz1
  have hddf_z : deriv (deriv f) z = a * b * deriv g z := by
    rw [hdf_nhd.deriv_eq, (hg_deriv.const_mul (a * b)).deriv]
  dsimp only [L]
  rw [hddf_z, hdf_z]
  linear_combination a * b * hg_ode

/-! ### 4. Concrete Non-Integer Evaluations Outside the Open Unit Disk -/

/-- Non-trivial half-integer evaluation outside the open unit disk via `olverGaussHG_euler`:
at `(a, b, c) = (3 / 2, 1 / 2, 1 / 2)` and `w = -1` (where `‖(-1 : ℂ)‖ = 1`),
`₂𝐅₁(3 / 2, 1 / 2; 1 / 2; -1) = 2 ^ (-3 / 2) * (Γ(1 / 2))⁻¹ ≠ 0`. -/
theorem olverGaussHG_three_halves_half_half_neg_one :
    ‖(-1 : ℂ)‖ = 1 ∧
      olverGaussHG (3 / 2) (1 / 2) (1 / 2) (-1) =
        (2 : ℂ) ^ (-(3 / 2 : ℂ)) * (Complex.Gamma (1 / 2))⁻¹ ∧
      olverGaussHG (3 / 2) (1 / 2) (1 / 2) (-1) ≠ 0 := by
  have hslit : (1 : ℂ) - (-1 : ℂ) ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring]
    exact ofNat_mem_slitPlane 2
  have hval : olverGaussHG (3 / 2) (1 / 2) (1 / 2) (-1) =
      (2 : ℂ) ^ (-(3 / 2 : ℂ)) * (Complex.Gamma (1 / 2))⁻¹ := by
    rw [olverGaussHG_euler (3 / 2) (1 / 2) (1 / 2) hslit,
      show (1 / 2 : ℂ) - 3 / 2 - 1 / 2 = -(3 / 2 : ℂ) by norm_num,
      show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num,
      show (1 : ℂ) - (-1 : ℂ) = 2 by ring,
      olverGaussHG_zero_right]
  have hG_ne : Complex.Gamma (1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hpow_ne : (2 : ℂ) ^ (-(3 / 2 : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  exact ⟨by simp, hval, by rw [hval]; exact mul_ne_zero hpow_ne (inv_ne_zero hG_ne)⟩

/-- Non-trivial second-derivative evaluation strictly outside the closed unit disk via
`iteratedDeriv_cpow_mul_one_sub_cpow_mul_olverGaussHG` and `olverGaussHG_eq_self_right`:
at `(a, b, c) = (5 / 2, 5 / 2, 5 / 2)` and `w = 2 * Complex.I` (where `1 < ‖2 * Complex.I‖`),
`iteratedDeriv 2 (fun z ↦ z ^ (3 / 2) * (1 - z) ^ (5 / 2) * ₂𝐅₁(5 / 2, 5 / 2; 5 / 2; z)) (2 * I)`
equals `(Γ(1 / 2))⁻¹ * (2 * I) ^ (-1 / 2) ≠ 0`. -/
theorem iteratedDeriv_two_cpow_mul_one_sub_cpow_olverGaussHG_two_mul_I :
    1 < ‖(2 : ℂ) * Complex.I‖ ∧
      iteratedDeriv 2
        (fun z ↦ z ^ (3 / 2 : ℂ) * (1 - z) ^ (5 / 2 : ℂ) *
          olverGaussHG (5 / 2) (5 / 2) (5 / 2) z) (2 * Complex.I) =
        (Complex.Gamma (1 / 2))⁻¹ * (2 * Complex.I) ^ (-(1 / 2 : ℂ)) ∧
      iteratedDeriv 2
        (fun z ↦ z ^ (3 / 2 : ℂ) * (1 - z) ^ (5 / 2 : ℂ) *
          olverGaussHG (5 / 2) (5 / 2) (5 / 2) z) (2 * Complex.I) ≠ 0 := by
  have hw_norm : 1 < ‖(2 : ℂ) * Complex.I‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    norm_num
  have hw0 : (2 : ℂ) * Complex.I ∈ Complex.slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hw1 : 1 - (2 : ℂ) * Complex.I ∈ Complex.slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by simp))
  have h1w_ne : 1 - (2 : ℂ) * Complex.I ≠ 0 := slitPlane_ne_zero hw1
  have hval :
      iteratedDeriv 2
        (fun z ↦ z ^ (3 / 2 : ℂ) * (1 - z) ^ (5 / 2 : ℂ) *
          olverGaussHG (5 / 2) (5 / 2) (5 / 2) z) (2 * Complex.I) =
        (Complex.Gamma (1 / 2))⁻¹ * (2 * Complex.I) ^ (-(1 / 2 : ℂ)) := by
    have hd := iteratedDeriv_cpow_mul_one_sub_cpow_mul_olverGaussHG 2 (5 / 2) (5 / 2) (5 / 2)
      hw0 hw1
    simp only [Nat.cast_ofNat,
      show (5 / 2 : ℂ) - 1 = 3 / 2 by norm_num,
      show (5 / 2 : ℂ) + 5 / 2 - 5 / 2 = 5 / 2 by norm_num,
      show (5 / 2 : ℂ) - 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num] at hd
    rw [hd, olverGaussHG_eq_self_right (1 / 2) (1 / 2) hw1]
    have hcancel :
        (1 - (2 : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
          (1 - (2 : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) = 1 := by
      rw [← cpow_add _ _ h1w_ne, add_neg_cancel, cpow_zero]
    linear_combination
      (Complex.Gamma (1 / 2))⁻¹ * ((2 : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * hcancel
  have hG_ne : Complex.Gamma (1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hpow_ne : ((2 : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hw0))
  exact ⟨hw_norm, hval, by rw [hval]; exact mul_ne_zero (inv_ne_zero hG_ne) hpow_ne⟩

end Complex
