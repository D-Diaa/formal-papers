/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadrant Holomorphic Barrier Estimate via Phragmén–Lindelöf

An elementary, zero-logarithmic-loss Phragmén–Lindelöf interpolation lemma on the right
half-plane: a bounded holomorphic function `F : ℂ → ℂ` on `{ζ | 0 ≤ ζ.re}` that obeys `‖F ζ‖ ≤ M`
globally and `‖F x‖ ≤ M exp(-A)` on the real segment `[0, 2 (s₀ + |u|)]` satisfies
`‖F (s₀ + u * I)‖ ≤ M * exp(-(A / π) * (s₀ / (15 * (s₀ + |u|))))`
for every `s₀ > 0` and `u : ℝ`.

The proof maps the closed first quadrant into the open upper half-plane via `w(ζ) = ζ² + i ε`
(`ε > 0`), constructs the singularity-free barrier
`h_ε(ζ) = exp(-i (A / π) log((w(ζ) - b) / (w(ζ) - a)))` with `a = s₀² / 4` and
`b = 2 (s₀ + u)²`, applies `PhragmenLindelof.quadrant_I` to `F · h_ε`, and sends `ε → 0⁺`.

## Main declarations

* `Complex.norm_le_of_re_nonneg_of_segment_decay`: the sharp off-axis decay estimate for all
  `s₀ > 0` and `u : ℝ` (including `u = 0` and `u < 0` via Schwarz reflection).
-/

@[expose] public section

noncomputable section

open scoped Real Topology ComplexConjugate
open Bornology Filter Set

namespace Complex

/-! ### Elementary Argument and Möbius Map Bounds -/

private lemma im_mobius_pos {a b : ℝ} (hab : a < b) {w : ℂ} (hw : 0 < w.im) :
    0 < ((w - (b : ℂ)) / (w - (a : ℂ))).im := by
  have hwa : w - (a : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
    linarith
  have hsplit : (w - (b : ℂ)) / (w - (a : ℂ)) =
      1 - ((b - a : ℝ) : ℂ) / (w - (a : ℂ)) := by
    field_simp [hwa]; push_cast; ring
  rw [hsplit, sub_im, one_im, zero_sub, div_im]
  simp only [ofReal_im, ofReal_re, zero_mul, sub_im, sub_zero, zero_div, zero_sub, neg_neg]
  rw [normSq_eq_norm_sq]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < ‖w - (a : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwa)
  positivity

private lemma arg_le_pi_div_two_mul_im_div_re {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    arg z ≤ (π / 2) * (z.im / z.re) := by
  have hnn : 0 ≤ arg z := arg_nonneg_iff.mpr him.le
  have hle : arg z ≤ π / 2 := arg_le_pi_div_two_iff.mpr (Or.inl hre.le)
  have hjordan : 2 / π * arg z ≤ Real.sin (arg z) := Real.mul_le_sin hnn hle
  rw [sin_arg] at hjordan
  have h1 : 2 / π * arg z ≤ z.im / z.re :=
    hjordan.trans (div_le_div_of_nonneg_left him.le hre (re_le_norm z))
  have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ π / 2 by positivity)
  calc arg z = (π / 2) * (2 / π * arg z) := by field_simp [Real.pi_pos.ne']
    _ ≤ (π / 2) * (z.im / z.re) := this

private lemma mobius_im_div_re_on_neg_real {a b ε v : ℝ}
    (ha : 0 < a) (hab : a < b) (hε : 0 < ε) :
    let w : ℂ := ((-v ^ 2 : ℝ) : ℂ) + (ε : ℂ) * I
    let q : ℂ := (w - (b : ℂ)) / (w - (a : ℂ))
    0 < q.re ∧ 0 < q.im ∧ q.im / q.re ≤ (b - a) * ε / a ^ 2 := by
  intro w q
  have hwa_re : (w - (a : ℂ)).re = -(v ^ 2 + a) := by
    dsimp [w]; simp only [mul_re, I_re, I_im, ofReal_im]; ring
  have hwa_im : (w - (a : ℂ)).im = ε := by
    dsimp [w]; simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hnsq : normSq (w - (a : ℂ)) = (v ^ 2 + a) ^ 2 + ε ^ 2 := by
    rw [normSq_apply, hwa_re, hwa_im]; ring
  have hwa : w - (a : ℂ) ≠ 0 := normSq_pos.mp (by rw [hnsq]; positivity)
  have hsplit : q = 1 - ((b - a : ℝ) : ℂ) / (w - (a : ℂ)) := by
    dsimp [q]; field_simp [hwa]; push_cast; ring
  have hq_re : q.re = 1 + (b - a) * (v ^ 2 + a) / ((v ^ 2 + a) ^ 2 + ε ^ 2) := by
    rw [hsplit, sub_re, one_re, div_re, hnsq, hwa_re, hwa_im]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]; ring
  have hq_im : q.im = (b - a) * ε / ((v ^ 2 + a) ^ 2 + ε ^ 2) := by
    rw [hsplit, sub_im, one_im, div_im, hnsq, hwa_re, hwa_im]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]; ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have hre1 : 1 ≤ q.re := by
    rw [hq_re]
    have : 0 ≤ (b - a) * (v ^ 2 + a) / ((v ^ 2 + a) ^ 2 + ε ^ 2) := by positivity
    linarith
  have him_pos : 0 < q.im := by rw [hq_im]; positivity
  have hden : a ^ 2 ≤ (v ^ 2 + a) ^ 2 + ε ^ 2 := by
    have : a ^ 2 ≤ (v ^ 2 + a) ^ 2 := pow_le_pow_left₀ ha.le (by linarith [sq_nonneg v]) 2
    linarith [sq_nonneg ε]
  refine ⟨by linarith, him_pos, ?_⟩
  calc q.im / q.re ≤ q.im / 1 := div_le_div_of_nonneg_left him_pos.le zero_lt_one hre1
    _ = (b - a) * ε / ((v ^ 2 + a) ^ 2 + ε ^ 2) := by rw [div_one, hq_im]
    _ ≤ (b - a) * ε / a ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) hden

private lemma mobius_im_div_re_on_large_real {a b ε x : ℝ}
    (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ≤ a) (hx : 2 * b < x ^ 2) :
    let w : ℂ := ((x ^ 2 : ℝ) : ℂ) + (ε : ℂ) * I
    let q : ℂ := (w - (b : ℂ)) / (w - (a : ℂ))
    0 < q.re ∧ 0 < q.im ∧ q.im / q.re ≤ 4 * (b - a) * ε / a ^ 2 := by
  intro w q
  have hwa_re : (w - (a : ℂ)).re = x ^ 2 - a := by
    dsimp [w]; simp only [mul_re, I_re, I_im, ofReal_im]; ring
  have hwa_im : (w - (a : ℂ)).im = ε := by
    dsimp [w]; simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hwb_re : (w - (b : ℂ)).re = x ^ 2 - b := by
    dsimp [w]; simp only [mul_re, I_re, I_im, ofReal_im]; ring
  have hwb_im : (w - (b : ℂ)).im = ε := by
    dsimp [w]; simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have hnsq : normSq (w - (a : ℂ)) = (x ^ 2 - a) ^ 2 + ε ^ 2 := by
    rw [normSq_apply, hwa_re, hwa_im]; ring
  have hwa : w - (a : ℂ) ≠ 0 := normSq_pos.mp (by rw [hnsq]; positivity)
  have hq_re : q.re = ((x ^ 2 - b) * (x ^ 2 - a) + ε ^ 2) / ((x ^ 2 - a) ^ 2 + ε ^ 2) := by
    dsimp [q]; rw [div_re, hnsq, hwa_re, hwa_im, hwb_re, hwb_im]; ring
  have hq_im : q.im = (b - a) * ε / ((x ^ 2 - a) ^ 2 + ε ^ 2) := by
    have hsplit : q = 1 - ((b - a : ℝ) : ℂ) / (w - (a : ℂ)) := by
      dsimp [q]; field_simp [hwa]; push_cast; ring
    rw [hsplit, sub_im, one_im, div_im, hnsq, hwa_re, hwa_im]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]; ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have hxa_pos : 0 < x ^ 2 - a := by linarith
  have hden_le : (x ^ 2 - a) ^ 2 + ε ^ 2 ≤ 2 * (x ^ 2 - a) ^ 2 := by
    have : ε ^ 2 ≤ (x ^ 2 - a) ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
    linarith
  have hnum_ge : (x ^ 2 - a) ^ 2 / 2 ≤ (x ^ 2 - b) * (x ^ 2 - a) + ε ^ 2 := by
    have h2 : (x ^ 2 - a) / 2 * (x ^ 2 - a) ≤ (x ^ 2 - b) * (x ^ 2 - a) :=
      mul_le_mul_of_nonneg_right (by linarith) hxa_pos.le
    nlinarith [sq_nonneg ε]
  have hre_ge : (1 / 4 : ℝ) ≤ q.re := by
    rw [hq_re, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have him_pos : 0 < q.im := by rw [hq_im]; positivity
  have hden_ge : a ^ 2 ≤ (x ^ 2 - a) ^ 2 + ε ^ 2 := by
    have : a ^ 2 ≤ (x ^ 2 - a) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
    linarith [sq_nonneg ε]
  refine ⟨by linarith, him_pos, ?_⟩
  calc q.im / q.re ≤ q.im / (1 / 4) :=
      div_le_div_of_nonneg_left him_pos.le (by norm_num) hre_ge
    _ = 4 * ((b - a) * ε / ((x ^ 2 - a) ^ 2 + ε ^ 2)) := by rw [hq_im]; ring
    _ ≤ 4 * ((b - a) * ε / a ^ 2) := by gcongr
    _ = 4 * (b - a) * ε / a ^ 2 := by ring

private lemma arg_mobius_lower_bound {s₀ u : ℝ} (hs₀ : 0 < s₀) (hu : 0 < u) :
    let a : ℝ := s₀ ^ 2 / 4
    let b : ℝ := 2 * (s₀ + u) ^ 2
    let w₀ : ℂ := ((s₀ : ℂ) + (u : ℂ) * I) ^ 2
    s₀ / (15 * (s₀ + u)) ≤ arg ((w₀ - (b : ℂ)) / (w₀ - (a : ℂ))) := by
  intro a b w₀
  have hw₀_re : w₀.re = s₀ ^ 2 - u ^ 2 := by
    dsimp [w₀]; rw [sq]; simp [Complex.mul_re]; ring
  have hw₀_im : w₀.im = 2 * s₀ * u := by
    dsimp [w₀]; rw [sq]; simp [Complex.mul_im]; ring
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hba_ge : (s₀ + u) ^ 2 ≤ b - a := by dsimp [a, b]; nlinarith
  set q₀ : ℂ := (w₀ - (b : ℂ)) / (w₀ - (a : ℂ))
  have hq₀_im_pos : 0 < q₀.im := im_mobius_pos hab (by rw [hw₀_im]; positivity)
  have hq₀_arg_nn : 0 ≤ arg q₀ := arg_nonneg_iff.mpr hq₀_im_pos.le
  by_cases hsmall : u ≤ s₀ / 4
  · have hq₀_re_neg : q₀.re < 0 := by
      have hwa_re : (w₀ - (a : ℂ)).re = s₀ ^ 2 - u ^ 2 - a := by simp [hw₀_re]
      have hwb_re : (w₀ - (b : ℂ)).re = s₀ ^ 2 - u ^ 2 - b := by simp [hw₀_re]
      have hwa_im : (w₀ - (a : ℂ)).im = 2 * s₀ * u := by simp [hw₀_im]
      have hwb_im : (w₀ - (b : ℂ)).im = 2 * s₀ * u := by simp [hw₀_im]
      have hnsq_pos : 0 < normSq (w₀ - (a : ℂ)) := by
        rw [normSq_apply, hwa_im]
        have hpos_im : 0 < (2 * s₀ * u) * (2 * s₀ * u) := by positivity
        nlinarith [mul_self_nonneg (w₀ - (a : ℂ)).re]
      have hre_eq : q₀.re = ((w₀ - (b : ℂ)).re * (w₀ - (a : ℂ)).re +
          (w₀ - (b : ℂ)).im * (w₀ - (a : ℂ)).im) / normSq (w₀ - (a : ℂ)) := by
        rw [show q₀ = (w₀ - (b : ℂ)) / (w₀ - (a : ℂ)) from rfl, div_re, add_div]
      rw [hre_eq]
      refine div_neg_of_neg_of_pos ?_ hnsq_pos
      rw [hwa_re, hwb_re, hwa_im, hwb_im]
      have hu2 : u ^ 2 ≤ s₀ ^ 2 / 16 := by nlinarith
      have hX_sub_a : (11 / 16 : ℝ) * s₀ ^ 2 ≤ s₀ ^ 2 - u ^ 2 - a := by dsimp [a]; linarith
      have hX_sub_b : s₀ ^ 2 - u ^ 2 - b ≤ -s₀ ^ 2 := by dsimp [b]; nlinarith
      have hprod : (s₀ ^ 2 - u ^ 2 - b) * (s₀ ^ 2 - u ^ 2 - a) ≤ -(11 / 16) * s₀ ^ 4 := by
        have hpos_a : 0 ≤ s₀ ^ 2 - u ^ 2 - a := by nlinarith
        nlinarith
      have hY2 : (2 * s₀ * u) * (2 * s₀ * u) ≤ (4 / 16 : ℝ) * s₀ ^ 4 := by
        have := mul_le_mul_of_nonneg_left hu2 (show (0 : ℝ) ≤ 4 * s₀ ^ 2 by positivity)
        linarith
      nlinarith [pow_pos hs₀ 4]
    have hgt : π / 2 < arg q₀ := by
      by_contra hle
      rcases arg_le_pi_div_two_iff.mp (not_lt.mp hle) with hre | him <;> linarith
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hfrac : s₀ / (15 * (s₀ + u)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  · have hu_ge : s₀ / 4 < u := lt_of_not_ge hsmall
    have hsin_le : Real.sin (arg q₀) ≤ arg q₀ := Real.sin_le hq₀_arg_nn
    rw [sin_arg] at hsin_le
    have hwa_ne : w₀ - (a : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [sub_im, ofReal_im, sub_zero, zero_im, hw₀_im] at this
      nlinarith
    have hq₀_norm : ‖q₀‖ = ‖w₀ - (b : ℂ)‖ / ‖w₀ - (a : ℂ)‖ := norm_div _ _
    have hq₀_im_eq : q₀.im = (b - a) * w₀.im / ‖w₀ - (a : ℂ)‖ ^ 2 := by
      have hsplit : q₀ = 1 - ((b - a : ℝ) : ℂ) / (w₀ - (a : ℂ)) := by
        dsimp [q₀]; field_simp [hwa_ne]; push_cast; ring
      rw [hsplit, sub_im, one_im, zero_sub, div_im, normSq_eq_norm_sq]
      simp only [ofReal_im, ofReal_re, zero_mul, sub_im, sub_zero, zero_div, zero_sub, neg_neg]
    have hw₀_norm : ‖w₀‖ ≤ (s₀ + u) ^ 2 := by
      dsimp [w₀]; rw [norm_pow]
      have htri : ‖(s₀ : ℂ) + (u : ℂ) * I‖ ≤ s₀ + u :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hs₀.le, Real.norm_of_nonneg hu.le])
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hnorm_a : ‖w₀ - (a : ℂ)‖ ≤ 2 * (s₀ + u) ^ 2 := by
      have ha_nn : 0 ≤ a := by dsimp [a]; positivity
      calc ‖w₀ - (a : ℂ)‖ ≤ ‖w₀‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = ‖w₀‖ + a := by rw [Complex.norm_real, Real.norm_of_nonneg ha_nn]
        _ ≤ (s₀ + u) ^ 2 + (s₀ + u) ^ 2 := by
          have : a ≤ (s₀ + u) ^ 2 := by dsimp [a]; nlinarith
          linarith
        _ = 2 * (s₀ + u) ^ 2 := by ring
    have hnorm_b : ‖w₀ - (b : ℂ)‖ ≤ 3 * (s₀ + u) ^ 2 := by
      have hb_nn : 0 ≤ b := by dsimp [b]; positivity
      calc ‖w₀ - (b : ℂ)‖ ≤ ‖w₀‖ + ‖(b : ℂ)‖ := norm_sub_le _ _
        _ = ‖w₀‖ + b := by rw [Complex.norm_real, Real.norm_of_nonneg hb_nn]
        _ ≤ (s₀ + u) ^ 2 + 2 * (s₀ + u) ^ 2 := by dsimp [b]; linarith
        _ = 3 * (s₀ + u) ^ 2 := by ring
    have hwb_pos : 0 < ‖w₀ - (b : ℂ)‖ := by
      rw [norm_pos_iff]; intro h; have := congrArg Complex.im h
      simp only [sub_im, ofReal_im, sub_zero, zero_im, hw₀_im] at this
      nlinarith
    have hwa_pos : 0 < ‖w₀ - (a : ℂ)‖ := norm_pos_iff.mpr hwa_ne
    have hratio : q₀.im / ‖q₀‖ = (b - a) * (2 * s₀ * u) / (‖w₀ - (b : ℂ)‖ * ‖w₀ - (a : ℂ)‖) := by
      rw [hq₀_im_eq, hq₀_norm, hw₀_im]; field_simp [hwa_pos.ne', hwb_pos.ne']
    have hden_le : ‖w₀ - (b : ℂ)‖ * ‖w₀ - (a : ℂ)‖ ≤ 6 * (s₀ + u) ^ 4 := by
      have := mul_le_mul hnorm_b hnorm_a hwa_pos.le (by positivity)
      linarith
    have hnum_ge : (2 / 5 : ℝ) * s₀ * (s₀ + u) ^ 3 ≤ (b - a) * (2 * s₀ * u) := by
      have := mul_le_mul hba_ge (by nlinarith : (2 / 5 : ℝ) * s₀ * (s₀ + u) ≤ 2 * s₀ * u)
        (by positivity) (by positivity)
      linarith
    refine le_trans ?_ hsin_le
    rw [hratio]
    calc s₀ / (15 * (s₀ + u))
      _ = ((2 / 5 : ℝ) * s₀ * (s₀ + u) ^ 3) / (6 * (s₀ + u) ^ 4) := by
        have hpos : s₀ + u ≠ 0 := (by positivity : 0 < s₀ + u).ne'
        field_simp [hpos]; ring
      _ ≤ ((b - a) * (2 * s₀ * u)) / (6 * (s₀ + u) ^ 4) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ ((b - a) * (2 * s₀ * u)) / (‖w₀ - (b : ℂ)‖ * ‖w₀ - (a : ℂ)‖) :=
        div_le_div_of_nonneg_left (by have : 0 < b - a := sub_pos.mpr hab; positivity)
          (by positivity) hden_le

/-! ### Main Quadrant Barrier Decay Estimate -/

private lemma closure_quadrant_I :
    closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) = {ζ : ℂ | 0 ≤ ζ.re ∧ 0 ≤ ζ.im} := by
  rw [closure_reProdIm, closure_Ioi]
  ext ζ; simp [mem_reProdIm]

private lemma norm_le_of_re_nonneg_pos_im {F : ℂ → ℂ} {M A s₀ u : ℝ}
    (hdiff : DiffContOnCl ℂ F (Ioi 0 ×ℂ Ioi 0))
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hs₀ : 0 < s₀) (hu : 0 < u)
    (hbound : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → ‖F ζ‖ ≤ M)
    (hseg : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (s₀ + u) → ‖F x‖ ≤ M * Real.exp (-A)) :
    ‖F ((s₀ : ℂ) + (u : ℂ) * I)‖ ≤ M * Real.exp (-(A / π) * (s₀ / (15 * (s₀ + u)))) := by
  set a : ℝ := s₀ ^ 2 / 4
  set b : ℝ := 2 * (s₀ + u) ^ 2
  have ha : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; nlinarith
  have h2b : Real.sqrt (2 * b) = 2 * (s₀ + u) := by
    dsimp [b]
    rw [show 2 * (2 * (s₀ + u) ^ 2) = (2 * (s₀ + u)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set ζ₀ : ℂ := (s₀ : ℂ) + (u : ℂ) * I
  set K : ℝ := 2 * (b - a) / a ^ 2
  have hK_nn : 0 ≤ K := by dsimp [K]; have := sub_pos.mpr hab; positivity
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ a →
      let q : ℂ → ℂ := fun ζ ↦
        ((ζ ^ 2 + (ε : ℂ) * I) - (b : ℂ)) / ((ζ ^ 2 + (ε : ℂ) * I) - (a : ℂ))
      ‖F ζ₀‖ * Real.exp ((A / π) * arg (q ζ₀)) ≤ M * Real.exp (A * K * ε) := by
    intro ε hε hεa q
    let w : ℂ → ℂ := fun ζ ↦ ζ ^ 2 + (ε : ℂ) * I
    let h : ℂ → ℂ := fun ζ ↦ Complex.exp (-I * ((A / π : ℝ) : ℂ) * Complex.log (q ζ))
    have hw_im : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → 0 < (w ζ).im := fun ζ hre him ↦ by
      dsimp [w]; rw [sq, mul_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; nlinarith
    have hq_im : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → 0 < (q ζ).im := fun ζ hre him ↦
      im_mobius_pos hab (hw_im ζ hre him)
    have h_norm : ∀ ζ : ℂ, ‖h ζ‖ = Real.exp ((A / π) * arg (q ζ)) := fun ζ ↦ by
      dsimp [h]; rw [Complex.norm_exp]; congr 1
      have hre : (-I * ((A / π : ℝ) : ℂ) * Complex.log (q ζ)).re =
          (A / π) * (Complex.log (q ζ)).im := by simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Complex.log_im]
    have h_diff_at : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → DifferentiableAt ℂ h ζ := fun ζ hre him ↦ by
      have hw_diff : DifferentiableAt ℂ w ζ :=
        (differentiableAt_id.pow 2).add (differentiableAt_const _)
      have hwa_ne : w ζ - (a : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0
        simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
        linarith [hw_im ζ hre him]
      have hq_diff : DifferentiableAt ℂ q ζ :=
        (hw_diff.sub (differentiableAt_const _)).div (hw_diff.sub (differentiableAt_const _)) hwa_ne
      have hlog_diff : DifferentiableAt ℂ (fun z ↦ Complex.log (q z)) ζ :=
        (Complex.differentiableAt_log (Or.inr (hq_im ζ hre him).ne')).comp ζ hq_diff
      exact ((differentiableAt_const _).mul hlog_diff).cexp
    have h_diffCont : DiffContOnCl ℂ h (Ioi 0 ×ℂ Ioi 0) := by
      refine ⟨fun ζ hζ ↦ (h_diff_at ζ (mem_reProdIm.mp hζ).1.le
        (mem_reProdIm.mp hζ).2.le).differentiableWithinAt, ?_⟩
      rw [closure_quadrant_I]
      exact fun ζ hζ ↦ (h_diff_at ζ hζ.1 hζ.2).continuousAt.continuousWithinAt
    have hFh_diff : DiffContOnCl ℂ (fun ζ ↦ F ζ * h ζ) (Ioi 0 ×ℂ Ioi 0) :=
      ⟨hdiff.1.mul h_diffCont.1, hdiff.2.mul h_diffCont.2⟩
    have h_le_expA : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → ‖h ζ‖ ≤ Real.exp A := fun ζ hre him ↦ by
      rw [h_norm]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (A / π) * arg (q ζ) ≤ (A / π) * π :=
        mul_le_mul_of_nonneg_left (arg_le_pi (q ζ)) (by positivity)
      rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1
    have hBigO : ∃ c < (2 : ℝ), ∃ B : ℝ,
        (fun ζ ↦ F ζ * h ζ) =O[cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)]
          fun z ↦ Real.exp (B * ‖z‖ ^ c) := by
      refine ⟨1, by norm_num, 0, Asymptotics.IsBigO.of_bound (M * Real.exp A) ?_⟩
      filter_upwards [inf_le_right (α := Filter ℂ) (Filter.mem_principal_self _)] with ζ hζ
      have hζ' := mem_reProdIm.mp hζ
      simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one, norm_mul]
      exact mul_le_mul (hbound ζ hζ'.1.le hζ'.2.le) (h_le_expA ζ hζ'.1.le hζ'.2.le)
        (norm_nonneg _) hM
    have hre_bd : ∀ x : ℝ, 0 ≤ x → ‖F x * h x‖ ≤ M * Real.exp (A * K * ε) := fun x hx ↦ by
      rw [norm_mul]
      by_cases hx2 : x ^ 2 ≤ 2 * b
      · have hx_le : x ≤ 2 * (s₀ + u) := by
          rw [← h2b]
          exact (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt hx2)
        calc ‖F x‖ * ‖h x‖
          _ ≤ (M * Real.exp (-A)) * Real.exp A :=
            mul_le_mul (hseg x hx hx_le) (h_le_expA x hx le_rfl) (norm_nonneg _) (by positivity)
          _ = M := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ M * Real.exp (A * K * ε) := by
            simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hM
      · have hxgt : 2 * b < x ^ 2 := lt_of_not_ge hx2
        have hm := mobius_im_div_re_on_large_real ha hab hε hεa hxgt
        set qx : ℂ := ((((x ^ 2 : ℝ) : ℂ) + (ε : ℂ) * I) - (b : ℂ)) /
            ((((x ^ 2 : ℝ) : ℂ) + (ε : ℂ) * I) - (a : ℂ))
        have hq_eq : q x = qx := by
          dsimp [q, qx]; rw [show ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        rw [h_norm, hq_eq]
        have harg : arg qx ≤ (π / 2) * (4 * (b - a) * ε / a ^ 2) :=
          (arg_le_pi_div_two_mul_im_div_re hm.1 hm.2.1).trans
            (mul_le_mul_of_nonneg_left hm.2.2 (by positivity))
        have harg_le : (A / π) * arg qx ≤ A * K * ε := by
          have h2 := mul_le_mul_of_nonneg_left harg (show (0 : ℝ) ≤ A / π by positivity)
          refine h2.trans_eq ?_
          dsimp [K]; field_simp [Real.pi_pos.ne']; ring
        exact mul_le_mul (hbound x hx le_rfl) (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le hM
    have him_bd : ∀ v : ℝ, 0 ≤ v →
        ‖F (v * I) * h (v * I)‖ ≤ M * Real.exp (A * K * ε) := fun v hv ↦ by
      rw [norm_mul, h_norm]
      set qv : ℂ := ((((-v ^ 2 : ℝ) : ℂ) + (ε : ℂ) * I) - (b : ℂ)) /
          ((((-v ^ 2 : ℝ) : ℂ) + (ε : ℂ) * I) - (a : ℂ))
      have hq_eq : q (v * I) = qv := by
        dsimp [q, qv]
        rw [show ((v : ℂ) * I) ^ 2 = ((-v ^ 2 : ℝ) : ℂ) by
          rw [mul_pow, Complex.I_sq]; push_cast; ring]
      rw [hq_eq]
      have hm := mobius_im_div_re_on_neg_real (v := v) ha hab hε
      have harg : arg qv ≤ (π / 2) * ((b - a) * ε / a ^ 2) :=
        (arg_le_pi_div_two_mul_im_div_re hm.1 hm.2.1).trans
          (mul_le_mul_of_nonneg_left hm.2.2 (by positivity))
      have harg_le : (A / π) * arg qv ≤ A * K * ε := by
        have h2 := mul_le_mul_of_nonneg_left harg (show (0 : ℝ) ≤ A / π by positivity)
        have hcalc : (A / π) * ((π / 2) * ((b - a) * ε / a ^ 2)) =
            A * ((b - a) / (2 * a ^ 2)) * ε := by field_simp [Real.pi_pos.ne']
        rw [hcalc] at h2
        refine h2.trans ?_
        dsimp [K]
        have hba_nn : 0 ≤ b - a := (sub_pos.mpr hab).le
        have : (b - a) / (2 * a ^ 2) ≤ 2 * (b - a) / a ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos ha]
        calc A * ((b - a) / (2 * a ^ 2)) * ε = (A * ε) * ((b - a) / (2 * a ^ 2)) := by ring
          _ ≤ (A * ε) * (2 * (b - a) / a ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = A * (2 * (b - a) / a ^ 2) * ε := by ring
      have hF_le : ‖F (v * I)‖ ≤ M := hbound (v * I) (by simp) (by simpa using hv)
      exact mul_le_mul hF_le (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le hM
    have hPL := PhragmenLindelof.quadrant_I hFh_diff hBigO hre_bd him_bd
      (show 0 ≤ ζ₀.re by dsimp [ζ₀]; simp [hs₀.le])
      (show 0 ≤ ζ₀.im by dsimp [ζ₀]; simp [hu.le])
    rwa [norm_mul, h_norm] at hPL
  set q₀ : ℂ := (ζ₀ ^ 2 - (b : ℂ)) / (ζ₀ ^ 2 - (a : ℂ))
  have hζ₀_im : 0 < (ζ₀ ^ 2).im := by
    dsimp [ζ₀]; rw [sq]; simp [Complex.mul_im]; nlinarith
  have hq₀_slit : q₀ ∈ slitPlane := Or.inr (im_mobius_pos hab hζ₀_im).ne'
  have hwa0_ne : ζ₀ ^ 2 - (a : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
    linarith
  let qf : ℝ → ℂ := fun ε ↦ ((ζ₀ ^ 2 + (ε : ℂ) * I) - (b : ℂ)) /
    ((ζ₀ ^ 2 + (ε : ℂ) * I) - (a : ℂ))
  have hqf_tend : Tendsto qf (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    have hcont_at : ContinuousAt qf 0 := by
      have hnum : ContinuousAt (fun ε : ℝ ↦ (ζ₀ ^ 2 + (ε : ℂ) * I) - (b : ℂ)) 0 :=
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousAt
      have hden : ContinuousAt (fun ε : ℝ ↦ (ζ₀ ^ 2 + (ε : ℂ) * I) - (a : ℂ)) 0 :=
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const).continuousAt
      exact hnum.div hden (by simpa using hwa0_ne)
    simpa [qf, q₀] using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hlhs_tend : Tendsto (fun ε : ℝ ↦ ‖F ζ₀‖ * Real.exp ((A / π) * arg (qf ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖F ζ₀‖ * Real.exp ((A / π) * arg q₀))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((continuousAt_arg hq₀_slit).tendsto.comp hqf_tend)))
  have hrhs_tend : Tendsto (fun ε : ℝ ↦ M * Real.exp (A * K * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ M * Real.exp (A * K * ε)) 0 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hle_lim : ‖F ζ₀‖ * Real.exp ((A / π) * arg q₀) ≤ M :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
      (by filter_upwards [Ioo_mem_nhdsGT ha] with ε hε; exact hstep ε hε.1 hε.2.le)
  have harg_lb : s₀ / (15 * (s₀ + u)) ≤ arg q₀ := arg_mobius_lower_bound hs₀ hu
  have hexp_pos : 0 < Real.exp ((A / π) * arg q₀) := Real.exp_pos _
  calc ‖F ζ₀‖
    _ ≤ M * Real.exp (-((A / π) * arg q₀)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]; exact hle_lim
    _ ≤ M * Real.exp (-(A / π) * (s₀ / (15 * (s₀ + u)))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      rw [show -(A / π) * (s₀ / (15 * (s₀ + u))) = -((A / π) * (s₀ / (15 * (s₀ + u)))) by ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_left harg_lb (by positivity))

private lemma diffContOnCl_conj_comp {F : ℂ → ℂ} {s : ℝ}
    (hF : DifferentiableOn ℂ F {ζ : ℂ | -s < ζ.re}) (hs : 0 < s) :
    DiffContOnCl ℂ (fun ζ ↦ starRingEnd ℂ (F (starRingEnd ℂ ζ))) (Ioi 0 ×ℂ Ioi 0) := by
  have hdiff_at : ∀ ζ : ℂ, 0 ≤ ζ.re →
      DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) ζ := fun ζ hζ ↦ by
    have hmem : starRingEnd ℂ ζ ∈ {z : ℂ | -s < z.re} := by simp; linarith
    have hopen : IsOpen {z : ℂ | -s < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hderiv := (hF.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
    set d := deriv F (starRingEnd ℂ ζ)
    have hhas : HasDerivAt (fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) (starRingEnd ℂ d) ζ := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv ⊢
      have hconj : Continuous (starRingEnd ℂ) := Complex.continuous_conj
      have ht_conj : Tendsto (fun t : ℂ ↦ starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : ContinuousAt (starRingEnd ℂ) (0 : ℂ) := hconj.continuousAt
          simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht
      have h1 := (hconj.tendsto d).comp (hderiv.comp ht_conj)
      refine h1.congr fun t ↦ ?_
      simp [Function.comp_apply, map_sub, map_add, map_inv₀, smul_eq_mul]
    exact hhas.differentiableAt
  refine ⟨fun ζ hζ ↦ (hdiff_at ζ (mem_reProdIm.mp hζ).1.le).differentiableWithinAt, ?_⟩
  rw [closure_quadrant_I]
  exact fun ζ hζ ↦ (hdiff_at ζ hζ.1).continuousAt.continuousWithinAt

/-- **Zero-log-loss Phragmén–Lindelöf quadrant barrier estimate**: if `F : ℂ → ℂ` is holomorphic
on `{ζ | -s < ζ.re}` (`s > 0`), uniformly bounded by `M ≥ 0` on `{ζ | 0 ≤ ζ.re}`, and obeys
`‖F x‖ ≤ M exp(-A)` (`A ≥ 0`) on the real segment `0 ≤ x ≤ 2 (s₀ + |u|)`, then for all `s₀ > 0`
and `u : ℝ`,
`‖F (s₀ + u * I)‖ ≤ M * exp(-(A / π) * (s₀ / (15 * (s₀ + |u|))))`. -/
theorem norm_le_of_re_nonneg_of_segment_decay {F : ℂ → ℂ} {s M A s₀ u : ℝ}
    (hs : 0 < s) (hF : DifferentiableOn ℂ F {ζ : ℂ | -s < ζ.re})
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hs₀ : 0 < s₀)
    (hbound : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖F ζ‖ ≤ M)
    (hseg : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (s₀ + |u|) → ‖F x‖ ≤ M * Real.exp (-A)) :
    ‖F ((s₀ : ℂ) + (u : ℂ) * I)‖ ≤ M * Real.exp (-(A / π) * (s₀ / (15 * (s₀ + |u|)))) := by
  have hopen : IsOpen {z : ℂ | -s < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DiffContOnCl ℂ F (Ioi 0 ×ℂ Ioi 0) := by
    refine ⟨hF.mono fun ζ hζ ↦ ?_, ?_⟩
    · have hpos : 0 < ζ.re := (mem_reProdIm.mp hζ).1
      change -s < ζ.re; linarith
    · rw [closure_quadrant_I]
      exact fun ζ hζ ↦ (hF.differentiableAt
        (hopen.mem_nhds (by change -s < ζ.re; linarith [hζ.1]))).continuousAt.continuousWithinAt
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · set G : ℂ → ℂ := fun ζ ↦ starRingEnd ℂ (F (starRingEnd ℂ ζ))
    have hu' : 0 < -u := neg_pos.mpr hu
    have habs : |u| = -u := abs_of_neg hu
    have hG_diff : DiffContOnCl ℂ G (Ioi 0 ×ℂ Ioi 0) := diffContOnCl_conj_comp hF hs
    have hG_bd : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → ‖G ζ‖ ≤ M := fun ζ hre _ ↦ by
      dsimp [G]; rw [Complex.norm_conj]; exact hbound (starRingEnd ℂ ζ) (by simpa using hre)
    have hG_seg : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (s₀ + (-u)) → ‖G x‖ ≤ M * Real.exp (-A) :=
      fun x hx1 hx2 ↦ by
        dsimp [G]; rw [Complex.norm_conj, Complex.conj_ofReal]
        exact hseg x hx1 (by rwa [habs])
    have hres := norm_le_of_re_nonneg_pos_im hG_diff hM hA hs₀ hu' hG_bd hG_seg
    rw [habs]
    have heq : ‖F ((s₀ : ℂ) + (u : ℂ) * I)‖ = ‖G ((s₀ : ℂ) + ((-u : ℝ) : ℂ) * I)‖ := by
      dsimp [G]; rw [Complex.norm_conj]
      congr 1; apply Complex.ext <;> simp
    rwa [heq]
  · simp only [abs_zero, add_zero, ofReal_zero, zero_mul, add_zero]
    have hs1 : ‖F s₀‖ ≤ M * Real.exp (-A) := hseg s₀ hs₀.le (by simp; linarith)
    refine hs1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    have hfrac : s₀ / (15 * s₀) = 1 / 15 := by field_simp [hs₀.ne']
    rw [hfrac]
    have hpi : 1 < 15 * π := by linarith [Real.pi_gt_three]
    have hle : A / π * (1 / 15) ≤ A := by
      rw [show A / π * (1 / 15) = A / (15 * π) by ring]
      exact div_le_self hA (by linarith)
    linarith
  · rw [abs_of_pos hu] at hseg ⊢
    exact norm_le_of_re_nonneg_pos_im hdiff hM hA hs₀ hu (fun ζ hre _ ↦ hbound ζ hre) hseg

end Complex
