module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Barnes
public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.BarnesOne
public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SectorBounds
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Sectorial Stirling Coefficients and Remainder Derivatives for `G(z; τ)`

This module defines the real and complex Stirling asymptotic coefficients and approximating
functions for `Complex.barnesDoubleGamma τ z` (`τ > 0`), proves the sectorial `O(‖z‖⁻⁴)` bound
on the third derivative of the Stirling remainder, establishes convergence to `0` of the remainder
and its first two derivatives along `(0, ∞)`, and evaluates `C₀(1) = ζ'(-1) - log(2π) / 2`, all
under standard Lean axioms.

## Main declarations

* `Real.barnesDoubleGammaStirlingA2`, `Real.barnesDoubleGammaStirlingA1`,
  `Real.barnesDoubleGammaStirlingA0`, `Real.barnesDoubleGammaStirlingB2`,
  `Real.barnesDoubleGammaStirlingB1`, `Real.barnesDoubleGammaStirlingC0`: explicit Stirling
  coefficients and `τ = 1` specialization `C₀(1) = ζ'(-1) - log(2π) / 2`.
* `Complex.barnesDoubleGammaStirlingPoly`, `Complex.barnesDoubleGammaStirlingMain`: complex
  Stirling approximating functions `S₀(z; τ)` and `S(z; τ) = S₀(z; τ) + C₀(τ)`, holomorphic on
  `Complex.slitPlane`.
* `Complex.exists_norm_iteratedDeriv_three_logBarnesDoubleGamma_sub_le`: uniform sectorial
  `O(‖z‖⁻⁴)` bound for the third derivative of `log G(z; τ) - S(z; τ)`.
* `Complex.tendsto_logBarnesDoubleGamma_sub_stirlingMain_ofReal`,
  `Complex.tendsto_deriv_logBarnesDoubleGamma_sub_stirlingMain_ofReal`,
  `Complex.tendsto_iteratedDeriv_two_logBarnesDoubleGamma_sub_stirlingMain_ofReal`: vanishing at
  `+∞` along the positive real axis of the remainder and its first two derivatives.
-/

public section

open Complex Real Filter Set Topology MeasureTheory Asymptotics Bornology
open scoped Topology

/-! ### Real Stirling coefficients -/

namespace Real

/-- Leading logarithmic-quadratic Stirling coefficient `A₂(τ) = (2 * τ)⁻¹`. -/
noncomputable def barnesDoubleGammaStirlingA2 (τ : ℝ) : ℝ := (2 * τ)⁻¹

/-- Definitional unfolding of `Real.barnesDoubleGammaStirlingA2`. -/
theorem barnesDoubleGammaStirlingA2_def (τ : ℝ) :
    barnesDoubleGammaStirlingA2 τ = (2 * τ)⁻¹ := by rfl

/-- Normalization `Real.barnesDoubleGammaStirlingA2 1 = 1 / 2`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingA2_one : barnesDoubleGammaStirlingA2 1 = 1 / 2 := by
  simp [barnesDoubleGammaStirlingA2_def]

/-- Logarithmic-linear Stirling coefficient `A₁(τ) = -(1 + τ⁻¹) / 2`. -/
noncomputable def barnesDoubleGammaStirlingA1 (τ : ℝ) : ℝ := -(1 + τ⁻¹) / 2

/-- Definitional unfolding of `Real.barnesDoubleGammaStirlingA1`. -/
theorem barnesDoubleGammaStirlingA1_def (τ : ℝ) :
    barnesDoubleGammaStirlingA1 τ = -(1 + τ⁻¹) / 2 := by rfl

/-- Normalization `Real.barnesDoubleGammaStirlingA1 1 = -1`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingA1_one : barnesDoubleGammaStirlingA1 1 = -1 := by
  simp [barnesDoubleGammaStirlingA1_def]

/-- Logarithmic-constant Stirling coefficient `A₀(τ) = τ / 12 + 1 / 4 + (12 * τ)⁻¹`. -/
noncomputable def barnesDoubleGammaStirlingA0 (τ : ℝ) : ℝ := τ / 12 + 1 / 4 + (12 * τ)⁻¹

/-- Definitional unfolding of `Real.barnesDoubleGammaStirlingA0`. -/
theorem barnesDoubleGammaStirlingA0_def (τ : ℝ) :
    barnesDoubleGammaStirlingA0 τ = τ / 12 + 1 / 4 + (12 * τ)⁻¹ := by rfl

/-- Normalization `Real.barnesDoubleGammaStirlingA0 1 = 5 / 12`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingA0_one : barnesDoubleGammaStirlingA0 1 = 5 / 12 := by
  simp [barnesDoubleGammaStirlingA0_def]; norm_num

/-- Quadratic Stirling coefficient `B₂(τ) = -(3 / 2 + log τ) / (2 * τ)`. -/
noncomputable def barnesDoubleGammaStirlingB2 (τ : ℝ) : ℝ := -(3 / 2 + Real.log τ) / (2 * τ)

/-- Definitional unfolding of `Real.barnesDoubleGammaStirlingB2`. -/
theorem barnesDoubleGammaStirlingB2_def (τ : ℝ) :
    barnesDoubleGammaStirlingB2 τ = -(3 / 2 + Real.log τ) / (2 * τ) := by rfl

/-- Normalization `Real.barnesDoubleGammaStirlingB2 1 = -3 / 4`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingB2_one : barnesDoubleGammaStirlingB2 1 = -3 / 4 := by
  simp [barnesDoubleGammaStirlingB2_def]; ring

/-- Linear Stirling coefficient `B₁(τ) = ((1 + τ⁻¹) * (1 + log τ) + log(2π)) / 2`. -/
noncomputable def barnesDoubleGammaStirlingB1 (τ : ℝ) : ℝ :=
  ((1 + τ⁻¹) * (1 + Real.log τ) + Real.log (2 * Real.pi)) / 2

/-- Definitional unfolding of `Real.barnesDoubleGammaStirlingB1`. -/
theorem barnesDoubleGammaStirlingB1_def (τ : ℝ) :
    barnesDoubleGammaStirlingB1 τ =
      ((1 + τ⁻¹) * (1 + Real.log τ) + Real.log (2 * Real.pi)) / 2 := by rfl

/-- Normalization `Real.barnesDoubleGammaStirlingB1 1 = 1 + log(2π) / 2`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingB1_one :
    barnesDoubleGammaStirlingB1 1 = 1 + Real.log (2 * Real.pi) / 2 := by
  simp [barnesDoubleGammaStirlingB1_def]; ring

/-- Constant Stirling term `C₀(τ)` for `τ > 0` (totalized to `0` for `τ ≤ 0`). -/
noncomputable def barnesDoubleGammaStirlingC0 (τ : ℝ) : ℝ :=
  if 0 < τ then
    -(barnesDoubleGammaStirlingB2 τ + barnesDoubleGammaStirlingB1 τ) +
      ∫ x in Ioi (1 : ℝ),
        (deriv (fun z : ℂ ↦ Complex.logBarnesDoubleGamma τ z -
          ((barnesDoubleGammaStirlingA2 τ : ℂ) * z ^ 2 +
            (barnesDoubleGammaStirlingA1 τ : ℂ) * z +
            (barnesDoubleGammaStirlingA0 τ : ℂ)) * Complex.log z -
          (barnesDoubleGammaStirlingB2 τ : ℂ) * z ^ 2 -
          (barnesDoubleGammaStirlingB1 τ : ℂ) * z) (x : ℂ)).re
  else 0

/-- Definitional unfolding of `Real.barnesDoubleGammaStirlingC0`. -/
theorem barnesDoubleGammaStirlingC0_def (τ : ℝ) :
    barnesDoubleGammaStirlingC0 τ =
      if 0 < τ then
        -(barnesDoubleGammaStirlingB2 τ + barnesDoubleGammaStirlingB1 τ) +
          ∫ x in Ioi (1 : ℝ),
            (deriv (fun z : ℂ ↦ Complex.logBarnesDoubleGamma τ z -
              ((barnesDoubleGammaStirlingA2 τ : ℂ) * z ^ 2 +
                (barnesDoubleGammaStirlingA1 τ : ℂ) * z +
                (barnesDoubleGammaStirlingA0 τ : ℂ)) * Complex.log z -
              (barnesDoubleGammaStirlingB2 τ : ℂ) * z ^ 2 -
              (barnesDoubleGammaStirlingB1 τ : ℂ) * z) (x : ℂ)).re
      else 0 := by rfl

/-- Totalized value `Real.barnesDoubleGammaStirlingC0 τ = 0` for `τ ≤ 0`. -/
theorem barnesDoubleGammaStirlingC0_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    barnesDoubleGammaStirlingC0 τ = 0 := by
  rw [barnesDoubleGammaStirlingC0_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

end Real

/-! ### Complex Stirling approximating functions -/

namespace Complex

/-- Polynomial-logarithmic Stirling main part `S₀(z; τ)` of `logBarnesDoubleGamma τ z`. -/
noncomputable def barnesDoubleGammaStirlingPoly (τ : ℝ) (z : ℂ) : ℂ :=
  ((Real.barnesDoubleGammaStirlingA2 τ : ℂ) * z ^ 2 +
    (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * z +
    (Real.barnesDoubleGammaStirlingA0 τ : ℂ)) * Complex.log z +
    (Real.barnesDoubleGammaStirlingB2 τ : ℂ) * z ^ 2 +
    (Real.barnesDoubleGammaStirlingB1 τ : ℂ) * z

/-- Unapplied definitional unfolding of `Complex.barnesDoubleGammaStirlingPoly`. -/
theorem barnesDoubleGammaStirlingPoly_def (τ : ℝ) :
    barnesDoubleGammaStirlingPoly τ = fun z ↦
      ((Real.barnesDoubleGammaStirlingA2 τ : ℂ) * z ^ 2 +
        (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * z +
        (Real.barnesDoubleGammaStirlingA0 τ : ℂ)) * Complex.log z +
        (Real.barnesDoubleGammaStirlingB2 τ : ℂ) * z ^ 2 +
        (Real.barnesDoubleGammaStirlingB1 τ : ℂ) * z := by rfl

/-- Applied evaluation of `Complex.barnesDoubleGammaStirlingPoly`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingPoly_apply (τ : ℝ) (z : ℂ) :
    barnesDoubleGammaStirlingPoly τ z =
      ((Real.barnesDoubleGammaStirlingA2 τ : ℂ) * z ^ 2 +
        (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * z +
        (Real.barnesDoubleGammaStirlingA0 τ : ℂ)) * Complex.log z +
        (Real.barnesDoubleGammaStirlingB2 τ : ℂ) * z ^ 2 +
        (Real.barnesDoubleGammaStirlingB1 τ : ℂ) * z := by rfl

/-- Full Stirling main part `S(z; τ) = S₀(z; τ) + C₀(τ)` of `logBarnesDoubleGamma τ z`. -/
noncomputable def barnesDoubleGammaStirlingMain (τ : ℝ) (z : ℂ) : ℂ :=
  barnesDoubleGammaStirlingPoly τ z + (Real.barnesDoubleGammaStirlingC0 τ : ℂ)

/-- Unapplied definitional unfolding of `Complex.barnesDoubleGammaStirlingMain`. -/
theorem barnesDoubleGammaStirlingMain_def (τ : ℝ) :
    barnesDoubleGammaStirlingMain τ = fun z ↦
      barnesDoubleGammaStirlingPoly τ z + (Real.barnesDoubleGammaStirlingC0 τ : ℂ) := by rfl

/-- Applied evaluation of `Complex.barnesDoubleGammaStirlingMain`. -/
@[simp, grind =]
theorem barnesDoubleGammaStirlingMain_apply (τ : ℝ) (z : ℂ) :
    barnesDoubleGammaStirlingMain τ z =
      barnesDoubleGammaStirlingPoly τ z + (Real.barnesDoubleGammaStirlingC0 τ : ℂ) := by rfl

/-! ### Complex Taylor estimates and kernel bounds -/

private noncomputable def stirlingErr (τ : ℝ) (z : ℂ) : ℂ :=
  logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingPoly τ z

private noncomputable def stirlingErr0 (τ : ℝ) (z : ℂ) : ℂ :=
  logBarnesDoubleGamma τ z - barnesDoubleGammaStirlingMain τ z

private noncomputable def dg3Kernel (τ : ℝ) (w : ℂ) : ℂ :=
  w ^ 2 / ((1 - Complex.exp (-w)) * (1 - Complex.exp (-(τ : ℂ) * w)))

private noncomputable def dg3Poly (τ : ℝ) (w : ℂ) : ℂ :=
  2 * (Real.barnesDoubleGammaStirlingA2 τ : ℂ) -
    (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * w +
    (Real.barnesDoubleGammaStirlingA0 τ : ℂ) * w ^ 2

private noncomputable def dg3Rem (τ : ℝ) (w : ℂ) : ℂ := dg3Kernel τ w - dg3Poly τ w

private theorem bs_exp_norm_le_three {x : ℂ} (hx : ‖x‖ ≤ 1 / 6) : Real.exp ‖x‖ ≤ 3 :=
  (Real.exp_le_exp.mpr (hx.trans (by norm_num))).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private theorem bs_norm_one_sub_cexp_neg_ge {x : ℂ} (hx : ‖x‖ ≤ 1 / 6) :
    ‖x‖ / 2 ≤ ‖1 - Complex.exp (-x)‖ := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-x) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, norm_neg] at h1
  have herr : ‖Complex.exp (-x) - (1 - x)‖ ≤ ‖x‖ / 2 :=
    h1.trans ((mul_le_mul_of_nonneg_left (bs_exp_norm_le_three hx) (sq_nonneg _)).trans
      (by rw [sq, mul_assoc]; linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg x)]))
  have htri : ‖x‖ - ‖Complex.exp (-x) - (1 - x)‖ ≤ ‖1 - Complex.exp (-x)‖ :=
    (norm_sub_norm_le x (Complex.exp (-x) - (1 - x))).trans_eq (by congr 1; ring)
  linarith

private theorem bs_norm_one_sub_cexp_neg_ge_of_re_pos (w : ℂ) :
    1 - Real.exp (-w.re) ≤ ‖1 - Complex.exp (-w)‖ := by
  simpa [norm_one, Complex.norm_exp, neg_re] using norm_sub_norm_le (1 : ℂ) (Complex.exp (-w))

private theorem bs_den_ne_zero {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : 0 < w.re) :
    (1 - Complex.exp (-w)) * (1 - Complex.exp (-(τ : ℂ) * w)) ≠ 0 := by
  have hp {ζ : ℂ} (hζ : 0 < ζ.re) : 1 - Complex.exp (-ζ) ≠ 0 := norm_pos_iff.mp
    ((sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).trans_le
      (bs_norm_one_sub_cexp_neg_ge_of_re_pos ζ))
  rw [neg_mul]
  exact mul_ne_zero (hp hw)
    (hp (by rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; positivity))

private theorem bs_norm_dg3Kernel_le_of_re_ge {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) {w : ℂ}
    (hw : c ≤ w.re) :
    ‖dg3Kernel τ w‖ ≤ ‖w‖ ^ 2 / ((1 - Real.exp (-c)) * (1 - Real.exp (-τ * c))) := by
  have htw : τ * c ≤ ((τ : ℂ) * w).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact mul_le_mul_of_nonneg_left hw hτ.le
  have h1 := (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hw)) 1).trans
    (bs_norm_one_sub_cexp_neg_ge_of_re_pos w)
  have h2 : 1 - Real.exp (-τ * c) ≤ ‖1 - Complex.exp (-(τ : ℂ) * w)‖ := by
    simpa [neg_mul] using (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg htw)) 1).trans
      (bs_norm_one_sub_cexp_neg_ge_of_re_pos ((τ : ℂ) * w))
  have hp1 : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp2 : 0 < 1 - Real.exp (-τ * c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hτ hc]))
  rw [dg3Kernel, norm_div, norm_mul, norm_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp1 hp2)
    (mul_le_mul h1 h2 hp2.le (norm_nonneg _))

private theorem bs_norm_dg3Kernel_le_of_small {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ ≤ min (1 / 6) (1 / (6 * τ))) : ‖dg3Kernel τ w‖ ≤ 4 / τ := by
  have htw : ‖(τ : ℂ) * w‖ ≤ 1 / 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left (hw.trans (min_le_right _ _)) hτ.le).trans_eq
      (by field_simp [hτ.ne'])
  have h2 : τ * ‖w‖ / 2 ≤ ‖1 - Complex.exp (-(τ : ℂ) * w)‖ := by
    rw [neg_mul]; simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le] using
      bs_norm_one_sub_cexp_neg_ge htw
  have hprod : τ / 4 * ‖w‖ ^ 2 ≤ ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (-(τ : ℂ) * w))‖ := by
    rw [norm_mul, show τ / 4 * ‖w‖ ^ 2 = (‖w‖ / 2) * (τ * ‖w‖ / 2) by ring]
    exact mul_le_mul (bs_norm_one_sub_cexp_neg_ge (hw.trans (min_le_left _ _))) h2
      (by positivity) (by positivity)
  rw [dg3Kernel, norm_div, norm_pow]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hprod).trans_eq
    (by field_simp [hτ.ne', (norm_pos_iff.mpr hw0).ne'])

private theorem bs_norm_dg3Rem_le_of_small {τ : ℝ} (hτ : 0 < τ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ min (1 / 6) (1 / (6 * τ)) →
      ‖dg3Rem τ w‖ ≤ K₁ * ‖w‖ ^ 3 := by
  let g : ℂ → ℂ := fun ζ ↦ ζ / (1 - Complex.exp (-ζ))
  let p : ℂ → ℂ := fun ζ ↦ 1 + ζ / 2 + ζ ^ 2 / 12
  have hg_sub {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ‖ζ‖ ≤ 1 / 6) :
      ‖g ζ - p ζ‖ ≤ 14 * ‖ζ‖ ^ 3 ∧ ‖g ζ‖ ≤ 2 ∧ ‖p ζ‖ ≤ 2 := by
    have hden := bs_norm_one_sub_cexp_neg_ge hζ; have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hden0 : 1 - Complex.exp (-ζ) ≠ 0 := norm_pos_iff.mp ((half_pos hζn).trans_le hden)
    have hg2 : ‖g ζ‖ ≤ 2 := (norm_div _ _).trans_le
      ((div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hζn) hden).trans_eq
        (by field_simp [hζn.ne']))
    have hp2 : ‖p ζ‖ ≤ 2 := by
      dsimp only [p]; grw [norm_add_le, norm_add_le, norm_one, norm_div, norm_div, norm_pow]
      norm_num; nlinarith [norm_nonneg ζ]
    have hE : ‖Complex.exp (-ζ) - 1 - (-ζ) - (-ζ) ^ 2 / 2 - (-ζ) ^ 3 / 6‖ ≤ 3 * ‖ζ‖ ^ 4 := by
      have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-ζ) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        show Nat.factorial 3 = 6 by decide, norm_neg] at h
      exact (le_of_eq (congrArg norm (by push_cast; ring))).trans (h.trans
        ((mul_le_mul_of_nonneg_left (bs_exp_norm_le_three hζ) (by positivity)).trans_eq (by ring)))
    have hrem : ‖ζ - (1 - Complex.exp (-ζ)) * p ζ‖ ≤ 7 * ‖ζ‖ ^ 4 := by
      rw [show ζ - (1 - Complex.exp (-ζ)) * p ζ = (-ζ ^ 4 / 24 - ζ ^ 5 / 72) +
          (Complex.exp (-ζ) - 1 - (-ζ) - (-ζ) ^ 2 / 2 - (-ζ) ^ 3 / 6) * p ζ by
        dsimp only [p]; ring]
      have ha : ‖-ζ ^ 4 / 24 - ζ ^ 5 / 72‖ ≤ ‖ζ‖ ^ 4 := by
        grw [norm_sub_le, norm_div, norm_div, norm_neg, norm_pow, norm_pow]
        have h5 : ‖ζ‖ ^ 5 ≤ ‖ζ‖ ^ 4 := (show ‖ζ‖ ^ 5 = ‖ζ‖ ^ 4 * ‖ζ‖ by ring) ▸
          mul_le_of_le_one_right (by positivity) (hζ.trans (by norm_num))
        norm_num; linarith [pow_nonneg (norm_nonneg ζ) 4]
      have hb : ‖(Complex.exp (-ζ) - 1 - (-ζ) - (-ζ) ^ 2 / 2 - (-ζ) ^ 3 / 6) * p ζ‖ ≤
          6 * ‖ζ‖ ^ 4 :=
        (norm_mul _ _).trans_le ((mul_le_mul hE hp2 (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
      exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    refine ⟨?_, hg2, hp2⟩
    rw [show g ζ - p ζ = (ζ - (1 - Complex.exp (-ζ)) * p ζ) / (1 - Complex.exp (-ζ)) by
      dsimp only [g]; rw [div_sub' hden0], norm_div]
    exact (div_le_div₀ (by positivity) hrem (half_pos hζn) hden).trans_eq
      (by field_simp [hζn.ne']; ring)
  let K₁ : ℝ := 28 * (1 + τ ^ 3) / τ + (1 + τ) / 24 + τ / 144
  refine ⟨K₁, by positivity, fun w hw0 hw ↦ ?_⟩
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have htw_n : ‖(τ : ℂ) * w‖ = τ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have htw6 : ‖(τ : ℂ) * w‖ ≤ 1 / 6 := by
    rw [htw_n]; exact (mul_le_mul_of_nonneg_left (hw.trans (min_le_right _ _)) hτ.le).trans_eq
      (by field_simp [hτ.ne'])
  obtain ⟨hgp1, _, hp1⟩ := hg_sub hw0 (hw.trans (min_le_left _ _))
  obtain ⟨hgp2, hg2, _⟩ := hg_sub (mul_ne_zero hτC hw0) htw6
  have h1 : ‖(g w * g ((τ : ℂ) * w) - p w * p ((τ : ℂ) * w)) / (τ : ℂ)‖ ≤
      (28 * (1 + τ ^ 3) / τ) * ‖w‖ ^ 3 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le,
      show g w * g ((τ : ℂ) * w) - p w * p ((τ : ℂ) * w) =
        (g w - p w) * g ((τ : ℂ) * w) + p w * (g ((τ : ℂ) * w) - p ((τ : ℂ) * w)) by ring]
    rw [htw_n] at hgp2
    have h1a : ‖(g w - p w) * g ((τ : ℂ) * w)‖ ≤ 28 * ‖w‖ ^ 3 :=
      (norm_mul _ _).trans_le ((mul_le_mul hgp1 hg2 (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    have h1b : ‖p w * (g ((τ : ℂ) * w) - p ((τ : ℂ) * w))‖ ≤ 28 * τ ^ 3 * ‖w‖ ^ 3 :=
      (norm_mul _ _).trans_le ((mul_le_mul hp1 hgp2 (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1a h1b))
      hτ.le).trans_eq (by ring)
  have h2 : ‖p w * p ((τ : ℂ) * w) / (τ : ℂ) - dg3Poly τ w‖ ≤
      ((1 + τ) / 24 + τ / 144) * ‖w‖ ^ 3 := by
    rw [show p w * p ((τ : ℂ) * w) / (τ : ℂ) - dg3Poly τ w =
        w ^ 3 * (((1 + τ : ℝ) : ℂ) / 24 + (τ : ℂ) * w / 144) by
      dsimp only [p, dg3Poly]; rw [Real.barnesDoubleGammaStirlingA2_def,
        Real.barnesDoubleGammaStirlingA1_def, Real.barnesDoubleGammaStirlingA0_def]
      push_cast; field_simp [hτC]; ring, norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    grw [norm_add_le, norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + τ), Real.norm_of_nonneg hτ.le,
      (hw.trans (min_le_left _ _)).trans (by norm_num : (1 / 6 : ℝ) ≤ 1)]
    norm_num
  rw [dg3Rem, show dg3Kernel τ w - dg3Poly τ w =
      (g w * g ((τ : ℂ) * w) - p w * p ((τ : ℂ) * w)) / (τ : ℂ) +
        (p w * p ((τ : ℂ) * w) / (τ : ℂ) - dg3Poly τ w) by
    dsimp only [dg3Kernel, g]; rw [neg_mul]; field_simp [hτC]; ring]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [K₁]; ring))

private theorem bs_norm_dg3Rem_le_sector {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hηπ : η < Real.pi / 2) :
    ∃ K > 0, ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ Real.pi / 2 - η → ‖dg3Rem τ w‖ ≤ K * ‖w‖ ^ 3 := by
  obtain ⟨K₁, hK₁, hsmall⟩ := bs_norm_dg3Rem_le_of_small hτ
  let r₀ : ℝ := min (1 / 6) (1 / (6 * τ)); have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη (by linarith)
  let c : ℝ := r₀ * Real.sin η; have hc : 0 < c := mul_pos hr₀ hsin
  let C_K : ℝ := 1 / ((1 - Real.exp (-c)) * (1 - Real.exp (-τ * c)))
  have hCK0 : 0 ≤ C_K := div_nonneg zero_le_one (mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mul_pos hτ hc]))))
  let C_P : ℝ := 2 * |Real.barnesDoubleGammaStirlingA2 τ| / r₀ ^ 3 +
    |Real.barnesDoubleGammaStirlingA1 τ| / r₀ ^ 2 + |Real.barnesDoubleGammaStirlingA0 τ| / r₀
  refine ⟨max K₁ (C_K / r₀ + C_P), hK₁.trans_le (le_max_left _ _), fun w hw0 hwarg ↦ ?_⟩
  by_cases hw : ‖w‖ ≤ r₀
  · exact (hsmall w hw0 hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hw
    have hcos_ge : Real.sin η ≤ Real.cos w.arg := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs w.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hwarg
    have hre : c ≤ w.re := (Complex.norm_mul_cos_arg w).symm ▸
      mul_le_mul hw.le hcos_ge hsin.le (norm_nonneg _)
    have hr1 : 1 ≤ ‖w‖ / r₀ := (one_le_div hr₀).mpr hw.le
    have hk_le : ‖dg3Kernel τ w‖ ≤ (C_K / r₀) * ‖w‖ ^ 3 :=
      ((bs_norm_dg3Kernel_le_of_re_ge hτ hc hre).trans_eq (by dsimp only [C_K]; ring)).trans
        ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hr1) hCK0).trans_eq
          (by ring))
    have hp_le : ‖dg3Poly τ w‖ ≤ C_P * ‖w‖ ^ 3 := by
      dsimp only [dg3Poly, C_P]; grw [norm_add_le, norm_sub_le, norm_mul, norm_mul, norm_mul,
        norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1 (n := 3))
        (by positivity : 0 ≤ 2 * |Real.barnesDoubleGammaStirlingA2 τ|)
      have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1 (n := 2))
        (by positivity : 0 ≤ |Real.barnesDoubleGammaStirlingA1 τ| * ‖w‖)
      have h3 := mul_le_mul_of_nonneg_left hr1
        (by positivity : 0 ≤ |Real.barnesDoubleGammaStirlingA0 τ| * ‖w‖ ^ 2)
      linarith [show 2 * |Real.barnesDoubleGammaStirlingA2 τ| * (‖w‖ / r₀) ^ 3 +
          |Real.barnesDoubleGammaStirlingA1 τ| * ‖w‖ * (‖w‖ / r₀) ^ 2 +
          |Real.barnesDoubleGammaStirlingA0 τ| * ‖w‖ ^ 2 * (‖w‖ / r₀) = C_P * ‖w‖ ^ 3 by ring]
    exact (norm_sub_le _ _).trans (((add_le_add hk_le hp_le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-! ### Laplace representation, contour rotation, and third-derivative error bound -/

private theorem bs_iteratedDeriv_three_logBarnesDoubleGamma_of_re_pos {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv 3 (logBarnesDoubleGamma τ) z =
      ∫ t in Ioi (0 : ℝ), dg3Kernel τ (t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
  let b : ℝ := (Real.sqrt τ)⁻¹; have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  let a : ℂ := (b : ℂ); have ha_eq : (Real.sqrt τ : ℂ)⁻¹ = a := by simp [a, b, Complex.ofReal_inv]
  let H : Set ℂ := {w : ℂ | 0 < w.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have haw : ∀ w ∈ H, 0 < (a * w).re := fun w (hw : 0 < w.re) ↦ by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact mul_pos hb hw
  let Q₀ : ℂ := ((Real.barnesDoubleGammaConst τ : ℝ) : ℂ)
  let Q₁ : ℂ := ((Real.barnesDoubleGammaLin τ : ℝ) : ℂ)
  let Q₂ : ℂ := ((Real.barnesDoubleGammaQuad τ : ℝ) : ℂ)
  have hd1 : ∀ w ∈ H, deriv (logBarnesDoubleGamma τ) w =
      Q₁ + 2 * Q₂ * w - a * deriv (doubleGammaLog b) (a * w) := fun w hw ↦
    ((((((hasDerivAt_id' w).const_mul Q₁).const_add Q₀).add ((hasDerivAt_pow 2 w).const_mul Q₂)).sub
      ((hasDerivAt_doubleGammaLog hb (haw w hw)).differentiableAt.hasDerivAt.comp w
        ((hasDerivAt_id' w).const_mul a))).congr_deriv (by ring) |>.congr_of_eventuallyEq (by
        filter_upwards [hH.mem_nhds hw] with u hu
        dsimp only [Q₀, Q₁, Q₂, b, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
        rw [logBarnesDoubleGamma_eq_of_re_pos hτ hu, ha_eq])).deriv
  have hd2 : ∀ w ∈ H, iteratedDeriv 2 (logBarnesDoubleGamma τ) w =
      2 * Q₂ - a ^ 2 * iteratedDeriv 2 (doubleGammaLog b) (a * w) := fun w hw ↦ by
    have hdg : HasDerivAt (deriv (doubleGammaLog b))
        (iteratedDeriv 2 (doubleGammaLog b) (a * w)) (a * w) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hasDerivAt_doubleGammaLog_deriv1 hb (haw w hw)).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((((hasDerivAt_id' w).const_mul (2 * Q₂)).const_add Q₁).sub
        ((hdg.comp w ((hasDerivAt_id' w).const_mul a)).const_mul a)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq (by
        filter_upwards [hH.mem_nhds hw] with u hu using hd1 u hu)).deriv
  have hd3 : iteratedDeriv 3 (logBarnesDoubleGamma τ) z =
      -(a ^ 3 * iteratedDeriv 3 (doubleGammaLog b) (a * z)) := by
    have hdg : HasDerivAt (iteratedDeriv 2 (doubleGammaLog b))
        (iteratedDeriv 3 (doubleGammaLog b) (a * z)) (a * z) :=
      (hasDerivAt_doubleGammaLog_deriv2 hb (haw z hz)).congr_deriv
        (iteratedDeriv_three_doubleGammaLog hb (haw z hz)).symm
    rw [iteratedDeriv_succ]
    exact ((((hdg.comp z ((hasDerivAt_id' z).const_mul a)).const_mul (a ^ 2)).const_sub
        (2 * Q₂)).congr_deriv (by ring) |>.congr_of_eventuallyEq (by
        filter_upwards [hH.mem_nhds hz] with u hu using hd2 u hu)).deriv
  rw [hd3, iteratedDeriv_three_doubleGammaLog hb (haw z hz), mul_neg, neg_neg, ← integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ dg3Kernel τ (t : ℂ) * Complex.exp (-z * (t : ℂ))) 0 hb
  rw [mul_zero] at hsub
  rw [show ∫ t in Ioi (0 : ℝ), dg3Kernel τ (t : ℂ) * Complex.exp (-z * (t : ℂ)) = (b : ℂ) *
      ∫ u in Ioi (0 : ℝ), dg3Kernel τ ((b * u : ℝ) : ℂ) * Complex.exp (-z * ((b * u : ℝ) : ℂ))
    by rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hb.ne', Complex.ofReal_one, one_mul], ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have htb : τ * b = b⁻¹ := by
    dsimp only [b]; rw [inv_inv, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hτ).ne',
      Real.mul_self_sqrt hτ.le]
  have harg2 : -(τ : ℂ) * ((b : ℂ) * (u : ℂ)) = -(b : ℂ)⁻¹ * (u : ℂ) := by
    calc -(τ : ℂ) * ((b : ℂ) * (u : ℂ)) = -(((τ * b : ℝ) : ℂ) * (u : ℂ)) := by push_cast; ring
      _ = -(b : ℂ)⁻¹ * (u : ℂ) := by rw [htb, Complex.ofReal_inv]; ring
  dsimp only [dg3Kernel, a]; rw [Complex.ofReal_mul, neg_mul, harg2,
    show -(b : ℂ) * (u : ℂ) = -((b : ℂ) * (u : ℂ)) by ring,
    show -((b : ℂ) * z * (u : ℂ)) = -z * ((b : ℂ) * (u : ℂ)) by ring]; ring

private theorem bs_norm_exp_neg_mul_ray_le {z : ℂ} {φ a u : ℝ} (hu : 0 ≤ u)
    (hz : a ≤ (z * Complex.exp ((φ : ℂ) * I)).re) :
    ‖Complex.exp (-z * ((u : ℂ) * Complex.exp ((φ : ℂ) * I)))‖ ≤ Real.exp (-(a * u)) := by
  rw [Complex.norm_exp, show -z * ((u : ℂ) * Complex.exp ((φ : ℂ) * I)) =
      -((z * Complex.exp ((φ : ℂ) * I)) * (u : ℂ)) by ring, neg_re, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (by nlinarith)

private theorem bs_norm_dg3Kernel_ray_le {τ φ : ℝ} (hτ : 0 < τ) (hφ : |φ| < Real.pi / 2) :
    ∃ C > 0, ∀ u : ℝ, 0 < u →
      ‖dg3Kernel τ ((u : ℂ) * Complex.exp ((φ : ℂ) * I))‖ ≤ 4 / τ + C * u ^ 2 := by
  let r₀ : ℝ := min (1 / 6) (1 / (6 * τ)); have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  let c : ℝ := r₀ * Real.cos φ; have hc : 0 < c := mul_pos hr₀ hcos_pos
  let C : ℝ := 1 / ((1 - Real.exp (-c)) * (1 - Real.exp (-τ * c)))
  have hC : 0 < C := div_pos one_pos (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hτ hc]))))
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  let eφ : ℂ := Complex.exp ((φ : ℂ) * I)
  have hnorm_eq : ‖(u : ℂ) * eφ‖ = u := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hur : u ≤ r₀
  · exact (bs_norm_dg3Kernel_le_of_small hτ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
      (Complex.exp_ne_zero _)) (by rwa [hnorm_eq])).trans
      (le_add_of_nonneg_right (mul_nonneg hC.le (sq_nonneg u)))
  · push Not at hur
    have hre : c ≤ ((u : ℂ) * eφ).re := by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_le_mul_of_nonneg_right hur.le hcos_pos.le
    exact ((bs_norm_dg3Kernel_le_of_re_ge hτ hc hre).trans_eq (by
      rw [hnorm_eq]; dsimp only [C]; ring)).trans (le_add_of_nonneg_left (by positivity))

private theorem bs_integrableOn_dg3Kernel_ray_exp {τ φ a : ℝ} (hτ : 0 < τ)
    (hφ : |φ| < Real.pi / 2) (ha : 0 < a) (n : ℕ) {z : ℂ}
    (hz : a ≤ (z * Complex.exp ((φ : ℂ) * I)).re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ n *
      dg3Kernel τ ((u : ℂ) * Complex.exp ((φ : ℂ) * I)) *
      Complex.exp (-z * ((u : ℂ) * Complex.exp ((φ : ℂ) * I)))) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := bs_norm_dg3Kernel_ray_le hτ hφ
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  have hden_ne : ∀ u ∈ Ioi (0 : ℝ),
      (1 - Complex.exp (-((u : ℂ) * Complex.exp ((φ : ℂ) * I)))) *
        (1 - Complex.exp (-(τ : ℂ) * ((u : ℂ) * Complex.exp ((φ : ℂ) * I)))) ≠ 0 :=
    fun u (hu : 0 < u) ↦ bs_den_ne_zero hτ (by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hu hcos_pos)
  have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ n *
      dg3Kernel τ ((u : ℂ) * Complex.exp ((φ : ℂ) * I)) *
      Complex.exp (-z * ((u : ℂ) * Complex.exp ((φ : ℂ) * I)))) (Ioi 0) := by
    refine (((continuous_ofReal.continuousOn.pow n).mul ?_).mul
      (continuousOn_const.mul (continuous_ofReal.continuousOn.mul continuousOn_const)).cexp)
    dsimp only [dg3Kernel]
    exact ((continuous_ofReal.continuousOn.mul continuousOn_const).pow 2).div
      ((continuousOn_const.sub (continuous_ofReal.continuousOn.mul continuousOn_const).neg.cexp).mul
        (continuousOn_const.sub
          (continuousOn_const.mul (continuous_ofReal.continuousOn.mul continuousOn_const)).cexp))
      hden_ne
  refine (((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n ha).const_mul (4 / τ)).add
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 2) ha).const_mul C)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun u (hu : 0 < u) ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
  calc u ^ n * ‖dg3Kernel τ ((u : ℂ) * Complex.exp ((φ : ℂ) * I))‖ *
        ‖Complex.exp (-z * ((u : ℂ) * Complex.exp ((φ : ℂ) * I)))‖
      ≤ u ^ n * (4 / τ + C * u ^ 2) * Real.exp (-(a * u)) := by
        gcongr; exacts [hC u hu, bs_norm_exp_neg_mul_ray_le hu.le hz]
    _ = _ := by dsimp only [Pi.add_apply]; rw [pow_add]; ring

private theorem bs_trapezoid_contour_limit {τ φ : ℝ} (hτ : 0 < τ) (hφ : |φ| < Real.pi / 2)
    {w : ℂ} (hw0 : 0 < w.re) (hwφ : 0 < (w * Complex.exp ((φ : ℂ) * I)).re) :
    (∫ u in Ioi (0 : ℝ), dg3Kernel τ (u : ℂ) * Complex.exp (-w * (u : ℂ))) =
      Complex.exp ((φ : ℂ) * I) * ∫ u in Ioi (0 : ℝ),
        dg3Kernel τ ((u : ℂ) * Complex.exp ((φ : ℂ) * I)) *
        Complex.exp (-w * ((u : ℂ) * Complex.exp ((φ : ℂ) * I))) := by
  let eφ : ℂ := Complex.exp ((φ : ℂ) * I)
  let F : ℂ → ℂ := fun ζ ↦ dg3Kernel τ ζ * Complex.exp (-w * ζ)
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  have heφ_re : eφ.re = Real.cos φ := Complex.exp_ofReal_mul_I_re φ
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | 0 < ζ.re} := fun ζ (hζ : 0 < ζ.re) ↦
    (((differentiableAt_id.pow 2).div ((differentiableAt_const 1 |>.sub
      differentiableAt_id.neg.cexp).mul (differentiableAt_const 1 |>.sub
        ((differentiableAt_id.const_mul (-(τ : ℂ))).cexp))) (bs_den_ne_zero hτ hζ)).mul
      ((differentiableAt_id.const_mul (-w)).cexp)).differentiableWithinAt
  let r₀ : ℝ := min (1 / 6) (1 / (6 * τ)); have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let c_w : ℝ := min w.re (w * eφ).re; have hcw : 0 < c_w := lt_min hw0 hwφ
  have hc_min : 0 < min (1 : ℝ) (Real.cos φ) := lt_min zero_lt_one hcos_pos
  let C_K : ℝ := 1 / ((1 - Real.exp (-(min (1 : ℝ) (Real.cos φ)))) *
    (1 - Real.exp (-τ * min (1 : ℝ) (Real.cos φ))))
  have hseg_n {t r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {a b : ℂ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) :
      ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ≤ r :=
    (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1.le, ha, hb]; ring)
  have hseg_r {t c : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {a b : ℂ} (ha : c ≤ a.re) (hb : c ≤ b.re) :
      c ≤ (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b).re := by
    rw [add_re, mul_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      ofReal_re, ofReal_im, zero_mul, sub_zero]; nlinarith [ht.1, ht.2]
  let rn : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 2); let Rn : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hRn_top : Tendsto Rn atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hrn_zero : Tendsto rn atTop (𝓝 0) := by
    simpa [rn, div_eq_mul_inv] using
      (tendsto_const_nhds (x := r₀)).mul (tendsto_inv_atTop_zero.comp hRn_top)
  have hrn_pos (n : ℕ) : 0 < rn n := div_pos hr₀ (by positivity)
  have hrn_le (n : ℕ) : rn n ≤ r₀ := div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrn_lt_Rn (n : ℕ) : rn n < Rn n :=
    (hrn_le n).trans_lt ((min_le_left _ _).trans_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have htrap (n : ℕ) : (∫ u in (rn n)..(Rn n), F (u : ℂ)) -
      eφ * (∫ u in (rn n)..(Rn n), F ((u : ℂ) * eφ)) =
      -((Rn n : ℂ) * eφ - (Rn n : ℂ)) * (∫ t in (0 : ℝ)..1,
        F (((1 - t : ℝ) : ℂ) * (Rn n : ℂ) + (t : ℂ) * ((Rn n : ℂ) * eφ))) -
      ((rn n : ℂ) - (rn n : ℂ) * eφ) * (∫ t in (0 : ℝ)..1,
        F (((1 - t : ℝ) : ℂ) * ((rn n : ℂ) * eφ) + (t : ℂ) * (rn n : ℂ))) := by
    let r := rn n; let R := Rn n; have hr := hrn_pos n; have hrR := hrn_lt_Rn n
    let poly : Polygon ℂ 4 := ⟨![(r : ℂ), (R : ℂ), (R : ℂ) * eφ, (r : ℂ) * eφ]⟩
    have hre_poly : ∀ i : Fin 4, 0 < (poly i).re := fun i ↦ by
      fin_cases i
      exacts [hr, hr.trans hrR,
        by simpa [poly, mul_re, heφ_re] using mul_pos (hr.trans hrR) hcos_pos,
        by simpa [poly, mul_re, heφ_re] using mul_pos hr hcos_pos]
    have hbd_sub : poly.boundary ℝ ⊆ {ζ : ℂ | 0 < ζ.re} := fun ζ hζ ↦ by
      obtain ⟨i, t, ht, rfl⟩ := Polygon.mem_boundary_iff.mp hζ
      rw [Polygon.edgePath, AffineMap.lineMap_apply_module']
      change 0 < (t • (poly (finRotate 4 i) - poly i) + poly i).re
      rw [show (t • (poly (finRotate 4 i) - poly i) + poly i).re =
          (1 - t) * (poly i).re + t * (poly (finRotate 4 i)).re by
        simp [Complex.add_re, Complex.real_smul]; ring]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hre_poly i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hre_poly i).le)
          (mul_pos ht0 (hre_poly (finRotate 4 i)))
    have hIn : TauCeti.Contour.Cycle.IsIn poly.contourCycle {ζ : ℂ | 0 < ζ.re} := by
      rw [TauCeti.Contour.Cycle.isIn_iff, Polygon.trace_contourCycle]; exact hbd_sub
    have hzero := TauCeti.Contour.Cycle.homologyCauchyTheorem
      (isOpen_lt continuous_const Complex.continuous_re) hIn hF_diff
      (TauCeti.Contour.Cycle.isNullHomologous_of_starConvex
        ((convex_halfSpace_re_gt 0).starConvex (by simp : (1 : ℂ) ∈ {ζ : ℂ | 0 < ζ.re})) hIn)
    rw [Polygon.integral_contourCycle poly (hF_diff.continuousOn.mono hbd_sub),
      Fin.sum_univ_four] at hzero
    have hc_ne : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
    have hedge (a b : ℂ) : (b - a) • ∫ t in (0 : ℝ)..1, F (AffineMap.lineMap a b t) =
        (b - a) * ∫ t in (0 : ℝ)..1, F (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) := by
      rw [smul_eq_mul]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [AffineMap.lineMap_apply_module']; congr 1; simp [Complex.real_smul]; ring
    have he0 : (poly (finRotate 4 0) - poly 0) •
        ∫ t in (0 : ℝ)..1, F (poly.edgePath ℝ 0 t) = ∫ u in r..R, F (u : ℂ) := by
      have h := intervalIntegral.integral_comp_add_mul (fun u : ℝ ↦ F (u : ℂ)) (a := 0) (b := 1)
        hc_ne r
      simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
      rw [Polygon.edgePath, hedge, show poly (finRotate 4 0) = (R : ℂ) from rfl,
        show poly 0 = (r : ℂ) from rfl, ← Complex.ofReal_sub,
        show (∫ t in (0 : ℝ)..1, F (((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * (R : ℂ))) =
          (R - r)⁻¹ • ∫ u in r..R, F (u : ℂ) from
          Eq.trans (intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring) h,
        Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc_ne)]
    have he2 : (poly (finRotate 4 2) - poly 2) •
        ∫ t in (0 : ℝ)..1, F (poly.edgePath ℝ 2 t) = -eφ * ∫ u in r..R, F ((u : ℂ) * eφ) := by
      have h := intervalIntegral.integral_comp_sub_mul (fun u : ℝ ↦ F ((u : ℂ) * eφ))
        (a := 0) (b := 1) hc_ne R
      simp only [mul_zero, sub_zero, mul_one, sub_sub_cancel] at h
      rw [Polygon.edgePath, hedge, show poly (finRotate 4 2) = (r : ℂ) * eφ from rfl,
        show poly 2 = (R : ℂ) * eφ from rfl,
        show (r : ℂ) * eφ - (R : ℂ) * eφ = (-eφ) * ((R - r : ℝ) : ℂ) by push_cast; ring,
        show (∫ t in (0 : ℝ)..1, F (((1 - t : ℝ) : ℂ) * ((R : ℂ) * eφ) +
            (t : ℂ) * ((r : ℂ) * eφ))) = (R - r)⁻¹ • ∫ u in r..R, F ((u : ℂ) * eφ) from
          Eq.trans (intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring) h,
        Complex.real_smul, Complex.ofReal_inv, mul_assoc,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc_ne)]
    rw [he0, he2] at hzero
    simp only [Polygon.edgePath, hedge, show poly (finRotate 4 1) = (R : ℂ) * eφ from rfl,
      show poly 1 = (R : ℂ) from rfl, show poly (finRotate 4 3) = (r : ℂ) from rfl,
      show poly 3 = (r : ℂ) * eφ from rfl] at hzero
    linear_combination hzero
  have hseg_bd {a b : ℂ} {r : ℝ} (B : ℝ) (ha : ‖a‖ = r) (hb : ‖b‖ = r)
      (hB : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b)‖ ≤ B) :
      ‖(b - a) * ∫ t in (0 : ℝ)..1, F (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b)‖ ≤ 2 * r * B := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      fun t ht ↦ hB t (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    rw [sub_zero, abs_one, mul_one] at hint; rw [norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans_eq (by rw [ha, hb]; ring)) hint (norm_nonneg _)
      (mul_nonneg zero_le_two ((norm_nonneg a).trans_eq ha))
  have hI1_bd (n : ℕ) : ‖((Rn n : ℂ) * eφ - (Rn n : ℂ)) * (∫ t in (0 : ℝ)..1,
      F (((1 - t : ℝ) : ℂ) * (Rn n : ℂ) + (t : ℂ) * ((Rn n : ℂ) * eφ)))‖ ≤
      2 * C_K * Rn n ^ 3 * Real.exp (-c_w * Rn n) := by
    let R := Rn n; have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hRen : ‖(R : ℂ) * eφ‖ = R := by rw [norm_mul, hRn, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hseg_bd (C_K * R ^ 2 * Real.exp (-c_w * R)) hRn hRen fun t ht ↦ ?_).trans_eq (by ring)
    let ζ := ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * ((R : ℂ) * eφ)
    have hζ_re : min (1 : ℝ) (Real.cos φ) ≤ ζ.re := hseg_r ht ((min_le_left _ _).trans hR)
      (by rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, heφ_re]
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans'
            (le_mul_of_one_le_left hc_min.le hR))
    have hwζ_re : c_w * R ≤ (w * ζ).re := by
      rw [show w * ζ = ((1 - t : ℝ) : ℂ) * ((R : ℂ) * w) + (t : ℂ) * ((R : ℂ) * (w * eφ)) by
        dsimp only [ζ]; ring]
      refine hseg_r ht ?_ ?_ <;> rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans_eq (mul_comm _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq (mul_comm _ _)
    have hCK0 : 0 ≤ C_K := div_nonneg zero_le_one (mul_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mul_pos hτ hc_min]))))
    have h1 : ‖dg3Kernel τ ζ‖ ≤ C_K * R ^ 2 :=
      ((bs_norm_dg3Kernel_le_of_re_ge hτ hc_min hζ_re).trans_eq (by dsimp [C_K]; ring)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hseg_n ht hRn hRen) 2) hCK0)
    have h2 : ‖Complex.exp (-w * ζ)‖ ≤ Real.exp (-c_w * R) := by
      rw [Complex.norm_exp, show -w * ζ = -(w * ζ) by ring, neg_re]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (norm_mul _ _).trans_le (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hI3_bd (n : ℕ) : ‖((rn n : ℂ) - (rn n : ℂ) * eφ) * (∫ t in (0 : ℝ)..1,
      F (((1 - t : ℝ) : ℂ) * ((rn n : ℂ) * eφ) + (t : ℂ) * (rn n : ℂ)))‖ ≤
      (8 / τ) * rn n * Real.exp (‖w‖ * rn n) := by
    let r := rn n; have hr := hrn_pos n
    have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hren : ‖(r : ℂ) * eφ‖ = r := by
      rw [norm_mul, hrn, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hseg_bd ((4 / τ) * Real.exp (‖w‖ * r)) hren hrn fun t ht ↦ ?_).trans_eq (by ring)
    let ζ := ((1 - t : ℝ) : ℂ) * ((r : ℂ) * eφ) + (t : ℂ) * (r : ℂ)
    have hζ_norm := hseg_n ht hren hrn
    have hζ_re : 0 < ζ.re := by
      rw [show ζ.re = r * ((1 - t) * Real.cos φ + t) by
        simp only [ζ, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, heφ_re]; ring]
      exact mul_pos hr
        (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hcos_pos.le) ht.1)
    have hexp : ‖Complex.exp (-w * ζ)‖ ≤ Real.exp (‖w‖ * r) := by
      rw [Complex.norm_exp, show -w * ζ = -(w * ζ) by ring, neg_re]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans ((Complex.abs_re_le_norm (w * ζ)).trans
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hζ_norm (norm_nonneg _))))
    exact (norm_mul _ _).trans_le (mul_le_mul (bs_norm_dg3Kernel_le_of_small hτ
      (fun h ↦ by change ζ = 0 at h; rw [h, Complex.zero_re] at hζ_re; exact lt_irrefl 0 hζ_re)
      (hζ_norm.trans (hrn_le n))) hexp (norm_nonneg _) (by positivity))
  have ht_lim {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
      Tendsto (fun n : ℕ ↦ ∫ u in (rn n)..(Rn n), g u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), g u)) := by
    have h1 := ((MeasureTheory.aecover_Ioi_of_Ioi (μ := volume)
      hrn_zero).integral_tendsto_of_countably_generated hg).congr fun n ↦ by
        rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left (hrn_pos n).le]
    have h2 : Tendsto (fun n : ℕ ↦ ∫ u in Ioi (Rn n), g u) atTop (𝓝 0) := by
      have hi := (intervalIntegral_tendsto_integral_Ioi 0 hg hRn_top).const_sub
        (∫ u in Ioi (0 : ℝ), g u)
      rw [sub_self] at hi; refine hi.congr fun n ↦ ?_
      have hR0 : 0 ≤ Rn n := by positivity
      rw [intervalIntegral.integral_of_le hR0, sub_eq_iff_eq_add', ← setIntegral_union
        Ioc_disjoint_Ioi_same measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self)
        (hg.mono_set (Ioi_subset_Ioi hR0)), Ioc_union_Ioi_eq_Ioi hR0]
    simpa only [sub_zero] using (h1.sub h2).congr fun n ↦ by
      have hle := (hrn_lt_Rn n).le; have hR0 : 0 ≤ Rn n := by positivity
      rw [intervalIntegral.integral_of_le hle, sub_eq_iff_eq_add, ← setIntegral_union
        Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg.mono_set ((Ioc_subset_Ioc_left (hrn_pos n).le).trans Ioc_subset_Ioi_self))
        (hg.mono_set (Ioi_subset_Ioi hR0)), Ioc_union_Ioi_eq_Ioi hle]
  have h1_zero : Tendsto (fun n : ℕ ↦ -((Rn n : ℂ) * eφ - (Rn n : ℂ)) * (∫ t in (0 : ℝ)..1,
      F (((1 - t : ℝ) : ℂ) * (Rn n : ℂ) + (t : ℂ) * ((Rn n : ℂ) * eφ)))) atTop (𝓝 0) := by
    have hdecay : Tendsto (fun n ↦ 2 * C_K * Rn n ^ 3 * Real.exp (-c_w * Rn n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, Real.rpow_ofNat, mul_zero, mul_assoc] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c_w hcw).comp hRn_top).const_mul (2 * C_K)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [neg_mul, norm_neg]; exact hI1_bd n) hdecay
  have h3_zero : Tendsto (fun n : ℕ ↦ ((rn n : ℂ) - (rn n : ℂ) * eφ) * (∫ t in (0 : ℝ)..1,
      F (((1 - t : ℝ) : ℂ) * ((rn n : ℂ) * eφ) + (t : ℂ) * (rn n : ℂ)))) atTop (𝓝 0) := by
    have hg0 : Tendsto (fun n ↦ (8 / τ) * rn n * Real.exp (‖w‖ * rn n)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (8 / τ : ℝ))).mul hrn_zero).mul
        ((Real.continuous_exp.tendsto 0).comp
          (by simpa using (tendsto_const_nhds (x := ‖w‖)).mul hrn_zero)))
    rw [tendsto_zero_iff_norm_tendsto_zero]; exact squeeze_zero (fun _ ↦ norm_nonneg _) hI3_bd hg0
  have hI0 : IntegrableOn (fun u : ℝ ↦ F (u : ℂ)) (Ioi 0) := by
    simpa [F, pow_zero, one_mul] using
      bs_integrableOn_dg3Kernel_ray_exp hτ (φ := 0) (by simpa using Real.pi_pos) hw0 0 (by simp)
  have hIφ : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) * eφ)) (Ioi 0) := by
    simpa [F, eφ, pow_zero, one_mul] using bs_integrableOn_dg3Kernel_ray_exp hτ hφ hwφ 0 le_rfl
  have hdiff_lim : Tendsto (fun n : ℕ ↦ (∫ u in (rn n)..(Rn n), F (u : ℂ)) -
      eφ * (∫ u in (rn n)..(Rn n), F ((u : ℂ) * eφ))) atTop (𝓝 0) := by
    simpa only [sub_zero] using (h1_zero.sub h3_zero).congr fun n ↦ (htrap n).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((ht_lim hI0).sub (tendsto_const_nhds.mul (ht_lim hIφ))) hdiff_lim)

private theorem bs_iteratedDeriv_three_logBarnesDoubleGamma_rotated {τ φ : ℝ} (hτ : 0 < τ)
    (hφ : |φ| < Real.pi / 2) {z : ℂ} (hz : 0 < (z * Complex.exp ((φ : ℂ) * I)).re) :
    iteratedDeriv 3 (logBarnesDoubleGamma τ) z =
      Complex.exp ((φ : ℂ) * I) * ∫ u in Ioi (0 : ℝ),
        dg3Kernel τ ((u : ℂ) * Complex.exp ((φ : ℂ) * I)) *
        Complex.exp (-z * ((u : ℂ) * Complex.exp ((φ : ℂ) * I))) := by
  let eφ : ℂ := Complex.exp ((φ : ℂ) * I); let U : Set ℂ := {w : ℂ | 0 < (w * eφ).re}
  have he : ‖eφ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change 0 < ((a • x + b • y) * eφ).re
    rw [add_mul, Complex.add_re, smul_mul_assoc, smul_mul_assoc, Complex.real_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ha with rfl | ha0
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hx) (mul_nonneg hb hy.le)
  have hU_sub : U ⊆ Complex.slitPlane := fun w hw ↦ by
    rw [Complex.mem_slitPlane_iff]; by_contra! hnot
    have hwe : (w * eφ).re = w.re * Real.cos φ := by
      rw [mul_re, Complex.exp_ofReal_mul_I_re, hnot.2, zero_mul, sub_zero]
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hnot.1 hcos_pos.le) (hwe ▸ hw)
  have hL_an : AnalyticOnNhd ℂ (iteratedDeriv 3 (logBarnesDoubleGamma τ)) U := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      ((analyticOnNhd_logBarnesDoubleGamma hτ).mono hU_sub).deriv.deriv.deriv
  obtain ⟨C, _, hC⟩ := bs_norm_dg3Kernel_ray_le hτ hφ
  let g : ℝ → ℂ := fun u ↦ dg3Kernel τ ((u : ℂ) * eφ)
  let G : ℂ → ℂ := fun w ↦ eφ * ∫ u in Ioi (0 : ℝ), g u * Complex.exp (-w * ((u : ℂ) * eφ))
  have hg0_int {w : ℂ} (hw : 0 < (w * eφ).re) :
      IntegrableOn (fun u : ℝ ↦ g u * Complex.exp (-w * ((u : ℂ) * eφ))) (Ioi 0) := by
    simpa [g, eφ] using bs_integrableOn_dg3Kernel_ray_exp hτ hφ hw 0 le_rfl
  have hG_diff : DifferentiableOn ℂ (fun w ↦ ∫ u in Ioi (0 : ℝ),
      g u * Complex.exp (-w * ((u : ℂ) * eφ))) U := fun w₀ hw₀ ↦ by
    let c : ℝ := (w₀ * eφ).re; have hc : 0 < c := hw₀
    let bound : ℝ → ℝ := fun u ↦
      (4 / τ) * (u ^ 1 * Real.exp (-(c / 2 * u))) + C * (u ^ 3 * Real.exp (-(c / 2 * u)))
    have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (half_pos hc)).const_mul (4 / τ)).add
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 (half_pos hc)).const_mul C)
    have hg1_meas : AEStronglyMeasurable (fun u : ℝ ↦
        -((u : ℂ) * eφ) * g u * Complex.exp (-w₀ * ((u : ℂ) * eφ)))
        (volume.restrict (Ioi 0)) := by
      have hg1 : IntegrableOn (fun u : ℝ ↦
          (u : ℂ) * g u * Complex.exp (-w₀ * ((u : ℂ) * eφ))) (Ioi 0) := by
        simpa [g, eφ] using bs_integrableOn_dg3Kernel_ray_exp hτ hφ hc 1 le_rfl
      exact (hg1.aestronglyMeasurable.const_mul (-eφ)).congr (ae_of_all _ fun u ↦ by ring)
    have h_bound : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ (c / 2),
        ‖-((u : ℂ) * eφ) * g u * Complex.exp (-w * ((u : ℂ) * eφ))‖ ≤ bound u := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u (hu : 0 < u) w hw ↦ ?_
      have hre : c / 2 ≤ (w * eφ).re := by
        have hd : ‖(w₀ - w) * eφ‖ < c / 2 := by
          rw [norm_mul, he, mul_one, norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp hw
        linarith [show (w₀ * eφ).re - (w * eφ).re ≤ ‖(w₀ - w) * eφ‖ by
          rw [← Complex.sub_re, ← sub_mul]; exact Complex.re_le_norm _]
      rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
        he, mul_one]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hC u hu) hu.le)
        (bs_norm_exp_neg_mul_ray_le hu.le hre) (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [bound]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w (u : ℝ) ↦ g u * Complex.exp (-w * ((u : ℂ) * eφ)))
      (F' := fun w (u : ℝ) ↦ -((u : ℂ) * eφ) * g u * Complex.exp (-w * ((u : ℂ) * eφ)))
      (Metric.ball_mem_nhds w₀ (half_pos hc))
      (by filter_upwards [hU_open.mem_nhds hw₀] with w hw; exact (hg0_int hw).aestronglyMeasurable)
      (hg0_int hc) hg1_meas h_bound hbound_int (ae_of_all _ fun u w _ ↦
        ((((hasDerivAt_id' w).neg.mul_const ((u : ℂ) * eφ)).cexp).const_mul (g u)).congr_deriv
          (by simp only [Pi.neg_apply]; ring))).2.differentiableAt.differentiableWithinAt
  let v₀ : ℂ := Complex.exp (((-(φ / 2) : ℝ) : ℂ) * I)
  have hc2 : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (by rw [abs_div, abs_two]; linarith [hφ, Real.pi_pos]))
  have hv₀_V : v₀ ∈ {w : ℂ | 0 < w.re} ∩ U := ⟨by
      change 0 < v₀.re; rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; exact hc2, by
    change 0 < (v₀ * eφ).re
    rw [show v₀ * eφ = Complex.exp (((φ / 2 : ℝ) : ℂ) * I) by
      dsimp only [v₀, eφ]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      Complex.exp_ofReal_mul_I_re]; exact hc2⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] v₀, iteratedDeriv 3 (logBarnesDoubleGamma τ) w = G w :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (((isOpen_lt continuous_const Complex.continuous_re).inter hU_open).mem_nhds
        hv₀_V)).frequently.mono fun w hw ↦
      (bs_iteratedDeriv_three_logBarnesDoubleGamma_of_re_pos hτ hw.1).trans
        (bs_trapezoid_contour_limit hτ hφ hw.1 hw.2)
  exact hL_an.eqOn_of_preconnected_of_frequently_eq
    ((hG_diff.const_mul eφ).analyticOnNhd hU_open) hU_conv.isPreconnected hv₀_V.2 hfreq hz

private theorem bs_differentiableOn_stirlingPoly (τ : ℝ) :
    DifferentiableOn ℂ (barnesDoubleGammaStirlingPoly τ) Complex.slitPlane := fun w hw ↦ by
  rw [barnesDoubleGammaStirlingPoly_def]
  exact (((((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦
      (Real.barnesDoubleGammaStirlingA2 τ : ℂ) * u ^ 2 +
        (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * u +
        (Real.barnesDoubleGammaStirlingA0 τ : ℂ)) w).mul
      (Complex.hasDerivAt_log hw).differentiableAt).add
    ((hasDerivAt_pow 2 w).const_mul _).differentiableAt).add
    ((hasDerivAt_id' w).const_mul _).differentiableAt)).differentiableWithinAt

private theorem bs_iteratedDeriv_three_stirlingPoly {τ : ℝ} {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv 3 (barnesDoubleGammaStirlingPoly τ) z =
      2 * (Real.barnesDoubleGammaStirlingA2 τ : ℂ) / z -
        (Real.barnesDoubleGammaStirlingA1 τ : ℂ) / z ^ 2 +
        2 * (Real.barnesDoubleGammaStirlingA0 τ : ℂ) / z ^ 3 := by
  let A2 : ℂ := (Real.barnesDoubleGammaStirlingA2 τ : ℂ)
  let A1 : ℂ := (Real.barnesDoubleGammaStirlingA1 τ : ℂ)
  let A0 : ℂ := (Real.barnesDoubleGammaStirlingA0 τ : ℂ)
  let B2 : ℂ := (Real.barnesDoubleGammaStirlingB2 τ : ℂ)
  let B1 : ℂ := (Real.barnesDoubleGammaStirlingB1 τ : ℂ)
  have hd1 : ∀ u ∈ Complex.slitPlane, deriv (barnesDoubleGammaStirlingPoly τ) u =
      (2 * A2 * u + A1) * Complex.log u + A2 * u + A1 + A0 / u + 2 * B2 * u + B1 := fun u hu ↦
    have hu0 := Complex.slitPlane_ne_zero hu
    have hP : HasDerivAt (fun v : ℂ ↦ A2 * v ^ 2 + A1 * v + A0) (2 * A2 * u + A1) u :=
      ((((hasDerivAt_pow 2 u).const_mul A2).add
        ((hasDerivAt_id' u).const_mul A1)).add_const A0).congr_deriv (by ring)
    have hQ : HasDerivAt (fun v : ℂ ↦ B2 * v ^ 2 + B1 * v) (2 * B2 * u + B1) u :=
      (((hasDerivAt_pow 2 u).const_mul B2).add
        ((hasDerivAt_id' u).const_mul B1)).congr_deriv (by ring)
    ((((hP.mul (Complex.hasDerivAt_log hu)).add hQ).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by
        dsimp only [A2, A1, A0, B2, B1, Pi.add_apply, Pi.mul_apply]
        rw [barnesDoubleGammaStirlingPoly_apply]; ring)).congr_deriv
      (by field_simp [hu0]; ring)).deriv
  have hd2 : ∀ u ∈ Complex.slitPlane, iteratedDeriv 2 (barnesDoubleGammaStirlingPoly τ) u =
      2 * A2 * Complex.log u + 3 * A2 + 2 * B2 + A1 / u - A0 / u ^ 2 := fun u hu ↦ by
    have hu0 := Complex.slitPlane_ne_zero hu
    have h2 : HasDerivAt (fun v : ℂ ↦ (2 * A2 * v + A1) * Complex.log v)
        (2 * A2 * Complex.log u + (2 * A2 * u + A1) * u⁻¹) u :=
      ((((hasDerivAt_id' u).const_mul (2 * A2)).add_const A1).mul
        (Complex.hasDerivAt_log hu)).congr_deriv (by ring)
    have hA0 : HasDerivAt (fun v : ℂ ↦ A0 / v) (-A0 / u ^ 2) u := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_inv hu0).const_mul A0).congr_deriv (by field_simp [hu0])
    have hcomp : HasDerivAt (fun v : ℂ ↦
          (2 * A2 * v + A1) * Complex.log v + A2 * v + A1 + A0 / v + 2 * B2 * v + B1)
        (2 * A2 * Complex.log u + 3 * A2 + 2 * B2 + A1 / u - A0 / u ^ 2) u :=
      ((((h2.add (((hasDerivAt_id' u).const_mul A2).add_const A1)).add hA0).add
          (((hasDerivAt_id' u).const_mul (2 * B2)).add_const B1)).congr_of_eventuallyEq
          (Eventually.of_forall fun v ↦ by simp only [Pi.add_apply]; ring)).congr_deriv
          (by field_simp [hu0]; ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hcomp.congr_of_eventuallyEq (by
      filter_upwards [isOpen_slitPlane.mem_nhds hu] with v hv using hd1 v hv)).deriv
  have hw0 := Complex.slitPlane_ne_zero hz
  have hA1 : HasDerivAt (fun u : ℂ ↦ A1 / u) (-A1 / z ^ 2) z := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_inv hw0).const_mul A1).congr_deriv (by field_simp [hw0])
  have h3 : HasDerivAt (fun u : ℂ ↦ A0 / u ^ 2) (-2 * A0 / z ^ 3) z :=
    ((((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hw0)).const_mul A0).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv])).congr_deriv
      (by field_simp [hw0]; ring)
  have hcomp : HasDerivAt (fun u : ℂ ↦
        2 * A2 * Complex.log u + 3 * A2 + 2 * B2 + A1 / u - A0 / u ^ 2)
      (2 * A2 / z - A1 / z ^ 2 + 2 * A0 / z ^ 3) z :=
    (((((Complex.hasDerivAt_log hz).const_mul (2 * A2)).add_const (3 * A2 + 2 * B2)).add
        hA1).sub h3 |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)).congr_deriv (by rw [div_eq_mul_inv]; ring)
  rw [iteratedDeriv_succ]
  exact (hcomp.congr_of_eventuallyEq (by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with u hu using hd2 u hu)).deriv

private theorem bs_integral_pow_mul_exp_neg_Ioi (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-w * (u : ℂ))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * Complex.exp (-w * (u : ℂ)) =
        (n.factorial : ℂ) / w ^ (n + 1) := by
  have hint_of (k : ℕ) :
      IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (-w * (u : ℂ))) (Ioi 0) := by
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hw).mono'
      (((continuous_ofReal.pow k).mul
        ((continuous_const.mul continuous_ofReal).cexp)).continuousOn.aestronglyMeasurable
          measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun u (hu : 0 < u) ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_exp,
      show (-w * (u : ℂ)).re = -(w.re * u) by
        rw [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]]
  refine ⟨hint_of n, ?_⟩; have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hlim (k : ℕ) :
      Tendsto (fun u : ℝ ↦ -((u : ℂ) ^ k / w) * Complex.exp (-w * (u : ℂ))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k w.re hw).const_mul ‖w‖⁻¹
    rw [mul_zero] at h0; rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu,
      Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by
        rw [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul],
      ← Real.rpow_natCast]; exact le_of_eq (by ring)
  induction n with
  | zero =>
    have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -(1 / w) * Complex.exp (-w * (t : ℂ)))
        ((u : ℂ) ^ 0 * Complex.exp (-w * (u : ℂ))) u := fun u _ ↦
      ((((hasDerivAt_id (u : ℂ)).comp_ofReal.const_mul (-w)).cexp).const_mul (-(1 / w))
        ).congr_deriv (by simp only [id_eq, pow_zero, one_mul]; field_simp [hw0])
    simpa [Nat.factorial_zero] using (MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (hint_of 0) (by simpa only [pow_zero] using hlim 0)).trans (by simp)
  | succ m ih =>
    let F : ℝ → ℂ := fun t ↦ -((t : ℂ) ^ (m + 1) / w) * Complex.exp (-w * (t : ℂ))
    let F' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (m + 1) * Complex.exp (-w * (t : ℂ)) -
      (((m : ℂ) + 1) / w) * ((t : ℂ) ^ m * Complex.exp (-w * (t : ℂ)))
    have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (F' u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ (m + 1) / w))
          (-(((m : ℂ) + 1) * (u : ℂ) ^ m / w)) u :=
        (((((hasDerivAt_id (u : ℂ)).comp_ofReal.pow (m + 1)).const_mul (-(1 / w)))
          ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
            simp only [Pi.pow_apply, id_eq]; ring)).congr_deriv (by
          simp only [id_eq, mul_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)))
          (-w * Complex.exp (-w * (u : ℂ))) u :=
        (((hasDerivAt_id (u : ℂ)).comp_ofReal.const_mul (-w)).cexp).congr_deriv
          (by simp only [id_eq, mul_one]; ring)
      exact (h1.mul h2).congr_deriv (by dsimp only [F']; field_simp [hw0]; ring)
    have hi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
      ((hint_of (m + 1)).sub ((hint_of m).const_mul (((m : ℂ) + 1) / w))) (hlim (m + 1))
    rw [show F 0 = 0 by simp [F], sub_zero, show ∫ t in Ioi (0 : ℝ), F' t =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (m + 1) * Complex.exp (-w * (t : ℂ))) -
        (((m : ℂ) + 1) / w) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * Complex.exp (-w * (t : ℂ)) by
      dsimp only [F']; rw [integral_sub (hint_of (m + 1)) ((hint_of m).const_mul _),
        integral_const_mul]] at hi
    rw [sub_eq_zero.mp hi, ih, Nat.factorial_succ]; push_cast; field_simp [hw0]; ring

private theorem bs_norm_iteratedDeriv_three_stirlingErr_le {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hδπ : δ < Real.pi) :
    ∃ M > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ →
      ‖iteratedDeriv 3 (stirlingErr τ) z‖ ≤ M / ‖z‖ ^ 4 := by
  have hη : 0 < δ / 2 := half_pos hδ; have hηπ : δ / 2 < Real.pi / 2 := by linarith
  obtain ⟨K, _, hrem⟩ := bs_norm_dg3Rem_le_sector hτ hη hηπ
  have hsin : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi hη (by linarith)
  refine ⟨6 * K / Real.sin (δ / 2) ^ 4, by positivity, fun z hz0 hzarg ↦ ?_⟩
  let φ : ℝ := if |z.arg| ≤ Real.pi / 2 - δ / 2 then 0
    else if 0 ≤ z.arg then -(Real.pi / 2 - δ / 2) else Real.pi / 2 - δ / 2
  have hφ_bd : |φ| ≤ Real.pi / 2 - δ / 2 := by
    dsimp only [φ]; split_ifs
    exacts [by simpa using (sub_pos.mpr hηπ).le,
      by rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hηπ.le)],
      by rw [abs_of_nonneg (sub_nonneg.mpr hηπ.le)]]
  have hφ : |φ| < Real.pi / 2 := hφ_bd.trans_lt (by linarith)
  have harg_sum : |z.arg + φ| ≤ Real.pi / 2 - δ / 2 := by
    dsimp only [φ]; split_ifs with h1 h2
    · simpa using h1
    · rw [abs_le]; constructor <;> linarith [(abs_le.mp hzarg).2]
    · push Not at h2; rw [abs_le]; constructor <;> linarith [(abs_le.mp hzarg).1]
  let eφ : ℂ := Complex.exp ((φ : ℂ) * I)
  have hz_re : ‖z‖ * Real.sin (δ / 2) ≤ (z * eφ).re := by
    have hz_eq : z * eφ = (‖z‖ : ℂ) * Complex.exp (((z.arg + φ : ℝ) : ℂ) * I) := by
      calc z * eφ = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I)) * eφ := by
            rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * Complex.exp (((z.arg + φ : ℝ) : ℂ) * I) := by
            dsimp only [eφ]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hz_eq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (z.arg + φ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg_sum
  have hz_re_pos : 0 < (z * eφ).re := lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hz0) hsin) hz_re
  have h1 := bs_iteratedDeriv_three_logBarnesDoubleGamma_rotated hτ hφ hz_re_pos
  obtain ⟨hi0, hv0⟩ := bs_integral_pow_mul_exp_neg_Ioi 0 hz_re_pos
  obtain ⟨hi1, hv1⟩ := bs_integral_pow_mul_exp_neg_Ioi 1 hz_re_pos
  obtain ⟨hi2, hv2⟩ := bs_integral_pow_mul_exp_neg_Ioi 2 hz_re_pos
  let c0 : ℂ := 2 * (Real.barnesDoubleGammaStirlingA2 τ : ℂ)
  let c1 : ℂ := -(Real.barnesDoubleGammaStirlingA1 τ : ℂ) * eφ
  let c2 : ℂ := (Real.barnesDoubleGammaStirlingA0 τ : ℂ) * eφ ^ 2
  have heq_fn : (fun u : ℝ ↦ dg3Poly τ ((u : ℂ) * eφ) * Complex.exp (-z * ((u : ℂ) * eφ))) =
      fun u : ℝ ↦ c0 * ((u : ℂ) ^ 0 * Complex.exp (-(z * eφ) * (u : ℂ))) +
        c1 * ((u : ℂ) ^ 1 * Complex.exp (-(z * eφ) * (u : ℂ))) +
        c2 * ((u : ℂ) ^ 2 * Complex.exp (-(z * eφ) * (u : ℂ))) := by
    funext u; dsimp only [dg3Poly, c0, c1, c2]
    rw [show -z * ((u : ℂ) * eφ) = -(z * eφ) * (u : ℂ) by ring]; ring
  have hPoly_int : IntegrableOn (fun u : ℝ ↦
      dg3Poly τ ((u : ℂ) * eφ) * Complex.exp (-z * ((u : ℂ) * eφ))) (Ioi 0) := by
    rw [heq_fn]; exact ((hi0.const_mul c0).add (hi1.const_mul c1)).add (hi2.const_mul c2)
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ hzarg hz0
  have hPoly_eq : iteratedDeriv 3 (barnesDoubleGammaStirlingPoly τ) z =
      eφ * ∫ u in Ioi (0 : ℝ), dg3Poly τ ((u : ℂ) * eφ) * Complex.exp (-z * ((u : ℂ) * eφ)) := by
    have ha1 := integral_add ((hi0.const_mul c0).add (hi1.const_mul c1)) (hi2.const_mul c2)
    have ha2 := integral_add (hi0.const_mul c0) (hi1.const_mul c1)
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [bs_iteratedDeriv_three_stirlingPoly hslit, heq_fn, ha1, ha2, integral_const_mul,
      integral_const_mul, integral_const_mul, hv0, hv1, hv2]
    have heφ0 : eφ ≠ 0 := Complex.exp_ne_zero _
    dsimp only [c0, c1, c2]; simp [Nat.factorial]; field_simp [hz0, heφ0]; ring
  have hst_eq : iteratedDeriv 3 (stirlingErr τ) z =
      eφ * ∫ u in Ioi (0 : ℝ), dg3Rem τ ((u : ℂ) * eφ) * Complex.exp (-z * ((u : ℂ) * eφ)) := by
    have hdiff3 := iteratedDeriv_sub (n := 3)
      (((differentiableOn_logBarnesDoubleGamma hτ).contDiffOn isOpen_slitPlane).contDiffAt
        (isOpen_slitPlane.mem_nhds hslit))
      (((bs_differentiableOn_stirlingPoly τ).contDiffOn isOpen_slitPlane).contDiffAt
        (isOpen_slitPlane.mem_nhds hslit))
    have hK_int : IntegrableOn (fun u : ℝ ↦
        dg3Kernel τ ((u : ℂ) * eφ) * Complex.exp (-z * ((u : ℂ) * eφ))) (Ioi 0) := by
      simpa [eφ] using bs_integrableOn_dg3Kernel_ray_exp hτ hφ hz_re_pos 0 le_rfl
    rw [show iteratedDeriv 3 (stirlingErr τ) z = _ from hdiff3, h1, hPoly_eq, ← mul_sub,
      ← integral_sub hK_int hPoly_int]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [dg3Rem]; ring
  rw [hst_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let a : ℝ := ‖z‖ * Real.sin (δ / 2); have ha : 0 < a := mul_pos (norm_pos_iff.mpr hz0) hsin
  refine (MeasureTheory.norm_integral_le_of_norm_le
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 ha).const_mul K)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 0 < u) ↦ ?_))
    ).trans ?_
  · have hu_arg : ((u : ℂ) * eφ).arg = φ := by
      rw [Complex.arg_real_mul _ hu, Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [(abs_lt.mp hφ).1, (abs_lt.mp hφ).2, Real.pi_pos]
    have hr1 : ‖dg3Rem τ ((u : ℂ) * eφ)‖ ≤ K * u ^ 3 := by
      simpa only [eφ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] using hrem ((u : ℂ) * eφ)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.exp_ne_zero _))
        (by rw [hu_arg]; exact hφ_bd)
    exact (norm_mul _ _).trans_le ((mul_le_mul hr1 (bs_norm_exp_neg_mul_ray_le hu.le hz_re)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 3 ha]
    dsimp only [a]; norm_num [Nat.factorial]; rw [mul_pow]; exact le_of_eq (by ring)

/-! ### Real-line asymptotics and evaluation `C₀(1) = ζ'(-1) - log(2π) / 2` -/

private theorem bs_stirlingErr_real_eq {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    stirlingErr τ (x : ℂ) = ((Real.log (Real.barnesDoubleGamma τ x) -
      ((Real.barnesDoubleGammaStirlingA2 τ * x ^ 2 + Real.barnesDoubleGammaStirlingA1 τ * x +
        Real.barnesDoubleGammaStirlingA0 τ) * Real.log x +
        Real.barnesDoubleGammaStirlingB2 τ * x ^ 2 +
        Real.barnesDoubleGammaStirlingB1 τ * x) : ℝ) : ℂ) := by
  rw [stirlingErr, logBarnesDoubleGamma_ofReal hτ hx, barnesDoubleGammaStirlingPoly_apply,
    ← Complex.ofReal_log hx.le]; push_cast; ring

private theorem bs_im_deriv_eq_zero_of_im_eq_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F Complex.slitPlane)
    (hFim : ∀ t : ℝ, 0 < t → (F (t : ℂ)).im = 0) {x : ℝ} (hx : 0 < x) :
    (deriv F (x : ℂ)).im = 0 :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hF.differentiableAt
    (isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.mpr hx))).hasDerivAt.comp_ofReal
    ).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using hFim t ht))

private theorem bs_hasDerivAt_re_ofReal {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Complex.slitPlane)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) (deriv F (x : ℂ)).re x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hF.differentiableAt
    (isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.mpr hx))).hasDerivAt.comp_ofReal
  rwa [Complex.reCLM_apply] at h

private theorem bs_tendsto_tail_bound_of_hasDerivAt {f f' : ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A) (k : ℕ)
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (f' x) x) (hf'c : ContinuousOn f' (Ioi 1))
    (hbd : ∀ x : ℝ, 1 ≤ x → |f' x| ≤ A * x ^ (-(k : ℝ) - 2)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧ (∫ t in Ioi (1 : ℝ), f' t = L - f 1) ∧
      ∀ x : ℝ, 1 ≤ x → |L - f x| ≤ A / ((k : ℝ) + 1) * x ^ (-(k : ℝ) - 1) := by
  have hlt : -(k : ℝ) - 2 < -1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint : IntegrableOn f' (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul A).mono'
      (hf'c.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ hbd x hx.le))
  have hlim := MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx ↦ hd x (le_of_lt hx)) hint
  refine ⟨limUnder atTop f, hlim,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [← (MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ hd t (hx.trans ht))
      (hint.mono_set (Ioi_subset_Ioi hx)) hlim), ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt hlt hx0).const_mul A)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht ↦ hbd t (hx.trans ht.le)))).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hx0,
    show -(k : ℝ) - 2 + 1 = -(k : ℝ) - 1 by ring]
  have hden : -(k : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact le_of_eq (by field_simp [hden]; ring)

private theorem bs_stirlingErr_add_one_sub_le {τ : ℝ} (hτ : 0 < τ) :
    ∃ K₁ > 0, ∀ x : ℝ, 2 ≤ x →
      |(stirlingErr τ ((x + 1 : ℝ) : ℂ)).re - (stirlingErr τ (x : ℂ)).re| ≤ K₁ / x := by
  let A2 := Real.barnesDoubleGammaStirlingA2 τ
  let A1 := Real.barnesDoubleGammaStirlingA1 τ
  let A0 := Real.barnesDoubleGammaStirlingA0 τ
  refine ⟨2 * τ + 2 * |A2| + 3 * |A1| + 2 * |A0| + 1, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hlogG : Real.log (Real.barnesDoubleGamma τ (x + 1)) -
      Real.log (Real.barnesDoubleGamma τ x) = Real.log (Real.Gamma (x / τ)) := by
    rw [Real.barnesDoubleGamma_add_one hτ fun m _ ↦ by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hτ.le],
      Real.log_mul (Real.Gamma_pos_of_pos (div_pos hx0 hτ)).ne'
        (Real.barnesDoubleGamma_pos hτ hx0).ne']; ring
  have hGam : |Real.log (Real.Gamma (x / τ)) -
      ((x / τ - 1 / 2) * Real.log (x / τ) - x / τ + Real.log (2 * Real.pi) / 2)| ≤ 2 * τ / x := by
    have hs_pos : 0 < x / τ := div_pos hx0 hτ
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (half_pos Real.pi_pos)
      (half_lt_self Real.pi_pos) (by
        rw [Complex.arg_ofReal_of_nonneg hs_pos.le, abs_zero]
        linarith [Real.pi_pos])
      (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hs_pos).le, Complex.ofReal_re, Complex.ofReal_im,
      Complex.arg_ofReal_of_nonneg hs_pos.le, zero_mul, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, Real.cos_pi_div_two] at hst
    exact hst.trans_eq (by field_simp [hτ.ne', hx0.ne']; ring)
  let u : ℂ := ((1 / x : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 / x := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1mu : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [hu_norm, inv_le_iff_one_le_mul₀ (by rw [sub_pos, div_lt_one hx0]; linarith)]
    nlinarith [mul_inv_cancel₀ hx0.ne', show (1 / x : ℝ) ≤ 1 / 2 by
      rw [div_le_div_iff₀ hx0 two_pos]; linarith]
  have hL3 : |Real.log (1 + 1 / x) - (1 / x - 1 / (2 * x ^ 2))| ≤ 2 / (3 * x ^ 3) := by
    have h := Complex.norm_log_sub_logTaylor_le 2
      (by rw [hu_norm, div_lt_one hx0]; linarith : ‖u‖ < 1)
    have hT3 : Complex.logTaylor 3 u = u - u ^ 2 / 2 := by
      simp [Complex.logTaylor_succ, Complex.logTaylor_zero]; ring
    rw [show Complex.log (1 + u) = (Real.log (1 + 1 / x) : ℂ) by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity)], hT3,
      show ((Real.log (1 + 1 / x) : ℝ) : ℂ) - (u - u ^ 2 / 2) =
        ((Real.log (1 + 1 / x) - (1 / x - 1 / (2 * x ^ 2)) : ℝ) : ℂ) by
      dsimp only [u]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans ?_; grw [h1mu, hu_norm]; norm_num; exact le_of_eq (by ring)
  have hlog_ub : Real.log (1 + 1 / x) ≤ 1 / x :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have hL1 : |Real.log (1 + 1 / x)| ≤ 3 / (2 * x) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [show 0 ≤ 1 / x by positivity]))]
    exact hlog_ub.trans (by rw [div_le_div_iff₀ hx0 (by positivity)]; linarith)
  have hL2 : |Real.log (1 + 1 / x) - 1 / x| ≤ 1 / x ^ 2 := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + 1 / x))
    rw [Real.log_inv] at hinv
    have h1 : 1 / x - (1 - (1 + 1 / x)⁻¹) = 1 / (x * (x + 1)) := by
      field_simp [hx0.ne', hx1.ne']; ring
    have h2 : 1 / (x * (x + 1)) ≤ 1 / x ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hx0) (by nlinarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog_ub)]; linarith
  have hlog_x1 : Real.log (x + 1) = Real.log x + Real.log (1 + 1 / x) := by
    linarith [show Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) by
      rw [← Real.log_div hx1.ne' hx0.ne', show (x + 1) / x = 1 + 1 / x by field_simp [hx0.ne']]]
  have hdiff_id : (stirlingErr τ ((x + 1 : ℝ) : ℂ)).re - (stirlingErr τ (x : ℂ)).re =
      (Real.log (Real.Gamma (x / τ)) -
        ((x / τ - 1 / 2) * Real.log (x / τ) - x / τ + Real.log (2 * Real.pi) / 2)) -
      (A2 * (x + 1) ^ 2 * (Real.log (1 + 1 / x) - (1 / x - 1 / (2 * x ^ 2))) +
        A1 * (x + 1) * (Real.log (1 + 1 / x) - 1 / x) +
        A0 * Real.log (1 + 1 / x) + (-A2 / (2 * x ^ 2) + A1 / x)) := by
    have hlogG' : Real.log (Real.barnesDoubleGamma τ (x + 1)) =
        Real.log (Real.Gamma (x / τ)) + Real.log (Real.barnesDoubleGamma τ x) := by linarith
    rw [bs_stirlingErr_real_eq hτ hx1, bs_stirlingErr_real_eq hτ hx0, Complex.ofReal_re,
      Complex.ofReal_re]
    dsimp only [A2, A1, A0]; rw [hlogG', Real.log_div hx0.ne' hτ.ne', hlog_x1,
      Real.barnesDoubleGammaStirlingA2_def, Real.barnesDoubleGammaStirlingA1_def,
      Real.barnesDoubleGammaStirlingA0_def, Real.barnesDoubleGammaStirlingB2_def,
      Real.barnesDoubleGammaStirlingB1_def]; field_simp [hτ.ne', hx0.ne']; ring
  have hx1_le : x + 1 ≤ 3 / 2 * x := by linarith
  have ht1 : |A2 * (x + 1) ^ 2 * (Real.log (1 + 1 / x) - (1 / x - 1 / (2 * x ^ 2)))| ≤
      (3 / 2 * |A2|) / x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x + 1))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx1.le hx1_le 2)
      (abs_nonneg _)) hL3 (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hx0.ne'])
  have ht2 : |A1 * (x + 1) * (Real.log (1 + 1 / x) - 1 / x)| ≤ (3 / 2 * |A1|) / x := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx1.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx1_le (abs_nonneg _)) hL2 (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp [hx0.ne'])
  have ht3 : |A0 * Real.log (1 + 1 / x)| ≤ (3 / 2 * |A0|) / x := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hL1 (abs_nonneg _)).trans_eq (by ring)
  have ht4 : |-A2 / (2 * x ^ 2) + A1 / x| ≤ (|A2| / 4 + |A1|) / x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * x ^ 2), abs_div,
      abs_of_nonneg hx0.le]
    exact (add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by nlinarith : 4 * x ≤ 2 * x ^ 2)) le_rfl).trans_eq (by ring)
  have hsum : |A2 * (x + 1) ^ 2 * (Real.log (1 + 1 / x) - (1 / x - 1 / (2 * x ^ 2))) +
      A1 * (x + 1) * (Real.log (1 + 1 / x) - 1 / x) +
      A0 * Real.log (1 + 1 / x) + (-A2 / (2 * x ^ 2) + A1 / x)| ≤
      (3 / 2 * |A2| + 3 / 2 * |A1| + 3 / 2 * |A0| + (|A2| / 4 + |A1|)) / x := by
    grw [abs_add_le, abs_add_le, abs_add_le, ht1, ht2, ht3, ht4]; ring_nf; rfl
  rw [hdiff_id]; refine (abs_sub _ _).trans ((add_le_add hGam hsum).trans ?_); rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith [abs_nonneg A2, abs_nonneg A1, abs_nonneg A0]) hx0.le

private theorem bs_eq_zero_of_tendsto_of_eventually_le_div {g : ℝ → ℝ} {L K : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) (_hK : 0 < K)
    (hbd : ∀ x : ℝ, 2 ≤ x → ∃ c, x ≤ c ∧ |g c| ≤ K / x) : L = 0 := by
  by_contra hne
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg) (|L| / 2) (half_pos (abs_pos.mpr hne))
  let x : ℝ := max 2 (max N (2 * K / |L| + 1))
  obtain ⟨c, hxc, hgc⟩ := hbd x (le_max_left _ _)
  have hlow : |L| / 2 < |g c| := by
    have h := hN c ((le_max_left _ _).trans ((le_max_right _ _).trans hxc))
    rw [Real.dist_eq, abs_sub_comm] at h; linarith [abs_sub_abs_le_abs_sub L (g c)]
  have hlt : K / x < |L| / 2 := by
    rw [div_lt_div_iff₀ (by linarith [le_max_left (2 : ℝ) (max N (2 * K / |L| + 1))]) two_pos]
    have h1 : 2 * K / |L| < x := by
      linarith [(le_max_right N (2 * K / |L| + 1)).trans (le_max_right 2 _)]
    rw [div_lt_iff₀ (abs_pos.mpr hne)] at h1; linarith
  linarith

private theorem bs_tendsto_stirlingErr_real_atTop {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x : ℝ ↦ (iteratedDeriv 2 (stirlingErr τ) (x : ℂ)).re) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (deriv (stirlingErr τ) (x : ℂ)).re) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (stirlingErr τ (x : ℂ)).re) atTop
        (𝓝 (Real.barnesDoubleGammaStirlingC0 τ)) ∧
      (∀ x : ℝ, 0 < x → (stirlingErr τ (x : ℂ)).im = 0 ∧
        (deriv (stirlingErr τ) (x : ℂ)).im = 0 ∧
        (iteratedDeriv 2 (stirlingErr τ) (x : ℂ)).im = 0) := by
  have hE_diff : DifferentiableOn ℂ (stirlingErr τ) Complex.slitPlane :=
    (differentiableOn_logBarnesDoubleGamma hτ).sub (bs_differentiableOn_stirlingPoly τ)
  have hE_an := hE_diff.analyticOnNhd isOpen_slitPlane
  have hE1_diff : DifferentiableOn ℂ (deriv (stirlingErr τ)) Complex.slitPlane :=
    hE_an.deriv.differentiableOn
  have hE2_diff : DifferentiableOn ℂ (iteratedDeriv 2 (stirlingErr τ)) Complex.slitPlane := by
    rw [show iteratedDeriv 2 (stirlingErr τ) = deriv (deriv (stirlingErr τ)) from
      funext fun z ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hE_an.deriv.deriv.differentiableOn
  have hE3_cont : ContinuousOn (iteratedDeriv 3 (stirlingErr τ)) Complex.slitPlane := by
    rw [show iteratedDeriv 3 (stirlingErr τ) = deriv (deriv (deriv (stirlingErr τ))) from
      funext fun z ↦ by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
    exact hE_an.deriv.deriv.deriv.continuousOn
  let E₀ : ℝ → ℝ := fun x ↦ (stirlingErr τ (x : ℂ)).re
  let E₁ : ℝ → ℝ := fun x ↦ (deriv (stirlingErr τ) (x : ℂ)).re
  let E₂ : ℝ → ℝ := fun x ↦ (iteratedDeriv 2 (stirlingErr τ) (x : ℂ)).re
  let E₃ : ℝ → ℝ := fun x ↦ (iteratedDeriv 3 (stirlingErr τ) (x : ℂ)).re
  have him : ∀ x : ℝ, 0 < x → (stirlingErr τ (x : ℂ)).im = 0 ∧
      (deriv (stirlingErr τ) (x : ℂ)).im = 0 ∧
      (iteratedDeriv 2 (stirlingErr τ) (x : ℂ)).im = 0 := fun x hx ↦ by
    have h0 : ∀ t : ℝ, 0 < t → (stirlingErr τ (t : ℂ)).im = 0 := fun t ht ↦ by
      rw [bs_stirlingErr_real_eq hτ ht, Complex.ofReal_im]
    have h1 : ∀ t : ℝ, 0 < t → (deriv (stirlingErr τ) (t : ℂ)).im = 0 :=
      fun t ht ↦ bs_im_deriv_eq_zero_of_im_eq_zero hE_diff h0 ht
    exact ⟨h0 x hx, h1 x hx, by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact bs_im_deriv_eq_zero_of_im_eq_zero hE1_diff h1 hx⟩
  have h01 : ∀ x : ℝ, 1 ≤ x → HasDerivAt E₀ (E₁ x) x :=
    fun x hx ↦ bs_hasDerivAt_re_ofReal hE_diff (zero_lt_one.trans_le hx)
  have h12 : ∀ x : ℝ, 1 ≤ x → HasDerivAt E₁ (E₂ x) x := fun x hx ↦ by
    dsimp only [E₁, E₂]; rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact bs_hasDerivAt_re_ofReal hE1_diff (zero_lt_one.trans_le hx)
  have h23 : ∀ x : ℝ, 1 ≤ x → HasDerivAt E₂ (E₃ x) x := fun x hx ↦ by
    dsimp only [E₂, E₃]; rw [show iteratedDeriv 3 (stirlingErr τ) =
      deriv (iteratedDeriv 2 (stirlingErr τ)) from iteratedDeriv_succ]
    exact bs_hasDerivAt_re_ofReal hE2_diff (zero_lt_one.trans_le hx)
  have hcont_of {F : ℂ → ℂ} (hF : ContinuousOn F Complex.slitPlane) :
      ContinuousOn (fun x : ℝ ↦ (F (x : ℂ)).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn (hF.comp Complex.continuous_ofReal.continuousOn
      fun t ht ↦ Complex.ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))
  obtain ⟨M, hM, hMbd⟩ := bs_norm_iteratedDeriv_three_stirlingErr_le hτ
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
  have hE3_bd : ∀ x : ℝ, 1 ≤ x → |E₃ x| ≤ M * x ^ (-(2 : ℕ) - 2 : ℝ) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hb := (Complex.abs_re_le_norm _).trans (hMbd (x : ℂ) (Complex.ofReal_ne_zero.mpr hx0.ne')
      (by rw [Complex.arg_ofReal_of_nonneg hx0.le, abs_zero]; linarith [Real.pi_pos]))
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le] at hb
    exact hb.trans_eq (by rw [show -((2 : ℕ) : ℝ) - 2 = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx0.le, Real.rpow_natCast, div_eq_mul_inv])
  obtain ⟨L₂, h2lim, _, h2bd⟩ :=
    bs_tendsto_tail_bound_of_hasDerivAt hM.le 2 h23 (hcont_of hE3_cont) hE3_bd
  obtain ⟨K₁, hK₁, hdiff1⟩ := bs_stirlingErr_add_one_sub_le hτ
  have hL2_eq : L₂ = 0 := by
    refine bs_eq_zero_of_tendsto_of_eventually_le_div h2lim (by positivity : 0 < 2 * K₁)
      fun x hx2 ↦ ?_
    have hg_d : ∀ t ∈ Icc x (x + 1),
        HasDerivAt (fun s ↦ E₀ (s + 1) - E₀ s) (E₁ (t + 1) - E₁ t) t := fun t ht ↦ by
      simpa only [Pi.sub_def, Function.comp_def, id_eq, mul_one] using
        ((h01 (t + 1) (by linarith [ht.1, hx2])).comp t ((hasDerivAt_id t).add_const 1)).sub
          (h01 t (by linarith [ht.1, hx2]))
    obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope (fun s ↦ E₀ (s + 1) - E₀ s)
      (fun t ↦ E₁ (t + 1) - E₁ t) (by linarith : x < x + 1)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_d t (Ioo_subset_Icc_self ht))
    obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope E₁ E₂ (by linarith : c₁ < c₁ + 1)
      (fun t ht ↦ (h12 t (by linarith [ht.1, hc₁.1, hx2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ h12 t (by linarith [ht.1, hc₁.1, hx2]))
    rw [add_sub_cancel_left, div_one] at hs1 hs2
    refine ⟨c₂, by linarith [hc₁.1, hc₂.1], ?_⟩; rw [hs2, hs1]
    calc |E₀ (x + 1 + 1) - E₀ (x + 1) - (E₀ (x + 1) - E₀ x)|
        ≤ |E₀ (x + 1 + 1) - E₀ (x + 1)| + |E₀ (x + 1) - E₀ x| := abs_sub _ _
      _ ≤ K₁ / (x + 1) + K₁ / x := add_le_add (hdiff1 (x + 1) (by linarith)) (hdiff1 x hx2)
      _ ≤ K₁ / x + K₁ / x := by gcongr; linarith
      _ = 2 * K₁ / x := by ring
  rw [hL2_eq] at h2lim h2bd
  have hE2_bd : ∀ x : ℝ, 1 ≤ x → |E₂ x| ≤ (M / 3) * x ^ (-(1 : ℕ) - 2 : ℝ) := fun x hx ↦ by
    have h := h2bd x hx; rw [zero_sub, abs_neg] at h
    rw [show -((2 : ℕ) : ℝ) - 1 = -((1 : ℕ) : ℝ) - 2 by norm_num,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h; exact h
  obtain ⟨L₁, h1lim, _, h1bd⟩ := bs_tendsto_tail_bound_of_hasDerivAt (by positivity) 1 h12
    (hcont_of hE2_diff.continuousOn) hE2_bd
  have hL1_eq : L₁ = 0 := by
    refine bs_eq_zero_of_tendsto_of_eventually_le_div h1lim hK₁ fun x hx2 ↦ ?_
    obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope E₀ E₁ (by linarith : x < x + 1)
      (fun t ht ↦ (h01 t (by linarith [ht.1, hx2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ h01 t (by linarith [ht.1, hx2]))
    rw [add_sub_cancel_left, div_one] at hs1; exact ⟨c₁, hc₁.1.le, by rw [hs1]; exact hdiff1 x hx2⟩
  rw [hL1_eq] at h1lim h1bd
  have hE1_bd : ∀ x : ℝ, 1 ≤ x → |E₁ x| ≤ (M / 6) * x ^ (-(0 : ℕ) - 2 : ℝ) := fun x hx ↦ by
    have h := h1bd x hx; rw [zero_sub, abs_neg] at h
    rw [show -((1 : ℕ) : ℝ) - 1 = -((0 : ℕ) : ℝ) - 2 by norm_num,
      show M / 3 / ((1 : ℕ) + 1 : ℝ) = M / 6 by norm_num; ring] at h; exact h
  obtain ⟨L₀, h0lim, h0int, _⟩ := bs_tendsto_tail_bound_of_hasDerivAt (by positivity) 0 h01
    (hcont_of hE1_diff.continuousOn) hE1_bd
  have hL0_eq : L₀ = Real.barnesDoubleGammaStirlingC0 τ := by
    have hE0_1 : E₀ 1 =
        -(Real.barnesDoubleGammaStirlingB2 τ + Real.barnesDoubleGammaStirlingB1 τ) := by
      simpa [E₀, Real.barnesDoubleGamma_one_arg hτ, Real.log_one] using
        congrArg Complex.re (bs_stirlingErr_real_eq hτ zero_lt_one)
    have hfn : (fun z : ℂ ↦ logBarnesDoubleGamma τ z -
        ((Real.barnesDoubleGammaStirlingA2 τ : ℂ) * z ^ 2 +
          (Real.barnesDoubleGammaStirlingA1 τ : ℂ) * z +
          (Real.barnesDoubleGammaStirlingA0 τ : ℂ)) * Complex.log z -
        (Real.barnesDoubleGammaStirlingB2 τ : ℂ) * z ^ 2 -
        (Real.barnesDoubleGammaStirlingB1 τ : ℂ) * z) = stirlingErr τ := by
      ext z; simp only [stirlingErr, barnesDoubleGammaStirlingPoly_apply]; ring
    rw [Real.barnesDoubleGammaStirlingC0_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h, hfn,
      h0int, ← hE0_1]; ring
  exact ⟨h2lim, h1lim, hL0_eq ▸ h0lim, him⟩

/-- Complex differentiability of `barnesDoubleGammaStirlingPoly τ` on `Complex.slitPlane`. -/
theorem differentiableOn_barnesDoubleGammaStirlingPoly (τ : ℝ) :
    DifferentiableOn ℂ (barnesDoubleGammaStirlingPoly τ) Complex.slitPlane :=
  bs_differentiableOn_stirlingPoly τ

/-- Complex differentiability of `barnesDoubleGammaStirlingMain τ` on `Complex.slitPlane`. -/
theorem differentiableOn_barnesDoubleGammaStirlingMain (τ : ℝ) :
    DifferentiableOn ℂ (barnesDoubleGammaStirlingMain τ) Complex.slitPlane := by
  simpa only [barnesDoubleGammaStirlingMain_def] using
    (bs_differentiableOn_stirlingPoly τ).add_const (Real.barnesDoubleGammaStirlingC0 τ : ℂ)

private theorem bs_stirlingErr0_eq (τ : ℝ) :
    (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) =
      fun w : ℂ ↦ stirlingErr τ w - (Real.barnesDoubleGammaStirlingC0 τ : ℂ) := by
  ext w; simp [stirlingErr, barnesDoubleGammaStirlingMain_apply]; ring

private theorem bs_stirlingErr0_apply (τ : ℝ) (w : ℂ) :
    logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w =
      stirlingErr τ w - (Real.barnesDoubleGammaStirlingC0 τ : ℂ) :=
  congrFun (bs_stirlingErr0_eq τ) w

private theorem bs_deriv_sub_const (f : ℂ → ℂ) (c : ℂ) :
    deriv (fun w : ℂ ↦ f w - c) = deriv f :=
  funext fun _ ↦ deriv_sub_const c

private theorem bs_iteratedDeriv_three_stirlingErr0_eq (τ : ℝ) (z : ℂ) :
    iteratedDeriv 3 (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) z =
      iteratedDeriv 3 (stirlingErr τ) z := by
  rw [bs_stirlingErr0_eq, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, bs_deriv_sub_const]

private theorem bs_tendsto_complex_of_re_of_im_zero {F : ℝ → ℂ}
    (hre : Tendsto (fun x : ℝ ↦ (F x).re) atTop (𝓝 0))
    (him : ∀ᶠ x in atTop, (F x).im = 0) :
    Tendsto F atTop (𝓝 0) := by
  refine ((Complex.continuous_ofReal.tendsto 0).comp hre).congr' ?_
  filter_upwards [him] with x hx
  exact Complex.ext rfl (by simp [hx])

/-- Uniform sectorial `O(‖z‖⁻⁴)` estimate for the third derivative of the Stirling remainder
`logBarnesDoubleGamma τ - barnesDoubleGammaStirlingMain τ` on `|z.arg| ≤ π - δ`. -/
theorem exists_norm_iteratedDeriv_three_logBarnesDoubleGamma_sub_le {τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ M > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ Real.pi - δ →
      ‖iteratedDeriv 3
        (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) z‖ ≤
        M / ‖z‖ ^ 4 := by
  obtain ⟨M, hM, hbd⟩ := bs_norm_iteratedDeriv_three_stirlingErr_le hτ hδ hδπ
  exact ⟨M, hM, fun z hz0 hzarg ↦ by
    rw [bs_iteratedDeriv_three_stirlingErr0_eq]; exact hbd z hz0 hzarg⟩

/-- Along the positive real axis, `logBarnesDoubleGamma τ x - barnesDoubleGammaStirlingMain τ x`
converges to `0` as `x → ∞`. -/
theorem tendsto_logBarnesDoubleGamma_sub_stirlingMain_ofReal {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x : ℝ ↦
      logBarnesDoubleGamma τ (x : ℂ) - barnesDoubleGammaStirlingMain τ (x : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨_, _, hlim, him⟩ := bs_tendsto_stirlingErr_real_atTop hτ
  refine bs_tendsto_complex_of_re_of_im_zero ?_ ?_
  · simp_rw [bs_stirlingErr0_apply, Complex.sub_re, Complex.ofReal_re]
    simpa only [sub_self] using hlim.sub_const (Real.barnesDoubleGammaStirlingC0 τ)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [bs_stirlingErr0_apply, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (him x hx).1

/-- Along the positive real axis, the first derivative of
`logBarnesDoubleGamma τ - barnesDoubleGammaStirlingMain τ` converges to `0` as `x → ∞`. -/
theorem tendsto_deriv_logBarnesDoubleGamma_sub_stirlingMain_ofReal {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x : ℝ ↦ deriv
      (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) (x : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨_, hlim, _, him⟩ := bs_tendsto_stirlingErr_real_atTop hτ
  have heq : (fun x : ℝ ↦ deriv
      (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) (x : ℂ)) =
      fun x : ℝ ↦ deriv (stirlingErr τ) (x : ℂ) := by
    ext x; rw [bs_stirlingErr0_eq]; exact deriv_sub_const _
  rw [heq]
  refine bs_tendsto_complex_of_re_of_im_zero hlim ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (him x hx).2.1

/-- Along the positive real axis, the second derivative of
`logBarnesDoubleGamma τ - barnesDoubleGammaStirlingMain τ` converges to `0` as `x → ∞`. -/
theorem tendsto_iteratedDeriv_two_logBarnesDoubleGamma_sub_stirlingMain_ofReal {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun x : ℝ ↦ iteratedDeriv 2
      (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) (x : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨hlim, _, _, him⟩ := bs_tendsto_stirlingErr_real_atTop hτ
  have heq : (fun x : ℝ ↦ iteratedDeriv 2
      (fun w : ℂ ↦ logBarnesDoubleGamma τ w - barnesDoubleGammaStirlingMain τ w) (x : ℂ)) =
      fun x : ℝ ↦ iteratedDeriv 2 (stirlingErr τ) (x : ℂ) := by
    ext x
    rw [bs_stirlingErr0_eq, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one, bs_deriv_sub_const]
  rw [heq]
  refine bs_tendsto_complex_of_re_of_im_zero hlim ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (him x hx).2.2

end Complex

namespace Real

/-- Explicit evaluation `C₀(1) = ζ'(-1) - log(2π) / 2` matching NIST 5.17.5 for `G(z; 1)`. -/
theorem barnesDoubleGammaStirlingC0_one :
    barnesDoubleGammaStirlingC0 1 = Real.zetaPrimeNegOne - Real.log (2 * Real.pi) / 2 := by
  have hlim1 := (Complex.bs_tendsto_stirlingErr_real_atTop zero_lt_one).2.2.1
  have hlim2 := ((Real.isBigO_log_barnesG_add_sub 0).trans_tendsto
    tendsto_inv_atTop_zero).add_const (Real.zetaPrimeNegOne - Real.log (2 * Real.pi) / 2)
  rw [zero_add] at hlim2
  refine tendsto_nhds_unique (hlim1.congr' (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Complex.bs_stirlingErr_real_eq zero_lt_one hx, Complex.ofReal_re]))
    (hlim2.congr fun x ↦ ?_)
  rw [add_zero, Real.barnesDoubleGamma_one_eq_barnesG, barnesDoubleGammaStirlingA2_one,
    barnesDoubleGammaStirlingA1_one, barnesDoubleGammaStirlingA0_one,
    barnesDoubleGammaStirlingB2_one, barnesDoubleGammaStirlingB1_one]; ring

end Real
