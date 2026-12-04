/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.DiscJensen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Möbius Pullback and 1D Complex Disc Exponential Integrability

Building on `DiscJensen.lean`, this file establishes uniform exponential integrability for `C²`
subharmonic functions `h : ℂ → ℝ` on `closedBall 0 3` with `h ≤ 0` and `-M₁ ≤ h 0`:

1. **Conformal automorphism `mobius3`**:
   `mobius3 ζ w = 9 * (w + ζ) / (9 + starRingEnd ℂ ζ * w)` maps `B(0, 3)` bijectively onto
   `B(0, 3)` with `mobius3 ζ 0 = ζ` and inverse `mobius3 (-ζ)`.
2. **Riesz-potential upper bound (`disc_neg_le_riesz_potential`)**:
   Using `disc_centered_jensen` and `disc_areaMean_le_circleMean` on `h ∘ mobius3 ζ` together with
   2D change of variables (`integral_image_eq_integral_abs_det_fderiv_smul`), we avoid all boundary
   circle parametrizations and obtain for every `ζ ∈ B(0, 2)`:
   `-h ζ ≤ 981 * M₁ + (2π)⁻¹ ∫_{B(0, 5/2)} log(5 / ‖u - ζ‖) * lap2D h u`
   with total Riesz mass `∫_{B(0, 5/2)} lap2D h ≤ (2π / log(6/5)) * M₁`.
3. **1D exponential integrability (`disc_exp_integral_le`)**:
   By Jensen's inequality on `exp` and Tonelli's theorem (`lintegral_lintegral_swap`),
   `∫_{B(0, 2)} exp(-α * h ζ) ≤ 50 π * exp(981 * log(6 / 5))`
   for all `0 ≤ α ≤ log(6 / 5) / (M₁ + 1)`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace TauCeti
namespace BandoMabuchi

section MobiusAndExpIntegrability

/-- The conformal automorphism `w ↦ 9 (w + ζ) / (9 + conj ζ * w)` of the disc `B(0, 3)` sending
`0` to `ζ`. -/
def mobius3 (ζ w : ℂ) : ℂ :=
  9 * (w + ζ) / (9 + starRingEnd ℂ ζ * w)

@[simp]
theorem mobius3_zero (ζ : ℂ) : mobius3 ζ 0 = ζ := by
  unfold mobius3; simp

theorem mobius3_denom_ne_zero {ζ w : ℂ} (h : ‖ζ‖ * ‖w‖ < 9) :
    (9 : ℂ) + starRingEnd ℂ ζ * w ≠ 0 := by
  intro heq
  have h1 : ‖starRingEnd ℂ ζ * w‖ = 9 := by
    have h2 : starRingEnd ℂ ζ * w = -9 := eq_neg_of_add_eq_zero_right heq
    rw [h2, norm_neg]; norm_num
  rw [norm_mul, Complex.norm_conj] at h1
  linarith

theorem mobius3_norm_sq {ζ w : ℂ} (h : ‖ζ‖ * ‖w‖ < 9) :
    9 - ‖mobius3 ζ w‖ ^ 2 =
      9 * (9 - ‖ζ‖ ^ 2) * (9 - ‖w‖ ^ 2) / ‖(9 : ℂ) + starRingEnd ℂ ζ * w‖ ^ 2 := by
  have hd : (9 : ℂ) + starRingEnd ℂ ζ * w ≠ 0 := mobius3_denom_ne_zero h
  have hd_pos : 0 < ‖(9 : ℂ) + starRingEnd ℂ ζ * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
  unfold mobius3
  rw [norm_div, div_pow, norm_mul, mul_pow, show ‖(9 : ℂ)‖ = 9 by norm_num]
  have hkey : 9 * ‖(9 : ℂ) + starRingEnd ℂ ζ * w‖ ^ 2 - 9 ^ 2 * ‖w + ζ‖ ^ 2 =
      9 * (9 - ‖ζ‖ ^ 2) * (9 - ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hd_pos.ne']
  linarith

theorem mobius3_mapsTo_ball {ζ : ℂ} (hζ : ‖ζ‖ < 3) :
    MapsTo (mobius3 ζ) (Metric.ball 0 3) (Metric.ball 0 3) := fun w hw ↦ by
  rw [mem_ball_zero_iff] at hw ⊢
  have hprod : ‖ζ‖ * ‖w‖ < 9 := by nlinarith [norm_nonneg ζ, norm_nonneg w]
  have hsq := mobius3_norm_sq hprod
  have hpos : 0 < 9 - ‖mobius3 ζ w‖ ^ 2 := by
    rw [hsq]
    have hd : 0 < ‖(9 : ℂ) + starRingEnd ℂ ζ * w‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (mobius3_denom_ne_zero hprod))
    have h1 : 0 < 9 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have h2 : 0 < 9 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  nlinarith [norm_nonneg (mobius3 ζ w)]

theorem mobius3_mapsTo_closedBall {ζ : ℂ} (hζ : ‖ζ‖ < 3) :
    MapsTo (mobius3 ζ) (closedBall 0 3) (closedBall 0 3) := fun w hw ↦ by
  rw [mem_closedBall_zero_iff] at hw ⊢
  have hprod : ‖ζ‖ * ‖w‖ < 9 := by nlinarith [norm_nonneg ζ, norm_nonneg w]
  have hsq := mobius3_norm_sq hprod
  have hnn : 0 ≤ 9 - ‖mobius3 ζ w‖ ^ 2 := by
    rw [hsq]
    have hd : 0 ≤ ‖(9 : ℂ) + starRingEnd ℂ ζ * w‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ 9 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have h2 : 0 ≤ 9 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  nlinarith [norm_nonneg (mobius3 ζ w)]

theorem mobius3_inv {ζ w : ℂ} (hζ : ‖ζ‖ < 3) (hw : ‖w‖ ≤ 3) :
    mobius3 (-ζ) (mobius3 ζ w) = w := by
  have hprod1 : ‖ζ‖ * ‖w‖ < 9 := by nlinarith [norm_nonneg ζ, norm_nonneg w]
  have hd1 : (9 : ℂ) + starRingEnd ℂ ζ * w ≠ 0 := mobius3_denom_ne_zero hprod1
  have h9sub : (9 : ℂ) - starRingEnd ℂ ζ * ζ ≠ 0 := by
    intro h0
    have hc : (starRingEnd ℂ ζ * ζ).re = 9 := by
      have := congrArg Complex.re (sub_eq_zero.1 h0)
      simpa using this.symm
    have h1 : ‖ζ‖ ^ 2 = 9 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hc
      linarith
    nlinarith [norm_nonneg ζ]
  unfold mobius3
  rw [map_neg]
  have hnum : (9 : ℂ) * (9 * (w + ζ) / (9 + starRingEnd ℂ ζ * w) + -ζ) =
      9 * (9 - starRingEnd ℂ ζ * ζ) * w / (9 + starRingEnd ℂ ζ * w) := by
    rw [eq_div_iff hd1, mul_assoc, add_mul, div_mul_cancel₀ _ hd1]; ring
  have hden : (9 : ℂ) + -(starRingEnd ℂ ζ) * (9 * (w + ζ) / (9 + starRingEnd ℂ ζ * w)) =
      9 * (9 - starRingEnd ℂ ζ * ζ) / (9 + starRingEnd ℂ ζ * w) := by
    rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
  rw [hnum, hden]
  have h9ne : (9 : ℂ) ≠ 0 := by norm_num
  field_simp [hd1, h9sub, h9ne]

theorem mobius3_image_ball {ζ : ℂ} (hζ : ‖ζ‖ < 3) :
    mobius3 ζ '' Metric.ball 0 3 = Metric.ball 0 3 := by
  refine Subset.antisymm (mobius3_mapsTo_ball hζ).image_subset fun u hu ↦ ?_
  have hneg : ‖-ζ‖ < 3 := by rwa [norm_neg]
  refine ⟨mobius3 (-ζ) u, mobius3_mapsTo_ball hneg hu, ?_⟩
  have h := mobius3_inv hneg (mem_ball_zero_iff.1 hu).le
  simpa only [neg_neg] using h

theorem hasDerivAt_mobius3 {ζ w : ℂ} (h : ‖ζ‖ * ‖w‖ < 9) :
    HasDerivAt (mobius3 ζ)
      (9 * ((9 : ℂ) - starRingEnd ℂ ζ * ζ) / ((9 : ℂ) + starRingEnd ℂ ζ * w) ^ 2) w := by
  have hd : (9 : ℂ) + starRingEnd ℂ ζ * w ≠ 0 := mobius3_denom_ne_zero h
  have hnum : HasDerivAt (fun u : ℂ ↦ 9 * (u + ζ)) 9 w := by
    simpa only [mul_one] using ((hasDerivAt_id' w).add_const ζ).const_mul (9 : ℂ)
  have hden : HasDerivAt (fun u : ℂ ↦ (9 : ℂ) + starRingEnd ℂ ζ * u) (starRingEnd ℂ ζ) w := by
    simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (starRingEnd ℂ ζ)).const_add (9 : ℂ)
  have hq := hnum.div hden hd
  have hder_eq : (9 * (9 + starRingEnd ℂ ζ * w) - 9 * (w + ζ) * starRingEnd ℂ ζ) /
      (9 + starRingEnd ℂ ζ * w) ^ 2 =
      9 * ((9 : ℂ) - starRingEnd ℂ ζ * ζ) / ((9 : ℂ) + starRingEnd ℂ ζ * w) ^ 2 := by
    ring
  rw [hder_eq] at hq
  exact hq

theorem norm_deriv_mobius3 {ζ w : ℂ} (hζ : ‖ζ‖ ≤ 3) (h : ‖ζ‖ * ‖w‖ < 9) :
    ‖deriv (mobius3 ζ) w‖ = 9 * (9 - ‖ζ‖ ^ 2) / ‖(9 : ℂ) + starRingEnd ℂ ζ * w‖ ^ 2 := by
  rw [(hasDerivAt_mobius3 h).deriv, norm_div, norm_mul, norm_pow, show ‖(9 : ℂ)‖ = 9 by norm_num]
  have hconj : (9 : ℂ) - starRingEnd ℂ ζ * ζ = ((9 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.sq_norm, Complex.normSq_apply]
    · simp [-Complex.ofReal_pow, mul_comm]
  rw [hconj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg ζ])]

theorem contDiffOn_mobius3 {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    ContDiffOn ℂ 2 (mobius3 ζ) (Metric.ball 0 (9 / 2)) := by
  refine (contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)).div
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun w hw ↦ ?_
  rw [mem_ball_zero_iff] at hw
  exact mobius3_denom_ne_zero (by nlinarith [norm_nonneg ζ, norm_nonneg w])

private theorem integral_ball_mobius3_comp {ζ : ℂ} (hζ : ‖ζ‖ < 3) (F : ℂ → ℝ) :
    ∫ u in Metric.ball (0 : ℂ) 3, F u =
      ∫ w in Metric.ball (0 : ℂ) 3, ‖deriv (mobius3 ζ) w‖ ^ 2 * F (mobius3 ζ w) := by
  have himg := mobius3_image_ball hζ
  have hinj : InjOn (mobius3 ζ) (Metric.ball 0 3) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := mobius3_inv hζ (mem_ball_zero_iff.1 hw₁).le
    have h2 := mobius3_inv hζ (mem_ball_zero_iff.1 hw₂).le
    rw [← h1, heq, h2]
  have hfd : ∀ w ∈ Metric.ball (0 : ℂ) 3,
      HasFDerivWithinAt (mobius3 ζ) (fderiv ℝ (mobius3 ζ) w) (Metric.ball 0 3) w := fun w hw ↦ by
    have hprod : ‖ζ‖ * ‖w‖ < 9 := by
      have := mem_ball_zero_iff.1 hw; nlinarith [norm_nonneg ζ, norm_nonneg w]
    exact ((hasDerivAt_mobius3 hprod).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.congr_fderiv
      (((hasDerivAt_mobius3 hprod).hasFDerivAt.restrictScalars ℝ).fderiv).symm
  conv_lhs => rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    hfd hinj F]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have hprod : ‖ζ‖ * ‖w‖ < 9 := by
    have := mem_ball_zero_iff.1 hw; nlinarith [norm_nonneg ζ, norm_nonneg w]
  have hd := hasDerivAt_mobius3 hprod
  rw [det_fderiv_real_of_hasDerivAt hd, ← hd.deriv, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

private theorem log_mobius3_annulus_le {ζ u : ℂ} (hζ : ‖ζ‖ ≤ 2) (hu1 : 5 / 2 ≤ ‖u‖)
    (hu2 : ‖u‖ < 3) :
    Real.log (3 / ‖mobius3 (-ζ) u‖) ≤ 900 * Real.log (3 / ‖u‖) := by
  have hprod : ‖-ζ‖ * ‖u‖ < 9 := by rw [norm_neg]; nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hden_ge : 3 ≤ ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ := by
    have htri := norm_sub_norm_le (9 : ℂ) (-(starRingEnd ℂ (-ζ) * u))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_conj, norm_neg,
      show ‖(9 : ℂ)‖ = 9 by norm_num] at htri
    nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hden_le : ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ ≤ 15 := by
    calc ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖
        ≤ ‖(9 : ℂ)‖ + ‖starRingEnd ℂ (-ζ) * u‖ := norm_add_le _ _
      _ = 9 + ‖ζ‖ * ‖u‖ := by
          rw [show ‖(9 : ℂ)‖ = 9 by norm_num, norm_mul, Complex.norm_conj, norm_neg]
      _ ≤ 15 := by nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hdiff_ge : (1 / 2 : ℝ) ≤ ‖u + (-ζ)‖ := by
    have htri := norm_sub_norm_le u ζ
    rw [← sub_eq_add_neg]; linarith
  set s : ℝ := ‖mobius3 (-ζ) u‖
  have hs_ge : (3 / 10 : ℝ) ≤ s := by
    dsimp only [s, mobius3]
    rw [norm_div, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num, le_div_iff₀ (by linarith : (0 : ℝ) < _)]
    nlinarith
  have hs_pos : 0 < s := by linarith
  have hsq : 9 - s ^ 2 ≤ 9 * (9 - ‖u‖ ^ 2) := by
    dsimp only [s]
    rw [mobius3_norm_sq hprod, norm_neg]
    have hnum_le : 9 * (9 - ‖ζ‖ ^ 2) * (9 - ‖u‖ ^ 2) ≤ 81 * (9 - ‖u‖ ^ 2) := by
      have h9u : 0 ≤ 9 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      nlinarith [sq_nonneg ‖ζ‖]
    have hd_sq : 9 ≤ ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [show 0 ≤ 9 - ‖u‖ ^ 2 by nlinarith [norm_nonneg u]]
  have hlog_s : Real.log (3 / s) ≤ 50 * (9 - ‖u‖ ^ 2) := by
    have h1 : Real.log (3 / s) = (1 / 2) * Real.log (9 / s ^ 2) := by
      have hsq_eq : (9 : ℝ) / s ^ 2 = (3 / s) ^ 2 := by ring
      rw [hsq_eq, Real.log_pow]; norm_num; ring
    have h2 : Real.log (9 / s ^ 2) ≤ 9 / s ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (sq_pos_of_pos hs_pos))
    have h3 : (1 / 2) * (9 / s ^ 2 - 1) = (9 - s ^ 2) / (2 * s ^ 2) := by
      field_simp [hs_pos.ne']
    have h4 : (9 - s ^ 2) / (2 * s ^ 2) ≤ 50 * (9 - ‖u‖ ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have hs2 : (9 / 50 : ℝ) ≤ 2 * s ^ 2 := by nlinarith
      nlinarith [show 0 ≤ 9 - ‖u‖ ^ 2 by nlinarith [norm_nonneg u]]
    linarith
  have hlog_u : (9 - ‖u‖ ^ 2) / 18 ≤ Real.log (3 / ‖u‖) := by
    have hu_pos : 0 < ‖u‖ := by linarith
    have h1 : Real.log (3 / ‖u‖) = -(1 / 2) * Real.log (‖u‖ ^ 2 / 9) := by
      have heq : ‖u‖ ^ 2 / 9 = ((3 / ‖u‖) ^ 2)⁻¹ := by field_simp [hu_pos.ne']; ring
      rw [heq, Real.log_inv, Real.log_pow]; norm_num; ring
    have h2 : Real.log (‖u‖ ^ 2 / 9) ≤ ‖u‖ ^ 2 / 9 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hu_pos) (by norm_num))
    linarith
  linarith

private theorem log_mobius3_inner_le {ζ u : ℂ} (hζ : ‖ζ‖ ≤ 2) (hu : ‖u‖ < 5 / 2) (hne : u ≠ ζ) :
    0 ≤ Real.log (5 / ‖u - ζ‖) ∧ Real.log (3 / ‖mobius3 (-ζ) u‖) ≤ Real.log (5 / ‖u - ζ‖) := by
  have hsub_pos : 0 < ‖u - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hsub_le : ‖u - ζ‖ < 5 := by
    calc ‖u - ζ‖ ≤ ‖u‖ + ‖ζ‖ := norm_sub_le u ζ
      _ < 5 := by linarith
  have h5_ge : 1 ≤ 5 / ‖u - ζ‖ := (one_le_div hsub_pos).2 hsub_le.le
  refine ⟨Real.log_nonneg h5_ge, ?_⟩
  have hprod : ‖-ζ‖ * ‖u‖ < 9 := by rw [norm_neg]; nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hden_pos : 0 < ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ :=
    norm_pos_iff.2 (mobius3_denom_ne_zero hprod)
  have hden_le : ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ ≤ 15 := by
    calc ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖
        ≤ ‖(9 : ℂ)‖ + ‖starRingEnd ℂ (-ζ) * u‖ := norm_add_le _ _
      _ = 9 + ‖ζ‖ * ‖u‖ := by
          rw [show ‖(9 : ℂ)‖ = 9 by norm_num, norm_mul, Complex.norm_conj, norm_neg]
      _ ≤ 15 := by nlinarith [norm_nonneg ζ, norm_nonneg u]
  have hm_pos : 0 < ‖mobius3 (-ζ) u‖ := by
    unfold mobius3
    rw [norm_div, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num, ← sub_eq_add_neg]
    positivity
  refine Real.log_le_log (div_pos (by norm_num) hm_pos) ?_
  unfold mobius3
  rw [norm_div, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num, ← sub_eq_add_neg]
  rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hsub_pos]
  nlinarith

private theorem lintegral_five_div_norm_sub_le {r R : ℝ} (hR : 0 < R) {c : ℂ}
    (hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball c R) :
    ∫⁻ w in Metric.ball (0 : ℂ) r, ENNReal.ofReal (5 / ‖w - c‖) ≤
      ENNReal.ofReal (10 * Real.pi * R) := by
  have hcont_pol : Continuous Complex.polarCoord.symm :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  calc ∫⁻ w in Metric.ball (0 : ℂ) r, ENNReal.ofReal (5 / ‖w - c‖)
      ≤ ∫⁻ w in Metric.ball c R, ENNReal.ofReal (5 / ‖w - c‖) :=
        lintegral_mono_set hsub
    _ = ∫⁻ w in Metric.ball (0 : ℂ) R, ENNReal.ofReal (5 / ‖w‖) := by
        have h1 := MeasureTheory.lintegral_add_right_eq_self
          (fun w : ℂ ↦ (Metric.ball c R).indicator (fun z ↦ ENNReal.ofReal (5 / ‖z - c‖)) w)
          c (μ := volume)
        have hpre : (fun w : ℂ ↦ (Metric.ball c R).indicator
              (fun z ↦ ENNReal.ofReal (5 / ‖z - c‖)) (w + c)) =
            (Metric.ball (0 : ℂ) R).indicator (fun w ↦ ENNReal.ofReal (5 / ‖w‖)) := by
          funext w
          by_cases hw : w ∈ Metric.ball (0 : ℂ) R
          · have hw' : w + c ∈ Metric.ball c R := by
              simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right] using
                mem_ball_zero_iff.1 hw
            rw [indicator_of_mem hw', indicator_of_mem hw, add_sub_cancel_right]
          · have hw' : w + c ∉ Metric.ball c R := by
              simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right] using
                (mt mem_ball_zero_iff.2 hw)
            rw [indicator_of_notMem hw', indicator_of_notMem hw]
        rw [hpre, lintegral_indicator measurableSet_ball,
          lintegral_indicator measurableSet_ball] at h1
        exact h1.symm
    _ = ENNReal.ofReal (10 * Real.pi * R) := by
        rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
        have hset : polarCoord.target ∩ (Complex.polarCoord.symm ⁻¹' Metric.ball (0 : ℂ) R) =
            Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
          ext ⟨t, θ⟩
          simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff, Complex.norm_polarCoord_symm,
            polarCoord_target, mem_prod, mem_Ioi, mem_Ioo]
          constructor
          · rintro ⟨⟨ht, hθ⟩, hlt⟩; exact ⟨⟨ht, by rwa [abs_of_pos ht] at hlt⟩, hθ⟩
          · rintro ⟨⟨ht, hlt⟩, hθ⟩; exact ⟨⟨ht, hθ⟩, by rwa [abs_of_pos ht]⟩
        have hsm : (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
              (Metric.ball (0 : ℂ) R).indicator (fun w ↦ ENNReal.ofReal (5 / ‖w‖))
                (Complex.polarCoord.symm p)) =
            (Complex.polarCoord.symm ⁻¹' Metric.ball (0 : ℂ) R).indicator
              (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
                ENNReal.ofReal (5 / ‖Complex.polarCoord.symm p‖)) := by
          funext p
          by_cases hp : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R
          · rw [indicator_of_mem hp, indicator_of_mem (mem_preimage.2 hp), smul_eq_mul]
          · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ _ from hp), smul_zero]
        rw [hsm, setLIntegral_indicator (measurableSet_ball.preimage hcont_pol.measurable),
          inter_comm, hset]
        have hconst : ∀ p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal p.1 * ENNReal.ofReal (5 / ‖Complex.polarCoord.symm p‖) =
              ENNReal.ofReal 5 := fun p hp ↦ by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, ← ENNReal.ofReal_mul hp.1.1.le,
            mul_div_cancel₀ _ hp.1.1.ne']
        rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hconst,
          setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
        congr 1; ring

private theorem ae_ne_point_on_ball (r : ℝ) (c : ℂ) :
    ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : ℂ) r)), u ≠ c := by
  rw [ae_restrict_iff' measurableSet_ball]
  refine ae_iff.2 (measure_mono_null (fun a ha ↦ ?_) (measure_singleton c))
  push Not at ha
  exact ha.2

/-- **Riesz-potential upper bound on `B(0, 2)` and total Riesz mass bound on `B(0, 5/2)`**:
for `C²` subharmonic `h ≤ 0` on `closedBall 0 3` with `-M₁ ≤ h 0`, we have
`∫_{B(0, 5/2)} lap2D h ≤ (2π / log(6/5)) * M₁` and for every `ζ ∈ B(0, 2)`,
`-h ζ ≤ 981 * M₁ + (2π)⁻¹ ∫_{B(0, 5/2)} log(5 / ‖u - ζ‖) * lap2D h u`. -/
theorem disc_neg_le_riesz_potential {U : Set ℂ} {h : ℂ → ℝ} {M₁ : ℝ}
    (hU : IsOpen U) (hsub : closedBall (0 : ℂ) 3 ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall (0 : ℂ) 3, 0 ≤ lap2D h z)
    (hle0 : ∀ z ∈ closedBall (0 : ℂ) 3, h z ≤ 0)
    (h0 : -M₁ ≤ h 0) :
    (∫ u in Metric.ball (0 : ℂ) (5 / 2), lap2D h u ≤
        (2 * Real.pi / Real.log (6 / 5)) * M₁) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 2,
      -h ζ ≤ 981 * M₁ +
        (2 * Real.pi)⁻¹ * ∫ u in Metric.ball (0 : ℂ) (5 / 2),
          Real.log (5 / ‖u - ζ‖) * lap2D h u) := by
  have hlog65 : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hj0 := disc_centered_jensen hU (by norm_num : (0 : ℝ) < 3) hsub hh hΔ
  have hM3_le : discCircleMean h 3 ≤ 0 := by
    change (2 * Real.pi)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, h ((3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ 0
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have hcont3 : ContinuousOn (fun θ : ℝ ↦ h ((3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Icc (-Real.pi) Real.pi) :=
      hh.continuousOn.comp
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.ofRealCLM.continuous.mul continuous_const))).continuousOn
        fun θ _ ↦ hsub (mem_closedBall_zero_iff.2 (by
          change ‖(3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 3
          rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_exp_ofReal_mul_I, mul_one]))
    calc ∫ θ in (-Real.pi)..Real.pi, h ((3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        ≤ ∫ _θ in (-Real.pi)..Real.pi, (0 : ℝ) :=
          intervalIntegral.integral_mono_on hpi (hcont3.intervalIntegrable_of_Icc hpi)
            intervalIntegrable_const fun θ _ ↦ hle0 _ (by
              rw [mem_closedBall_zero_iff, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
                Complex.norm_exp_ofReal_mul_I, mul_one])
      _ = 0 := intervalIntegral.integral_zero
  have hriesz0 : (2 * Real.pi)⁻¹ *
      ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u ≤ M₁ := by
    linarith
  have hlap_cont : ContinuousOn (lap2D h) (closedBall (0 : ℂ) 3) :=
    (continuousOn_lap2D hU hh).mono hsub
  have hlap_int3 : IntegrableOn (lap2D h) (Metric.ball (0 : ℂ) 3) volume :=
    (hlap_cont.integrableOn_compact (isCompact_closedBall 0 3)).mono_set ball_subset_closedBall
  have hlap_int52 : IntegrableOn (lap2D h) (Metric.ball (0 : ℂ) (5 / 2)) volume :=
    hlap_int3.mono_set (ball_subset_ball (by norm_num))
  obtain ⟨ML, hML⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hlap_cont
  have hML' : ∀ u ∈ closedBall (0 : ℂ) 3, lap2D h u ≤ max ML 0 := fun u hu ↦ by
    have h1 : |lap2D h u| ≤ ML := by simpa only [Real.norm_eq_abs] using hML u hu
    exact (le_abs_self _).trans (h1.trans (le_max_left ML 0))
  have hlog0_int : IntegrableOn (fun u : ℂ ↦ Real.log (3 / ‖u‖) * lap2D h u)
      (Metric.ball (0 : ℂ) 3) volume := by
    have hlint : ∫⁻ u in Metric.ball (0 : ℂ) 3,
        ‖Real.log (3 / ‖u‖) * lap2D h u‖ₑ < ⊤ := by
      have hdom : ∀ u ∈ Metric.ball (0 : ℂ) 3,
          ‖Real.log (3 / ‖u‖) * lap2D h u‖ₑ ≤
            ENNReal.ofReal (max ML 0) * ENNReal.ofReal (5 / ‖u - 0‖) := fun u hu ↦ by
        rw [sub_zero, ← ENNReal.ofReal_mul (le_max_right ML 0), Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hu0 : u = 0
        · subst hu0; simp
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
          have hu_lt : ‖u‖ < 3 := mem_ball_zero_iff.1 hu
          have hlog_nn : 0 ≤ Real.log (3 / ‖u‖) :=
            Real.log_nonneg ((one_le_div hu_pos).2 hu_lt.le)
          have h35 : 3 / ‖u‖ ≤ 5 / ‖u‖ := div_le_div_of_nonneg_right (by norm_num) hu_pos.le
          have hlog_le : Real.log (3 / ‖u‖) ≤ 5 / ‖u‖ :=
            (Real.log_le_sub_one_of_pos (div_pos (by norm_num) hu_pos)).trans (by linarith)
          rw [abs_of_nonneg (mul_nonneg hlog_nn (hΔ u (ball_subset_closedBall hu)))]
          calc Real.log (3 / ‖u‖) * lap2D h u
              ≤ (5 / ‖u‖) * max ML 0 :=
                mul_le_mul hlog_le (hML' u (ball_subset_closedBall hu))
                  (hΔ u (ball_subset_closedBall hu)) (by positivity)
            _ = max ML 0 * (5 / ‖u‖) := mul_comm _ _
      calc ∫⁻ u in Metric.ball (0 : ℂ) 3, ‖Real.log (3 / ‖u‖) * lap2D h u‖ₑ
          ≤ ∫⁻ u in Metric.ball (0 : ℂ) 3,
              ENNReal.ofReal (max ML 0) * ENNReal.ofReal (5 / ‖u - 0‖) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hdom)
        _ = ENNReal.ofReal (max ML 0) *
              ∫⁻ u in Metric.ball (0 : ℂ) 3, ENNReal.ofReal (5 / ‖u - 0‖) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (max ML 0) * ENNReal.ofReal (10 * Real.pi * 3) := by
            gcongr; exact lintegral_five_div_norm_sub_le (by norm_num) Subset.rfl
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fun u : ℂ ↦ Real.log (3 / ‖u‖) * lap2D h u)
        (volume.restrict (Metric.ball (0 : ℂ) 3)) :=
      ((Real.measurable_log.comp (measurable_const.div measurable_norm)).aestronglyMeasurable).mul
        ((hlap_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    exact ⟨hmeas, hlint⟩
  have hmass : ∫ u in Metric.ball (0 : ℂ) (5 / 2), lap2D h u ≤
      (2 * Real.pi / Real.log (6 / 5)) * M₁ := by
    have h1 : Real.log (6 / 5) * ∫ u in Metric.ball (0 : ℂ) (5 / 2), lap2D h u ≤
        ∫ u in Metric.ball (0 : ℂ) (5 / 2), Real.log (3 / ‖u‖) * lap2D h u := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict (hlap_int52.const_mul _)
        (hlog0_int.mono_set (ball_subset_ball (by norm_num))) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_ne_point_on_ball (5 / 2) 0] with u hu hu0
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hu_lt : ‖u‖ < 5 / 2 := mem_ball_zero_iff.1 hu
      refine mul_le_mul_of_nonneg_right ?_
        (hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu)))
      refine Real.log_le_log (by norm_num) ?_
      rw [div_le_div_iff₀ (by norm_num) hu_pos]; linarith
    have h2 : ∫ u in Metric.ball (0 : ℂ) (5 / 2), Real.log (3 / ‖u‖) * lap2D h u ≤
        ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u := by
      refine setIntegral_mono_set hlog0_int ?_ (ball_subset_ball (by norm_num)).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
        exact mul_nonneg (Real.log_nonneg ((one_le_div hu_pos).2 (mem_ball_zero_iff.1 hu).le))
          (hΔ u (ball_subset_closedBall hu))
    have h3 : ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u ≤ 2 * Real.pi * M₁ := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u
          = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
              ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u) := by
            field_simp [h2pi.ne']
        _ ≤ (2 * Real.pi) * M₁ := mul_le_mul_of_nonneg_left hriesz0 h2pi.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog65]
    nlinarith
  refine ⟨hmass, fun ζ hζ ↦ ?_⟩
  have hζ2 : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.1 hζ).le
  have hζ3 : ‖ζ‖ < 3 := by linarith
  have hneg3 : ‖-ζ‖ < 3 := by rwa [norm_neg]
  let g : ℂ → ℝ := h ∘ mobius3 ζ
  let Ug : Set ℂ := Metric.ball (0 : ℂ) (9 / 2) ∩ mobius3 ζ ⁻¹' U
  have hUg : IsOpen Ug :=
    (contDiffOn_mobius3 hζ2).continuousOn.isOpen_inter_preimage isOpen_ball hU
  have hsub_g : closedBall (0 : ℂ) 3 ⊆ Ug := fun w hw ↦
    ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hw]),
      hsub (mobius3_mapsTo_closedBall hζ3 hw)⟩
  have hg_cd : ContDiffOn ℝ 2 g Ug :=
    hh.comp ((contDiffOn_mobius3 hζ2).restrict_scalars ℝ |>.mono inter_subset_left)
      (fun _ hw ↦ hw.2)
  have hg_lap (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 3) :
      lap2D g w = ‖deriv (mobius3 ζ) w‖ ^ 2 * lap2D h (mobius3 ζ w) :=
    lap2D_holomorphic_comp
      (hh.contDiffAt (hU.mem_nhds (hsub (mobius3_mapsTo_closedBall hζ3 hw))))
      ((contDiffOn_mobius3 hζ2).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hw]))))
  have hg_Δ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 3) : 0 ≤ lap2D g w := by
    rw [hg_lap w hw]
    exact mul_nonneg (sq_nonneg _) (hΔ _ (mobius3_mapsTo_closedBall hζ3 hw))
  have hjg := disc_centered_jensen hUg (by norm_num : (0 : ℝ) < 3) hsub_g hg_cd hg_Δ
  have harea_g := disc_areaMean_le_circleMean hUg (by norm_num : (0 : ℝ) < 3) hsub_g hg_cd hg_Δ
  have hg0 : g 0 = h ζ := by simp [g]
  have harea_lower : -81 * M₁ ≤ (Real.pi * 3 ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) 3, g w := by
    have hchg := integral_ball_mobius3_comp hneg3 g
    have hrew : ∫ u in Metric.ball (0 : ℂ) 3, ‖deriv (mobius3 (-ζ)) u‖ ^ 2 * g (mobius3 (-ζ) u) =
        ∫ u in Metric.ball (0 : ℂ) 3, ‖deriv (mobius3 (-ζ)) u‖ ^ 2 * h u := by
      refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
      dsimp only [g, Function.comp_apply]
      have hinv := mobius3_inv hneg3 (mem_ball_zero_iff.1 hu).le
      rw [neg_neg] at hinv; rw [hinv]
    rw [hchg, hrew]
    have hderiv_le : ∀ u ∈ Metric.ball (0 : ℂ) 3, ‖deriv (mobius3 (-ζ)) u‖ ^ 2 ≤ 81 := fun u hu ↦ by
      have hprod : ‖-ζ‖ * ‖u‖ < 9 := by
        rw [norm_neg]; nlinarith [mem_ball_zero_iff.1 hu, norm_nonneg ζ, norm_nonneg u]
      rw [norm_deriv_mobius3 (by rw [norm_neg]; linarith) hprod, norm_neg]
      have hden_ge : 3 ≤ ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ := by
        have htri := norm_sub_norm_le (9 : ℂ) (-(starRingEnd ℂ (-ζ) * u))
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_conj, norm_neg,
          show ‖(9 : ℂ)‖ = 9 by norm_num] at htri
        nlinarith [mem_ball_zero_iff.1 hu, norm_nonneg ζ, norm_nonneg u]
      have hle9 : 9 * (9 - ‖ζ‖ ^ 2) / ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ ^ 2 ≤ 9 := by
        rw [div_le_iff₀ (by nlinarith)]
        nlinarith [sq_nonneg ‖ζ‖]
      have hnn : 0 ≤ 9 * (9 - ‖ζ‖ ^ 2) / ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ ^ 2 := by
        have : 0 ≤ 9 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
        positivity
      nlinarith
    have hint_h : IntegrableOn h (Metric.ball (0 : ℂ) 3) volume :=
      ((hh.continuousOn.mono hsub).integrableOn_compact
        (isCompact_closedBall 0 3)).mono_set ball_subset_closedBall
    have hint_g : IntegrableOn (fun u : ℂ ↦ ‖deriv (mobius3 (-ζ)) u‖ ^ 2 * h u)
        (Metric.ball (0 : ℂ) 3) volume := by
      have hcont_d : ContinuousOn (fun u : ℂ ↦ ‖deriv (mobius3 (-ζ)) u‖ ^ 2)
          (closedBall (0 : ℂ) 3) := by
        have hcd := (contDiffOn_mobius3 (by rwa [norm_neg])).deriv_of_isOpen isOpen_ball
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        exact ((hcd.continuousOn.mono (closedBall_subset_ball (by norm_num))).norm.pow 2)
      exact ((hcont_d.mul (hh.continuousOn.mono hsub)).integrableOn_compact
        (isCompact_closedBall 0 3)).mono_set ball_subset_closedBall
    have hge81 : 81 * ∫ u in Metric.ball (0 : ℂ) 3, h u ≤
        ∫ u in Metric.ball (0 : ℂ) 3, ‖deriv (mobius3 (-ζ)) u‖ ^ 2 * h u := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_h.const_mul 81) hint_g measurableSet_ball fun u hu ↦ ?_
      have hu0 := hle0 u (ball_subset_closedBall hu)
      nlinarith [hderiv_le u hu]
    have hmv := disc_meanValue_le_zero hU (by norm_num : (0 : ℝ) < 3) hsub hh hΔ
    have hpi9 : (0 : ℝ) ≤ (Real.pi * 3 ^ 2)⁻¹ := by positivity
    calc -81 * M₁ = 81 * (-M₁) := by ring
      _ ≤ 81 * h 0 := by linarith
      _ ≤ 81 * ((Real.pi * 3 ^ 2)⁻¹ * ∫ u in Metric.ball (0 : ℂ) 3, h u) :=
          mul_le_mul_of_nonneg_left hmv (by norm_num)
      _ = (Real.pi * 3 ^ 2)⁻¹ * (81 * ∫ u in Metric.ball (0 : ℂ) 3, h u) := by ring
      _ ≤ (Real.pi * 3 ^ 2)⁻¹ *
            ∫ u in Metric.ball (0 : ℂ) 3, ‖deriv (mobius3 (-ζ)) u‖ ^ 2 * h u :=
          mul_le_mul_of_nonneg_left hge81 hpi9
  have hriesz_chg : ∫ w in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖w‖) * lap2D g w =
      ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u := by
    rw [integral_ball_mobius3_comp hζ3 (fun u ↦ Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u)]
    refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    rw [mobius3_inv hζ3 (mem_ball_zero_iff.1 hw).le, hg_lap w (ball_subset_closedBall hw)]
    ring
  let A : Set ℂ := Metric.ball (0 : ℂ) 3 \ Metric.ball (0 : ℂ) (5 / 2)
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hsplit_set : Metric.ball (0 : ℂ) 3 = Metric.ball (0 : ℂ) (5 / 2) ∪ A :=
    (union_sdiff_cancel (ball_subset_ball (by norm_num))).symm
  have hdisj : Disjoint (Metric.ball (0 : ℂ) (5 / 2)) A := disjoint_sdiff_self_right
  have hker_int_52 : IntegrableOn (fun u : ℂ ↦ Real.log (5 / ‖u - ζ‖) * lap2D h u)
      (Metric.ball (0 : ℂ) (5 / 2)) volume := by
    have hlint : ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
        ‖Real.log (5 / ‖u - ζ‖) * lap2D h u‖ₑ < ⊤ := by
      have hdom : ∀ u ∈ Metric.ball (0 : ℂ) (5 / 2),
          ‖Real.log (5 / ‖u - ζ‖) * lap2D h u‖ₑ ≤
            ENNReal.ofReal (max ML 0) * ENNReal.ofReal (5 / ‖u - ζ‖) := fun u hu ↦ by
        rw [← ENNReal.ofReal_mul (le_max_right ML 0), Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hne : u = ζ
        · subst hne; simp
        · have hsub_pos : 0 < ‖u - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
          have hlog_nn := (log_mobius3_inner_le hζ2 (mem_ball_zero_iff.1 hu) hne).1
          have hlog_le : Real.log (5 / ‖u - ζ‖) ≤ 5 / ‖u - ζ‖ :=
            (Real.log_le_sub_one_of_pos (div_pos (by norm_num) hsub_pos)).trans (by linarith)
          have hmem3 : u ∈ closedBall (0 : ℂ) 3 :=
            ball_subset_closedBall (ball_subset_ball (by norm_num) hu)
          have hΔu := hΔ u hmem3
          rw [abs_of_nonneg (mul_nonneg hlog_nn hΔu)]
          calc Real.log (5 / ‖u - ζ‖) * lap2D h u
              ≤ (5 / ‖u - ζ‖) * max ML 0 := mul_le_mul hlog_le (hML' u hmem3) hΔu (by positivity)
            _ = max ML 0 * (5 / ‖u - ζ‖) := mul_comm _ _
      have hsub5 : Metric.ball (0 : ℂ) (5 / 2) ⊆ Metric.ball ζ 5 := fun u hu ↦ by
        rw [mem_ball, dist_eq_norm]
        calc ‖u - ζ‖ ≤ ‖u‖ + ‖ζ‖ := norm_sub_le u ζ
          _ < 5 := by linarith [mem_ball_zero_iff.1 hu]
      calc ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2), ‖Real.log (5 / ‖u - ζ‖) * lap2D h u‖ₑ
          ≤ ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
              ENNReal.ofReal (max ML 0) * ENNReal.ofReal (5 / ‖u - ζ‖) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hdom)
        _ = ENNReal.ofReal (max ML 0) *
              ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2), ENNReal.ofReal (5 / ‖u - ζ‖) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (max ML 0) * ENNReal.ofReal (10 * Real.pi * 5) := by
            gcongr; exact lintegral_five_div_norm_sub_le (by norm_num) hsub5
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmeas : AEStronglyMeasurable (fun u : ℂ ↦ Real.log (5 / ‖u - ζ‖) * lap2D h u)
        (volume.restrict (Metric.ball (0 : ℂ) (5 / 2))) :=
      ((Real.measurable_log.comp (measurable_const.div
        (measurable_id.sub measurable_const).norm)).aestronglyMeasurable).mul
        ((hlap_cont.mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num)))).aestronglyMeasurable measurableSet_ball)
    exact ⟨hmeas, hlint⟩
  have hmob_meas : AEStronglyMeasurable (fun u : ℂ ↦ Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u)
      (volume.restrict (Metric.ball (0 : ℂ) 3)) := by
    have hm_cont : ContinuousOn (mobius3 (-ζ)) (Metric.ball (0 : ℂ) 3) :=
      (contDiffOn_mobius3 (by rwa [norm_neg])).continuousOn.mono (ball_subset_ball (by norm_num))
    exact ((Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.div
          (hm_cont.norm.aemeasurable measurableSet_ball))).aestronglyMeasurable).mul
      ((hlap_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  have hmob_int_52 : IntegrableOn (fun u : ℂ ↦ Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u)
      (Metric.ball (0 : ℂ) (5 / 2)) volume := by
    refine Integrable.mono' hker_int_52 (hmob_meas.mono_set (ball_subset_ball (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_point_on_ball (5 / 2) ζ] with u hu hne
    have hmem3 : u ∈ Metric.ball (0 : ℂ) 3 := ball_subset_ball (by norm_num) hu
    have hmb : ‖mobius3 (-ζ) u‖ < 3 := mem_ball_zero_iff.1 (mobius3_mapsTo_ball hneg3 hmem3)
    have hmb_pos : 0 < ‖mobius3 (-ζ) u‖ := by
      unfold mobius3
      have hprod : ‖-ζ‖ * ‖u‖ < 9 := by
        rw [norm_neg]; nlinarith [mem_ball_zero_iff.1 hmem3, norm_nonneg ζ, norm_nonneg u]
      have hd_pos : 0 < ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ :=
        norm_pos_iff.2 (mobius3_denom_ne_zero hprod)
      rw [norm_div, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num, ← sub_eq_add_neg]
      exact div_pos (mul_pos (by norm_num) (norm_pos_iff.2 (sub_ne_zero.2 hne))) hd_pos
    have hΔu := hΔ u (ball_subset_closedBall hmem3)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.log_nonneg ((one_le_div hmb_pos).2 hmb.le)) hΔu)]
    exact mul_le_mul_of_nonneg_right
      (log_mobius3_inner_le hζ2 (mem_ball_zero_iff.1 hu) hne).2 hΔu
  have hmob_int_A : IntegrableOn (fun u : ℂ ↦ Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u)
      A volume := by
    refine Integrable.mono' ((hlog0_int.mono_set sdiff_subset).const_mul 900)
      (hmob_meas.mono_set sdiff_subset) ?_
    filter_upwards [ae_restrict_mem hA_meas] with u hu
    have hu1 : 5 / 2 ≤ ‖u‖ := not_lt.1 (by simpa only [mem_ball_zero_iff] using hu.2)
    have hu2 : ‖u‖ < 3 := mem_ball_zero_iff.1 hu.1
    have hmb : ‖mobius3 (-ζ) u‖ < 3 := mem_ball_zero_iff.1 (mobius3_mapsTo_ball hneg3 hu.1)
    have hne : u ≠ ζ := fun heq ↦ by subst heq; linarith
    have hmb_pos : 0 < ‖mobius3 (-ζ) u‖ := by
      unfold mobius3
      have hprod : ‖-ζ‖ * ‖u‖ < 9 := by rw [norm_neg]; nlinarith [norm_nonneg ζ, norm_nonneg u]
      have hd_pos : 0 < ‖(9 : ℂ) + starRingEnd ℂ (-ζ) * u‖ :=
        norm_pos_iff.2 (mobius3_denom_ne_zero hprod)
      rw [norm_div, norm_mul, show ‖(9 : ℂ)‖ = 9 by norm_num, ← sub_eq_add_neg]
      exact div_pos (mul_pos (by norm_num) (norm_pos_iff.2 (sub_ne_zero.2 hne))) hd_pos
    have hΔu := hΔ u (ball_subset_closedBall hu.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.log_nonneg ((one_le_div hmb_pos).2 hmb.le)) hΔu)]
    calc Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u
        ≤ (900 * Real.log (3 / ‖u‖)) * lap2D h u :=
          mul_le_mul_of_nonneg_right (log_mobius3_annulus_le hζ2 hu1 hu2) hΔu
      _ = 900 * (Real.log (3 / ‖u‖) * lap2D h u) := by ring
  have hpart_52 : ∫ u in Metric.ball (0 : ℂ) (5 / 2),
        Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u ≤
      ∫ u in Metric.ball (0 : ℂ) (5 / 2), Real.log (5 / ‖u - ζ‖) * lap2D h u := by
    refine setIntegral_mono_ae_restrict hmob_int_52 hker_int_52 ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_point_on_ball (5 / 2) ζ] with u hu hne
    exact mul_le_mul_of_nonneg_right
      (log_mobius3_inner_le hζ2 (mem_ball_zero_iff.1 hu) hne).2
      (hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu)))
  have hpart_A : (2 * Real.pi)⁻¹ *
      ∫ u in A, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u ≤ 900 * M₁ := by
    have hA_le : ∫ u in A, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u ≤
        900 * ∫ u in A, Real.log (3 / ‖u‖) * lap2D h u := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hmob_int_A ((hlog0_int.mono_set sdiff_subset).const_mul 900)
        hA_meas fun u hu ↦ ?_
      have hu1 : 5 / 2 ≤ ‖u‖ := not_lt.1 (by simpa only [mem_ball_zero_iff] using hu.2)
      have hu2 : ‖u‖ < 3 := mem_ball_zero_iff.1 hu.1
      have hΔu := hΔ u (ball_subset_closedBall hu.1)
      calc Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u
          ≤ (900 * Real.log (3 / ‖u‖)) * lap2D h u :=
            mul_le_mul_of_nonneg_right (log_mobius3_annulus_le hζ2 hu1 hu2) hΔu
        _ = 900 * (Real.log (3 / ‖u‖) * lap2D h u) := by ring
    have hA_sub : ∫ u in A, Real.log (3 / ‖u‖) * lap2D h u ≤
        ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u := by
      refine setIntegral_mono_set hlog0_int ?_ sdiff_subset.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
        exact mul_nonneg (Real.log_nonneg ((one_le_div hu_pos).2 (mem_ball_zero_iff.1 hu).le))
          (hΔ u (ball_subset_closedBall hu))
    calc (2 * Real.pi)⁻¹ * ∫ u in A, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u
        ≤ (2 * Real.pi)⁻¹ * (900 * ∫ u in Metric.ball (0 : ℂ) 3,
            Real.log (3 / ‖u‖) * lap2D h u) := by
          gcongr; exact hA_le.trans (mul_le_mul_of_nonneg_left hA_sub (by norm_num))
      _ = 900 * ((2 * Real.pi)⁻¹ *
            ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖u‖) * lap2D h u) := by ring
      _ ≤ 900 * M₁ := mul_le_mul_of_nonneg_left hriesz0 (by norm_num)
  have hsplit_int : ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u =
      (∫ u in Metric.ball (0 : ℂ) (5 / 2), Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u) +
        (∫ u in A, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u) := by
    rw [hsplit_set, setIntegral_union hdisj hA_meas hmob_int_52 hmob_int_A]
  have h2pi_nn : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hstep1 : -h ζ ≤ 81 * M₁ + (2 * Real.pi)⁻¹ *
      ∫ u in Metric.ball (0 : ℂ) 3, Real.log (3 / ‖mobius3 (-ζ) u‖) * lap2D h u := by
    rw [← hriesz_chg, ← hg0]; linarith
  rw [hsplit_int, mul_add] at hstep1
  have hpart_52' := mul_le_mul_of_nonneg_left hpart_52 h2pi_nn
  linarith

/-- **1D complex disc exponential integrability**:
for any `C²` subharmonic `h ≤ 0` on `closedBall 0 3` with `-M₁ ≤ h 0` (`M₁ ≥ 0`), and any
`0 ≤ α ≤ Real.log (6 / 5) / (M₁ + 1)`,
`∫ ζ in Metric.ball 0 2, Real.exp (-α * h ζ) ≤ 50 * Real.pi * Real.exp (981 * Real.log (6 / 5))`. -/
theorem disc_exp_integral_le {U : Set ℂ} {h : ℂ → ℝ} {M₁ α : ℝ}
    (hU : IsOpen U) (hsub : closedBall (0 : ℂ) 3 ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ z ∈ closedBall (0 : ℂ) 3, 0 ≤ lap2D h z)
    (hle0 : ∀ z ∈ closedBall (0 : ℂ) 3, h z ≤ 0)
    (hM₁ : 0 ≤ M₁) (h0 : -M₁ ≤ h 0) (hα0 : 0 ≤ α) (hα : α ≤ Real.log (6 / 5) / (M₁ + 1)) :
    ∫ ζ in Metric.ball (0 : ℂ) 2, Real.exp (-α * h ζ) ≤
      50 * Real.pi * Real.exp (981 * Real.log (6 / 5)) := by
  have hlog65 : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hαM₁ : α * M₁ ≤ Real.log (6 / 5) := by
    calc α * M₁ ≤ (Real.log (6 / 5) / (M₁ + 1)) * M₁ := mul_le_mul_of_nonneg_right hα hM₁
      _ = Real.log (6 / 5) * (M₁ / (M₁ + 1)) := by ring
      _ ≤ Real.log (6 / 5) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2
          (by linarith)) hlog65.le
      _ = Real.log (6 / 5) := mul_one _
  have ⟨hmass, hriesz⟩ := disc_neg_le_riesz_potential hU hsub hh hΔ hle0 h0
  set μ_val : ℝ := ∫ u in Metric.ball (0 : ℂ) (5 / 2), lap2D h u
  have hlap_cont : ContinuousOn (lap2D h) (closedBall (0 : ℂ) 3) :=
    (continuousOn_lap2D hU hh).mono hsub
  have hlap_int52 : IntegrableOn (lap2D h) (Metric.ball (0 : ℂ) (5 / 2)) volume :=
    ((hlap_cont.integrableOn_compact (isCompact_closedBall 0 3)).mono_set
      ball_subset_closedBall).mono_set (ball_subset_ball (by norm_num))
  have hμ_nn : 0 ≤ μ_val := setIntegral_nonneg measurableSet_ball fun u hu ↦
    hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
  have hexp_int2 : IntegrableOn (fun ζ : ℂ ↦ Real.exp (-α * h ζ))
      (Metric.ball (0 : ℂ) 2) volume :=
    ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hh.continuousOn.mono
        ((closedBall_subset_closedBall (by norm_num)).trans hsub)))).integrableOn_compact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hae0 : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : ℂ) (5 / 2))), lap2D h u = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
          hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu)))
        hlap_int52).1 hμ0.symm
    have hpt : ∀ ζ ∈ Metric.ball (0 : ℂ) 2,
        Real.exp (-α * h ζ) ≤ Real.exp (981 * Real.log (6 / 5)) := fun ζ hζ ↦ by
      have h0int : ∫ u in Metric.ball (0 : ℂ) (5 / 2), Real.log (5 / ‖u - ζ‖) * lap2D h u = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hae0.mono fun u hu ↦ by simp [hu]),
          integral_zero]
      have hle := hriesz ζ hζ
      rw [h0int, mul_zero, add_zero] at hle
      refine Real.exp_le_exp.mpr ?_
      calc -α * h ζ = α * (-h ζ) := by ring
        _ ≤ α * (981 * M₁) := mul_le_mul_of_nonneg_left hle hα0
        _ = 981 * (α * M₁) := by ring
        _ ≤ 981 * Real.log (6 / 5) := by linarith
    have hvol2 : (volume (Metric.ball (0 : ℂ) 2)).toReal = 4 * Real.pi := by
      have h1 : ∫ _ζ in Metric.ball (0 : ℂ) 2, (1 : ℝ) = 4 * Real.pi := by
        rw [integral_ball_eq_polar (by norm_num : (0 : ℝ) < 2)
          ((continuousOn_fst.mul continuousOn_const).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc) |>.mono_set
            (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
        simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one]
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
      exact h1
    calc ∫ ζ in Metric.ball (0 : ℂ) 2, Real.exp (-α * h ζ)
        ≤ ∫ _ζ in Metric.ball (0 : ℂ) 2, Real.exp (981 * Real.log (6 / 5)) :=
          setIntegral_mono_on hexp_int2 (integrableOn_const (by finiteness)) measurableSet_ball hpt
      _ = (volume (Metric.ball (0 : ℂ) 2)).toReal * Real.exp (981 * Real.log (6 / 5)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = 4 * Real.pi * Real.exp (981 * Real.log (6 / 5)) := by rw [hvol2]
      _ ≤ 50 * Real.pi * Real.exp (981 * Real.log (6 / 5)) := by
          have : 0 < Real.pi * Real.exp (981 * Real.log (6 / 5)) := by positivity
          linarith
  · let p : ℝ := α * μ_val / (2 * Real.pi)
    have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
    have hp_le1 : p ≤ 1 := by
      dsimp only [p]
      rw [div_le_one (by positivity)]
      calc α * μ_val ≤ α * ((2 * Real.pi / Real.log (6 / 5)) * M₁) :=
            mul_le_mul_of_nonneg_left hmass hα0
        _ = (2 * Real.pi / Real.log (6 / 5)) * (α * M₁) := by ring
        _ ≤ (2 * Real.pi / Real.log (6 / 5)) * Real.log (6 / 5) :=
            mul_le_mul_of_nonneg_left hαM₁ (by positivity)
        _ = 2 * Real.pi := div_mul_cancel₀ _ hlog65.ne'
    let μ_res : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) (5 / 2))
    let dens : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (lap2D h u)
    let ν : Measure ℂ := μ_res.withDensity dens
    have hdens_aem : AEMeasurable dens μ_res :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hlap_cont.mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num)))).aemeasurable measurableSet_ball)
    have hdens_lt : ∀ᵐ u ∂μ_res, dens u < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hν_univ : ν Set.univ = ENNReal.ofReal μ_val := by
      dsimp only [ν, μ_res, dens]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hlap_int52
          (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
            hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu)))]
    have hν0 : ν Set.univ ≠ 0 := by
      rw [hν_univ]; exact (ENNReal.ofReal_pos.2 hμ_pos).ne'
    have hν_top : ν Set.univ ≠ ⊤ := by
      rw [hν_univ]; exact ENNReal.ofReal_ne_top
    obtain ⟨ML, hML⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hlap_cont
    have hML_le : ∀ u ∈ Metric.ball (0 : ℂ) (5 / 2), lap2D h u ≤ max ML 0 := fun u hu ↦ by
      have h1 : |lap2D h u| ≤ ML := by
        simpa only [Real.norm_eq_abs] using
          hML u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
      exact (le_abs_self _).trans (h1.trans (le_max_left ML 0))
    set C₀ : ℝ := Real.exp (981 * Real.log (6 / 5)) * μ_val⁻¹
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hpt_lin (ζ : ℂ) (hζ : ζ ∈ Metric.ball (0 : ℂ) 2) :
        ENNReal.ofReal (Real.exp (-α * h ζ)) ≤
          ENNReal.ofReal C₀ * ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
            ENNReal.ofReal ((5 / ‖u - ζ‖) * lap2D h u) := by
      have hζ2 : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.1 hζ).le
      let f : ℂ → ℝ := fun u ↦ p * Real.log (5 / ‖u - ζ‖)
      have hsub5 : Metric.ball (0 : ℂ) (5 / 2) ⊆ Metric.ball ζ 5 := fun u hu ↦ by
        rw [mem_ball, dist_eq_norm]
        calc ‖u - ζ‖ ≤ ‖u‖ + ‖ζ‖ := norm_sub_le u ζ
          _ < 5 := by linarith [mem_ball_zero_iff.1 hu]
      have hfive_int : Integrable (fun u : ℂ ↦ (5 / ‖u - ζ‖) * lap2D h u) μ_res := by
        have hmeas : AEStronglyMeasurable (fun u : ℂ ↦ (5 / ‖u - ζ‖) * lap2D h u) μ_res :=
          ((measurable_const.div
            (measurable_id.sub measurable_const).norm).aestronglyMeasurable).mul
            ((hlap_cont.mono (ball_subset_closedBall.trans
              (closedBall_subset_closedBall (by norm_num)))).aestronglyMeasurable
              measurableSet_ball)
        refine ⟨hmeas, ?_⟩
        have hdom : ∀ u ∈ Metric.ball (0 : ℂ) (5 / 2),
            ‖(5 / ‖u - ζ‖) * lap2D h u‖ₑ ≤
              ENNReal.ofReal (max ML 0) * ENNReal.ofReal (5 / ‖u - ζ‖) := fun u hu ↦ by
          rw [← ENNReal.ofReal_mul (le_max_right ML 0), Real.eNorm_eq_ofReal_abs]
          have hΔu := hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (norm_nonneg _)) hΔu)]
          calc (5 / ‖u - ζ‖) * lap2D h u ≤ (5 / ‖u - ζ‖) * max ML 0 :=
                mul_le_mul_of_nonneg_left (hML_le u hu) (div_nonneg (by norm_num) (norm_nonneg _))
            _ = max ML 0 * (5 / ‖u - ζ‖) := mul_comm _ _
        calc ∫⁻ u, ‖(5 / ‖u - ζ‖) * lap2D h u‖ₑ ∂μ_res
            ≤ ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
                ENNReal.ofReal (max ML 0) * ENNReal.ofReal (5 / ‖u - ζ‖) :=
              lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hdom)
          _ = ENNReal.ofReal (max ML 0) *
                ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2), ENNReal.ofReal (5 / ‖u - ζ‖) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (max ML 0) * ENNReal.ofReal (10 * Real.pi * 5) := by
              gcongr; exact lintegral_five_div_norm_sub_le (by norm_num) hsub5
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hneζ : ∀ᵐ u ∂μ_res, u ≠ ζ := ae_ne_point_on_ball (5 / 2) ζ
      have hdens_toReal : ∀ᵐ u ∂μ_res, (dens u).toReal = lap2D h u :=
        ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
          ENNReal.toReal_ofReal (hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu)))
      have hf_int_ν : IntegrableOn f Set.univ ν := by
        rw [integrableOn_univ]
        refine (integrable_withDensity_iff_integrable_smul₀' hdens_aem hdens_lt).2 ?_
        have hmeas_f : AEStronglyMeasurable (fun u ↦ (dens u).toReal • f u) μ_res :=
          (hdens_aem.ennreal_toReal.aestronglyMeasurable).smul
            ((measurable_const.mul (Real.measurable_log.comp (measurable_const.div
              (measurable_id.sub measurable_const).norm))).aestronglyMeasurable)
        refine hfive_int.mono' hmeas_f ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, hneζ, hdens_toReal] with u hu hne htr
        rw [smul_eq_mul, htr, Real.norm_eq_abs]
        have hsub_pos : 0 < ‖u - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        have hlog_nn := (log_mobius3_inner_le hζ2 (mem_ball_zero_iff.1 hu) hne).1
        have hlog_le : Real.log (5 / ‖u - ζ‖) ≤ 5 / ‖u - ζ‖ :=
          (Real.log_le_sub_one_of_pos (div_pos (by norm_num) hsub_pos)).trans (by linarith)
        have hΔu := hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
        have hf_nn : 0 ≤ f u := mul_nonneg hp_nn hlog_nn
        rw [abs_of_nonneg (mul_nonneg hΔu hf_nn)]
        calc lap2D h u * (p * Real.log (5 / ‖u - ζ‖))
            ≤ lap2D h u * (1 * (5 / ‖u - ζ‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hp_le1 hlog_le hlog_nn zero_le_one) hΔu
          _ = (5 / ‖u - ζ‖) * lap2D h u := by ring
      have hexp_f_int_ν : IntegrableOn (Real.exp ∘ f) Set.univ ν := by
        rw [integrableOn_univ]
        refine (integrable_withDensity_iff_integrable_smul₀' hdens_aem hdens_lt).2 ?_
        have hmeas_ef : AEStronglyMeasurable (fun u ↦ (dens u).toReal • (Real.exp ∘ f) u) μ_res :=
          (hdens_aem.ennreal_toReal.aestronglyMeasurable).smul
            ((Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp
              (measurable_const.div
                (measurable_id.sub measurable_const).norm)))).aestronglyMeasurable)
        refine hfive_int.mono' hmeas_ef ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, hneζ, hdens_toReal] with u hu hne htr
        rw [smul_eq_mul, htr, Function.comp_apply, Real.norm_eq_abs]
        have hsub_pos : 0 < ‖u - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        have hlog_nn := (log_mobius3_inner_le hζ2 (mem_ball_zero_iff.1 hu) hne).1
        have hΔu := hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
        have hexp_le : Real.exp (f u) ≤ 5 / ‖u - ζ‖ := by
          calc Real.exp (p * Real.log (5 / ‖u - ζ‖))
              ≤ Real.exp (Real.log (5 / ‖u - ζ‖)) := Real.exp_le_exp.mpr (by nlinarith)
            _ = 5 / ‖u - ζ‖ := Real.exp_log (div_pos (by norm_num) hsub_pos)
        rw [abs_of_nonneg (mul_nonneg hΔu (Real.exp_pos _).le)]
        calc lap2D h u * Real.exp (f u) ≤ lap2D h u * (5 / ‖u - ζ‖) :=
              mul_le_mul_of_nonneg_left hexp_le hΔu
          _ = (5 / ‖u - ζ‖) * lap2D h u := mul_comm _ _
      have hjensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn
        isClosed_univ hν0 hν_top (ae_of_all _ fun _ ↦ mem_univ _) hf_int_ν hexp_f_int_ν
      have havg_f : ⨍ u in Set.univ, f u ∂ν =
          α * ((2 * Real.pi)⁻¹ * ∫ u in Metric.ball (0 : ℂ) (5 / 2),
            Real.log (5 / ‖u - ζ‖) * lap2D h u) := by
        rw [setAverage_eq, Measure.restrict_univ, Measure.real_def, hν_univ,
          ENNReal.toReal_ofReal hμ_pos.le, smul_eq_mul,
          integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hdens_lt]
        have hcongr : ∫ u, (dens u).toReal • f u ∂μ_res =
            p * ∫ u in Metric.ball (0 : ℂ) (5 / 2), Real.log (5 / ‖u - ζ‖) * lap2D h u := by
          rw [← integral_const_mul]
          refine integral_congr_ae (hdens_toReal.mono fun u htr ↦ ?_)
          dsimp only; rw [smul_eq_mul, htr]; dsimp only [f]; ring
        rw [hcongr]
        dsimp only [p]
        field_simp [hμ_pos.ne', Real.pi_ne_zero]
      have havg_ef : ⨍ u in Set.univ, Real.exp (f u) ∂ν ≤
          μ_val⁻¹ * ∫ u in Metric.ball (0 : ℂ) (5 / 2), (5 / ‖u - ζ‖) * lap2D h u := by
        rw [setAverage_eq, Measure.restrict_univ, Measure.real_def, hν_univ,
          ENNReal.toReal_ofReal hμ_pos.le, smul_eq_mul,
          integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hdens_lt]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hμ_pos.le)
        refine integral_mono_ae
          ((integrable_withDensity_iff_integrable_smul₀' hdens_aem hdens_lt).1
            (integrableOn_univ.1 hexp_f_int_ν))
          hfive_int ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, hneζ, hdens_toReal] with u hu hne htr
        rw [smul_eq_mul, htr]
        have hsub_pos : 0 < ‖u - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        have hlog_nn := (log_mobius3_inner_le hζ2 (mem_ball_zero_iff.1 hu) hne).1
        have hΔu := hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
        have hexp_le : Real.exp (f u) ≤ 5 / ‖u - ζ‖ := by
          calc Real.exp (p * Real.log (5 / ‖u - ζ‖))
              ≤ Real.exp (Real.log (5 / ‖u - ζ‖)) := Real.exp_le_exp.mpr (by nlinarith)
            _ = 5 / ‖u - ζ‖ := Real.exp_log (div_pos (by norm_num) hsub_pos)
        calc lap2D h u * Real.exp (f u) ≤ lap2D h u * (5 / ‖u - ζ‖) :=
              mul_le_mul_of_nonneg_left hexp_le hΔu
          _ = (5 / ‖u - ζ‖) * lap2D h u := mul_comm _ _
      have hle_exp : -α * h ζ ≤ 981 * Real.log (6 / 5) + ⨍ u in Set.univ, f u ∂ν := by
        rw [havg_f]
        have h1 := mul_le_mul_of_nonneg_left (hriesz ζ hζ) hα0
        linarith
      have hpt_real : Real.exp (-α * h ζ) ≤ C₀ *
          ∫ u in Metric.ball (0 : ℂ) (5 / 2), (5 / ‖u - ζ‖) * lap2D h u := by
        calc Real.exp (-α * h ζ)
            ≤ Real.exp (981 * Real.log (6 / 5) + ⨍ u in Set.univ, f u ∂ν) :=
              Real.exp_le_exp.mpr hle_exp
          _ = Real.exp (981 * Real.log (6 / 5)) * Real.exp (⨍ u in Set.univ, f u ∂ν) :=
              Real.exp_add _ _
          _ ≤ Real.exp (981 * Real.log (6 / 5)) * (⨍ u in Set.univ, Real.exp (f u) ∂ν) :=
              mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le
          _ ≤ Real.exp (981 * Real.log (6 / 5)) *
                (μ_val⁻¹ * ∫ u in Metric.ball (0 : ℂ) (5 / 2), (5 / ‖u - ζ‖) * lap2D h u) :=
              mul_le_mul_of_nonneg_left havg_ef (Real.exp_pos _).le
          _ = C₀ * ∫ u in Metric.ball (0 : ℂ) (5 / 2), (5 / ‖u - ζ‖) * lap2D h u := by
              dsimp only [C₀]; ring
      have h1 := ENNReal.ofReal_le_ofReal hpt_real
      rw [ENNReal.ofReal_mul hC₀_nn, ofReal_integral_eq_lintegral_ofReal hfive_int
        (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
          mul_nonneg (div_nonneg (by norm_num) (norm_nonneg _))
            (hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))))] at h1
      exact h1
    have hmeas_prod : AEMeasurable
        (fun q : ℂ × ℂ ↦ ENNReal.ofReal ((5 / ‖q.2 - q.1‖) * lap2D h q.2))
        ((volume.restrict (Metric.ball (0 : ℂ) 2)).prod
          (volume.restrict (Metric.ball (0 : ℂ) (5 / 2)))) := by
      have hm1 : Measurable (fun q : ℂ × ℂ ↦ 5 / ‖q.2 - q.1‖) :=
        measurable_const.div (measurable_snd.sub measurable_fst).norm
      have hm2 : AEMeasurable (fun q : ℂ × ℂ ↦ lap2D h q.2)
          ((volume.restrict (Metric.ball (0 : ℂ) 2)).prod
            (volume.restrict (Metric.ball (0 : ℂ) (5 / 2)))) :=
        ((hlap_cont.mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num)))).aemeasurable measurableSet_ball).comp_snd
      exact ENNReal.measurable_ofReal.comp_aemeasurable (hm1.aemeasurable.mul hm2)
    have hlin_bound : ∫⁻ ζ in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (Real.exp (-α * h ζ)) ≤
        ENNReal.ofReal (50 * Real.pi * Real.exp (981 * Real.log (6 / 5))) := by
      calc ∫⁻ ζ in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (Real.exp (-α * h ζ))
          ≤ ∫⁻ ζ in Metric.ball (0 : ℂ) 2,
              ENNReal.ofReal C₀ * ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
                ENNReal.ofReal ((5 / ‖u - ζ‖) * lap2D h u) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball hpt_lin)
        _ = ENNReal.ofReal C₀ * ∫⁻ ζ in Metric.ball (0 : ℂ) 2,
              ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
                ENNReal.ofReal ((5 / ‖u - ζ‖) * lap2D h u) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal C₀ * ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
              ∫⁻ ζ in Metric.ball (0 : ℂ) 2,
                ENNReal.ofReal ((5 / ‖u - ζ‖) * lap2D h u) := by
            rw [lintegral_lintegral_swap hmeas_prod]
        _ ≤ ENNReal.ofReal C₀ * ∫⁻ u in Metric.ball (0 : ℂ) (5 / 2),
              ENNReal.ofReal (lap2D h u) * ENNReal.ofReal (10 * Real.pi * 5) := by
            refine mul_le_mul' le_rfl
              (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦ ?_))
            have hΔu := hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
            have hsub5 : Metric.ball (0 : ℂ) 2 ⊆ Metric.ball u 5 := fun ζ hζ ↦ by
              rw [mem_ball, dist_eq_norm]
              calc ‖ζ - u‖ ≤ ‖ζ‖ + ‖u‖ := norm_sub_le ζ u
                _ < 5 := by linarith [mem_ball_zero_iff.1 hζ, mem_ball_zero_iff.1 hu]
            have hmul_eq : ∀ ζ : ℂ, ENNReal.ofReal ((5 / ‖u - ζ‖) * lap2D h u) =
                ENNReal.ofReal (lap2D h u) * ENNReal.ofReal (5 / ‖ζ - u‖) := fun ζ ↦ by
              rw [norm_sub_rev u ζ, mul_comm, ENNReal.ofReal_mul hΔu]
            simp_rw [hmul_eq]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl (lintegral_five_div_norm_sub_le (by norm_num) hsub5)
        _ = ENNReal.ofReal C₀ * (ENNReal.ofReal μ_val * ENNReal.ofReal (10 * Real.pi * 5)) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal hlap_int52
                (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
                  hΔ u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu)))]
        _ = ENNReal.ofReal (50 * Real.pi * Real.exp (981 * Real.log (6 / 5))) := by
            rw [← ENNReal.ofReal_mul hμ_pos.le, ← ENNReal.ofReal_mul hC₀_nn]
            congr 1; dsimp only [C₀]; field_simp [hμ_pos.ne']; ring
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [ofReal_integral_eq_lintegral_ofReal hexp_int2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact hlin_bound

end MobiusAndExpIntegrability

end BandoMabuchi
end TauCeti

end
