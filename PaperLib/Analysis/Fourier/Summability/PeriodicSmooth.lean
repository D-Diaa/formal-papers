/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.Fourier.AbsFourierSeries
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Fourier Summability and Pointwise Inversion for `2π`-Periodic `C¹` and `C²` Functions

This module specializes the general periodic absolute-convergence and Fourier-inversion theory of
`PaperLib.Analysis.Fourier.AbsFourierSeries` to continuously differentiable (`C¹`) and twice
continuously differentiable (`C²`) `2π`-periodic complex-valued functions on `ℝ`, expressed directly
in terms of Mathlib's `fourierCoeffOn Real.two_pi_pos`.

## Main declarations

* `PaperLib.Fourier.summable_natAbs_mul_sq_fourierCoeffOn`: weighted Fourier energy summability
  `∑ k, |k|^2 * ‖c_k(F)‖^2 < ∞` for `2π`-periodic `C¹` functions.
* `PaperLib.Fourier.summable_fourierCoeffOn_contDiff`: absolute summability
  `Summable (fourierCoeffOn Real.two_pi_pos F)` for `2π`-periodic `C¹` functions.
* `PaperLib.Fourier.hasSum_fourierCoeffOn_of_contDiff`: pointwise unconditional Fourier inversion
  `F t = ∑' k, c_k(F) * exp (I * k * t)` for `2π`-periodic `C¹` functions.
* `PaperLib.Fourier.summable_natAbs_mul_norm_fourierCoeffOn_contDiff_two`: first-moment Fourier
  summability `∑ k, |k| * ‖c_k(F)‖ < ∞` for `2π`-periodic `C²` functions.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval Real

namespace PaperLib.Fourier

open FourierSeries

private lemma contDiff_one_periodic_integral_rep {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) :
    Continuous (deriv F) ∧
      AEStronglyMeasurable (deriv F) (volume.restrict (Ioc 0 (2 * Real.pi))) ∧
      BddAbove ((fun t ↦ ‖deriv F t‖) '' Icc 0 (2 * Real.pi)) ∧
      (∀ t ∈ Icc 0 (2 * Real.pi), F t - F 0 = ∫ s in (0 : ℝ)..t, deriv F s) := by
  have hderiv_cont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  refine ⟨hderiv_cont, hderiv_cont.aestronglyMeasurable,
    (isCompact_Icc.image hderiv_cont.norm).bddAbove, fun t _ ↦ ?_⟩
  have hhas : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (deriv F x) x := fun x _ ↦
    (hF.differentiable one_ne_zero x).hasDerivAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas
    (hderiv_cont.intervalIntegrable _ _)).symm

/-- For a `2π`-periodic `C¹` function `F : ℝ → ℂ`, the weighted Fourier energy
`∑ k : ℤ, k^2 * ‖c_k‖^2` is summable. -/
theorem summable_natAbs_mul_sq_fourierCoeffOn {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    Summable fun k : ℤ ↦ ((k.natAbs : ℝ) ^ 2) * ‖fourierCoeffOn Real.two_pi_pos F k‖ ^ 2 := by
  obtain ⟨hderiv_cont, hψm, hbdd, hint⟩ := contDiff_one_periodic_integral_rep hF
  obtain ⟨M, hM_raw⟩ := hbdd
  have hM : ∀ t ∈ Ioc 0 (2 * Real.pi), ‖deriv F t‖ ≤ M := fun t ht ↦
    hM_raw ⟨t, Ioc_subset_Icc_self ht, rfl⟩
  have hsum_d := (tsum_sq_norm_fourierCoeffOn_le Real.two_pi_pos hψm hM).1
  have hderiv_int : IntervalIntegrable (deriv F) volume 0 (2 * Real.pi) :=
    hderiv_cont.intervalIntegrable _ _
  have hnorm_eq : (fun k : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos (deriv F) k‖ ^ 2) =
      fun k : ℤ ↦ ((k.natAbs : ℝ) ^ 2) * ‖fourierCoeffOn Real.two_pi_pos F k‖ ^ 2 := by
    funext k
    have hrel := periodicFourierCoeff_density_eq_mul Real.pi_pos hper hderiv_int hint k
    rw [periodicFourierCoeff_eq_fourierCoeffOn Real.pi_pos,
      periodicFourierCoeff_eq_fourierCoeffOn Real.pi_pos] at hrel
    rw [hrel, norm_mul, mul_pow]
    have hpref : ‖Complex.I * (Real.pi : ℂ) * (k : ℂ) / (Real.pi : ℂ)‖ ^ 2 =
        (k.natAbs : ℝ) ^ 2 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsimp : Complex.I * (Real.pi : ℂ) * (k : ℂ) / (Real.pi : ℂ) =
          Complex.I * (k : ℂ) := by
        field_simp [hpi]
      rw [hsimp, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, sq_abs]
      obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, k = n ∨ k = -n := ⟨k.natAbs, Int.natAbs_eq k⟩ <;>
        simp
    rw [hpref]
  rwa [← hnorm_eq]

/-- **Absolute summability of Fourier coefficients** for any `2π`-periodic `C¹` function `F`. -/
theorem summable_fourierCoeffOn_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    Summable (fourierCoeffOn Real.two_pi_pos F) := by
  obtain ⟨_, hψm, hbdd, hint⟩ := contDiff_one_periodic_integral_rep hF
  have hnorm := summable_norm_periodicFourierCoeff Real.pi_pos hper hψm hbdd hint
  simp_rw [periodicFourierCoeff_eq_fourierCoeffOn Real.pi_pos] at hnorm
  exact hnorm.of_norm

/-- **Pointwise Fourier inversion** for any `2π`-periodic `C¹` function `F : ℝ → ℂ`. -/
theorem hasSum_fourierCoeffOn_of_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F (2 * Real.pi)) (t : ℝ) :
    HasSum (fun k : ℤ ↦
      fourierCoeffOn Real.two_pi_pos F k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (F t) := by
  obtain ⟨_, hψm, hbdd, hint⟩ := contDiff_one_periodic_integral_rep hF
  have hsum := hasSum_periodicFourierCoeff_mul_exp Real.pi_pos hper hψm hbdd hint t
  refine hsum.congr_fun fun k ↦ ?_
  rw [periodicFourierCoeff_eq_fourierCoeffOn Real.pi_pos]
  congr 1
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- For a `2π`-periodic `C²` function `F : ℝ → ℂ`, the frequency-weighted sequence
`k ↦ |k| * ‖c_k(F)‖` is summable. -/
theorem summable_natAbs_mul_norm_fourierCoeffOn_contDiff_two {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F)
    (hper : Function.Periodic F (2 * Real.pi)) :
    Summable fun k : ℤ ↦ (k.natAbs : ℝ) * ‖fourierCoeffOn Real.two_pi_pos F k‖ := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  obtain ⟨hderiv_cont, _, _, hint⟩ := contDiff_one_periodic_integral_rep hF1
  have hd_cont : ContDiff ℝ 1 (deriv F) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF).2.2
  have hd_per : Function.Periodic (deriv F) (2 * Real.pi) := fun t ↦ by
    have heq : (fun s ↦ F (s + 2 * Real.pi)) = F := funext hper
    simpa [deriv_comp_add_const] using congrFun (congrArg deriv heq) t
  have hsum_d := (summable_fourierCoeffOn_contDiff hd_cont hd_per).norm
  have hderiv_int : IntervalIntegrable (deriv F) volume 0 (2 * Real.pi) :=
    hderiv_cont.intervalIntegrable _ _
  have hnorm_eq : (fun k : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos (deriv F) k‖) =
      fun k : ℤ ↦ (k.natAbs : ℝ) * ‖fourierCoeffOn Real.two_pi_pos F k‖ := by
    funext k
    have hrel := periodicFourierCoeff_density_eq_mul Real.pi_pos hper hderiv_int hint k
    rw [periodicFourierCoeff_eq_fourierCoeffOn Real.pi_pos,
      periodicFourierCoeff_eq_fourierCoeffOn Real.pi_pos] at hrel
    rw [hrel, norm_mul]
    have hpref : ‖Complex.I * (Real.pi : ℂ) * (k : ℂ) / (Real.pi : ℂ)‖ = (k.natAbs : ℝ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsimp : Complex.I * (Real.pi : ℂ) * (k : ℂ) / (Real.pi : ℂ) =
          Complex.I * (k : ℂ) := by
        field_simp [hpi]
      rw [hsimp, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, k = n ∨ k = -n := ⟨k.natAbs, Int.natAbs_eq k⟩ <;>
        simp
    rw [hpref]
  rwa [← hnorm_eq]

end PaperLib.Fourier
