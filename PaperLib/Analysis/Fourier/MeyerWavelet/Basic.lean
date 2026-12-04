/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Meyer Wavelet, Smooth Frequency Window, and Fractional Meyer Wavelet

This module develops the one-dimensional Meyer wavelet in frequency and physical space on `ℝ`:

- The Meyer frequency annulus
  `PaperLib.Real.meyerAnnulus := {ξ | 2 * π / 3 ≤ |ξ| ∧ |ξ| ≤ 8 * π / 3}`
  and smooth Meyer window `PaperLib.Real.meyerWindow` built from Mathlib's `Real.smoothTransition`,
  establishing evenness, `[0, 1]`-valuedness, smoothness (`ContDiff ℝ n`), compact support in
  `meyerAnnulus`, finite dyadic support, and the dyadic partition-of-squares identity
  `∑' j : ℤ, (PaperLib.Real.meyerWindow ((2 : ℝ) ^ (-j) * ξ)) ^ 2 = 1` for `ξ ≠ 0`.
- The Fourier-side Meyer wavelet `PaperLib.Real.meyerWaveletFourier` and physical-space Meyer
  wavelet `PaperLib.Real.meyerWavelet`, proving conjugate symmetry, reality of the inverse Fourier
  integral, smoothness, and rapid Schwartz-type decay.
- The fractional Meyer wavelet `PaperLib.Real.meyerFractionalWavelet s` of real order `s : ℝ`
  (inverse Fourier integral of `meyerWaveletFourier ξ / |ξ| ^ s`), together with its
  two-parameter specialization `PaperLib.Real.meyerFractionalPsi α H` (`s = H + 1 / α`), proving
  reality, integrability, smoothness, rapid derivative decay, general shifted rapid decay, and the
  uniform shifted lattice `ℓ^p` decay bound
  `PaperLib.Real.exists_tsum_inv_one_add_abs_sub_rpow_le`.

## Main definitions

* `PaperLib.Real.meyerAnnulus`, `PaperLib.Real.meyerWindow`: the Meyer frequency annulus and
  smooth cosine-transition frequency window.
* `PaperLib.Real.meyerWaveletFourier`, `PaperLib.Real.meyerWavelet`: the Fourier-space and
  physical-space one-dimensional Meyer wavelets.
* `PaperLib.Real.meyerFractionalWavelet`, `PaperLib.Real.meyerFractionalPsi`: the canonical
  single-parameter fractional Meyer wavelet of order `s : ℝ` and its two-parameter specialization.

## Main results

* `PaperLib.Real.contDiff_meyerWindow`, `PaperLib.Real.hasCompactSupport_meyerWindow`,
  `PaperLib.Real.tsupport_meyerWindow_subset`, `PaperLib.Real.meyerWindow_dyadic_sum_sq`,
  `PaperLib.Real.meyerWindow_dyadic_finite_support`.
* `PaperLib.Real.meyerWaveletFourier_conj`, `PaperLib.Real.norm_meyerWaveletFourier`,
  `PaperLib.Real.contDiff_meyerWaveletFourier`,
  `PaperLib.Real.hasCompactSupport_meyerWaveletFourier`,
  `PaperLib.Real.meyerWaveletFourier_neg_mul_self`,
  `PaperLib.Real.meyerWaveletFourier_aliasing_cancel`,
  `PaperLib.Real.meyerWaveletFourier_aliasing_cancel_neg`,
  `PaperLib.Real.integrable_meyerWaveletFourier`.
* `PaperLib.Real.meyerWavelet_integral_im_eq_zero`, `PaperLib.Real.contDiff_meyerWavelet`,
  `PaperLib.Real.exists_meyerWavelet_decay`.
* `PaperLib.Real.integrable_meyerFractionalWaveletIntegrand`,
  `PaperLib.Real.meyerFractionalWavelet_integral_im_eq_zero`,
  `PaperLib.Real.contDiff_meyerFractionalWavelet`,
  `PaperLib.Real.exists_meyerFractionalWavelet_decay`,
  `PaperLib.Real.exists_meyerFractionalWavelet_decay_shift`,
  `PaperLib.Real.meyerFractionalPsi_integral_im_eq_zero`,
  `PaperLib.Real.integrable_meyerFractionalIntegrand`,
  `PaperLib.Real.contDiff_meyerFractionalPsi`,
  `PaperLib.Real.exists_meyerFractionalPsi_decay`,
  `PaperLib.Real.exists_meyerFractionalPsi_decay_shift`,
  `PaperLib.Real.exists_tsum_inv_one_add_abs_sub_rpow_le`.

## References

* Y. Meyer, *Wavelets and Operators*, Cambridge University Press, 1989,
  DOI `10.1017/cbo9780511623820`.
* P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511623790`.
* Y. Meyer, F. Sellan, and M. S. Taqqu, *Wavelets, generalized white noise and fractional
  integration: The synthesis of fractional Brownian motion*, J. Fourier Anal. Appl. 5 (1999),
  no. 5, 465–494, DOI `10.1007/bf01261639`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff FourierTransform Real SchwartzMap Topology

namespace PaperLib.Real

/-! ### 1. Smooth Transition Identity, Meyer Annulus, and Meyer Window -/

section MeyerWindow

private lemma smoothTransition_add_one_sub (x : ℝ) :
    smoothTransition x + smoothTransition (1 - x) = 1 := by
  simp only [smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  rw [← add_div, div_self (smoothTransition.pos_denom x).ne']

/-- The closed frequency annulus `{ξ : ℝ | 2 * π / 3 ≤ |ξ| ∧ |ξ| ≤ 8 * π / 3}` supporting the
Meyer wavelet window. -/
@[expose] def meyerAnnulus : Set ℝ :=
  {ξ : ℝ | 2 * π / 3 ≤ |ξ| ∧ |ξ| ≤ 8 * π / 3}

/-- Definitional unfolding of `PaperLib.Real.meyerAnnulus`. -/
theorem meyerAnnulus_def :
    meyerAnnulus = {ξ : ℝ | 2 * π / 3 ≤ |ξ| ∧ |ξ| ≤ 8 * π / 3} := rfl

/-- Membership characterization for `PaperLib.Real.meyerAnnulus`. -/
@[simp, grind =]
theorem mem_meyerAnnulus {ξ : ℝ} :
    ξ ∈ meyerAnnulus ↔ 2 * π / 3 ≤ |ξ| ∧ |ξ| ≤ 8 * π / 3 :=
  Iff.rfl

private lemma isClosed_meyerAnnulus : IsClosed meyerAnnulus :=
  (isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)

private lemma meyerAnnulus_subset_Icc :
    meyerAnnulus ⊆ Icc (-(8 * π / 3)) (8 * π / 3) :=
  fun _ h ↦ abs_le.mp h.2

/-- The smooth Meyer frequency window `b : ℝ → ℝ`, defined via `Real.smoothTransition` on the
transition bands `[2π / 3, 4π / 3]` and `[4π / 3, 8π / 3]`. -/
@[expose] def meyerWindow (ξ : ℝ) : ℝ :=
  if |ξ| ≤ 4 * π / 3 then
    sin ((π / 2) * smoothTransition (3 * |ξ| / (2 * π) - 1))
  else
    cos ((π / 2) * smoothTransition (3 * |ξ| / (4 * π) - 1))

/-- Definitional unfolding of `PaperLib.Real.meyerWindow`. -/
theorem meyerWindow_def (ξ : ℝ) :
    meyerWindow ξ =
      if |ξ| ≤ 4 * π / 3 then
        sin ((π / 2) * smoothTransition (3 * |ξ| / (2 * π) - 1))
      else
        cos ((π / 2) * smoothTransition (3 * |ξ| / (4 * π) - 1)) := rfl

private lemma meyerWindow_eq_mul (ξ : ℝ) :
    meyerWindow ξ =
      sin ((π / 2) * smoothTransition (3 * |ξ| / (2 * π) - 1)) *
        cos ((π / 2) * smoothTransition (3 * |ξ| / (4 * π) - 1)) := by
  by_cases h : |ξ| ≤ 4 * π / 3
  · have h0 : 3 * |ξ| / (4 * π) - 1 ≤ 0 := by
      have : 3 * |ξ| ≤ 4 * π := by linarith
      rw [sub_nonpos, div_le_one (by positivity)]
      exact this
    rw [meyerWindow_def]
    simp only [h, ↓reduceIte, smoothTransition.zero_of_nonpos h0, mul_zero, cos_zero, mul_one]
  · have h1 : 1 ≤ 3 * |ξ| / (2 * π) - 1 := by
      have : 4 * π < 3 * |ξ| := by linarith [not_le.mp h]
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (by positivity)]
      linarith
    rw [meyerWindow_def]
    simp only [h, ↓reduceIte, smoothTransition.one_of_one_le h1, mul_one, sin_pi_div_two, one_mul]

/-- The Meyer window is an even function: `meyerWindow (-ξ) = meyerWindow ξ`. -/
@[simp]
theorem meyerWindow_even (ξ : ℝ) : meyerWindow (-ξ) = meyerWindow ξ := by
  simp only [meyerWindow_def, abs_neg]

/-- The Meyer window is everywhere nonnegative. -/
theorem meyerWindow_nonneg (ξ : ℝ) : 0 ≤ meyerWindow ξ := by
  rw [meyerWindow_def]
  split_ifs
  · apply sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (smoothTransition.nonneg _)
    · calc
        (π / 2) * smoothTransition _ ≤ (π / 2) * 1 :=
          mul_le_mul_of_nonneg_left (smoothTransition.le_one _) (by positivity)
        _ ≤ π := by linarith [pi_pos]
  · apply cos_nonneg_of_mem_Icc
    refine ⟨?_, ?_⟩
    · linarith [pi_pos, mul_nonneg (by positivity : 0 ≤ π / 2)
        (smoothTransition.nonneg (3 * |ξ| / (4 * π) - 1))]
    · calc
        (π / 2) * smoothTransition _ ≤ (π / 2) * 1 :=
          mul_le_mul_of_nonneg_left (smoothTransition.le_one _) (by positivity)
        _ = π / 2 := mul_one _

/-- The Meyer window is bounded above by `1`. -/
theorem meyerWindow_le_one (ξ : ℝ) : meyerWindow ξ ≤ 1 := by
  rw [meyerWindow_def]
  split_ifs
  · exact sin_le_one _
  · exact cos_le_one _

/-- The Meyer window vanishes outside `PaperLib.Real.meyerAnnulus`. -/
theorem meyerWindow_eq_zero_of_not_mem {ξ : ℝ} (hξ : ξ ∉ meyerAnnulus) :
    meyerWindow ξ = 0 := by
  rw [mem_meyerAnnulus, not_and_or, not_le, not_le] at hξ
  rcases hξ with hlt | hgt
  · have hle : |ξ| ≤ 4 * π / 3 := by linarith [pi_pos]
    have h0 : 3 * |ξ| / (2 * π) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]
      linarith
    rw [meyerWindow_def]
    simp only [hle, ↓reduceIte, smoothTransition.zero_of_nonpos h0, mul_zero, sin_zero]
  · have hnle : ¬ |ξ| ≤ 4 * π / 3 := by linarith [pi_pos]
    have h1 : 1 ≤ 3 * |ξ| / (4 * π) - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (by positivity)]
      linarith
    rw [meyerWindow_def]
    simp only [hnle, ↓reduceIte, smoothTransition.one_of_one_le h1, mul_one, cos_pi_div_two]

private lemma meyerWindow_eq_zero_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 2 * π / 3) :
    meyerWindow ξ = 0 := by
  have hle : |ξ| ≤ 4 * π / 3 := by linarith [pi_pos]
  have h0 : 3 * |ξ| / (2 * π) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by positivity)]
    linarith
  rw [meyerWindow_def]
  simp only [hle, ↓reduceIte, smoothTransition.zero_of_nonpos h0, mul_zero, sin_zero]

private lemma meyerWindow_eq_zero_of_le_abs {ξ : ℝ} (hξ : 8 * π / 3 ≤ |ξ|) :
    meyerWindow ξ = 0 := by
  have hnle : ¬ |ξ| ≤ 4 * π / 3 := by linarith [pi_pos]
  have h1 : 1 ≤ 3 * |ξ| / (4 * π) - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (by positivity)]
    linarith
  rw [meyerWindow_def]
  simp only [hnle, ↓reduceIte, smoothTransition.one_of_one_le h1, mul_one, cos_pi_div_two]

private lemma contDiffAt_abs_of_ne_zero {n : ℕ∞ω} {ξ : ℝ} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ n abs ξ := by
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hev : abs =ᶠ[𝓝 ξ] (fun y : ℝ ↦ -y) :=
      Filter.Eventually.mono (Iio_mem_nhds hneg) fun y hy ↦ abs_of_neg hy
    exact (contDiff_neg.contDiffAt (x := ξ)).congr_of_eventuallyEq hev
  · have hev : abs =ᶠ[𝓝 ξ] (fun y : ℝ ↦ y) :=
      Filter.Eventually.mono (Ioi_mem_nhds hpos) fun y hy ↦ abs_of_pos hy
    exact (contDiff_id.contDiffAt (x := ξ)).congr_of_eventuallyEq hev

/-- The Meyer window `PaperLib.Real.meyerWindow` is smooth of arbitrary order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_meyerWindow {n : ℕ∞} : ContDiff ℝ n meyerWindow := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * π / 3)] with η hη
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
    exact meyerWindow_eq_zero_of_abs_le hη.le
  · rw [funext meyerWindow_eq_mul]
    have habs : ContDiffAt ℝ n abs ξ := contDiffAt_abs_of_ne_zero hξ
    have hs1 : ContDiffAt ℝ n
        (fun η ↦ sin ((π / 2) * smoothTransition (3 * |η| / (2 * π) - 1))) ξ := by
      refine contDiff_sin.contDiffAt.comp _ (contDiffAt_const.mul
        ((smoothTransition.contDiff (n := n)).contDiffAt.comp _ ?_))
      exact ((contDiffAt_const.mul habs).div_const (2 * π)).sub contDiffAt_const
    have hs2 : ContDiffAt ℝ n
        (fun η ↦ cos ((π / 2) * smoothTransition (3 * |η| / (4 * π) - 1))) ξ := by
      refine contDiff_cos.contDiffAt.comp _ (contDiffAt_const.mul
        ((smoothTransition.contDiff (n := n)).contDiffAt.comp _ ?_))
      exact ((contDiffAt_const.mul habs).div_const (4 * π)).sub contDiffAt_const
    exact hs1.mul hs2

/-- The topological support of `PaperLib.Real.meyerWindow` is contained in
`PaperLib.Real.meyerAnnulus`. -/
theorem tsupport_meyerWindow_subset : tsupport meyerWindow ⊆ meyerAnnulus :=
  isClosed_meyerAnnulus.closure_subset_iff.mpr fun _ h ↦
    by_contra fun hnot ↦ h (meyerWindow_eq_zero_of_not_mem hnot)

/-- The Meyer window `PaperLib.Real.meyerWindow` has compact support. -/
theorem hasCompactSupport_meyerWindow : HasCompactSupport meyerWindow :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_meyerWindow_subset.trans meyerAnnulus_subset_Icc)

private lemma exists_unique_dyadic_band {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∃ j₀ : ℤ, 2 * π / 3 ≤ (2 : ℝ) ^ (-j₀) * |ξ| ∧ (2 : ℝ) ^ (-j₀) * |ξ| < 4 * π / 3 := by
  set x : ℝ := 3 * |ξ| / (2 * π)
  have hx : 0 < x := by positivity
  set j₀ : ℤ := ⌊Real.logb 2 x⌋
  have hj₀_lo : (j₀ : ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have hj₀_hi : Real.logb 2 x < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hrpow_lo : (2 : ℝ) ^ j₀ ≤ x := by
    calc
      (2 : ℝ) ^ j₀ = (2 : ℝ) ^ (j₀ : ℝ) := (rpow_intCast 2 j₀).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x) := rpow_le_rpow_of_exponent_le (by norm_num) hj₀_lo
      _ = x := rpow_logb (by norm_num) (by norm_num) hx
  have hrpow_hi : x < (2 : ℝ) ^ (j₀ + 1) := by
    calc
      x = (2 : ℝ) ^ (Real.logb 2 x) := (rpow_logb (by norm_num) (by norm_num) hx).symm
      _ < (2 : ℝ) ^ ((j₀ : ℝ) + 1) := rpow_lt_rpow_of_exponent_lt (by norm_num) hj₀_hi
      _ = (2 : ℝ) ^ (j₀ + 1) := by rw [← rpow_intCast 2 (j₀ + 1)]; push_cast; rfl
  refine ⟨j₀, ?_, ?_⟩
  · rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ j₀ * (2 * π) ≤ 3 * |ξ| := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * π)).mp hrpow_lo
      linarith
    linarith
  · rw [zpow_neg, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    rw [zpow_add_one₀ (by norm_num), mul_comm ((2 : ℝ) ^ j₀) 2] at hrpow_hi
    have h2 : 3 * |ξ| < 2 * (2 : ℝ) ^ j₀ * (2 * π) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hrpow_hi
      linarith
    linarith

private lemma meyerWindow_dyadic_eq_zero_of_ne {ξ : ℝ} {j₀ j : ℤ}
    (hj₀_lo : 2 * π / 3 ≤ (2 : ℝ) ^ (-j₀) * |ξ|)
    (hj₀_hi : (2 : ℝ) ^ (-j₀) * |ξ| < 4 * π / 3)
    (hj0 : j ≠ j₀) (hj1 : j ≠ j₀ - 1) :
    meyerWindow ((2 : ℝ) ^ (-j) * ξ) = 0 := by
  have habs : |(2 : ℝ) ^ (-j) * ξ| = (2 : ℝ) ^ (-j) * |ξ| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rcases lt_or_gt_of_ne hj1 with hlt | hgt
  · have hle : -(j₀ - 2) ≤ -j := by omega
    have hpow := mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hle) (abs_nonneg ξ)
    have hfour : (2 : ℝ) ^ (-(j₀ - 2)) * |ξ| = 4 * ((2 : ℝ) ^ (-j₀) * |ξ|) := by
      rw [show -(j₀ - 2) = -j₀ + 2 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    exact meyerWindow_eq_zero_of_le_abs (by linarith)
  · have hle : -j ≤ -(j₀ + 1) := by omega
    have hpow := mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hle) (abs_nonneg ξ)
    have hhalf : (2 : ℝ) ^ (-(j₀ + 1)) * |ξ| = ((2 : ℝ) ^ (-j₀) * |ξ|) / 2 := by
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    exact meyerWindow_eq_zero_of_abs_le (by linarith)

/-- For every nonzero frequency `ξ ≠ 0`, only finitely many dyadic scales `j : ℤ` have
`meyerWindow ((2 : ℝ) ^ (-j) * ξ) ≠ 0`. -/
theorem meyerWindow_dyadic_finite_support {ξ : ℝ} (hξ : ξ ≠ 0) :
    Set.Finite {j : ℤ | meyerWindow ((2 : ℝ) ^ (-j) * ξ) ≠ 0} := by
  obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := exists_unique_dyadic_band hξ
  refine ({j₀ - 1, j₀} : Finset ℤ).finite_toSet.subset fun j hj ↦ ?_
  by_contra hnot
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hnot
  exact hj (meyerWindow_dyadic_eq_zero_of_ne hj₀_lo hj₀_hi hnot.2 hnot.1)

/-- Dyadic partition-of-squares identity for the Meyer window: for every `ξ ≠ 0`,
`∑' j : ℤ, (meyerWindow ((2 : ℝ) ^ (-j) * ξ)) ^ 2 = 1`. -/
theorem meyerWindow_dyadic_sum_sq {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∑' j : ℤ, (meyerWindow ((2 : ℝ) ^ (-j) * ξ)) ^ 2 = 1 := by
  obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := exists_unique_dyadic_band hξ
  have hsupp : ∀ j : ℤ, j ∉ ({j₀ - 1, j₀} : Finset ℤ) →
      (meyerWindow ((2 : ℝ) ^ (-j) * ξ)) ^ 2 = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [meyerWindow_dyadic_eq_zero_of_ne hj₀_lo hj₀_hi hj.2 hj.1, sq, mul_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
  set u : ℝ := (2 : ℝ) ^ (-j₀) * |ξ|
  have h2u : |(2 : ℝ) ^ (-(j₀ - 1)) * ξ| = 2 * u := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-(j₀ - 1))),
      show -(j₀ - 1) = -j₀ + 1 by ring, zpow_add₀ (by norm_num), zpow_one]
    dsimp only [u]; ring
  have hu_abs : |(2 : ℝ) ^ (-j₀) * ξ| = u := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-j₀))]
  have hw0 : meyerWindow ((2 : ℝ) ^ (-j₀) * ξ) =
      sin ((π / 2) * smoothTransition (3 * u / (2 * π) - 1)) := by
    rw [meyerWindow_def, hu_abs]
    simp only [hj₀_hi.le, ↓reduceIte]
  have hw1 : meyerWindow ((2 : ℝ) ^ (-(j₀ - 1)) * ξ) =
      cos ((π / 2) * smoothTransition (3 * u / (2 * π) - 1)) := by
    rw [meyerWindow_eq_mul, h2u]
    have h1 : 1 ≤ 3 * (2 * u) / (2 * π) - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (by positivity)]
      linarith
    rw [smoothTransition.one_of_one_le h1, mul_one, sin_pi_div_two, one_mul]
    congr 3; ring
  rw [hw0, hw1, add_comm]
  exact sin_sq_add_cos_sq _

end MeyerWindow

/-! ### 2. Fourier-Side and Physical-Space Meyer Wavelets -/

section MeyerWavelet

/-- The Fourier transform `ψ̂(ξ) = (2π)^{-1/2} exp (-i ξ / 2) meyerWindow(ξ)` of the Meyer
wavelet. -/
@[expose] def meyerWaveletFourier (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * π))⁻¹ : ℝ) * Complex.exp (-Complex.I * ξ / 2) * (meyerWindow ξ : ℂ)

/-- Definitional unfolding of `PaperLib.Real.meyerWaveletFourier`. -/
theorem meyerWaveletFourier_def (ξ : ℝ) :
    meyerWaveletFourier ξ =
      ((Real.sqrt (2 * π))⁻¹ : ℝ) * Complex.exp (-Complex.I * ξ / 2) * (meyerWindow ξ : ℂ) :=
  rfl

/-- Conjugate symmetry of `PaperLib.Real.meyerWaveletFourier`:
`starRingEnd ℂ (meyerWaveletFourier ξ) = meyerWaveletFourier (-ξ)`. -/
@[simp]
theorem meyerWaveletFourier_conj (ξ : ℝ) :
    starRingEnd ℂ (meyerWaveletFourier ξ) = meyerWaveletFourier (-ξ) := by
  simp only [meyerWaveletFourier_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_div₀, map_neg, map_ofNat, Complex.conj_I, meyerWindow_even]
  congr 2
  simp [Complex.ofReal_neg]

/-- Modulus of `PaperLib.Real.meyerWaveletFourier`:
`‖meyerWaveletFourier ξ‖ = (Real.sqrt (2 * π))⁻¹ * meyerWindow ξ`. -/
theorem norm_meyerWaveletFourier (ξ : ℝ) :
    ‖meyerWaveletFourier ξ‖ = (Real.sqrt (2 * π))⁻¹ * meyerWindow ξ := by
  have hexp : ‖Complex.exp (-Complex.I * ξ / 2)‖ = 1 := by
    rw [show -Complex.I * ξ / 2 = ((-ξ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [meyerWaveletFourier_def, norm_mul, norm_mul, hexp, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (meyerWindow_nonneg ξ)]

/-- `PaperLib.Real.meyerWaveletFourier` vanishes outside `PaperLib.Real.meyerAnnulus`. -/
theorem meyerWaveletFourier_eq_zero_of_not_mem {ξ : ℝ} (hξ : ξ ∉ meyerAnnulus) :
    meyerWaveletFourier ξ = 0 := by
  rw [meyerWaveletFourier_def, meyerWindow_eq_zero_of_not_mem hξ, Complex.ofReal_zero, mul_zero]

/-- `PaperLib.Real.meyerWaveletFourier` is smooth of arbitrary order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_meyerWaveletFourier {n : ℕ∞} : ContDiff ℝ n meyerWaveletFourier := by
  rw [funext meyerWaveletFourier_def]
  have h1 : ContDiff ℝ n (fun ξ : ℝ ↦ Complex.exp (-Complex.I * ξ / 2)) :=
    Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const 2)
  have h2 : ContDiff ℝ n (fun ξ : ℝ ↦ (meyerWindow ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_meyerWindow
  exact (contDiff_const.mul h1).mul h2

/-- The topological support of `PaperLib.Real.meyerWaveletFourier` is contained in
`PaperLib.Real.meyerAnnulus`. -/
theorem tsupport_meyerWaveletFourier_subset :
    tsupport meyerWaveletFourier ⊆ meyerAnnulus :=
  isClosed_meyerAnnulus.closure_subset_iff.mpr fun _ h ↦
    by_contra fun hnot ↦ h (meyerWaveletFourier_eq_zero_of_not_mem hnot)

/-- `PaperLib.Real.meyerWaveletFourier` has compact support. -/
theorem hasCompactSupport_meyerWaveletFourier : HasCompactSupport meyerWaveletFourier :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_meyerWaveletFourier_subset.trans meyerAnnulus_subset_Icc)

/-- `PaperLib.Real.meyerWaveletFourier` vanishes when `|ξ| ≤ 2 * π / 3`. -/
theorem meyerWaveletFourier_eq_zero_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 2 * π / 3) :
    meyerWaveletFourier ξ = 0 := by
  rw [meyerWaveletFourier_def, meyerWindow_eq_zero_of_abs_le hξ, Complex.ofReal_zero, mul_zero]

/-- `PaperLib.Real.meyerWaveletFourier` vanishes when `8 * π / 3 ≤ |ξ|`. -/
theorem meyerWaveletFourier_eq_zero_of_le_abs {ξ : ℝ} (hξ : 8 * π / 3 ≤ |ξ|) :
    meyerWaveletFourier ξ = 0 := by
  rw [meyerWaveletFourier_def, meyerWindow_eq_zero_of_le_abs hξ, Complex.ofReal_zero, mul_zero]

private lemma two_pi_mul_meyerWaveletFourier_mul (a b : ℝ) :
    2 * (π : ℂ) * (meyerWaveletFourier a * meyerWaveletFourier b) =
      Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ) / 2) *
        ((meyerWindow a * meyerWindow b : ℝ) : ℂ) := by
  have hp : ((Real.sqrt (2 * π))⁻¹ : ℝ) * (Real.sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hnorm : (2 : ℂ) * (π : ℂ) *
      (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) = 1 := by
    calc
      (2 : ℂ) * (π : ℂ) * (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ)
          = ((2 * π * ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹) : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((2 * π * (2 * π)⁻¹ : ℝ) : ℂ) := by rw [hp]
      _ = 1 := by rw [mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  have hexp : Complex.exp (-Complex.I * (a : ℂ) / 2) * Complex.exp (-Complex.I * (b : ℂ) / 2) =
      Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [meyerWaveletFourier_def, meyerWaveletFourier_def]
  calc
    2 * (π : ℂ) *
        ((((Real.sqrt (2 * π))⁻¹ : ℝ) * Complex.exp (-Complex.I * (a : ℂ) / 2) *
            ((meyerWindow a : ℝ) : ℂ)) *
          (((Real.sqrt (2 * π))⁻¹ : ℝ) * Complex.exp (-Complex.I * (b : ℂ) / 2) *
            ((meyerWindow b : ℝ) : ℂ)))
        = ((2 : ℂ) * (π : ℂ) * (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ)) *
          ((Complex.exp (-Complex.I * (a : ℂ) / 2) *
              Complex.exp (-Complex.I * (b : ℂ) / 2)) *
            ((meyerWindow a * meyerWindow b : ℝ) : ℂ)) := by
              push_cast; ring
    _ = Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ) / 2) *
          ((meyerWindow a * meyerWindow b : ℝ) : ℂ) := by
          rw [hnorm, one_mul, hexp]

/-- Product identity for conjugate Meyer Fourier factors:
`2 * π * (meyerWaveletFourier (-u) * meyerWaveletFourier u) = (meyerWindow u) ^ 2`. -/
theorem meyerWaveletFourier_neg_mul_self (u : ℝ) :
    2 * (π : ℂ) * (meyerWaveletFourier (-u) * meyerWaveletFourier u) =
      ((meyerWindow u ^ 2 : ℝ) : ℂ) := by
  rw [two_pi_mul_meyerWaveletFourier_mul, neg_add_cancel, Complex.ofReal_zero, mul_zero,
    zero_div, Complex.exp_zero, one_mul, meyerWindow_even, sq]

/-- Exact dyadic aliasing cancellation identity for `PaperLib.Real.meyerWaveletFourier`:
for all `u : ℝ`, the `m = 1` aliasing product at `u` cancels the `m = 2` product at `2 * u`. -/
theorem meyerWaveletFourier_aliasing_cancel (u : ℝ) :
    2 * (π : ℂ) * (meyerWaveletFourier (-u) * meyerWaveletFourier (u + 2 * π)) +
      2 * (π : ℂ) * (meyerWaveletFourier (-(2 * u)) * meyerWaveletFourier (2 * u + 4 * π)) = 0 := by
  rw [two_pi_mul_meyerWaveletFourier_mul, two_pi_mul_meyerWaveletFourier_mul]
  have hexp1 : Complex.exp (-Complex.I * ((-u + (u + 2 * π) : ℝ) : ℂ) / 2) = -1 := by
    rw [show -u + (u + 2 * π) = 2 * π by ring, show -Complex.I * ((2 * π : ℝ) : ℂ) / 2 =
      -(π * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  have hexp2 : Complex.exp (-Complex.I * ((-(2 * u) + (2 * u + 4 * π) : ℝ) : ℂ) / 2) = 1 := by
    rw [show -(2 * u) + (2 * u + 4 * π) = 4 * π by ring,
      show -Complex.I * ((4 * π : ℝ) : ℂ) / 2 = -((2 : ℂ) * π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hexp1, hexp2]
  rcases le_or_gt u (-(4 * π / 3)) with hu1 | hu1
  · have h2u : meyerWindow (-(2 * u)) = 0 := meyerWindow_eq_zero_of_le_abs (by
      rw [abs_neg, abs_of_nonpos (by linarith [pi_pos])]; linarith)
    have hfirst : meyerWindow (-u) * meyerWindow (u + 2 * π) = 0 := by
      rcases le_or_gt u (-(8 * π / 3)) with hu0 | hu0
      · rw [meyerWindow_eq_zero_of_le_abs (by
          rw [abs_neg, abs_of_nonpos (by linarith [pi_pos])]; linarith), zero_mul]
      · rw [meyerWindow_eq_zero_of_abs_le (ξ := u + 2 * π)
          (by rw [abs_le]; constructor <;> linarith [pi_pos]), mul_zero]
    rw [hfirst, h2u, zero_mul]; norm_num
  · rcases le_or_gt (-(2 * π / 3)) u with hu2 | hu2
    · have h2u4 : meyerWindow (2 * u + 4 * π) = 0 := meyerWindow_eq_zero_of_le_abs (by
        rw [abs_of_nonneg (by linarith [pi_pos])]; linarith [pi_pos])
      have hfirst : meyerWindow (-u) * meyerWindow (u + 2 * π) = 0 := by
        rcases lt_or_ge u (2 * π / 3) with hu0 | hu0
        · rw [meyerWindow_eq_zero_of_abs_le (ξ := -u) (by rw [abs_neg, abs_le]; constructor <;>
            linarith [pi_pos]), zero_mul]
        · rw [meyerWindow_eq_zero_of_le_abs (ξ := u + 2 * π) (by
            rw [abs_of_nonneg (by linarith [pi_pos])]; linarith [pi_pos]), mul_zero]
      rw [hfirst, h2u4, mul_zero]; norm_num
    · set t : ℝ := 3 * (-u) / (2 * π) - 1
      set θ : ℝ := (π / 2) * smoothTransition t
      have ht_sub : smoothTransition (1 - t) = 1 - smoothTransition t :=
        eq_sub_of_add_eq' (smoothTransition_add_one_sub t)
      have hw_nu : meyerWindow (-u) = sin θ := by
        rw [meyerWindow_def, abs_neg, abs_of_neg (by linarith [pi_pos])]
        simp only [show -u ≤ 4 * π / 3 by linarith, ↓reduceIte]; rfl
      have hw_n2u : meyerWindow (-(2 * u)) = cos θ := by
        rw [meyerWindow_eq_mul, abs_neg, abs_of_neg (by linarith [pi_pos])]
        have hge : 1 ≤ 3 * (-2 * u) / (2 * π) - 1 := by
          rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (by positivity)]; linarith
        rw [show -(2 * u) = -2 * u by ring, smoothTransition.one_of_one_le hge, mul_one,
          sin_pi_div_two, one_mul]
        congr 3; dsimp only [t]; ring
      have hw_u2p : meyerWindow (u + 2 * π) = cos θ := by
        rw [meyerWindow_def, abs_of_pos (by linarith [pi_pos])]
        simp only [show u + 2 * π ≤ 4 * π / 3 by linarith, ↓reduceIte]
        have harg : 3 * (u + 2 * π) / (2 * π) - 1 = 1 - t := by
          dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
        rw [harg, ht_sub, mul_sub, mul_one, sin_pi_div_two_sub]
      have hw_2u4p : meyerWindow (2 * u + 4 * π) = sin θ := by
        rw [meyerWindow_eq_mul, abs_of_pos (by linarith [pi_pos])]
        have hge : 1 ≤ 3 * (2 * u + 4 * π) / (2 * π) - 1 := by
          rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (by positivity)]; linarith
        rw [smoothTransition.one_of_one_le hge, mul_one, sin_pi_div_two, one_mul]
        have harg : 3 * (2 * u + 4 * π) / (4 * π) - 1 = 1 - t := by
          dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
        rw [harg, ht_sub, mul_sub, mul_one, cos_pi_div_two_sub]
      rw [hw_nu, hw_n2u, hw_u2p, hw_2u4p]
      push_cast; ring

/-- Negative-frequency dyadic aliasing cancellation identity for
`PaperLib.Real.meyerWaveletFourier`: for all `u : ℝ`, the `m = -1` aliasing product at `u` cancels
the `m = -2` product at `2 * u`. -/
theorem meyerWaveletFourier_aliasing_cancel_neg (u : ℝ) :
    2 * (π : ℂ) * (meyerWaveletFourier (-u) * meyerWaveletFourier (u - 2 * π)) +
      2 * (π : ℂ) * (meyerWaveletFourier (-(2 * u)) * meyerWaveletFourier (2 * u - 4 * π)) = 0 := by
  have h := congrArg (starRingEnd ℂ) (meyerWaveletFourier_aliasing_cancel (-u))
  simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, meyerWaveletFourier_conj, neg_neg,
    map_zero] at h
  convert h using 4 <;> ring_nf

/-- `PaperLib.Real.meyerWaveletFourier` is Lebesgue integrable on `ℝ`. -/
theorem integrable_meyerWaveletFourier : Integrable meyerWaveletFourier :=
  (contDiff_meyerWaveletFourier (n := 0)).continuous.integrable_of_hasCompactSupport
    hasCompactSupport_meyerWaveletFourier

private lemma integrable_cexp_mul_of_hasCompactSupport {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) (y : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * y * ξ) * φ ξ) := by
  have hc : Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * y * ξ) * φ ξ) :=
    (Complex.continuous_exp.comp (by fun_prop)).mul hcont
  exact hc.integrable_of_hasCompactSupport hsupp.mul_left

private lemma integral_im_eq_zero_of_conj_symm {φ : ℝ → ℂ}
    (hconj : ∀ ξ : ℝ, starRingEnd ℂ (φ ξ) = φ (-ξ)) (y : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ).im = 0 := by
  set I0 : ℂ := ∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ
  have hstar : starRingEnd ℂ I0 = I0 := by
    dsimp only [I0]
    rw [← integral_conj]
    have hpt : (fun ξ : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * y * ξ) * φ ξ)) =
        fun ξ : ℝ ↦ (fun η : ℝ ↦ Complex.exp (Complex.I * y * η) * φ η) (-ξ) := by
      ext ξ
      rw [map_mul, ← Complex.exp_conj, hconj ξ]
      congr 2
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hpt]
    exact integral_neg_eq_self (fun η : ℝ ↦ Complex.exp (Complex.I * y * η) * φ η) volume
  have him : -I0.im = I0.im := by
    simpa [Complex.conj_im] using congrArg Complex.im hstar
  linarith

private lemma integral_cexp_eq_fourierInv_schwartz (φ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ) = (𝓕⁻ φ) ((2 * π)⁻¹ * y) := by
  rw [SchwartzMap.fourierInv_coe, fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma invFourierRe_contDiff_and_decay {φ : ℝ → ℂ} (hsm : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) {n : ℕ∞} :
    ContDiff ℝ n (fun y : ℝ ↦ (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ).re) ∧
      ∀ N : ℕ, ∃ C > 0, ∀ y : ℝ,
        |(∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ).re| +
          |deriv (fun z : ℝ ↦ (∫ ξ : ℝ, Complex.exp (Complex.I * z * ξ) * φ ξ).re) y| ≤
          C * (1 + |y|) ^ (-(N : ℝ)) := by
  set φS : 𝓢(ℝ, ℂ) := hsupp.toSchwartzMap hsm
  set ψS : 𝓢(ℝ, ℂ) := 𝓕⁻ φS
  have hcoe : ∀ ξ : ℝ, φS ξ = φ ξ := HasCompactSupport.toSchwartzMap_toFun hsupp hsm
  have heq : (fun y : ℝ ↦ (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ).re) =
      fun y : ℝ ↦ (ψS ((2 * π)⁻¹ * y)).re := by
    ext y
    congr 1
    simpa only [hcoe] using integral_cexp_eq_fourierInv_schwartz φS y
  have hcd_ψ : ContDiff ℝ ∞ (fun y : ℝ ↦ ψS ((2 * π)⁻¹ * y)) :=
    ((ψS.smooth ⊤).of_le (mod_cast le_top)).comp (contDiff_const.mul contDiff_id)
  have hcd_re : ContDiff ℝ n (fun y : ℝ ↦ (ψS ((2 * π)⁻¹ * y)).re) :=
    (Complex.reCLM.contDiff.comp hcd_ψ).of_le (mod_cast le_top)
  refine ⟨heq ▸ hcd_re, fun N ↦ ?_⟩
  rw [heq]
  set dψS : 𝓢(ℝ, ℂ) := SchwartzMap.evalCLM ℝ ℝ ℂ (1 : ℝ) (SchwartzMap.fderivCLM ℝ ℝ ℂ ψS)
  have hd_eq : ∀ y : ℝ,
      deriv (fun z : ℝ ↦ (ψS ((2 * π)⁻¹ * z)).re) y = ((2 * π)⁻¹ * dψS ((2 * π)⁻¹ * y)).re := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ (2 * π)⁻¹ * z) (2 * π)⁻¹ y := by
      simpa using (hasDerivAt_id y).const_mul (2 * π)⁻¹
    have h2 : HasFDerivAt (ψS : ℝ → ℂ) (fderiv ℝ (ψS : ℝ → ℂ) ((2 * π)⁻¹ * y))
        ((2 * π)⁻¹ * y) :=
      ψS.differentiableAt.hasFDerivAt
    have h2' : HasDerivAt (fun z : ℝ ↦ ψS ((2 * π)⁻¹ * z))
        ((2 * π)⁻¹ • fderiv ℝ (ψS : ℝ → ℂ) ((2 * π)⁻¹ * y) 1) y := by
      simpa only [Function.comp_def, ← map_smul, smul_eq_mul, mul_one] using
        h2.comp_hasDerivAt y h1
    have h3 : HasDerivAt (fun z : ℝ ↦ (ψS ((2 * π)⁻¹ * z)).re)
        (Complex.reCLM ((2 * π)⁻¹ • fderiv ℝ (ψS : ℝ → ℂ) ((2 * π)⁻¹ * y) 1)) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h2'
    rw [h3.deriv, Complex.reCLM_apply, Complex.real_smul]
    rfl
  have hsch_decay : ∀ (g : 𝓢(ℝ, ℂ)), ∃ C > 0, ∀ y : ℝ,
      ‖g ((2 * π)⁻¹ * y)‖ ≤ C * (1 + |y|) ^ (-(N : ℝ)) := fun g ↦ by
    obtain ⟨C0, hC0, h0⟩ := g.decay 0 0
    obtain ⟨CN, _, hN⟩ := g.decay N 0
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 hN
    set A : ℝ := (4 * π) ^ N * max C0 CN
    refine ⟨A, by positivity, fun y ↦ ?_⟩
    have h1y_pos : 0 < 1 + |y| := by positivity
    rw [Real.rpow_neg h1y_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1y_pos N)]
    by_cases hy : |y| ≤ 1
    · have hle : (1 + |y|) ^ N ≤ (2 : ℝ) ^ N :=
        pow_le_pow_left₀ h1y_pos.le (by linarith) N
      have h2pi : (2 : ℝ) ^ N ≤ (4 * π) ^ N :=
        pow_le_pow_left₀ zero_le_two (by linarith [Real.two_le_pi]) N
      calc
        ‖g ((2 * π)⁻¹ * y)‖ * (1 + |y|) ^ N ≤ C0 * (2 : ℝ) ^ N :=
          mul_le_mul (h0 _) hle (by positivity) hC0.le
        _ ≤ max C0 CN * (4 * π) ^ N :=
          mul_le_mul (le_max_left _ _) h2pi (by positivity) (by positivity)
        _ = A := by dsimp only [A]; ring
    · have hy1 : 1 < |y| := not_le.mp hy
      have h1y : 1 + |y| ≤ 2 * |y| := by linarith
      have hw : |((2 * π)⁻¹ * y)| = (2 * π)⁻¹ * |y| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
      have hbound := hN ((2 * π)⁻¹ * y)
      rw [hw] at hbound
      have hpow_eq : (4 * π) ^ N * ((2 * π)⁻¹ * |y|) ^ N = (2 : ℝ) ^ N * |y| ^ N := by
        rw [← mul_pow, show (4 * π) * ((2 * π)⁻¹ * |y|) = 2 * |y| by
          field_simp [Real.pi_ne_zero]; ring, mul_pow]
      calc
        ‖g ((2 * π)⁻¹ * y)‖ * (1 + |y|) ^ N
            ≤ ‖g ((2 * π)⁻¹ * y)‖ * (2 * |y|) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1y_pos.le h1y N) (norm_nonneg _)
        _ = ‖g ((2 * π)⁻¹ * y)‖ * (2 ^ N * |y| ^ N) := by rw [mul_pow]
        _ = ‖g ((2 * π)⁻¹ * y)‖ * ((4 * π) ^ N * ((2 * π)⁻¹ * |y|) ^ N) := by rw [hpow_eq]
        _ = (4 * π) ^ N * (((2 * π)⁻¹ * |y|) ^ N * ‖g ((2 * π)⁻¹ * y)‖) := by ring
        _ ≤ (4 * π) ^ N * CN := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ ≤ (4 * π) ^ N * max C0 CN := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨C1, hC1, h1⟩ := hsch_decay ψS
  obtain ⟨C2, hC2, h2⟩ := hsch_decay dψS
  refine ⟨C1 + (2 * π)⁻¹ * C2, by positivity, fun y ↦ ?_⟩
  rw [hd_eq y]
  have ha1 : |(∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) * φ ξ).re| ≤
      C1 * (1 + |y|) ^ (-(N : ℝ)) := by
    rw [congrFun heq y]
    exact (Complex.abs_re_le_norm _).trans (h1 y)
  have ha2 : |(((2 * π)⁻¹ : ℝ) * dψS ((2 * π)⁻¹ * y)).re| ≤
      (2 * π)⁻¹ * C2 * (1 + |y|) ^ (-(N : ℝ)) := by
    calc
      |(((2 * π)⁻¹ : ℝ) * dψS ((2 * π)⁻¹ * y)).re|
          ≤ ‖(((2 * π)⁻¹ : ℝ) : ℂ) * dψS ((2 * π)⁻¹ * y)‖ := Complex.abs_re_le_norm _
      _ = (2 * π)⁻¹ * ‖dψS ((2 * π)⁻¹ * y)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2 * π)⁻¹ * (C2 * (1 + |y|) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (h2 y) (by positivity)
      _ = (2 * π)⁻¹ * C2 * (1 + |y|) ^ (-(N : ℝ)) := by ring
  linarith

/-- The physical-space Meyer wavelet `ψ(x) = (2π)^{-1/2} ∫ exp (i x ξ) ψ̂(ξ) dξ`. -/
@[expose] def meyerWavelet (x : ℝ) : ℝ :=
  (((Real.sqrt (2 * π))⁻¹ : ℝ) *
    ∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).re

/-- Definitional unfolding of `PaperLib.Real.meyerWavelet`. -/
theorem meyerWavelet_def (x : ℝ) :
    meyerWavelet x =
      (((Real.sqrt (2 * π))⁻¹ : ℝ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).re :=
  rfl

/-- The Fourier inversion integral defining `PaperLib.Real.meyerWavelet` has zero imaginary part. -/
theorem meyerWavelet_integral_im_eq_zero (x : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).im = 0 :=
  integral_im_eq_zero_of_conj_symm meyerWaveletFourier_conj x

/-- Complexified evaluation of `PaperLib.Real.meyerWavelet` equals the full complex inverse Fourier
integral. -/
theorem ofReal_meyerWavelet (x : ℝ) :
    (meyerWavelet x : ℂ) =
      ((Real.sqrt (2 * π))⁻¹ : ℝ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ := by
  apply Complex.ext
  · simp [meyerWavelet_def]
  · simp [Complex.mul_im, meyerWavelet_integral_im_eq_zero]

/-- `PaperLib.Real.meyerWavelet` is smooth of arbitrary order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_meyerWavelet {n : ℕ∞} : ContDiff ℝ n meyerWavelet := by
  have h1 := (invFourierRe_contDiff_and_decay
    ((contDiff_meyerWaveletFourier (n := (⊤ : ℕ∞))).of_le (mod_cast le_top))
    hasCompactSupport_meyerWaveletFourier (n := n)).1
  have heq : meyerWavelet = fun x : ℝ ↦ (Real.sqrt (2 * π))⁻¹ *
      (∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).re := by
    ext x
    rw [meyerWavelet_def, Complex.re_ofReal_mul]
  rw [heq]
  exact contDiff_const.mul h1

/-- `PaperLib.Real.meyerWavelet` decays faster than any negative power of `(1 + |x|)`. -/
theorem exists_meyerWavelet_decay (N : ℕ) :
    ∃ C > 0, ∀ x : ℝ, |meyerWavelet x| ≤ C * (1 + |x|) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := (invFourierRe_contDiff_and_decay
    ((contDiff_meyerWaveletFourier (n := (⊤ : ℕ∞))).of_le (mod_cast le_top))
    hasCompactSupport_meyerWaveletFourier (n := (⊤ : ℕ∞))).2 N
  refine ⟨(Real.sqrt (2 * π))⁻¹ * C, by positivity, fun x ↦ ?_⟩
  have heq : meyerWavelet x = (Real.sqrt (2 * π))⁻¹ *
      (∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).re := by
    rw [meyerWavelet_def, Complex.re_ofReal_mul]
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt (2 * π))⁻¹)]
  have hle : |(∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).re| ≤
      C * (1 + |x|) ^ (-(N : ℝ)) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd x)
  calc
    (Real.sqrt (2 * π))⁻¹ *
        |(∫ ξ : ℝ, Complex.exp (Complex.I * x * ξ) * meyerWaveletFourier ξ).re|
        ≤ (Real.sqrt (2 * π))⁻¹ * (C * (1 + |x|) ^ (-(N : ℝ))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((Real.sqrt (2 * π))⁻¹ * C) * (1 + |x|) ^ (-(N : ℝ)) := by ring

end MeyerWavelet

/-! ### 3. Fractional Meyer Wavelet and Shifted Lattice Decay -/

section FractionalMeyer

private def meyerFractionalSymbol (α H ξ : ℝ) : ℂ :=
  meyerWaveletFourier ξ / (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ)

private lemma meyerFractionalSymbol_conj (α H ξ : ℝ) :
    starRingEnd ℂ (meyerFractionalSymbol α H ξ) = meyerFractionalSymbol α H (-ξ) := by
  simp only [meyerFractionalSymbol, map_div₀, meyerWaveletFourier_conj, Complex.conj_ofReal,
    abs_neg]

private lemma meyerFractionalSymbol_eq_zero_of_not_mem {α H ξ : ℝ} (hξ : ξ ∉ meyerAnnulus) :
    meyerFractionalSymbol α H ξ = 0 := by
  simp [meyerFractionalSymbol, meyerWaveletFourier_eq_zero_of_not_mem hξ]

private lemma meyerFractionalSymbol_eq_zero_of_abs_le {α H ξ : ℝ} (hξ : |ξ| ≤ 2 * π / 3) :
    meyerFractionalSymbol α H ξ = 0 := by
  simp [meyerFractionalSymbol, meyerWaveletFourier_def, meyerWindow_eq_zero_of_abs_le hξ]

private lemma contDiff_meyerFractionalSymbol (α H : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (meyerFractionalSymbol α H) := by
  suffices ContDiff ℝ ∞ (meyerFractionalSymbol α H) from this.of_le (mod_cast le_top)
  rw [contDiff_infty]
  intro m
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * π / 3)] with η hη
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
    exact meyerFractionalSymbol_eq_zero_of_abs_le hη.le
  · have habs : ContDiffAt ℝ m abs ξ := contDiffAt_abs_of_ne_zero hξ
    have hpow : ContDiffAt ℝ m (fun η : ℝ ↦ (|η| : ℝ) ^ (H + 1 / α)) ξ :=
      (contDiffAt_rpow_const (n := m) (x := |ξ|) (p := H + 1 / α)
        (Or.inl (abs_pos.mpr hξ).ne')).comp ξ habs
    have hpow_ne : (|ξ| : ℝ) ^ (H + 1 / α) ≠ 0 :=
      (rpow_pos_of_pos (abs_pos.mpr hξ) _).ne'
    have hinv : ContDiffAt ℝ m (fun η : ℝ ↦ ((|η| : ℝ) ^ (H + 1 / α))⁻¹) ξ :=
      hpow.inv hpow_ne
    have hden : ContDiffAt ℝ m (fun η : ℝ ↦ ((((|η| : ℝ) ^ (H + 1 / α))⁻¹ : ℝ) : ℂ)) ξ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hinv
    have hprod : ContDiffAt ℝ m (fun η : ℝ ↦ meyerWaveletFourier η *
        ((((|η| : ℝ) ^ (H + 1 / α))⁻¹ : ℝ) : ℂ)) ξ :=
      (contDiff_meyerWaveletFourier.contDiffAt).mul hden
    refine hprod.congr_of_eventuallyEq (.of_forall fun η ↦ ?_)
    simp only [meyerFractionalSymbol, div_eq_mul_inv, Complex.ofReal_inv]

private lemma hasCompactSupport_meyerFractionalSymbol (α H : ℝ) :
    HasCompactSupport (meyerFractionalSymbol α H) := by
  have hsub : tsupport (meyerFractionalSymbol α H) ⊆ Icc (-(8 * π / 3)) (8 * π / 3) :=
    (isClosed_meyerAnnulus.closure_subset_iff.mpr fun _ h ↦
      by_contra fun hnot ↦ Function.mem_support.mp h
        (meyerFractionalSymbol_eq_zero_of_not_mem hnot)).trans
      meyerAnnulus_subset_Icc
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub

/-- The fractional Meyer wavelet `Ψ_{α, H}(y) = Re ∫ exp (i y ξ) ψ̂(ξ) / |ξ|^{H + 1/α} dξ`. -/
@[expose] def meyerFractionalPsi (α H y : ℝ) : ℝ :=
  (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) *
    (meyerWaveletFourier ξ / (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ))).re

/-- Definitional unfolding of `PaperLib.Real.meyerFractionalPsi`. -/
theorem meyerFractionalPsi_def (α H y : ℝ) :
    meyerFractionalPsi α H y =
      (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) *
        (meyerWaveletFourier ξ / (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ))).re :=
  rfl

/-- Integrability of the frequency-space integrand defining `PaperLib.Real.meyerFractionalPsi`. -/
theorem integrable_meyerFractionalIntegrand (α H y : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * y * ξ) *
      (meyerWaveletFourier ξ / (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ))) :=
  integrable_cexp_mul_of_hasCompactSupport
    ((contDiff_meyerFractionalSymbol α H (n := 0)).continuous)
    (hasCompactSupport_meyerFractionalSymbol α H) y

/-- The integral defining `PaperLib.Real.meyerFractionalPsi` has zero imaginary part. -/
theorem meyerFractionalPsi_integral_im_eq_zero (α H y : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) *
      (meyerWaveletFourier ξ / (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ))).im = 0 :=
  integral_im_eq_zero_of_conj_symm (meyerFractionalSymbol_conj α H) y

/-- Complexified evaluation of `PaperLib.Real.meyerFractionalPsi α H y` equals the full complex
Fourier integral. -/
theorem ofReal_meyerFractionalPsi (α H y : ℝ) :
    (meyerFractionalPsi α H y : ℂ) =
      ∫ ξ : ℝ, Complex.exp (Complex.I * y * ξ) *
        (meyerWaveletFourier ξ / (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ)) := by
  apply Complex.ext
  · simp [meyerFractionalPsi_def]
  · rw [Complex.ofReal_im, meyerFractionalPsi_integral_im_eq_zero]

/-- `PaperLib.Real.meyerFractionalPsi α H` is smooth of arbitrary order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_meyerFractionalPsi (α H : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (meyerFractionalPsi α H) :=
  (invFourierRe_contDiff_and_decay
    ((contDiff_meyerFractionalSymbol α H (n := (⊤ : ℕ∞))).of_le (mod_cast le_top))
    (hasCompactSupport_meyerFractionalSymbol α H) (n := n)).1

/-- Rapid decay of `PaperLib.Real.meyerFractionalPsi α H` and its derivative: for every `N : ℕ`,
there exists `C > 0` such that `|Ψ_{α, H}(y)| + |Ψ'_{α, H}(y)| ≤ C (1 + |y|)^{-N}` for all `y`. -/
theorem exists_meyerFractionalPsi_decay (α H : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ y : ℝ,
      |meyerFractionalPsi α H y| + |deriv (meyerFractionalPsi α H) y| ≤
        C * (1 + |y|) ^ (-(N : ℝ)) :=
  (invFourierRe_contDiff_and_decay
    ((contDiff_meyerFractionalSymbol α H (n := (⊤ : ℕ∞))).of_le (mod_cast le_top))
    (hasCompactSupport_meyerFractionalSymbol α H) (n := (⊤ : ℕ∞))).2 N

/-- Shifted inverse-cubic decay of `PaperLib.Real.meyerFractionalPsi α H` and its derivative: for
any `ρ ≥ 0`, there exists `C > 0` such that
`|Ψ_{α, H}(y)| + |Ψ'_{α, H}(y)| ≤ C (1 + 2ρ + |y|)^{-3}` for all `y : ℝ`. -/
theorem exists_meyerFractionalPsi_decay_shift (α H : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ y : ℝ,
      |meyerFractionalPsi α H y| + |deriv (meyerFractionalPsi α H) y| ≤
        C * (1 + 2 * ρ + |y|) ^ (-(3 : ℝ)) := by
  obtain ⟨C0, hC0, hbd⟩ := exists_meyerFractionalPsi_decay α H 3
  refine ⟨C0 * (1 + 2 * ρ) ^ 3, by positivity, fun y ↦ ?_⟩
  refine (hbd y).trans ?_
  have h1y_pos : 0 < 1 + |y| := by positivity
  have h1ry_pos : 0 < 1 + 2 * ρ + |y| := by positivity
  have hprod : 1 + 2 * ρ + |y| ≤ (1 + 2 * ρ) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have hrpow : (1 + |y|) ^ (-(3 : ℝ)) ≤ (1 + 2 * ρ) ^ 3 * (1 + 2 * ρ + |y|) ^ (-(3 : ℝ)) := by
    rw [show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg h1y_pos.le,
      rpow_neg h1ry_pos.le, rpow_natCast, rpow_natCast, inv_eq_one_div, inv_eq_one_div,
      mul_one_div, div_le_div_iff₀ (pow_pos h1y_pos 3) (pow_pos h1ry_pos 3), one_mul]
    rw [← mul_pow]
    exact pow_le_pow_left₀ h1ry_pos.le hprod 3
  calc
    C0 * (1 + |y|) ^ (-(3 : ℝ))
        ≤ C0 * ((1 + 2 * ρ) ^ 3 * (1 + 2 * ρ + |y|) ^ (-(3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hrpow hC0.le
    _ = C0 * (1 + 2 * ρ) ^ 3 * (1 + 2 * ρ + |y|) ^ (-(3 : ℝ)) := by ring

/-- Uniform shifted lattice decay bound: for any `p > 1`, there exists `C > 0` such that for all
`y : ℝ`, the series `∑' k : ℤ, (1 + |y - k|)^{-p}` converges and is bounded by `C`. -/
theorem exists_tsum_inv_one_add_abs_sub_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ y : ℝ,
      Summable (fun k : ℤ ↦ (1 + |y - (k : ℝ)|) ^ (-p)) ∧
        ∑' k : ℤ, (1 + |y - (k : ℝ)|) ^ (-p) ≤ C := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hs01 : Summable (fun m : ℤ ↦ if m = 0 ∨ m = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ by simp at hm; simp [hm]
  let g : ℤ → ℝ := fun m ↦ (if m = 0 ∨ m = 1 then (1 : ℝ) else 0) + |(m : ℝ)| ^ (-p)
  have hg_sum : Summable g := hs01.add (summable_abs_int_rpow hp)
  have hC_pos : 0 < ∑' m : ℤ, g m := by
    have h0 : g 0 ≤ ∑' m : ℤ, g m := hg_sum.le_tsum 0 fun m _ ↦ by dsimp [g]; positivity
    have hg0 : (1 : ℝ) ≤ g 0 := by dsimp [g]; simp [rpow_nonneg]
    linarith
  refine ⟨∑' m : ℤ, g m, hC_pos, fun y ↦ ?_⟩
  set n0 : ℤ := Int.floor y
  set r : ℝ := y - n0
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le y)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
  have hshift : (fun k : ℤ ↦ (1 + |y - (k : ℝ)|) ^ (-p)) ∘ (fun m : ℤ ↦ n0 + m) =
      fun m : ℤ ↦ (1 + |r - (m : ℝ)|) ^ (-p) := by
    ext m; simp only [Function.comp_apply, Int.cast_add, r]; ring_nf
  have hbound : ∀ m : ℤ, (1 + |r - (m : ℝ)|) ^ (-p) ≤ g m := fun m ↦ by
    have h1 : (1 + |r - (m : ℝ)|) ^ (-p) ≤ 1 := by
      rw [rpow_neg (by positivity), inv_le_one_iff₀]
      exact Or.inr (one_le_rpow (by linarith [abs_nonneg (r - (m : ℝ))]) hp_pos.le)
    by_cases hm : m = 0 ∨ m = 1
    · simp only [g, hm, ↓reduceIte]; linarith [rpow_nonneg (abs_nonneg (m : ℝ)) (-p)]
    · have hm_abs : |(m : ℝ)| ≤ 1 + |r - (m : ℝ)| := by
        rcases le_or_gt m (-1) with hm_neg | hm_pos
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm_neg
          rw [abs_of_nonpos (by linarith : (m : ℝ) ≤ 0), abs_of_nonneg (by linarith)]
          linarith
        · have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m), abs_of_nonpos (by linarith)]
          linarith
      have hrpow : (1 + |r - (m : ℝ)|) ^ (-p) ≤ |(m : ℝ)| ^ (-p) :=
        rpow_le_rpow_of_nonpos (by
          rcases le_or_gt m (-1) with h | h
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast h
            rw [abs_of_nonpos (by linarith : (m : ℝ) ≤ 0)]; linarith
          · have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
            rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)]; linarith)
          hm_abs (neg_nonpos.mpr hp_pos.le)
      simp only [g, hm, ↓reduceIte, zero_add]; exact hrpow
  have hsum_m : Summable (fun m : ℤ ↦ (1 + |r - (m : ℝ)|) ^ (-p)) :=
    hg_sum.of_nonneg_of_le (fun _ ↦ by positivity) hbound
  have heq_equiv := (Equiv.addLeft n0).summable_iff (f := fun k : ℤ ↦ (1 + |y - (k : ℝ)|) ^ (-p))
  change Summable ((fun k : ℤ ↦ (1 + |y - (k : ℝ)|) ^ (-p)) ∘ (Equiv.addLeft n0)) ↔ _ at heq_equiv
  have hsum_k : Summable (fun k : ℤ ↦ (1 + |y - (k : ℝ)|) ^ (-p)) :=
    heq_equiv.mp (by simpa only [Equiv.coe_addLeft, hshift] using hsum_m)
  refine ⟨hsum_k, ?_⟩
  calc
    ∑' k : ℤ, (1 + |y - (k : ℝ)|) ^ (-p)
        = ∑' m : ℤ, (1 + |r - (m : ℝ)|) ^ (-p) := by
      rw [← (Equiv.addLeft n0).tsum_eq (fun k : ℤ ↦ (1 + |y - (k : ℝ)|) ^ (-p))]
      exact congrArg tsum hshift
    _ ≤ ∑' m : ℤ, g m := hsum_m.tsum_le_tsum hbound hg_sum

end FractionalMeyer

end PaperLib.Real
