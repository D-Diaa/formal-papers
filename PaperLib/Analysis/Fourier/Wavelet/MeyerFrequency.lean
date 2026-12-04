/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Meyer Wavelet Frequency-Domain Windows and Orthogonality Integrals

Constructs the $C^\infty$ compactly supported Meyer frequency-domain scaling window
`PaperLib.MeasureTheory.meyerTheta` and mother wavelet symbol `PaperLib.MeasureTheory.meyerOmega`,
together with their partition-of-unity, symmetry, and unit-interval periodization integral
identities.

## Main declarations

* `PaperLib.MeasureTheory.meyerTheta`: smooth compactly supported Meyer scaling window on
  $\mathbb{R}$, supported in $[-2/3, 2/3]$ and identically $1$ on $[-1/3, 1/3]$.
* `PaperLib.MeasureTheory.meyerOmega`: smooth compactly supported Meyer mother wavelet symbol on
  $\mathbb{R}$, supported in $[-4/3, -1/3] \cup [1/3, 4/3]$.
* `PaperLib.MeasureTheory.integral_meyerTheta_sq_exp`,
  `PaperLib.MeasureTheory.integral_meyerOmega_normSq_exp`,
  `PaperLib.MeasureTheory.integral_meyerTheta_mul_meyerOmega_exp`: frequency-side orthogonality
  integrals.
-/

public section

open Filter Set Topology FourierTransform MeasureTheory
open scoped ENNReal NNReal ContDiff Real SchwartzMap

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### 1. Smooth Bump Transition Function -/

private def meyerBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma meyerBump_symm (t : ℝ) : meyerBump (1 - t) = meyerBump t := by
  simpa only [show (1 / 2 : ℝ) - (t - 1 / 2) = 1 - t by ring,
    show (1 / 2 : ℝ) + (t - 1 / 2) = t by ring] using meyerBump.sub (t - 1 / 2)

private lemma meyerBump_support : Function.support meyerBump = Set.Ioo (0 : ℝ) 1 := by
  rw [meyerBump.support_eq]; ext t
  simp only [meyerBump, Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma meyerBump_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : meyerBump t = 0 := by
  rw [← Function.notMem_support, meyerBump_support, Set.mem_Ioo]; exact fun h ↦ h.1.not_ge ht

private lemma meyerBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : meyerBump t = 0 := by
  rw [← Function.notMem_support, meyerBump_support, Set.mem_Ioo]; exact fun h ↦ h.2.not_ge ht

private def meyerMass : ℝ := ∫ s in (0 : ℝ)..1, meyerBump s

private lemma meyerMass_pos : 0 < meyerMass := by
  refine intervalIntegral.integral_pos zero_lt_one meyerBump.continuous.continuousOn
    (fun _ _ ↦ meyerBump.nonneg) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [meyerBump.one_of_mem_closedBall (Metric.mem_closedBall_self meyerBump.rIn_pos.le)]
  exact one_pos

private def meyerNu (t : ℝ) : ℝ := (∫ s in (0 : ℝ)..t, meyerBump s) / meyerMass

private lemma contDiff_meyerNu : ContDiff ℝ ∞ meyerNu := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, meyerBump s
  have hderiv : ∀ t : ℝ, HasDerivAt F (meyerBump t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (meyerBump.continuous.intervalIntegrable 0 t)
      (meyerBump.continuous.stronglyMeasurableAtFilter _ _) meyerBump.continuous.continuousAt
  exact (contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, by
    rw [show deriv F = meyerBump from funext fun t ↦ (hderiv t).deriv]
    exact meyerBump.contDiff⟩).div_const meyerMass

private lemma meyerNu_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : meyerNu t = 0 := by
  rw [meyerNu]
  have h0 : ∫ s in (0 : ℝ)..t, meyerBump s = 0 := by
    rw [intervalIntegral.integral_symm, neg_eq_zero,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
        meyerBump_eq_zero_of_le_zero ((Set.uIcc_of_le ht ▸ hs).2),
      intervalIntegral.integral_zero]
  rw [h0, zero_div]

private lemma meyerNu_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : meyerNu t = 1 := by
  rw [meyerNu]
  have h1 : ∫ s in (1 : ℝ)..t, meyerBump s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
        meyerBump_eq_zero_of_one_le ((Set.uIcc_of_le ht ▸ hs).1),
      intervalIntegral.integral_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (meyerBump.continuous.intervalIntegrable (μ := volume) 0 1)
    (meyerBump.continuous.intervalIntegrable (μ := volume) 1 t)
  rw [h1, add_zero] at hsplit
  rw [← hsplit]; exact div_self meyerMass_pos.ne'

private lemma meyerNu_add_one_sub (t : ℝ) : meyerNu t + meyerNu (1 - t) = 1 := by
  rw [meyerNu, meyerNu, ← add_div, div_eq_one_iff_eq meyerMass_pos.ne']
  have hsub : ∫ s in (0 : ℝ)..(1 - t), meyerBump s = ∫ u in t..1, meyerBump u := by
    have hc :=
      intervalIntegral.integral_comp_sub_left (fun s ↦ meyerBump s) 1 (a := 0) (b := 1 - t)
    simp only [sub_zero, sub_sub_cancel] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun s _ ↦ (meyerBump_symm s).symm
  rw [hsub]
  exact intervalIntegral.integral_add_adjacent_intervals
    (meyerBump.continuous.intervalIntegrable 0 t) (meyerBump.continuous.intervalIntegrable t 1)

/-! ### 2. The Meyer Scaling Window `meyerTheta` and Wavelet Symbol `meyerOmega` -/

/-- The smooth compactly supported Meyer frequency-domain scaling window $\theta(\xi)$ supported
in $[-2/3, 2/3]$, identically $1$ on $[-1/3, 1/3]$, and satisfying $\theta(\xi)^2 + \theta(1 -
\xi)^2 = 1$ on $[0, 1]$. -/
def meyerTheta (ξ : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * meyerNu (3 * ξ - 1)) *
    Real.cos ((Real.pi / 2) * meyerNu (-3 * ξ - 1))

/-- Smoothness of the Meyer scaling window `meyerTheta`. -/
theorem contDiff_meyerTheta : ContDiff ℝ ∞ meyerTheta :=
  (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_meyerNu.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))).mul
  (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_meyerNu.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))))

/-- Even symmetry `meyerTheta (-ξ) = meyerTheta ξ`. -/
theorem meyerTheta_neg (ξ : ℝ) : meyerTheta (-ξ) = meyerTheta ξ := by
  simp only [meyerTheta]
  rw [show (3 : ℝ) * (-ξ) - 1 = -3 * ξ - 1 by ring,
    show (-3 : ℝ) * (-ξ) - 1 = 3 * ξ - 1 by ring, mul_comm]

private lemma meyerTheta_eq_cos_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    meyerTheta ξ = Real.cos ((Real.pi / 2) * meyerNu (3 * ξ - 1)) := by
  rw [meyerTheta, meyerNu_eq_zero_of_le_zero (by linarith : -3 * ξ - 1 ≤ 0),
    mul_zero, Real.cos_zero, mul_one]

/-- `meyerTheta ξ = 1` on `[-1/3, 1/3]`. -/
theorem meyerTheta_eq_one_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 3) : meyerTheta ξ = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hξ
  rw [meyerTheta, meyerNu_eq_zero_of_le_zero (by linarith : 3 * ξ - 1 ≤ 0),
    meyerNu_eq_zero_of_le_zero (by linarith : -3 * ξ - 1 ≤ 0)]
  simp

/-- `meyerTheta ξ = 0` for `2/3 ≤ |ξ|`. -/
theorem meyerTheta_eq_zero_of_le_abs {ξ : ℝ} (hξ : 2 / 3 ≤ |ξ|) : meyerTheta ξ = 0 := by
  rcases le_or_gt 0 ξ with hpos | hneg
  · rw [abs_of_nonneg hpos] at hξ
    rw [meyerTheta_eq_cos_of_nonneg hpos, meyerNu_eq_one_of_one_le (by linarith), mul_one,
      Real.cos_pi_div_two]
  · rw [abs_of_neg hneg] at hξ
    rw [← meyerTheta_neg, meyerTheta_eq_cos_of_nonneg (by linarith),
      meyerNu_eq_one_of_one_le (by linarith), mul_one, Real.cos_pi_div_two]

/-- Compact support of `meyerTheta`. -/
theorem hasCompactSupport_meyerTheta : HasCompactSupport meyerTheta :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 / 3 : ℝ)) (b := 2 / 3))
    fun ξ hξ ↦ by
      by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hξ (meyerTheta_eq_zero_of_le_abs (by
        rcases hnot with h1 | h2
        · exact le_trans (by linarith) (neg_le_abs ξ)
        · exact le_trans h2.le (le_abs_self ξ)))

private lemma meyerTheta_one_sub {ξ : ℝ} (hξ1 : ξ ≤ 1) :
    meyerTheta (1 - ξ) = Real.sin ((Real.pi / 2) * meyerNu (3 * ξ - 1)) := by
  rw [meyerTheta_eq_cos_of_nonneg (by linarith),
    show 3 * (1 - ξ) - 1 = 1 - (3 * ξ - 1) by ring,
    show meyerNu (1 - (3 * ξ - 1)) = 1 - meyerNu (3 * ξ - 1) by
      linarith [meyerNu_add_one_sub (3 * ξ - 1)],
    mul_sub, mul_one, Real.cos_pi_div_two_sub]

/-- Partition-of-unity identity $\theta(\xi)^2 + \theta(\xi - 1)^2 = 1$ on $[0, 1]$. -/
theorem meyerTheta_sq_add_sub_one_sq {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    meyerTheta ξ ^ 2 + meyerTheta (ξ - 1) ^ 2 = 1 := by
  rw [show ξ - 1 = -(1 - ξ) by ring, meyerTheta_neg,
    meyerTheta_eq_cos_of_nonneg h0, meyerTheta_one_sub h1]
  exact Real.cos_sq_add_sin_sq _

/-- Uniform norm bound `‖meyerTheta ξ‖ ≤ 1`. -/
theorem norm_meyerTheta_le_one (ξ : ℝ) : ‖meyerTheta ξ‖ ≤ 1 := by
  rw [meyerTheta, Real.norm_eq_abs, abs_mul]
  calc |Real.cos _| * |Real.cos _| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private def meyerAlphaPos (ξ : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * meyerNu (3 * ξ - 1)) *
    Real.cos ((Real.pi / 2) * meyerNu (3 * ξ / 2 - 1))

private def meyerAlpha (ξ : ℝ) : ℝ := meyerAlphaPos ξ + meyerAlphaPos (-ξ)

private lemma contDiff_meyerAlphaPos : ContDiff ℝ ∞ meyerAlphaPos :=
  (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_meyerNu.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))).mul
  (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_meyerNu.comp
    (((contDiff_const.mul contDiff_id).div_const 2).sub contDiff_const))))

private lemma contDiff_meyerAlpha : ContDiff ℝ ∞ meyerAlpha :=
  contDiff_meyerAlphaPos.add (contDiff_meyerAlphaPos.comp contDiff_neg)

private lemma meyerAlpha_neg (ξ : ℝ) : meyerAlpha (-ξ) = meyerAlpha ξ := by
  simp only [meyerAlpha, neg_neg, add_comm]

private lemma meyerAlphaPos_eq_zero_of_le {ξ : ℝ} (hξ : ξ ≤ 1 / 3) : meyerAlphaPos ξ = 0 := by
  rw [meyerAlphaPos, meyerNu_eq_zero_of_le_zero (by linarith), mul_zero, Real.sin_zero, zero_mul]

private lemma meyerAlphaPos_eq_zero_of_ge {ξ : ℝ} (hξ : 4 / 3 ≤ ξ) : meyerAlphaPos ξ = 0 := by
  rw [meyerAlphaPos, meyerNu_eq_one_of_one_le (by linarith : 1 ≤ 3 * ξ / 2 - 1),
    mul_one, Real.cos_pi_div_two, mul_zero]

private lemma meyerAlpha_eq_pos_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    meyerAlpha ξ = meyerAlphaPos ξ := by
  rw [meyerAlpha, meyerAlphaPos_eq_zero_of_le (by linarith : -ξ ≤ 1 / 3), add_zero]

private lemma meyerAlpha_eq_zero_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 3) : meyerAlpha ξ = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hξ
  rw [meyerAlpha, meyerAlphaPos_eq_zero_of_le h2, meyerAlphaPos_eq_zero_of_le (by linarith),
    add_zero]

private lemma meyerAlpha_eq_zero_of_le_abs {ξ : ℝ} (hξ : 4 / 3 ≤ |ξ|) : meyerAlpha ξ = 0 := by
  rcases le_or_gt 0 ξ with hpos | hneg
  · rw [abs_of_nonneg hpos] at hξ
    rw [meyerAlpha_eq_pos_of_nonneg hpos, meyerAlphaPos_eq_zero_of_ge hξ]
  · rw [abs_of_neg hneg] at hξ
    rw [← meyerAlpha_neg, meyerAlpha_eq_pos_of_nonneg (by linarith), meyerAlphaPos_eq_zero_of_ge hξ]

private lemma meyerAlpha_sq_eq {ξ : ℝ} :
    meyerAlpha ξ ^ 2 = meyerTheta (ξ / 2) ^ 2 - meyerTheta ξ ^ 2 := by
  wlog hpos : 0 ≤ ξ
  · simpa only [meyerAlpha_neg, neg_div, meyerTheta_neg] using this (by linarith : 0 ≤ -ξ)
  rw [meyerAlpha_eq_pos_of_nonneg hpos, meyerAlphaPos]
  rcases le_or_gt ξ (1 / 3) with h1 | h1
  · have h12 : |ξ / 2| ≤ 1 / 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h11 : |ξ| ≤ 1 / 3 := by rw [abs_of_nonneg hpos]; exact h1
    rw [meyerNu_eq_zero_of_le_zero (by linarith), mul_zero, Real.sin_zero, zero_mul,
      zero_pow two_ne_zero, meyerTheta_eq_one_of_abs_le h12, meyerTheta_eq_one_of_abs_le h11,
      one_pow, sub_self]
  · rcases le_or_gt ξ (2 / 3) with h2 | h2
    · have h12 : |ξ / 2| ≤ 1 / 3 := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [meyerNu_eq_zero_of_le_zero (by linarith : 3 * ξ / 2 - 1 ≤ 0), mul_zero, Real.cos_zero,
        mul_one, meyerTheta_eq_one_of_abs_le h12, meyerTheta_eq_cos_of_nonneg hpos, one_pow,
        Real.sin_sq]
    · have h20 : 2 / 3 ≤ |ξ| := by rw [abs_of_nonneg hpos]; exact h2.le
      rw [meyerNu_eq_one_of_one_le (by linarith : 1 ≤ 3 * ξ - 1), mul_one, Real.sin_pi_div_two,
        one_mul, meyerTheta_eq_zero_of_le_abs h20, zero_pow two_ne_zero, sub_zero,
        meyerTheta_eq_cos_of_nonneg (by linarith : 0 ≤ ξ / 2)]
      congr 2; ring_nf

private lemma meyerAlpha_two_mul_eq_theta {ζ : ℝ} (hζ : 1 / 3 ≤ |ζ|) :
    meyerAlpha (2 * ζ) = meyerTheta ζ := by
  wlog hpos : 0 ≤ ζ
  · simpa only [mul_neg, meyerAlpha_neg, meyerTheta_neg] using
      this (by simpa [abs_neg] using hζ) (by linarith : 0 ≤ -ζ)
  rw [abs_of_nonneg hpos] at hζ
  rw [meyerAlpha_eq_pos_of_nonneg (by linarith), meyerAlphaPos,
    meyerNu_eq_one_of_one_le (by linarith : 1 ≤ 3 * (2 * ζ) - 1), mul_one, Real.sin_pi_div_two,
    one_mul, meyerTheta_eq_cos_of_nonneg hpos]
  congr 2; ring_nf

/-- The smooth compactly supported Meyer frequency-domain mother wavelet symbol
$\Omega(\xi) = e^{-\pi i \xi} \alpha(\xi)$, supported in $[-4/3, -1/3] \cup [1/3, 4/3]$. -/
def meyerOmega (ξ : ℝ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * ξ) * (meyerAlpha ξ : ℂ)

/-- Smoothness of the Meyer wavelet symbol `meyerOmega`. -/
theorem contDiff_meyerOmega : ContDiff ℝ ∞ meyerOmega :=
  (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
    (Complex.ofRealCLM.contDiff.comp contDiff_meyerAlpha)

/-- Compact support of `meyerOmega`. -/
theorem hasCompactSupport_meyerOmega : HasCompactSupport meyerOmega :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(4 / 3 : ℝ)) (b := 4 / 3))
    fun ξ hξ ↦ by
      by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hξ (by
        simp [meyerOmega, meyerAlpha_eq_zero_of_le_abs (by
          rcases hnot with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs ξ)
          · exact le_trans h2.le (le_abs_self ξ))])

/-- Hermitian symmetry `star (meyerOmega (-ξ)) = meyerOmega ξ`. -/
theorem star_meyerOmega_neg (ξ : ℝ) : star (meyerOmega (-ξ)) = meyerOmega ξ := by
  simp only [meyerOmega, meyerAlpha_neg, map_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg, Complex.conj_I]
  congr 2; push_cast; ring

/-- `meyerOmega ξ = 0` for `|ξ| ≤ 1/3`. -/
theorem meyerOmega_eq_zero_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 3) : meyerOmega ξ = 0 := by
  simp [meyerOmega, meyerAlpha_eq_zero_of_abs_le hξ]

/-- `meyerOmega ξ = 0` for `4/3 ≤ |ξ|`. -/
theorem meyerOmega_eq_zero_of_le_abs {ξ : ℝ} (hξ : 4 / 3 ≤ |ξ|) : meyerOmega ξ = 0 := by
  simp [meyerOmega, meyerAlpha_eq_zero_of_le_abs hξ]

/-- Uniform norm bound `‖meyerOmega ξ‖ ≤ 1`. -/
theorem norm_meyerOmega_le_one (ξ : ℝ) : ‖meyerOmega ξ‖ ≤ 1 := by
  rw [meyerOmega, norm_mul,
    show -Real.pi * Complex.I * (ξ : ℂ) = ↑(-Real.pi * ξ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt 0 ξ with hpos | hneg
  · rw [meyerAlpha_eq_pos_of_nonneg hpos, meyerAlphaPos, abs_mul]
    calc |Real.sin _| * |Real.cos _| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [← meyerAlpha_neg, meyerAlpha_eq_pos_of_nonneg (by linarith), meyerAlphaPos, abs_mul]
    calc |Real.sin _| * |Real.cos _| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma star_meyerOmega_eq (ξ : ℝ) :
    star (meyerOmega ξ) = Complex.exp (Real.pi * Complex.I * ↑ξ) * (meyerAlpha ξ : ℂ) := by
  simp only [meyerOmega, map_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, map_neg, Complex.conj_I, neg_mul_neg]

/-- On `2/3 ≤ |ξ|`, `star (meyerOmega ξ) = cexp (π i ξ) * meyerTheta (ξ / 2)`. -/
theorem star_meyerOmega_of_two_thirds_le {ξ : ℝ} (hξ : 2 / 3 ≤ |ξ|) :
    star (meyerOmega ξ) =
      Complex.exp (Real.pi * Complex.I * ↑ξ) * (meyerTheta (ξ / 2) : ℂ) := by
  have ha : meyerAlpha ξ = meyerTheta (ξ / 2) := by
    have hζ : 1 / 3 ≤ |ξ / 2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    simpa [mul_div_cancel₀ ξ (two_ne_zero : (2 : ℝ) ≠ 0)] using meyerAlpha_two_mul_eq_theta hζ
  rw [star_meyerOmega_eq, ha]

/-- On `[1/3, 2/3]`, `star (meyerOmega η) = cexp (π i η) * meyerTheta (η - 1)`. -/
theorem star_meyerOmega_mid_zero {η : ℝ} (h0 : 1 / 3 ≤ η) (h1 : η ≤ 2 / 3) :
    star (meyerOmega η) =
      Complex.exp (Real.pi * Complex.I * ↑η) * (meyerTheta (η - 1) : ℂ) := by
  have ha : meyerAlpha η = meyerTheta (η - 1) := by
    rw [show η - 1 = -(1 - η) by ring, meyerTheta_neg, meyerTheta_one_sub (by linarith),
      meyerAlpha_eq_pos_of_nonneg (by linarith), meyerAlphaPos,
      meyerNu_eq_zero_of_le_zero (by linarith : 3 * η / 2 - 1 ≤ 0), mul_zero,
      Real.cos_zero, mul_one]
  rw [star_meyerOmega_eq, ha]

/-- On `[1/3, 2/3]`, `star (meyerOmega (η - 1)) = -cexp (π i η) * meyerTheta η`. -/
theorem star_meyerOmega_mid_sub_one {η : ℝ} (h0 : 1 / 3 ≤ η) (h1 : η ≤ 2 / 3) :
    star (meyerOmega (η - 1)) =
      -Complex.exp (Real.pi * Complex.I * ↑η) * (meyerTheta η : ℂ) := by
  have ha : meyerAlpha (η - 1) = meyerTheta η := by
    rw [show η - 1 = -(1 - η) by ring, meyerAlpha_neg,
      meyerAlpha_eq_pos_of_nonneg (by linarith), meyerAlphaPos,
      meyerNu_eq_zero_of_le_zero (by linarith : 3 * (1 - η) / 2 - 1 ≤ 0),
      mul_zero, Real.cos_zero, mul_one, show 3 * (1 - η) - 1 = 1 - (3 * η - 1) by ring,
      show meyerNu (1 - (3 * η - 1)) = 1 - meyerNu (3 * η - 1) by
        linarith [meyerNu_add_one_sub (3 * η - 1)],
      mul_sub, mul_one, Real.sin_pi_div_two_sub, meyerTheta_eq_cos_of_nonneg (by linarith)]
  rw [star_meyerOmega_eq, ha,
    show Real.pi * Complex.I * ↑(η - 1) =
      Real.pi * Complex.I * ↑η + -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

/-- `star (meyerOmega ξ) * meyerOmega ξ` expressed as a real squared modulus. -/
theorem star_meyerOmega_mul_meyerOmega (ξ : ℝ) :
    star (meyerOmega ξ) * meyerOmega ξ =
      ((meyerTheta (ξ / 2) ^ 2 - meyerTheta ξ ^ 2 : ℝ) : ℂ) := by
  rw [star_meyerOmega_eq, meyerOmega]
  calc (Complex.exp (Real.pi * Complex.I * ↑ξ) * ↑(meyerAlpha ξ)) *
        (Complex.exp (-Real.pi * Complex.I * ↑ξ) * ↑(meyerAlpha ξ))
      = Complex.exp (Real.pi * Complex.I * ↑ξ + -Real.pi * Complex.I * ↑ξ) *
          (↑(meyerAlpha ξ) * ↑(meyerAlpha ξ)) := by rw [Complex.exp_add]; ring
    _ = ((meyerAlpha ξ ^ 2 : ℝ) : ℂ) := by
        rw [show Real.pi * Complex.I * ↑ξ + -Real.pi * Complex.I * ↑ξ = 0 by ring,
          Complex.exp_zero, one_mul, ← Complex.ofReal_mul, ← sq]
    _ = ((meyerTheta (ξ / 2) ^ 2 - meyerTheta ξ ^ 2 : ℝ) : ℂ) := by rw [meyerAlpha_sq_eq]

/-- Relation between `cexp (2 π i ζ) * meyerOmega ζ` and `star (meyerOmega ζ)`. -/
theorem cexp_two_pi_mul_meyerOmega (ζ : ℝ) :
    Complex.exp (Real.pi * Complex.I * (2 * ↑ζ)) * meyerOmega ζ = star (meyerOmega ζ) := by
  calc Complex.exp (Real.pi * Complex.I * (2 * ↑ζ)) * meyerOmega ζ
      = (Complex.exp (Real.pi * Complex.I * (2 * ↑ζ)) *
          Complex.exp (-Real.pi * Complex.I * ↑ζ)) * (meyerAlpha ζ : ℂ) := by
          rw [meyerOmega]; ring
    _ = Complex.exp (Real.pi * Complex.I * ↑ζ) * (meyerAlpha ζ : ℂ) := by
          rw [← Complex.exp_add,
            show Real.pi * Complex.I * (2 * ↑ζ) + -Real.pi * Complex.I * ↑ζ =
              Real.pi * Complex.I * ↑ζ by ring]
    _ = star (meyerOmega ζ) := (star_meyerOmega_eq ζ).symm

/-! ### 3. Periodization and Orthogonality Integrals -/

/-- Inverse Fourier transform of a Hermitian Schwartz function is real-valued. -/
theorem fourierInv_eq_re_of_hermitian {S : 𝓢(ℝ, ℂ)}
    (hS : ∀ ξ : ℝ, star (S (-ξ)) = S ξ) (x : ℝ) :
    (((𝓕⁻ S : 𝓢(ℝ, ℂ)) x).re : ℂ) = (𝓕⁻ S : 𝓢(ℝ, ℂ)) x := by
  rw [← Complex.conj_eq_iff_re, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
  simp_rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.star_def, RCLike.inner_apply, conj_trivial]
  have h1 : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (x * ξ)) * -Complex.I) * star (S ξ)) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (-ξ * x)) * Complex.I) * star (S ξ) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [show ↑(2 * Real.pi * (x * ξ)) * -Complex.I =
      ↑(2 * Real.pi * (-ξ * x)) * Complex.I by push_cast; ring]
  have hneg := integral_neg_eq_self (μ := volume) fun ξ : ℝ ↦
    Complex.exp (↑(2 * Real.pi * (-ξ * x)) * Complex.I) * star (S ξ)
  rw [h1, ← hneg]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [hS ξ, show ↑(2 * Real.pi * (- -ξ * x)) * Complex.I =
    ↑(2 * Real.pi * (x * ξ)) * Complex.I by push_cast; ring]

/-- Unit-interval exponential orthogonality integral. -/
theorem integral_exp_unit_interval (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (↑(2 * Real.pi * (m : ℝ) * x) * Complex.I) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * (m : ℂ) * Complex.I
    have hc : c ≠ 0 := by simp [c, hm, Real.pi_ne_zero]
    let F : ℝ → ℂ := fun x ↦ c⁻¹ * Complex.exp (c * (x : ℂ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (↑(2 * Real.pi * (m : ℝ) * x) * Complex.I)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h3 := ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1).const_mul c⁻¹
      rw [mul_left_comm, inv_mul_cancel₀ hc, mul_one] at h3
      have h3' : HasDerivAt F (Complex.exp (c * ↑x)) x := h3
      convert h3' using 1; congr 1; simp only [c]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
    have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      simp only [c, Complex.ofReal_one, mul_one]
      simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    dsimp only [F]; rw [h1, h0, sub_self]

/-- Integer translation invariance of `cexp (2 π i m η)`. -/
theorem cexp_two_pi_int_sub (m : ℤ) (η : ℝ) (n : ℤ) :
    Complex.exp (↑(2 * Real.pi * (m : ℝ) * (η + n)) * Complex.I) =
      Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) := by
  have hexp : ↑(2 * Real.pi * (m : ℝ) * (η + n)) * Complex.I =
      ↑(2 * Real.pi * (m : ℝ) * η) * Complex.I + ↑(m * n) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Folding an integrable function supported in `[-2, 2]` onto `[0, 1]`. -/
theorem integral_eq_unit_interval_sum_four {f : ℝ → ℂ} (hf : Integrable f volume)
    (hout : ∀ ξ ∉ Set.Icc (-2 : ℝ) 2, f ξ = 0) :
    ∫ ξ : ℝ, f ξ =
      ∫ η in (0 : ℝ)..1,
        (f (η + (-2 : ℤ)) + f (η + (-1 : ℤ)) + f η + f (η + (1 : ℤ))) := by
  have hIcc : ∫ ξ : ℝ, f ξ = ∫ ξ in (-2 : ℝ)..2, f ξ := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have hsplit : ∫ ξ in (-2 : ℝ)..2, f ξ =
      (∫ ξ in (-2 : ℝ)..(-1), f ξ) + (∫ ξ in (-1 : ℝ)..0, f ξ) +
        (∫ ξ in (0 : ℝ)..1, f ξ) + (∫ ξ in (1 : ℝ)..2, f ξ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-2) (-1)) (hi (-1) 0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-2) 0) (hi 0 1)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (-2) 1) (hi 1 2)
    rw [← h3, ← h2, ← h1]
  have hs (m : ℤ) :
      ∫ ξ in (0 + (m : ℝ))..(1 + (m : ℝ)), f ξ = ∫ η in (0 : ℝ)..1, f (η + m) :=
    (intervalIntegral.integral_comp_add_right f (m : ℝ) (a := 0) (b := 1)).symm
  have hs_m2 : ∫ ξ in (-2 : ℝ)..(-1), f ξ = ∫ η in (0 : ℝ)..1, f (η + (-2 : ℤ)) := by
    convert hs (-2) using 2 <;> norm_num
  have hs_m1 : ∫ ξ in (-1 : ℝ)..0, f ξ = ∫ η in (0 : ℝ)..1, f (η + (-1 : ℤ)) := by
    convert hs (-1) using 2 <;> norm_num
  have hs_p1 : ∫ ξ in (1 : ℝ)..2, f ξ = ∫ η in (0 : ℝ)..1, f (η + (1 : ℤ)) := by
    convert hs 1 using 2 <;> norm_num
  have hi_sh (m : ℤ) : IntervalIntegrable (fun η : ℝ ↦ f (η + m)) volume 0 1 :=
    hf.comp_add_right (m : ℝ) |>.intervalIntegrable
  rw [hIcc, hsplit, hs_m2, hs_m1, hs_p1]
  have h1 := intervalIntegral.integral_add (hi_sh (-2)) (hi_sh (-1))
  have h2 := intervalIntegral.integral_add ((hi_sh (-2)).add (hi_sh (-1))) (hi 0 1)
  have h3 := intervalIntegral.integral_add (((hi_sh (-2)).add (hi_sh (-1))).add (hi 0 1)) (hi_sh 1)
  rw [← h1, ← h2, ← h3]

private lemma integrable_of_continuous_support_Icc {f : ℝ → ℂ} (hf : Continuous f)
    (hout : ∀ ξ ∉ Set.Icc (-2 : ℝ) 2, f ξ = 0) : Integrable f volume := by
  have hind : (Set.Icc (-2 : ℝ) 2).indicator f = f := by
    ext ξ; by_cases h : ξ ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hout ξ h]
  rw [← hind]; exact (hf.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- Orthogonality of integer translates of `meyerPhi` on the frequency side. -/
theorem integral_meyerTheta_sq_exp (m : ℤ) :
    ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) *
        ((meyerTheta ξ ^ 2 : ℝ) : ℂ) = if m = 0 then 1 else 0 := by
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) * ((meyerTheta ξ ^ 2 : ℝ) : ℂ)
  have hf : Continuous f :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I)).mul
      (Complex.continuous_ofReal.comp (contDiff_meyerTheta.continuous.pow 2))
  have hout : ∀ ξ ∉ Set.Icc (-2 : ℝ) 2, f ξ = 0 := fun ξ hξ ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
    simp [f, meyerTheta_eq_zero_of_le_abs (by
      rcases hξ with h1 | h2
      · exact le_trans (by linarith) (neg_le_abs ξ)
      · exact le_trans (by linarith) (le_abs_self ξ))]
  change ∫ ξ : ℝ, f ξ = _
  rw [integral_eq_unit_interval_sum_four (integrable_of_continuous_support_Icc hf hout) hout]
  have hcongr : ∫ η in (0 : ℝ)..1, (f (η + (-2 : ℤ)) + f (η + (-1 : ℤ)) + f η + f (η + (1 : ℤ))) =
      ∫ η in (0 : ℝ)..1, Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hη
    have hz1 : meyerTheta (η + (-2 : ℤ)) = 0 :=
      meyerTheta_eq_zero_of_le_abs (le_trans (by linarith [hη.2]) (neg_le_abs _))
    have hz2 : meyerTheta (η + (1 : ℤ)) = 0 :=
      meyerTheta_eq_zero_of_le_abs (le_trans (by linarith [hη.1]) (le_abs_self _))
    have hth : meyerTheta η ^ 2 + meyerTheta (η + (-1 : ℤ)) ^ 2 = 1 := by
      simpa [← sub_eq_add_neg] using meyerTheta_sq_add_sub_one_sq hη.1 hη.2
    simp only [f, cexp_two_pi_int_sub, hz1, hz2, zero_pow two_ne_zero, Complex.ofReal_zero,
      mul_zero, zero_add, add_zero]
    rw [← mul_add, ← Complex.ofReal_add, add_comm (meyerTheta (η + (-1 : ℤ)) ^ 2), hth,
      Complex.ofReal_one, mul_one]
  rw [hcongr, integral_exp_unit_interval]

private lemma meyerAlpha_sq_add_four {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    meyerAlpha (η + (-2 : ℤ)) ^ 2 + meyerAlpha (η + (-1 : ℤ)) ^ 2 + meyerAlpha η ^ 2 +
      meyerAlpha (η + (1 : ℤ)) ^ 2 = 1 := by
  simp only [meyerAlpha_sq_eq]
  have hz1 : meyerTheta (η + (-2 : ℤ)) = 0 :=
    meyerTheta_eq_zero_of_le_abs (le_trans (by linarith) (neg_le_abs _))
  have hz2 : meyerTheta (η + (1 : ℤ)) = 0 :=
    meyerTheta_eq_zero_of_le_abs (le_trans (by linarith) (le_abs_self _))
  have hs0 : meyerTheta (η / 2) ^ 2 + meyerTheta (η / 2 - 1) ^ 2 = 1 :=
    meyerTheta_sq_add_sub_one_sq (ξ := η / 2) (by linarith) (by linarith)
  have hs1 : meyerTheta ((η + 1) / 2) ^ 2 + meyerTheta ((η - 1) / 2) ^ 2 = 1 := by
    rw [show (η - 1) / 2 = (η + 1) / 2 - 1 by ring]
    exact meyerTheta_sq_add_sub_one_sq (ξ := (η + 1) / 2) (by linarith) (by linarith)
  have hs2 := meyerTheta_sq_add_sub_one_sq h0 h1
  have hm2 : (η + ((-2 : ℤ) : ℝ)) / 2 = η / 2 - 1 := by push_cast; ring
  have hm1 : (η + ((-1 : ℤ) : ℝ)) / 2 = (η - 1) / 2 := by push_cast; ring
  have hm1' : η + ((-1 : ℤ) : ℝ) = η - 1 := by push_cast; ring
  have hp1 : (η + ((1 : ℤ) : ℝ)) / 2 = (η + 1) / 2 := by push_cast; ring
  rw [hz1, hz2, hm2, hm1, hm1', hp1]; linarith

/-- Orthogonality of same-scale integer translates of `meyerPsi` on the frequency side. -/
theorem integral_meyerOmega_normSq_exp (m : ℤ) :
    ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) *
        (star (meyerOmega ξ) * meyerOmega ξ) = if m = 0 then 1 else 0 := by
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) * ((meyerAlpha ξ ^ 2 : ℝ) : ℂ)
  have heq : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) *
      (star (meyerOmega ξ) * meyerOmega ξ)) = f := by
    ext ξ; simp only [f, star_meyerOmega_mul_meyerOmega, meyerAlpha_sq_eq]
  rw [heq]
  have hf : Continuous f :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I)).mul
      (Complex.continuous_ofReal.comp (contDiff_meyerAlpha.continuous.pow 2))
  have hout : ∀ ξ ∉ Set.Icc (-2 : ℝ) 2, f ξ = 0 := fun ξ hξ ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
    simp [f, meyerAlpha_eq_zero_of_le_abs (by
      rcases hξ with h1 | h2
      · exact le_trans (by linarith) (neg_le_abs ξ)
      · exact le_trans (by linarith) (le_abs_self ξ))]
  change ∫ ξ : ℝ, f ξ = _
  rw [integral_eq_unit_interval_sum_four (integrable_of_continuous_support_Icc hf hout) hout]
  have hcongr : ∫ η in (0 : ℝ)..1, (f (η + (-2 : ℤ)) + f (η + (-1 : ℤ)) + f η + f (η + (1 : ℤ))) =
      ∫ η in (0 : ℝ)..1, Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hη
    simp only [f, cexp_two_pi_int_sub]
    calc _ = Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) *
          ((meyerAlpha (η + (-2 : ℤ)) ^ 2 + meyerAlpha (η + (-1 : ℤ)) ^ 2 + meyerAlpha η ^ 2 +
            meyerAlpha (η + (1 : ℤ)) ^ 2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_add]; ring
      _ = Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) := by
          rw [meyerAlpha_sq_add_four hη.1 hη.2, Complex.ofReal_one, mul_one]
  rw [hcongr, integral_exp_unit_interval]

private lemma meyerTheta_mul_meyerAlpha_shift {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    meyerTheta (η - 1) * meyerAlpha (η - 1) = meyerTheta η * meyerAlpha η := by
  rcases le_or_gt η (1 / 3) with ha | ha
  · rw [meyerTheta_eq_zero_of_le_abs (le_trans (by linarith) (neg_le_abs _)), zero_mul,
      meyerAlpha_eq_zero_of_abs_le (by rw [abs_of_nonneg h0]; exact ha), mul_zero]
  · rcases le_or_gt η (2 / 3) with hb | hb
    · have hth1 : meyerTheta (η - 1) = Real.sin ((Real.pi / 2) * meyerNu (3 * η - 1)) := by
        rw [show η - 1 = -(1 - η) by ring, meyerTheta_neg, meyerTheta_one_sub h1]
      have hal0 : meyerAlpha η = Real.sin ((Real.pi / 2) * meyerNu (3 * η - 1)) := by
        rw [meyerAlpha_eq_pos_of_nonneg h0, meyerAlphaPos,
          meyerNu_eq_zero_of_le_zero (by linarith : 3 * η / 2 - 1 ≤ 0), mul_zero,
          Real.cos_zero, mul_one]
      have hal1 : meyerAlpha (η - 1) = Real.cos ((Real.pi / 2) * meyerNu (3 * η - 1)) := by
        rw [show η - 1 = -(1 - η) by ring, meyerAlpha_neg,
          meyerAlpha_eq_pos_of_nonneg (by linarith), meyerAlphaPos,
          meyerNu_eq_zero_of_le_zero (by linarith : 3 * (1 - η) / 2 - 1 ≤ 0),
          mul_zero, Real.cos_zero, mul_one,
          show 3 * (1 - η) - 1 = 1 - (3 * η - 1) by ring,
          show meyerNu (1 - (3 * η - 1)) = 1 - meyerNu (3 * η - 1) by
            linarith [meyerNu_add_one_sub (3 * η - 1)],
          mul_sub, mul_one, Real.sin_pi_div_two_sub]
      rw [hth1, hal1, meyerTheta_eq_cos_of_nonneg h0, hal0, mul_comm]
    · rw [meyerTheta_eq_zero_of_le_abs (le_trans hb.le (le_abs_self _)), zero_mul,
        meyerAlpha_eq_zero_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩), mul_zero]

/-- Orthogonality between `meyerPhi` and `meyerPsi` (and consecutive scales of `meyerPsi`) on
the frequency side. -/
theorem integral_meyerTheta_mul_meyerOmega_exp (m : ℤ) :
    ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) *
        (meyerTheta ξ : ℂ) * meyerOmega ξ = 0 := by
  let f : ℝ → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I) * (meyerTheta ξ : ℂ) * meyerOmega ξ
  have hf : Continuous f :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (m : ℝ) * ξ) * Complex.I)).mul
      (Complex.continuous_ofReal.comp contDiff_meyerTheta.continuous)).mul
      contDiff_meyerOmega.continuous
  have hout : ∀ ξ ∉ Set.Icc (-2 : ℝ) 2, f ξ = 0 := fun ξ hξ ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
    simp [f, meyerTheta_eq_zero_of_le_abs (by
      rcases hξ with h1 | h2
      · exact le_trans (by linarith) (neg_le_abs ξ)
      · exact le_trans (by linarith) (le_abs_self ξ))]
  change ∫ ξ : ℝ, f ξ = 0
  rw [integral_eq_unit_interval_sum_four (integrable_of_continuous_support_Icc hf hout) hout]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun η hη ↦ ?_,
    intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hη
  have hz1 : meyerTheta (η + (-2 : ℤ)) = 0 :=
    meyerTheta_eq_zero_of_le_abs (le_trans (by linarith [hη.2]) (neg_le_abs _))
  have hz2 : meyerTheta (η + (1 : ℤ)) = 0 :=
    meyerTheta_eq_zero_of_le_abs (le_trans (by linarith [hη.1]) (le_abs_self _))
  have hexp2 : Complex.exp (-Real.pi * Complex.I * ↑(η - 1)) =
      -Complex.exp (-Real.pi * Complex.I * ↑η) := by
    rw [show -Real.pi * Complex.I * ↑(η - 1) =
      -Real.pi * Complex.I * ↑η + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hprodC : (meyerTheta (η - 1) : ℂ) * (meyerAlpha (η - 1) : ℂ) =
      (meyerTheta η : ℂ) * (meyerAlpha η : ℂ) := by
    exact_mod_cast meyerTheta_mul_meyerAlpha_shift hη.1 hη.2
  dsimp only [f]
  rw [cexp_two_pi_int_sub m η (-2), cexp_two_pi_int_sub m η (-1), cexp_two_pi_int_sub m η 1,
    hz1, hz2, show η + ((-1 : ℤ) : ℝ) = η - 1 by push_cast; ring]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, add_zero, meyerOmega, hexp2]
  calc Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) * (meyerTheta (η - 1) : ℂ) *
          (-Complex.exp (-Real.pi * Complex.I * ↑η) * (meyerAlpha (η - 1) : ℂ)) +
        Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) * (meyerTheta η : ℂ) *
          (Complex.exp (-Real.pi * Complex.I * ↑η) * (meyerAlpha η : ℂ))
      = Complex.exp (↑(2 * Real.pi * (m : ℝ) * η) * Complex.I) *
          Complex.exp (-Real.pi * Complex.I * ↑η) *
          (-((meyerTheta (η - 1) : ℂ) * (meyerAlpha (η - 1) : ℂ)) +
            (meyerTheta η : ℂ) * (meyerAlpha η : ℂ)) := by ring
    _ = 0 := by rw [hprodC, neg_add_cancel, mul_zero]

end
end PaperLib.MeasureTheory
