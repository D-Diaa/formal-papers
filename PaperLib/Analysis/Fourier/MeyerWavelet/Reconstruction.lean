/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.MeyerWavelet.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Periodic
import TauCeti.Analysis.Fourier.Decay

/-!
# Pointwise Meyer Wavelet Reconstruction and Bandlimited Schwartz Test Functions

This module establishes the pointwise frequency-domain Meyer wavelet reconstruction theorem for
functions `F : ℝ → ℂ` that are `C^2` away from the origin, evaluates Meyer wavelet coefficients on
the fractional stable motion frequency kernel, and constructs a concrete even real-valued
bandlimited Schwartz test function `PaperLib.Real.bandlimitedTest` with spectrum in
`[5/8, 7/8] ⊆ (1/2, 1)`.

## Main definitions

* `PaperLib.Real.meyerWaveletCoeff`, `PaperLib.Real.meyerFreqBasis`: Meyer wavelet coefficients
  and frequency-space basis functions at dyadic scale `j : ℤ` and shift `k : ℤ`.
* `PaperLib.Real.bandlimitedTestHat`, `PaperLib.Real.bandlimitedTest`: smooth even compactly
  supported spectral bump and its inverse Fourier transform.

## Main results

* `PaperLib.Real.meyerWavelet_scale_sum`: single-scale Fourier series expansion and aliasing
  formula for `∑' k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ`.
* `PaperLib.Real.meyerWavelet_reconstruct`: pointwise dyadic Meyer reconstruction
  `∑' j : ℤ, (∑' k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ) = F ξ` for `ξ ≠ 0`.
* `PaperLib.Real.meyerWaveletCoeff_hfsmKernel`: evaluation of Meyer coefficients of the fractional
  kernel `(exp (i t ξ) - 1) / |ξ|^{H + 1/α}` in terms of `PaperLib.Real.meyerFractionalPsi`.
* `PaperLib.Real.bandlimitedTest_even`, `PaperLib.Real.contDiff_bandlimitedTest`,
  `PaperLib.Real.exists_bandlimitedTest_decay`, `PaperLib.Real.integral_bandlimitedTest_eq_zero`,
  `PaperLib.Real.fourier_bandlimitedTest`, `PaperLib.Real.bandlimitedTestHat_pos_integral`,
  `PaperLib.Real.bandlimitedTestHat_disjoint_dyadic`.

## References

* Y. Meyer, *Wavelets and Operators*, Cambridge University Press, 1989,
  DOI `10.1017/cbo9780511623820`.
* P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511623790`.
* I. Daubechies, *Orthonormal bases of compactly supported wavelets*, Comm. Pure Appl. Math. 41
  (1988), no. 7, 909–996, DOI `10.1002/cpa.3160410705`.
* Y. Meyer, F. Sellan, and M. S. Taqqu, *Wavelets, generalized white noise and fractional
  integration: The synthesis of fractional Brownian motion*, J. Fourier Anal. Appl. 5 (1999),
  no. 5, 465–494, DOI `10.1007/bf01261639`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff FourierTransform Interval Real SchwartzMap Topology

namespace PaperLib.Real

/-! ### 1. Meyer Wavelet Coefficients and Single-Scale Aliasing Formula -/

section Reconstruction

/-- Frequency-space Meyer wavelet coefficient of `F : ℝ → ℂ` at scale `j : ℤ` and shift
`k : ℤ`. -/
@[expose] def meyerWaveletCoeff (F : ℝ → ℂ) (j k : ℤ) : ℂ :=
  ∫ η : ℝ, F η * ((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) *
    Complex.exp (-Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * η) *
    meyerWaveletFourier ((2 : ℝ) ^ (-j) * η)

/-- Definitional unfolding of `PaperLib.Real.meyerWaveletCoeff`. -/
theorem meyerWaveletCoeff_def (F : ℝ → ℂ) (j k : ℤ) :
    meyerWaveletCoeff F j k =
      ∫ η : ℝ, F η * ((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) *
        Complex.exp (-Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * η) *
        meyerWaveletFourier ((2 : ℝ) ^ (-j) * η) :=
  rfl

/-- Frequency-space Meyer wavelet basis function `ψ̂_{j,k}(-ξ)` at scale `j : ℤ` and shift
`k : ℤ`. -/
@[expose] def meyerFreqBasis (j k : ℤ) (ξ : ℝ) : ℂ :=
  ((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) *
    Complex.exp (Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * ξ) *
    meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ)

/-- Definitional unfolding of `PaperLib.Real.meyerFreqBasis`. -/
theorem meyerFreqBasis_def (j k : ℤ) (ξ : ℝ) :
    meyerFreqBasis j k ξ =
      ((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) *
        Complex.exp (Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * ξ) *
        meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ) :=
  rfl

private lemma rpow_scale_mul (j : ℤ) :
    ((2 : ℝ) ^ j) * ((2 : ℝ) ^ (-(j : ℝ) / 2)) * ((2 : ℝ) ^ (-(j : ℝ) / 2)) = 1 := by
  rw [← rpow_intCast 2 j, ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
  have hexp : (j : ℝ) + (-(j : ℝ) / 2) + (-(j : ℝ) / 2) = 0 := by ring
  rw [hexp, rpow_zero]

private lemma meyerWaveletCoeff_change_var (F : ℝ → ℂ) (j k : ℤ) :
    meyerWaveletCoeff F j k =
      ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) *
        ∫ u : ℝ, Complex.exp (-Complex.I * (k : ℝ) * u) *
          (F ((2 : ℝ) ^ j * u) * meyerWaveletFourier u) := by
  rw [meyerWaveletCoeff_def]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hchg := (MeasureTheory.Measure.integral_comp_mul_left
    (fun η : ℝ ↦ F η * ((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) *
      Complex.exp (-Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * η) *
      meyerWaveletFourier ((2 : ℝ) ^ (-j) * η))
    ((2 : ℝ) ^ j)).symm
  rw [abs_of_pos (inv_pos.mpr hpow_pos), Complex.real_smul] at hchg
  have hmul := congrArg ((((2 : ℝ) ^ j : ℝ) : ℂ) * ·) hchg
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpow_pos.ne',
    Complex.ofReal_one, one_mul] at hmul
  rw [hmul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hcancel : (2 : ℝ) ^ (-j) * ((2 : ℝ) ^ j * u) = u := by
    rw [← mul_assoc, zpow_neg, inv_mul_cancel₀ hpow_pos.ne', one_mul]
  have hz : (2 : ℝ) ^ (-j) * (2 : ℝ) ^ j = 1 := by
    rw [zpow_neg, inv_mul_cancel₀ hpow_pos.ne']
  rw [hcancel]
  have hexp_arg : -Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * (((2 : ℝ) ^ j * u : ℝ) : ℂ) =
      -Complex.I * (k : ℝ) * u := by
    calc
      -Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * (((2 : ℝ) ^ j * u : ℝ) : ℂ)
          = -Complex.I * (k : ℝ) * ((((2 : ℝ) ^ (-j) * (2 : ℝ) ^ j : ℝ) : ℂ) * u) := by
            push_cast; ring
      _ = -Complex.I * (k : ℝ) * u := by rw [hz, Complex.ofReal_one, one_mul]
  rw [hexp_arg]
  push_cast; ring

private lemma contDiff_scaled_mul_meyerWaveletFourier {F : ℝ → ℂ}
    (hF : ∀ x ≠ 0, ContDiffAt ℝ 2 F x) (j : ℤ) :
    ContDiff ℝ 2 (fun u : ℝ ↦ F ((2 : ℝ) ^ j * u) * meyerWaveletFourier u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * π / 3)] with v hv
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
    rw [meyerWaveletFourier_eq_zero_of_abs_le hv.le, mul_zero]
  · have h2j : (2 : ℝ) ^ j * u ≠ 0 := mul_ne_zero (by positivity) hu
    exact ((hF _ h2j).comp u (contDiffAt_const.mul contDiffAt_id)).mul
      (contDiff_meyerWaveletFourier.contDiffAt)

private lemma periodization_tsum_eq_sum {G : ℝ → ℂ}
    (hsupp : ∀ u : ℝ, 8 * π / 3 ≤ |u| → G u = 0) {a b : ℝ} :
    ∃ M : ℕ, ∀ u ∈ Icc a b,
      (∑' m : ℤ, G (u + 2 * π * (m : ℝ))) =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G (u + 2 * π * (m : ℝ)) := by
  set B : ℝ := max (|a|) (|b|) + 8 * π / 3
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (2 * π))
  refine ⟨M, fun u hu ↦ tsum_eq_sum fun m hm ↦ hsupp _ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  have hu_abs : |u| ≤ max (|a|) (|b|) := abs_le.mpr
    ⟨by linarith [neg_abs_le a, hu.1, le_max_left (|a|) (|b|)],
     by linarith [le_abs_self b, hu.2, le_max_right (|a|) (|b|)]⟩
  have h2pm_lt : max (|a|) (|b|) + 8 * π / 3 < 2 * π * (M : ℝ) := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hM; dsimp only [B] at this; linarith
  have hm_abs : (M : ℝ) + 1 ≤ |(m : ℝ)| := by
    rcases hm with hlt | hgt
    · have : (m : ℝ) ≤ -((M : ℝ) + 1) := by exact_mod_cast (by omega : m ≤ -((M : ℤ) + 1))
      rw [abs_of_nonpos (by linarith : (m : ℝ) ≤ 0)]; linarith
    · have : (M : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : (M : ℤ) + 1 ≤ m)
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)]; linarith
  have h2pm_le : 2 * π * (M : ℝ) + 2 * π ≤ 2 * π * |(m : ℝ)| := by
    nlinarith [mul_le_mul_of_nonneg_left hm_abs (by positivity : 0 ≤ 2 * π)]
  have htri : 2 * π * |(m : ℝ)| - |u| ≤ |u + 2 * π * (m : ℝ)| := by
    have h1 := norm_sub_le (u + 2 * π * (m : ℝ)) u
    rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
    linarith
  linarith [pi_pos]

private lemma periodization_periodic (G : ℝ → ℂ) :
    Function.Periodic (fun u : ℝ ↦ ∑' m : ℤ, G (u + 2 * π * (m : ℝ))) (2 * π) := by
  intro u
  have hshift : (fun m : ℤ ↦ G (u + 2 * π + 2 * π * (m : ℝ))) =
      (fun m : ℤ ↦ G (u + 2 * π * (m : ℝ))) ∘ (Equiv.addRight (1 : ℤ)) := by
    ext m
    simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    congr 1; ring
  dsimp only
  rw [hshift]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ ↦ G (u + 2 * π * (m : ℝ)))

private lemma periodization_contDiff {G : ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ u : ℝ, 8 * π / 3 ≤ |u| → G u = 0) :
    ContDiff ℝ 2 (fun u : ℝ ↦ ∑' m : ℤ, G (u + 2 * π * (m : ℝ))) := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  obtain ⟨M, hM⟩ := periodization_tsum_eq_sum hsupp (a := u₀ - 1) (b := u₀ + 1)
  have hcd_fin : ContDiff ℝ 2
      (fun u : ℝ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), G (u + 2 * π * (m : ℝ))) :=
    ContDiff.sum fun m _ ↦ hG.comp (contDiff_id.add contDiff_const)
  refine hcd_fin.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by linarith : u₀ - 1 < u₀) (by linarith : u₀ < u₀ + 1)] with u hu
  exact hM u hu

private lemma periodization_integral_eq {G : ℝ → ℂ} (hG_cont : Continuous G)
    (hsupp : ∀ u : ℝ, 8 * π / 3 ≤ |u| → G u = 0) (k : ℤ) :
    (∫ u in (0 : ℝ)..2 * π, Complex.exp (-Complex.I * (k : ℝ) * u) *
        (∑' m : ℤ, G (u + 2 * π * (m : ℝ)))) =
      ∫ v : ℝ, Complex.exp (-Complex.I * (k : ℝ) * v) * G v := by
  let f : ℝ → ℂ := fun v ↦ Complex.exp (-Complex.I * (k : ℝ) * v) * G v
  have hf_cont : Continuous f := (Complex.continuous_exp.comp (by fun_prop)).mul hG_cont
  have hf_supp : ∀ v : ℝ, 8 * π / 3 ≤ |v| → f v = 0 := fun v hv ↦ by
    dsimp [f]; rw [hsupp v hv, mul_zero]
  have htsum_eq : ∀ u ∈ Icc (0 : ℝ) (2 * π),
      (∑' m : ℤ, G (u + 2 * π * (m : ℝ))) =
        ∑ m ∈ Finset.Icc (-2 : ℤ) 2, G (u + 2 * π * (m : ℝ)) := fun u hu ↦ by
    refine tsum_eq_sum fun m hm ↦ hsupp _ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hlt | hgt
    · have hm_le : (m : ℝ) ≤ -3 := by exact_mod_cast (by omega : m ≤ -3)
      have hle : u + 2 * π * (m : ℝ) ≤ -(8 * π / 3) := by nlinarith [hu.1, hu.2, pi_pos]
      rw [abs_of_nonpos (by linarith [pi_pos])]; linarith
    · have hm_ge : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      have hge : 8 * π / 3 ≤ u + 2 * π * (m : ℝ) := by nlinarith [hu.1, hu.2, pi_pos]
      rw [abs_of_nonneg (by linarith [pi_pos])]; exact hge
  have hcongr : EqOn
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℝ) * u) * (∑' m : ℤ, G (u + 2 * π * (m : ℝ))))
      (fun u : ℝ ↦ ∑ m ∈ Finset.Icc (-2 : ℤ) 2,
        Complex.exp (-Complex.I * (k : ℝ) * u) * G (u + 2 * π * (m : ℝ)))
      (Ioc 0 (2 * π)) := fun u hu ↦ by
    dsimp only; rw [htsum_eq u (Ioc_subset_Icc_self hu), Finset.mul_sum]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hint_m : ∀ m ∈ Finset.Icc (-2 : ℤ) 2,
      IntegrableOn (fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℝ) * u) * G (u + 2 * π * (m : ℝ)))
        (Ioc 0 (2 * π)) volume := fun m _ ↦
    ((Complex.continuous_exp.comp (by fun_prop)).mul
      (hG_cont.comp (continuous_id.add continuous_const))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [MeasureTheory.integral_finsetSum _ hint_m]
  have hpiece : ∀ m : ℤ,
      (∫ u in Ioc (0 : ℝ) (2 * π),
        Complex.exp (-Complex.I * (k : ℝ) * u) * G (u + 2 * π * (m : ℝ))) =
        ∫ v in (2 * π * (m : ℝ))..(2 * π * ((m : ℝ) + 1)), f v := fun m ↦ by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hper_e : ∀ u : ℝ, Complex.exp (-Complex.I * (k : ℝ) * u) =
        Complex.exp (-Complex.I * (k : ℝ) * ((u + 2 * π * (m : ℝ) : ℝ) : ℂ)) := fun u ↦ by
      have hexp_m : Complex.exp (-Complex.I * (k : ℝ) * ((2 * π * (m : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [show -Complex.I * (k : ℝ) * ((2 * π * (m : ℝ) : ℝ) : ℂ) =
          ((-k * m : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_m, mul_one]
    have heq_f : (fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℝ) * u) *
          G (u + 2 * π * (m : ℝ))) =
        fun u : ℝ ↦ f (u + 2 * π * (m : ℝ)) := by
      ext u; dsimp only [f]; rw [← hper_e u]
    rw [heq_f, intervalIntegral.integral_comp_add_right f (2 * π * (m : ℝ)), zero_add,
      show 2 * π + 2 * π * (m : ℝ) = 2 * π * ((m : ℝ) + 1) by ring]
  simp_rw [hpiece]
  have hsum_adj : (∑ m ∈ Finset.Icc (-2 : ℤ) 2,
      ∫ v in (2 * π * (m : ℝ))..(2 * π * ((m : ℝ) + 1)), f v) =
      ∫ v in (-(4 * π))..(6 * π), f v := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun i : ℕ ↦ 2 * π * (-2 + (i : ℝ))) (n := 5) (f := f) fun i _ ↦
        hf_cont.intervalIntegrable _ _
    have hlhs : (∑ m ∈ Finset.Icc (-2 : ℤ) 2,
          ∫ v in (2 * π * (m : ℝ))..(2 * π * ((m : ℝ) + 1)), f v) =
        ∑ i ∈ Finset.range 5,
          ∫ v in (2 * π * (-2 + (i : ℝ)))..(2 * π * (-2 + ((i + 1 : ℕ) : ℝ))), f v := by
      rw [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    rw [hlhs, hsplit, show 2 * π * (-2 + (0 : ℕ)) = -(4 * π) by norm_num; ring,
      show 2 * π * (-2 + (5 : ℕ)) = 6 * π by norm_num; ring]
  rw [hsum_adj, intervalIntegral.integral_of_le (by linarith [pi_pos])]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ hf_supp v ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
  rcases hv with hle | hgt
  · rw [abs_of_nonpos (by linarith [pi_pos])]; linarith [pi_pos]
  · rw [abs_of_nonneg (by linarith [pi_pos])]; linarith [pi_pos]

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨by positivity⟩

private lemma periodization_fourierCoeff_summable {G : ℝ → ℂ}
    (hG : ContDiff ℝ 2 G) (hsupp : ∀ u : ℝ, 8 * π / 3 ≤ |u| → G u = 0) :
    Summable (fourierCoeff ((periodization_periodic G).lift : AddCircle (2 * π) → ℂ)) := by
  let Hcirc : AddCircle (2 * π) → ℂ := (periodization_periodic G).lift
  have hHcirc_cd : ContDiff ℝ 2 (fun u : ℝ ↦ Hcirc u) := by
    simpa only [Hcirc, Function.Periodic.lift_coe] using periodization_contDiff hG hsupp
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 2 * π) hHcirc_cd
  have hdom : Summable (fun k : ℤ ↦ (if k = 0 then ‖fourierCoeff Hcirc 0‖ else 0) +
      C * |(k : ℝ)| ^ (-(2 : ℝ))) := by
    have hs0 : Summable (fun k : ℤ ↦ if k = 0 then ‖fourierCoeff Hcirc 0‖ else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk]
    exact hs0.add (Summable.mul_left C (summable_abs_int_rpow (b := 2) (by norm_num)))
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, Int.cast_zero, abs_zero]
    have hC0 : 0 ≤ C := by simpa using hC 0
    linarith [show 0 ≤ C * (0 : ℝ) ^ (-(2 : ℝ)) by positivity]
  · simp only [hk, ↓reduceIte, zero_add]
    have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    have hpow2 : |(k : ℝ)| ^ (-(2 : ℝ)) = (|(k : ℝ)| ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hk_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow2, le_mul_inv_iff₀ (pow_pos hk_pos 2), mul_comm]
    linarith [hC k]

private lemma periodization_fourierCoeff_eq {G : ℝ → ℂ}
    (hG_cont : Continuous G) (hsupp : ∀ u : ℝ, 8 * π / 3 ≤ |u| → G u = 0) (k : ℤ) :
    fourierCoeff ((periodization_periodic G).lift : AddCircle (2 * π) → ℂ) k =
      (2 * π : ℂ)⁻¹ * ∫ u : ℝ, Complex.exp (-Complex.I * (k : ℝ) * u) * G u := by
  let Hcirc : AddCircle (2 * π) → ℂ := (periodization_periodic G).lift
  rw [fourierCoeff_eq_intervalIntegral Hcirc k 0, zero_add, one_div, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [← periodization_integral_eq hG_cont hsupp k]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [Hcirc]
  rw [smul_eq_mul, fourier_coe_apply, Function.Periodic.lift_coe]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- Single-scale Meyer wavelet sum equals the `2π`-periodized Fourier sum with aliasing shifts:
for any `F : ℝ → ℂ` that is `C^2` on `ℝ \ {0}`, any `j : ℤ`, and any `ξ : ℝ`, the `k`-series
converges and evaluates to `2π ψ̂(-2^{-j} ξ) ∑' m, F(ξ + 2π m 2^j) ψ̂(2^{-j} ξ + 2π m)`. -/
theorem meyerWavelet_scale_sum {F : ℝ → ℂ} (hF : ∀ x ≠ 0, ContDiffAt ℝ 2 F x)
    (j : ℤ) (ξ : ℝ) :
    Summable (fun k : ℤ ↦ meyerWaveletCoeff F j k * meyerFreqBasis j k ξ) ∧
      ∑' k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ =
        2 * π * meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ) *
          ∑' m : ℤ, F (ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j) *
            meyerWaveletFourier ((2 : ℝ) ^ (-j) * ξ + 2 * π * (m : ℝ)) := by
  let G : ℝ → ℂ := fun u ↦ F ((2 : ℝ) ^ j * u) * meyerWaveletFourier u
  have hG_cd : ContDiff ℝ 2 G := contDiff_scaled_mul_meyerWaveletFourier hF j
  have hG_supp : ∀ u : ℝ, 8 * π / 3 ≤ |u| → G u = 0 := fun u hu ↦ by
    dsimp [G]; rw [meyerWaveletFourier_eq_zero_of_le_abs hu, mul_zero]
  let Hcirc : AddCircle (2 * π) → ℂ := (periodization_periodic G).lift
  have hcoeff_sum : Summable (fourierCoeff Hcirc) :=
    periodization_fourierCoeff_summable hG_cd hG_supp
  set u0 : ℝ := (2 : ℝ) ^ (-j) * ξ
  have hterm : ∀ k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ =
      (2 * π * meyerWaveletFourier (-u0)) *
        (fourierCoeff Hcirc k • fourier k (u0 : AddCircle (2 * π))) := fun k ↦ by
    rw [meyerWaveletCoeff_change_var, meyerFreqBasis_def, smul_eq_mul,
      periodization_fourierCoeff_eq hG_cd.continuous hG_supp k, fourier_coe_apply]
    have hexp_eq : Complex.exp (2 * ↑π * Complex.I * ↑k * ↑u0 / ↑(2 * π)) =
        Complex.exp (Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * ξ) := by
      congr 1; dsimp only [u0]; push_cast; field_simp [Real.pi_ne_zero]
    rw [hexp_eq, show -(2 : ℝ) ^ (-j) * ξ = -u0 by dsimp only [u0]; ring]
    have h2pi : (2 : ℂ) * ↑π * (2 * ↑π : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hpowC : (((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, rpow_scale_mul j, Complex.ofReal_one]
    set Iu : ℂ := ∫ u : ℝ, Complex.exp (-Complex.I * (k : ℝ) * u) * G u
    set E : ℂ := Complex.exp (Complex.I * (k : ℝ) * (2 : ℝ) ^ (-j) * ξ)
    calc
      (((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) * Iu *
          (((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) * E * meyerWaveletFourier (-u0))
          = ((((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) *
              (((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ)) *
            (meyerWaveletFourier (-u0) * (Iu * E)) := by ring
      _ = (2 * ↑π * (2 * ↑π : ℂ)⁻¹) * (meyerWaveletFourier (-u0) * (Iu * E)) := by
            rw [hpowC, ← h2pi]
      _ = (2 * ↑π * meyerWaveletFourier (-u0)) * ((2 * ↑π : ℂ)⁻¹ * Iu * E) := by ring
  let Hcmap : C(AddCircle (2 * π), ℂ) :=
    ⟨Hcirc, continuous_coinduced_dom.mpr (periodization_contDiff hG_cd hG_supp).continuous⟩
  have hsum_fourier : HasSum
      (fun k : ℤ ↦ fourierCoeff Hcirc k • fourier k (u0 : AddCircle (2 * π)))
      (Hcirc (u0 : AddCircle (2 * π))) :=
    has_pointwise_sum_fourier_series_of_summable (f := Hcmap) hcoeff_sum (u0 : AddCircle (2 * π))
  have hsum_lhs : Summable (fun k : ℤ ↦ meyerWaveletCoeff F j k * meyerFreqBasis j k ξ) :=
    (hsum_fourier.summable.mul_left (2 * (π : ℂ) * meyerWaveletFourier (-u0))).congr
      fun k ↦ (hterm k).symm
  refine ⟨hsum_lhs, ?_⟩
  rw [tsum_congr hterm, tsum_mul_left, hsum_fourier.tsum_eq]
  dsimp only [Hcirc]
  rw [Function.Periodic.lift_coe, show -(2 : ℝ) ^ (-j) * ξ = -u0 by dsimp only [u0]; ring]
  congr 1
  refine tsum_congr fun m ↦ ?_
  dsimp only [G, u0]
  have h2j_pos : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [show (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * ξ + 2 * π * (m : ℝ)) =
      ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j by
    rw [mul_add, ← mul_assoc, zpow_neg, mul_inv_cancel₀ h2j_pos, one_mul]; ring]

/-! ### 2. Pointwise Dyadic Meyer Wavelet Reconstruction -/

private lemma tsum_meyerWavelet_aliasing_finset {F : ℝ → ℂ} (j : ℤ) (ξ : ℝ) :
    2 * (π : ℂ) * meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ) *
        (∑' m : ℤ, F (ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j) *
          meyerWaveletFourier ((2 : ℝ) ^ (-j) * ξ + 2 * π * (m : ℝ))) =
      ∑ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        2 * (π : ℂ) * (meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ) *
          (F (ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j) *
            meyerWaveletFourier ((2 : ℝ) ^ (-j) * ξ + 2 * π * (m : ℝ)))) := by
  set u : ℝ := (2 : ℝ) ^ (-j) * ξ
  rw [show -(2 : ℝ) ^ (-j) * ξ = -u by dsimp only [u]; ring]
  by_cases hu : 8 * π / 3 ≤ |-u|
  · rw [meyerWaveletFourier_eq_zero_of_le_abs hu]; simp
  · rw [not_le, abs_neg] at hu
    have hts : (∑' m : ℤ, F (ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j) *
          meyerWaveletFourier (u + 2 * π * (m : ℝ))) =
        ∑ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
          F (ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j) *
            meyerWaveletFourier (u + 2 * π * (m : ℝ)) := by
      refine tsum_eq_sum fun m hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hm_ge3 : (3 : ℝ) ≤ |(m : ℝ)| := by
        rcases le_or_gt m 0 with hm0 | hm0
        · have : (m : ℝ) ≤ -3 := by exact_mod_cast (by omega : m ≤ -3)
          rw [abs_of_nonpos (by linarith : (m : ℝ) ≤ 0)]; linarith
        · have : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)]; linarith
      have hge8 : 8 * π / 3 ≤ |u + 2 * π * (m : ℝ)| := by
        have htri := norm_sub_le (u + 2 * π * (m : ℝ)) u
        rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at htri
        nlinarith [pi_pos]
      rw [meyerWaveletFourier_eq_zero_of_le_abs hge8, mul_zero]
    rw [hts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Pointwise dyadic Meyer wavelet reconstruction: for any `F : ℝ → ℂ` with
`∀ x ≠ 0, ContDiffAt ℝ 2 F x` and any nonzero frequency `ξ ≠ 0`,
`∑' j : ℤ, (∑' k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ) = F ξ`. -/
theorem meyerWavelet_reconstruct {F : ℝ → ℂ} (hF : ∀ x ≠ 0, ContDiffAt ℝ 2 F x)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∑' j : ℤ, (∑' k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ) = F ξ := by
  let T : ℤ → ℤ → ℂ := fun m j ↦
    2 * (π : ℂ) * (meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ) *
      (F (ξ + 2 * π * (m : ℝ) * (2 : ℝ) ^ j) *
        meyerWaveletFourier ((2 : ℝ) ^ (-j) * ξ + 2 * π * (m : ℝ))))
  have hT_fin : ∀ m : ℤ, Set.Finite {j : ℤ | T m j ≠ 0} := fun m ↦ by
    refine (meyerWindow_dyadic_finite_support hξ).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hj ⊢
    intro hw
    apply hj
    dsimp [T]
    have hnu : meyerWaveletFourier (-(2 : ℝ) ^ (-j) * ξ) = 0 := by
      rw [meyerWaveletFourier_def, show -(2 : ℝ) ^ (-j) * ξ = -((2 : ℝ) ^ (-j) * ξ) by ring,
        meyerWindow_even, hw, Complex.ofReal_zero, mul_zero]
    rw [hnu, zero_mul, mul_zero]
  have hT_sum : ∀ m : ℤ, Summable (T m) := fun m ↦ by
    refine summable_of_ne_finset_zero (s := (hT_fin m).toFinset) fun j hj ↦ ?_
    by_contra hne
    exact hj ((hT_fin m).mem_toFinset.mpr hne)
  have hscale : ∀ j : ℤ, (∑' k : ℤ, meyerWaveletCoeff F j k * meyerFreqBasis j k ξ) =
      ∑ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), T m j := fun j ↦ by
    rw [(meyerWavelet_scale_sum hF j ξ).2, tsum_meyerWavelet_aliasing_finset]
  simp_rw [hscale]
  rw [Summable.tsum_finsetSum (fun m _ ↦ hT_sum m)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hm0 : (∑' j : ℤ, T 0 j) = F ξ := by
    have hterm0 : ∀ j : ℤ, T 0 j = ((meyerWindow ((2 : ℝ) ^ (-j) * ξ) ^ 2 : ℝ) : ℂ) * F ξ :=
      fun j ↦ by
      dsimp [T]
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
      rw [show -(2 : ℝ) ^ (-j) * ξ = -((2 : ℝ) ^ (-j) * ξ) by ring,
        mul_comm (F ξ), ← mul_assoc (meyerWaveletFourier _),
        ← mul_assoc (2 * (π : ℂ)) _ (F ξ), meyerWaveletFourier_neg_mul_self]
    simp_rw [hterm0]
    have hsq_sum : Summable (fun j : ℤ ↦ (meyerWindow ((2 : ℝ) ^ (-j) * ξ)) ^ 2) :=
      summable_of_ne_finset_zero (s := (meyerWindow_dyadic_finite_support hξ).toFinset) fun j hj ↦
        by
          have hw : meyerWindow ((2 : ℝ) ^ (-j) * ξ) = 0 := by
            by_contra hne
            exact hj ((meyerWindow_dyadic_finite_support hξ).mem_toFinset.mpr hne)
          rw [hw, sq, mul_zero]
    have hsq_cast : ∑' j : ℤ, ((meyerWindow ((2 : ℝ) ^ (-j) * ξ) ^ 2 : ℝ) : ℂ) =
        ((∑' j : ℤ, (meyerWindow ((2 : ℝ) ^ (-j) * ξ)) ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.map_tsum hsq_sum).symm
    rw [tsum_mul_right, hsq_cast, meyerWindow_dyadic_sum_sq hξ, Complex.ofReal_one, one_mul]
  have hpair_cancel : ∀ (m₁ m₂ : ℤ), m₂ = 2 * m₁ →
      (∀ u : ℝ, 2 * (π : ℂ) * (meyerWaveletFourier (-u) *
          meyerWaveletFourier (u + 2 * π * (m₁ : ℝ))) +
        2 * (π : ℂ) * (meyerWaveletFourier (-(2 * u)) *
          meyerWaveletFourier (2 * u + 2 * π * (m₂ : ℝ))) = 0) →
      (∑' j : ℤ, T m₁ j) + (∑' j : ℤ, T m₂ j) = 0 := by
    intro m₁ m₂ hm2 hfac
    have h2sum : Summable (fun j : ℤ ↦ T m₂ ((Equiv.subRight (1 : ℤ)) j)) :=
      (hT_sum m₂).comp_injective (Equiv.subRight (1 : ℤ)).injective
    rw [((Equiv.subRight (1 : ℤ)).tsum_eq (T m₂)).symm, ← (hT_sum m₁).tsum_add h2sum]
    have hz : ∀ j : ℤ, T m₁ j + T m₂ ((Equiv.subRight (1 : ℤ)) j) = 0 := fun j ↦ by
      set u : ℝ := (2 : ℝ) ^ (-j) * ξ
      have h2u : (2 : ℝ) ^ (-(j - 1)) * ξ = 2 * u := by
        rw [show -(j - 1) = -j + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; dsimp [u]; ring
      have hF_arg : ξ + 2 * π * (m₂ : ℝ) * (2 : ℝ) ^ (j - 1) =
          ξ + 2 * π * (m₁ : ℝ) * (2 : ℝ) ^ j := by
        have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]
          ring
        rw [hm2, Int.cast_mul, Int.cast_ofNat, h2j]
        ring
      dsimp [T]; simp only [Equiv.subRight_apply]
      rw [show -(2 : ℝ) ^ (-j) * ξ = -u by dsimp [u]; ring,
        show -(2 : ℝ) ^ (-(j - 1)) * ξ = -(2 * u) by rw [← h2u]; ring, h2u, hF_arg]
      calc
        2 * (π : ℂ) * (meyerWaveletFourier (-u) *
            (F (ξ + 2 * π * (m₁ : ℝ) * (2 : ℝ) ^ j) *
              meyerWaveletFourier (u + 2 * π * (m₁ : ℝ)))) +
          2 * (π : ℂ) * (meyerWaveletFourier (-(2 * u)) *
            (F (ξ + 2 * π * (m₁ : ℝ) * (2 : ℝ) ^ j) *
              meyerWaveletFourier (2 * u + 2 * π * (m₂ : ℝ))))
            = F (ξ + 2 * π * (m₁ : ℝ) * (2 : ℝ) ^ j) *
                (2 * (π : ℂ) * (meyerWaveletFourier (-u) *
                  meyerWaveletFourier (u + 2 * π * (m₁ : ℝ))) +
                  2 * (π : ℂ) * (meyerWaveletFourier (-(2 * u)) *
                    meyerWaveletFourier (2 * u + 2 * π * (m₂ : ℝ)))) := by ring
        _ = 0 := by rw [hfac u, mul_zero]
    simp_rw [hz]; exact tsum_zero
  have hpos_cancel : (∑' j : ℤ, T 1 j) + (∑' j : ℤ, T 2 j) = 0 :=
    hpair_cancel 1 2 rfl fun u ↦ by
      rw [show u + 2 * π * ((1 : ℤ) : ℝ) = u + 2 * π by push_cast; ring,
        show 2 * u + 2 * π * ((2 : ℤ) : ℝ) = 2 * u + 4 * π by push_cast; ring]
      exact meyerWaveletFourier_aliasing_cancel u
  have hneg_cancel : (∑' j : ℤ, T (-1) j) + (∑' j : ℤ, T (-2) j) = 0 :=
    hpair_cancel (-1) (-2) rfl fun u ↦ by
      rw [show u + 2 * π * ((-1 : ℤ) : ℝ) = u - 2 * π by push_cast; ring,
        show 2 * u + 2 * π * ((-2 : ℤ) : ℝ) = 2 * u - 4 * π by push_cast; ring]
      exact meyerWaveletFourier_aliasing_cancel_neg u
  calc
    (∑' j : ℤ, T (-2) j) + ((∑' j : ℤ, T (-1) j) + ((∑' j : ℤ, T 0 j) +
        ((∑' j : ℤ, T 1 j) + ∑' j : ℤ, T 2 j)))
        = ((∑' j : ℤ, T (-1) j) + ∑' j : ℤ, T (-2) j) + (∑' j : ℤ, T 0 j) +
            ((∑' j : ℤ, T 1 j) + ∑' j : ℤ, T 2 j) := by ring
    _ = 0 + F ξ + 0 := by rw [hneg_cancel, hm0, hpos_cancel]
    _ = F ξ := by ring

end Reconstruction

/-! ### 3. Meyer Wavelet Coefficients of the Fractional Stable Kernel -/

section FractionalKernel

/-- Exact evaluation of Meyer wavelet coefficients of the fractional stable kernel
`ξ ↦ (exp (i t ξ) - 1) / |ξ|^{H + 1/α}` in terms of `PaperLib.Real.meyerFractionalPsi`. -/
theorem meyerWaveletCoeff_hfsmKernel (α H t : ℝ) (j k : ℤ) :
    meyerWaveletCoeff
        (fun ξ : ℝ ↦ (Complex.exp (Complex.I * t * ξ) - 1) /
          (((|ξ| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ)) j k =
      ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - H - 1 / α)) : ℝ) *
        ((meyerFractionalPsi α H ((2 : ℝ) ^ j * t - k) - meyerFractionalPsi α H (-k) : ℝ) : ℂ) := by
  rw [meyerWaveletCoeff_change_var]
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  set c : ℝ := ((2 : ℝ) ^ j) ^ (-(H + 1 / α))
  have hc_pref : ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) / 2)) * c =
      (2 : ℝ) ^ ((j : ℝ) * (1 / 2 - H - 1 / α)) := by
    dsimp only [c]
    rw [← rpow_intCast 2 j, ← rpow_mul (by norm_num), ← rpow_add (by norm_num),
      ← rpow_add (by norm_num)]
    congr 1; ring
  have hint_eq : (∫ u : ℝ, Complex.exp (-Complex.I * (k : ℝ) * u) *
      (((Complex.exp (Complex.I * t * (((2 : ℝ) ^ j * u : ℝ) : ℂ)) - 1) /
          (((|(2 : ℝ) ^ j * u| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ)) *
        meyerWaveletFourier u)) =
      (c : ℂ) * ∫ u : ℝ,
        (Complex.exp (Complex.I * (((2 : ℝ) ^ j * t - k : ℝ) : ℂ) * u) *
          (meyerWaveletFourier u / (((|u| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * u) *
          (meyerWaveletFourier u / (((|u| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    rcases eq_or_ne u 0 with rfl | _
    · simp [meyerWaveletFourier_eq_zero_of_abs_le (by norm_num; positivity : |(0 : ℝ)| ≤ 2 * π / 3)]
    · have hc_inv : c⁻¹ = ((2 : ℝ) ^ j) ^ (H + 1 / α) := by
        dsimp only [c]; rw [Real.rpow_neg h2j_pos.le, inv_inv]
      have hden : (((|(2 : ℝ) ^ j * u| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ) =
          (c : ℂ)⁻¹ * (((|u| : ℝ) ^ (H + 1 / α) : ℝ) : ℂ) := by
        rw [abs_mul, abs_of_pos h2j_pos, Real.mul_rpow h2j_pos.le (abs_nonneg u), ← hc_inv,
          Complex.ofReal_mul, Complex.ofReal_inv]
      have hnum : Complex.exp (-(Complex.I * (k : ℝ) * u)) *
          (Complex.exp (Complex.I * t * (((2 : ℝ) ^ j * u : ℝ) : ℂ)) - 1) =
          Complex.exp (Complex.I * u * (((2 : ℝ) ^ j * t - k : ℝ) : ℂ)) -
            Complex.exp (Complex.I * u * ((-k : ℝ) : ℂ)) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h2j_pos _).ne'
      dsimp only
      rw [hden]
      field_simp [hc_ne]
      rw [hnum]
      ring
  rw [hint_eq, ← mul_assoc, ← Complex.ofReal_mul, hc_pref]
  congr 1
  rw [integral_sub (integrable_meyerFractionalIntegrand α H _)
    (integrable_meyerFractionalIntegrand α H _),
    ← ofReal_meyerFractionalPsi α H ((2 : ℝ) ^ j * t - k),
    ← ofReal_meyerFractionalPsi α H (-k)]
  push_cast
  rfl

end FractionalKernel

/-! ### 4. Bandlimited Even Real-Valued Schwartz Test Function -/

section BandlimitedTest

/-- Smooth even nonnegative frequency-space bump supported in `{ξ | 5/8 ≤ |ξ| ≤ 7/8}`. -/
@[expose] def bandlimitedTestHat (ξ : ℝ) : ℝ :=
  smoothTransition (8 * |ξ| - 5) * smoothTransition (7 - 8 * |ξ|)

/-- Definitional unfolding of `PaperLib.Real.bandlimitedTestHat`. -/
theorem bandlimitedTestHat_def (ξ : ℝ) :
    bandlimitedTestHat ξ =
      smoothTransition (8 * |ξ| - 5) * smoothTransition (7 - 8 * |ξ|) :=
  rfl

/-- `PaperLib.Real.bandlimitedTestHat` is an even function. -/
@[simp]
theorem bandlimitedTestHat_even (ξ : ℝ) : bandlimitedTestHat (-ξ) = bandlimitedTestHat ξ := by
  simp only [bandlimitedTestHat_def, abs_neg]

/-- `PaperLib.Real.bandlimitedTestHat` is everywhere nonnegative. -/
theorem bandlimitedTestHat_nonneg (ξ : ℝ) : 0 ≤ bandlimitedTestHat ξ :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

/-- `PaperLib.Real.bandlimitedTestHat` equals `1` at `ξ = 3 / 4`. -/
theorem bandlimitedTestHat_three_fourths : bandlimitedTestHat (3 / 4) = 1 := by
  rw [bandlimitedTestHat_def, abs_of_pos (by norm_num)]
  norm_num [smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 1)]

/-- `PaperLib.Real.bandlimitedTestHat` vanishes outside `{ξ : ℝ | 5 / 8 ≤ |ξ| ∧ |ξ| ≤ 7 / 8}`. -/
theorem bandlimitedTestHat_eq_zero_of_not_mem {ξ : ℝ}
    (hξ : ¬ (5 / 8 ≤ |ξ| ∧ |ξ| ≤ 7 / 8)) : bandlimitedTestHat ξ = 0 := by
  rw [not_and_or, not_le, not_le] at hξ
  rw [bandlimitedTestHat_def]
  rcases hξ with hlt | hgt
  · rw [smoothTransition.zero_of_nonpos (x := 8 * |ξ| - 5) (by linarith), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := 7 - 8 * |ξ|) (by linarith), mul_zero]

/-- `PaperLib.Real.bandlimitedTestHat` is smooth of arbitrary order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_bandlimitedTestHat {n : ℕ∞} : ContDiff ℝ n bandlimitedTestHat := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 5 / 8)] with η hη
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
    exact bandlimitedTestHat_eq_zero_of_not_mem fun h ↦ hη.not_ge h.1
  · have habs : ContDiffAt ℝ n abs ξ := by
      rcases lt_or_gt_of_ne hξ with hneg | hpos
      · exact (contDiff_neg.contDiffAt (x := ξ)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Iio_mem_nhds hneg) fun y hy ↦ abs_of_neg hy)
      · exact (contDiff_id.contDiffAt (x := ξ)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds hpos) fun y hy ↦ abs_of_pos hy)
    have h1 : ContDiffAt ℝ n (fun η : ℝ ↦ smoothTransition (8 * |η| - 5)) ξ :=
      (smoothTransition.contDiff (n := n)).contDiffAt.comp _
        ((contDiffAt_const.mul habs).sub contDiffAt_const)
    have h2 : ContDiffAt ℝ n (fun η : ℝ ↦ smoothTransition (7 - 8 * |η|)) ξ :=
      (smoothTransition.contDiff (n := n)).contDiffAt.comp _
        (contDiffAt_const.sub (contDiffAt_const.mul habs))
    exact h1.mul h2

/-- `PaperLib.Real.bandlimitedTestHat` has compact support contained in `[-7/8, 7/8]`. -/
theorem hasCompactSupport_bandlimitedTestHat : HasCompactSupport bandlimitedTestHat := by
  have hsub : tsupport bandlimitedTestHat ⊆ Icc (-(7 / 8)) (7 / 8) :=
    isClosed_Icc.closure_subset_iff.mpr fun ξ hξ ↦ by
      by_contra hnot
      rw [Function.mem_support] at hξ
      exact hξ (bandlimitedTestHat_eq_zero_of_not_mem fun hmem ↦ hnot (abs_le.mp hmem.2))
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub

private def bandlimitedTestHatComplex (ξ : ℝ) : ℂ := (bandlimitedTestHat ξ : ℂ)

private lemma contDiff_bandlimitedTestHatComplex {n : ℕ∞} :
    ContDiff ℝ n bandlimitedTestHatComplex :=
  Complex.ofRealCLM.contDiff.comp contDiff_bandlimitedTestHat

private lemma hasCompactSupport_bandlimitedTestHatComplex :
    HasCompactSupport bandlimitedTestHatComplex := by
  refine hasCompactSupport_bandlimitedTestHat.mono fun ξ hξ ↦ ?_
  simpa [Function.mem_support, bandlimitedTestHatComplex] using hξ

/-- Physical-space even real-valued bandlimited Schwartz test function `θ(t)`. -/
@[expose] def bandlimitedTest (t : ℝ) : ℝ :=
  ((2 * π)⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * t * ξ) * (bandlimitedTestHat ξ : ℂ)).re

/-- Definitional unfolding of `PaperLib.Real.bandlimitedTest`. -/
theorem bandlimitedTest_def (t : ℝ) :
    bandlimitedTest t =
      ((2 * π)⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * t * ξ) * (bandlimitedTestHat ξ : ℂ)).re :=
  rfl

private lemma bandlimitedTest_integral_im_eq_zero (t : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * t * ξ) * (bandlimitedTestHat ξ : ℂ)).im = 0 := by
  set I0 : ℂ := ∫ ξ : ℝ, Complex.exp (Complex.I * t * ξ) * (bandlimitedTestHat ξ : ℂ)
  have hstar : starRingEnd ℂ I0 = I0 := by
    dsimp only [I0]
    rw [← integral_conj]
    have hpt : (fun ξ : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * t * ξ) *
          (bandlimitedTestHat ξ : ℂ))) =
        fun ξ : ℝ ↦ (fun η : ℝ ↦ Complex.exp (Complex.I * t * η) *
          (bandlimitedTestHat η : ℂ)) (-ξ) := by
      ext ξ
      rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, ← bandlimitedTestHat_even ξ]
      congr 2
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hpt]
    exact integral_neg_eq_self
      (fun η : ℝ ↦ Complex.exp (Complex.I * t * η) * (bandlimitedTestHat η : ℂ)) volume
  have him : -I0.im = I0.im := by simpa [Complex.conj_im] using congrArg Complex.im hstar
  linarith

private lemma ofReal_bandlimitedTest (t : ℝ) :
    (bandlimitedTest t : ℂ) =
      ((2 * π)⁻¹ : ℝ) * ∫ ξ : ℝ, Complex.exp (Complex.I * t * ξ) * (bandlimitedTestHat ξ : ℂ) := by
  apply Complex.ext
  · simp [bandlimitedTest_def]
  · simp [Complex.mul_im, bandlimitedTest_integral_im_eq_zero]

/-- `PaperLib.Real.bandlimitedTest` is an even function:
`bandlimitedTest (-t) = bandlimitedTest t`. -/
@[simp]
theorem bandlimitedTest_even (t : ℝ) : bandlimitedTest (-t) = bandlimitedTest t := by
  rw [bandlimitedTest_def, bandlimitedTest_def]
  congr 2
  have hpt : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (-t : ℝ) * ξ) * (bandlimitedTestHat ξ : ℂ)) =
      fun ξ : ℝ ↦ (fun η : ℝ ↦ Complex.exp (Complex.I * t * η) *
        (bandlimitedTestHat η : ℂ)) (-ξ) := by
    ext ξ
    rw [← bandlimitedTestHat_even ξ]
    congr 2; push_cast; ring
  rw [hpt]
  exact integral_neg_eq_self
    (fun η : ℝ ↦ Complex.exp (Complex.I * t * η) * (bandlimitedTestHat η : ℂ)) volume

private lemma bandlimitedTest_eq_schwartz (t : ℝ) :
    let ψS : 𝓢(ℝ, ℂ) := 𝓕⁻ (hasCompactSupport_bandlimitedTestHatComplex.toSchwartzMap
      (contDiff_bandlimitedTestHatComplex (n := (⊤ : ℕ∞))))
    (bandlimitedTest t : ℂ) = ((2 * π)⁻¹ : ℝ) * ψS ((2 * π)⁻¹ * t) := by
  intro ψS
  rw [ofReal_bandlimitedTest]
  congr 1
  dsimp only [ψS]
  rw [SchwartzMap.fourierInv_coe, fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hcoe := HasCompactSupport.toSchwartzMap_toFun
    hasCompactSupport_bandlimitedTestHatComplex (contDiff_bandlimitedTestHatComplex (n := (⊤ : ℕ∞)))
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul, hcoe,
    bandlimitedTestHatComplex]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- `PaperLib.Real.bandlimitedTest` is smooth of arbitrary order `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_bandlimitedTest {n : ℕ∞} : ContDiff ℝ n bandlimitedTest := by
  let ψS : 𝓢(ℝ, ℂ) := 𝓕⁻ (hasCompactSupport_bandlimitedTestHatComplex.toSchwartzMap
    (contDiff_bandlimitedTestHatComplex (n := (⊤ : ℕ∞))))
  have heq : bandlimitedTest = fun t : ℝ ↦ ((2 * π)⁻¹ * (ψS ((2 * π)⁻¹ * t)).re) := by
    ext t
    have h := congrArg Complex.re (bandlimitedTest_eq_schwartz t)
    simpa [Complex.re_ofReal_mul] using h
  rw [heq]
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ ψS ((2 * π)⁻¹ * t)) :=
    ((ψS.smooth ⊤).of_le (mod_cast le_top)).comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((Complex.reCLM.contDiff.comp hcd).of_le (mod_cast le_top))

/-- `PaperLib.Real.bandlimitedTest` decays faster than any negative power of `(1 + |t|)`. -/
theorem exists_bandlimitedTest_decay (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |bandlimitedTest t| ≤ C * (1 + |t|) ^ (-(N : ℝ)) := by
  let ψS : 𝓢(ℝ, ℂ) := 𝓕⁻ (hasCompactSupport_bandlimitedTestHatComplex.toSchwartzMap
    (contDiff_bandlimitedTestHatComplex (n := (⊤ : ℕ∞))))
  obtain ⟨C0, hC0, h0⟩ := ψS.decay 0 0
  obtain ⟨CN, _, hN⟩ := ψS.decay N 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 hN
  set A : ℝ := (2 * π)⁻¹ * ((4 * π) ^ N * max C0 CN)
  refine ⟨A, by positivity, fun t ↦ ?_⟩
  have hre : |bandlimitedTest t| ≤ (2 * π)⁻¹ * ‖ψS ((2 * π)⁻¹ * t)‖ := by
    have hnorm : ‖(bandlimitedTest t : ℂ)‖ = |bandlimitedTest t| := by simp
    rw [← hnorm, bandlimitedTest_eq_schwartz t, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine hre.trans ?_
  have hsch : ‖ψS ((2 * π)⁻¹ * t)‖ ≤ (4 * π) ^ N * max C0 CN * (1 + |t|) ^ (-(N : ℝ)) := by
    have h1t_pos : 0 < 1 + |t| := by positivity
    rw [Real.rpow_neg h1t_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1t_pos N)]
    by_cases ht : |t| ≤ 1
    · calc
        ‖ψS ((2 * π)⁻¹ * t)‖ * (1 + |t|) ^ N ≤ C0 * (2 : ℝ) ^ N :=
          mul_le_mul (h0 _) (pow_le_pow_left₀ h1t_pos.le (by linarith) N) (by positivity) hC0.le
        _ ≤ (4 * π) ^ N * max C0 CN := by
          rw [mul_comm ((4 * π) ^ N)]
          exact mul_le_mul (le_max_left _ _)
            (pow_le_pow_left₀ zero_le_two (by linarith [Real.two_le_pi]) N)
            (by positivity) (by positivity)
    · have h1t : 1 + |t| ≤ 2 * |t| := by linarith [not_le.mp ht]
      have hbound := hN ((2 * π)⁻¹ * t)
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)] at hbound
      have hpow_eq : (4 * π) ^ N * ((2 * π)⁻¹ * |t|) ^ N = (2 : ℝ) ^ N * |t| ^ N := by
        rw [← mul_pow, show (4 * π) * ((2 * π)⁻¹ * |t|) = 2 * |t| by
          field_simp [Real.pi_ne_zero]; ring, mul_pow]
      calc
        ‖ψS ((2 * π)⁻¹ * t)‖ * (1 + |t|) ^ N
            ≤ ‖ψS ((2 * π)⁻¹ * t)‖ * ((4 * π) ^ N * ((2 * π)⁻¹ * |t|) ^ N) := by
          refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1t_pos.le h1t N)
            (norm_nonneg _)).trans_eq ?_
          rw [mul_pow, hpow_eq]
        _ = (4 * π) ^ N * (((2 * π)⁻¹ * |t|) ^ N * ‖ψS ((2 * π)⁻¹ * t)‖) := by ring
        _ ≤ (4 * π) ^ N * max C0 CN :=
          mul_le_mul_of_nonneg_left (hbound.trans (le_max_right _ _)) (by positivity)
  calc
    (2 * π)⁻¹ * ‖ψS ((2 * π)⁻¹ * t)‖
        ≤ (2 * π)⁻¹ * ((4 * π) ^ N * max C0 CN * (1 + |t|) ^ (-(N : ℝ))) :=
      mul_le_mul_of_nonneg_left hsch (by positivity)
    _ = A * (1 + |t|) ^ (-(N : ℝ)) := by dsimp only [A]; ring

/-- Fourier transform of `PaperLib.Real.bandlimitedTest` recovers
`PaperLib.Real.bandlimitedTestHat`. -/
theorem fourier_bandlimitedTest (ξ : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * t * ξ) * (bandlimitedTest t : ℂ) =
      (bandlimitedTestHat ξ : ℂ) := by
  let gS : 𝓢(ℝ, ℂ) := hasCompactSupport_bandlimitedTestHatComplex.toSchwartzMap
    (contDiff_bandlimitedTestHatComplex (n := (⊤ : ℕ∞)))
  let ψS : 𝓢(ℝ, ℂ) := 𝓕⁻ gS
  have hchg := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-Complex.I * t * ξ) * (bandlimitedTest t : ℂ)) (2 * π)
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), Complex.real_smul] at hchg
  have hmul : ((2 * π : ℝ) : ℂ) *
      ∫ s : ℝ, Complex.exp (-Complex.I * ((2 * π * s : ℝ) : ℂ) * ξ) *
          (bandlimitedTest (2 * π * s) : ℂ) =
      ∫ t : ℝ, Complex.exp (-Complex.I * t * ξ) * (bandlimitedTest t : ℂ) := by
    rw [hchg, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
      Complex.ofReal_one, one_mul]
  rw [← hmul, ← integral_const_mul]
  have heq : (fun s : ℝ ↦ ((2 * π : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((2 * π * s : ℝ) : ℂ) * ξ) *
          (bandlimitedTest (2 * π * s) : ℂ))) =
      fun s : ℝ ↦ Complex.exp (↑(-2 * π * (inner ℝ s ξ : ℝ)) * Complex.I) • ψS s := by
    ext s
    have htest : (bandlimitedTest (2 * π * s) : ℂ) =
        ((2 * π)⁻¹ : ℝ) * ψS ((2 * π)⁻¹ * (2 * π * s)) := bandlimitedTest_eq_schwartz (2 * π * s)
    have hs_eq : (2 * π)⁻¹ * (2 * π * s) = s := by field_simp [Real.pi_ne_zero]
    rw [hs_eq] at htest
    rw [htest, smul_eq_mul]
    have h2pi : ((2 * π : ℝ) : ℂ) * (((2 * π)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    have hexp : Complex.exp (-Complex.I * ((2 * π * s : ℝ) : ℂ) * ξ) =
        Complex.exp (↑(-2 * π * (inner ℝ s ξ : ℝ)) * Complex.I) := by
      congr 1; simp [RCLike.inner_apply]; ring
    rw [hexp]
    calc
      ((2 * π : ℝ) : ℂ) *
          (Complex.exp (↑(-2 * π * (inner ℝ s ξ : ℝ)) * Complex.I) *
            (((2 * π)⁻¹ : ℝ) * ψS s))
          = (((2 * π : ℝ) : ℂ) * (((2 * π)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (↑(-2 * π * (inner ℝ s ξ : ℝ)) * Complex.I) * ψS s) := by ring
      _ = Complex.exp (↑(-2 * π * (inner ℝ s ξ : ℝ)) * Complex.I) * ψS s := by rw [h2pi, one_mul]
  rw [heq]
  have hinv : 𝓕 (𝓕⁻ (gS : ℝ → ℂ)) ξ = gS ξ :=
    congrFun (gS.continuous.fourier_fourierInv_eq gS.integrable ((𝓕 gS : 𝓢(ℝ, ℂ)).integrable)) ξ
  have hcoe := HasCompactSupport.toSchwartzMap_toFun
    hasCompactSupport_bandlimitedTestHatComplex (contDiff_bandlimitedTestHatComplex (n := (⊤ : ℕ∞)))
  have hfourier_coe : 𝓕 (ψS : ℝ → ℂ) ξ = 𝓕 (𝓕⁻ (gS : ℝ → ℂ)) ξ :=
    congrArg (fun f : ℝ → ℂ ↦ 𝓕 f ξ) (SchwartzMap.fourierInv_coe gS)
  rw [← Real.fourier_eq', hfourier_coe, hinv, hcoe]
  rfl

/-- `PaperLib.Real.bandlimitedTest` has zero mean: `∫ t : ℝ, bandlimitedTest t = 0`. -/
theorem integral_bandlimitedTest_eq_zero : ∫ t : ℝ, bandlimitedTest t = 0 := by
  have h0 := congrArg Complex.re (fourier_bandlimitedTest 0)
  have hhat0 : bandlimitedTestHat 0 = 0 := bandlimitedTestHat_eq_zero_of_not_mem (by norm_num)
  have hint : (∫ t : ℝ, (bandlimitedTest t : ℂ)) = ((∫ t : ℝ, bandlimitedTest t : ℝ) : ℂ) :=
    integral_ofReal
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
  rw [hhat0, Complex.ofReal_zero, Complex.zero_re, hint, Complex.ofReal_re] at h0
  exact h0

/-- Weighted `L^α` positivity of `PaperLib.Real.bandlimitedTestHat`: for all `α > 0` and `H : ℝ`,
`0 < ∫ η : ℝ, |η| ^ (-α * H - 1) * |bandlimitedTestHat η| ^ α`. -/
theorem bandlimitedTestHat_pos_integral (α H : ℝ) (hα : 0 < α) :
    0 < ∫ η : ℝ, |η| ^ (-α * H - 1) * |bandlimitedTestHat η| ^ α := by
  let g : ℝ → ℝ := fun η ↦ |η| ^ (-α * H - 1) * |bandlimitedTestHat η| ^ α
  have hg_nn : ∀ η : ℝ, 0 ≤ g η := fun η ↦ by dsimp [g]; positivity
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro η
    rcases eq_or_ne η 0 with rfl | hη
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 5 / 8)] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have hz : bandlimitedTestHat y = 0 :=
        bandlimitedTestHat_eq_zero_of_not_mem fun h ↦ hy.not_ge h.1
      dsimp [g]
      rw [hz, abs_zero, Real.zero_rpow hα.ne', mul_zero]
    · have h1 : ContinuousAt (fun y : ℝ ↦ |y| ^ (-α * H - 1)) η :=
        (continuousAt_rpow_const _ _ (Or.inl (abs_pos.mpr hη).ne')).comp continuous_abs.continuousAt
      have h2 : ContinuousAt (fun y : ℝ ↦ |bandlimitedTestHat y| ^ α) η :=
        (continuous_abs.continuousAt.comp
          (contDiff_bandlimitedTestHat (n := 0)).continuous.continuousAt).rpow_const
          (Or.inr hα.le)
      exact h1.mul h2
  have hg_supp : HasCompactSupport g := by
    refine hasCompactSupport_bandlimitedTestHat.mono fun η hη ↦ ?_
    rw [Function.mem_support] at hη ⊢
    intro h0
    apply hη
    dsimp [g]
    rw [h0, abs_zero, Real.zero_rpow hα.ne', mul_zero]
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  rw [integral_pos_iff_support_of_nonneg_ae (.of_forall hg_nn) hg_int]
  have hg_pos : 0 < g (3 / 4) := by
    dsimp [g]
    rw [bandlimitedTestHat_three_fourths, abs_of_pos (by norm_num), abs_one, Real.one_rpow, mul_one]
    exact Real.rpow_pos_of_pos (by norm_num) _
  exact ((isOpen_ne_fun hg_cont continuous_const).measure_pos volume ⟨3 / 4, hg_pos.ne'⟩)

/-- Dyadic dilates of `PaperLib.Real.bandlimitedTestHat` at distinct scales `j₁ ≠ j₂ : ℕ` have
disjoint supports: for every `ξ : ℝ`, at least one of `bandlimitedTestHat (2^(-j₁) * ξ)` and
`bandlimitedTestHat (2^(-j₂) * ξ)` vanishes. -/
theorem bandlimitedTestHat_disjoint_dyadic {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (ξ : ℝ) :
    bandlimitedTestHat ((2 : ℝ) ^ (-(j₁ : ℤ)) * ξ) = 0 ∨
      bandlimitedTestHat ((2 : ℝ) ^ (-(j₂ : ℤ)) * ξ) = 0 := by
  by_contra hboth
  rw [not_or] at hboth
  have hmem : ∀ j : ℕ, bandlimitedTestHat ((2 : ℝ) ^ (-(j : ℤ)) * ξ) ≠ 0 →
      5 / 8 ≤ (2 : ℝ) ^ (-(j : ℤ)) * |ξ| ∧ (2 : ℝ) ^ (-(j : ℤ)) * |ξ| ≤ 7 / 8 := fun j hj ↦ by
    by_contra hnot
    rw [← abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-(j : ℤ))), ← abs_mul] at hnot
    exact hj (bandlimitedTestHat_eq_zero_of_not_mem hnot)
  obtain ⟨h1_lo, h1_hi⟩ := hmem j₁ hboth.1
  obtain ⟨h2_lo, h2_hi⟩ := hmem j₂ hboth.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : -((j₂ : ℤ)) ≤ -((j₁ : ℤ) + 1) := by omega
    have hpow := mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hle) (abs_nonneg ξ)
    have hhalf : (2 : ℝ) ^ (-((j₁ : ℤ) + 1)) * |ξ| = ((2 : ℝ) ^ (-(j₁ : ℤ)) * |ξ|) / 2 := by
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    linarith
  · have hle : -((j₁ : ℤ)) ≤ -((j₂ : ℤ) + 1) := by omega
    have hpow := mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hle) (abs_nonneg ξ)
    have hhalf : (2 : ℝ) ^ (-((j₂ : ℤ) + 1)) * |ξ| = ((2 : ℝ) ^ (-(j₂ : ℤ)) * |ξ|) / 2 := by
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    linarith

end BandlimitedTest

end PaperLib.Real
