module

public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.CutoffPointwise
public import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.SingleGaussianSeries

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian-Windowed Off-Diagonal Mean-Square Integral Bounds

This module integrates the off-diagonal Dirichlet series `∑' p, offDiagonalCutoffTerm p t` against
the smooth indicator window `gaussianWindow A B G t` on `[T₁ / 2, 3 * T₁]` via two-stage
oscillatory integration by parts:

1. **First-stage integration by parts**:
   decomposes each oscillatory integral `∫ t in (T₁ / 2)..(3 * T₁)` into an exterior Gaussian
   boundary term (damped by `exp (-L₁ ^ 2 / 2)`), a cutoff-derivative middle integral involving
   `cutoffTimeDeriv1`, and the difference
   `singleGaussianTerm T₁ B G p - singleGaussianTerm T₁ A G p`
   of two single-Gaussian series bounded in `SingleGaussianSeries.lean`.
2. **Second-stage integration by parts on the cutoff-derivative integral**:
   integrates the `cutoffTimeDeriv1` middle term by parts a second time using
   `hasDerivAt_cutoffTimeDeriv1` and bounds all pieces by `O(log T₁)` via the second-order coarse
   majorant in `GaussianWindowSums.lean`.

## Main declarations

- `RiemannZeta.exists_norm_integral_offDiag_gaussianWindow_le`: subconvex bound
  `O(√(T₁ * L₁ / G) * log T₁ + T₁ ^ (1 / 12) * log T₁ + G * T₁ ^ (-1 / 2) * log T₁)` for the
  Gaussian-windowed off-diagonal integral on `[T₁ / 2, 3 * T₁]`.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology
open PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta
open PaperLib.RiemannZeta (gaussianCutoff gaussianCutoff_eq_ofReal_re re_gaussianCutoff_nonneg
  exists_re_gaussianCutoff_le)

namespace RiemannZeta

/-! ### Two-Stage Integration by Parts for the Windowed Off-Diagonal Integral -/

private lemma oscillatory_ibp_window {ω K A B G a b : ℝ} (hω : 0 < ω) (hK : 0 < K) (hG : 0 < G)
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b,
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((cutoffTimeWeight K t : ℝ) : ℂ) * ((gaussianWindow A B G t : ℝ) : ℂ)) =
      (Complex.I * (ω : ℂ))⁻¹ *
        (Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ)) *
            ((cutoffTimeWeight K b * gaussianWindow A B G b : ℝ) : ℂ) -
          Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) *
            ((cutoffTimeWeight K a * gaussianWindow A B G a : ℝ) : ℂ)) -
      (Complex.I * (ω : ℂ))⁻¹ *
        (∫ t in a..b,
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ)) -
      (Complex.I * (ω : ℂ))⁻¹ *
        (∫ t in a..b,
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            ((cutoffTimeWeight K t : ℝ) : ℂ) *
            (((√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) : ℝ) : ℂ)) +
      (Complex.I * (ω : ℂ))⁻¹ *
        (∫ t in a..b,
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            ((cutoffTimeWeight K t : ℝ) : ℂ) *
            (((√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) : ℝ) : ℂ)) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
  let U : ℝ → ℂ := fun t ↦ (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let U' : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let V : ℝ → ℂ := fun t ↦ ((cutoffTimeWeight K t * gaussianWindow A B G t : ℝ) : ℂ)
  let V' : ℝ → ℂ := fun t ↦
    ((cutoffTimeDeriv1 K t * gaussianWindow A B G t +
        cutoffTimeWeight K t * gaussianWindowDeriv A B G t : ℝ) : ℂ)
  have hUV_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ U s * V s)
      (U' t * V t + U t * V' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hd_U : HasDerivAt U (U' t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
          (Complex.I * (ω : ℂ)) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))
      refine (hlin.cexp.const_mul (Complex.I * (ω : ℂ))⁻¹).congr_deriv ?_
      dsimp only [U']
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hIω, one_mul]
    have hd_V_r := (hasDerivAt_cutoffTimeWeight hK ht_pos).mul (hasDerivAt_gaussianWindow A B hG t)
    have hd_V : HasDerivAt V (V' t) t := hd_V_r.ofReal_comp
    exact hd_U.mul hd_V
  have hc_wt : ContinuousOn (cutoffTimeWeight K) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    exact (hasDerivAt_cutoffTimeWeight hK ht_pos).continuousAt.continuousWithinAt
  have hc_d1 : ContinuousOn (cutoffTimeDeriv1 K) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    exact (hasDerivAt_cutoffTimeDeriv1 hK ht_pos).continuousAt.continuousWithinAt
  have hc_win : Continuous (gaussianWindow A B G) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gaussianWindow A B hG t).continuousAt
  have hc_wd : Continuous (gaussianWindowDeriv A B G) := by
    have hfun : gaussianWindowDeriv A B G = fun t ↦
        (√Real.pi * G)⁻¹ *
          (Real.exp (-((t - A) ^ 2 / G ^ 2)) - Real.exp (-((t - B) ^ 2 / G ^ 2))) :=
      funext (gaussianWindowDeriv_def A B G)
    rw [hfun]
    fun_prop
  have hint_lhs : IntervalIntegrable (fun t ↦ U' t * V t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    dsimp only [U', V]
    exact (by fun_prop : Continuous U').continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (hc_wt.mul hc_win.continuousOn))
  have hint_rhs1 : IntervalIntegrable
      (fun t ↦ U' t * ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (by fun_prop : Continuous U').continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (hc_d1.mul hc_win.continuousOn))
  have hint_gA : IntervalIntegrable
      (fun t ↦ U' t * ((cutoffTimeWeight K t : ℝ) : ℂ) *
        (((√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) : ℝ) : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((by fun_prop : Continuous U').continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hc_wt)).mul (by fun_prop)
  have hint_gB : IntervalIntegrable
      (fun t ↦ U' t * ((cutoffTimeWeight K t : ℝ) : ℂ) *
        (((√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) : ℝ) : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((by fun_prop : Continuous U').continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hc_wt)).mul (by fun_prop)
  have hint_UV' : IntervalIntegrable (fun t ↦ U t * V' t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    dsimp only [U, V']
    exact (by fun_prop : Continuous U).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((hc_d1.mul hc_win.continuousOn).add (hc_wt.mul hc_wd.continuousOn)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hUV_deriv (hint_lhs.add hint_UV')
  rw [intervalIntegral.integral_add hint_lhs hint_UV'] at hftc
  have hV'_split : (∫ t in a..b, U t * V' t) =
      (Complex.I * (ω : ℂ))⁻¹ *
        (∫ t in a..b, U' t * ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ)) +
      (Complex.I * (ω : ℂ))⁻¹ *
        (∫ t in a..b, U' t * ((cutoffTimeWeight K t : ℝ) : ℂ) *
          (((√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) : ℝ) : ℂ)) -
      (Complex.I * (ω : ℂ))⁻¹ *
        (∫ t in a..b, U' t * ((cutoffTimeWeight K t : ℝ) : ℂ) *
          (((√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) : ℝ) : ℂ)) := by
    have hcongr : (fun t ↦ U t * V' t) = fun t ↦
        (Complex.I * (ω : ℂ))⁻¹ *
          ((U' t * ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ) +
            U' t * ((cutoffTimeWeight K t : ℝ) : ℂ) *
              (((√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) : ℝ) : ℂ)) -
            U' t * ((cutoffTimeWeight K t : ℝ) : ℂ) *
              (((√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) : ℝ) : ℂ)) := by
      ext t
      dsimp only [U, U', V']
      rw [gaussianWindowDeriv_def]
      push_cast
      ring
    rw [intervalIntegral.integral_congr fun t _ ↦ congrFun hcongr t,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_rhs1.add hint_gA) hint_gB,
      intervalIntegral.integral_add hint_rhs1 hint_gA]
    ring
  have hlhs_eq : (∫ t in a..b,
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((cutoffTimeWeight K t : ℝ) : ℂ) * ((gaussianWindow A B G t : ℝ) : ℂ)) =
      ∫ t in a..b, U' t * V t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [U', V]
      push_cast
      ring
  rw [hlhs_eq]
  have hbdry : U b * V b - U a * V a =
      (Complex.I * (ω : ℂ))⁻¹ *
        (Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ)) *
            ((cutoffTimeWeight K b * gaussianWindow A B G b : ℝ) : ℂ) -
          Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) *
            ((cutoffTimeWeight K a * gaussianWindow A B G a : ℝ) : ℂ)) := by
    dsimp only [U, V]
    ring
  rw [hbdry, hV'_split] at hftc
  linear_combination hftc

private lemma norm_second_ibp_midDeriv_le
    {C_d : ℝ} (hC_d : 0 < C_d)
    (hd_bd : ∀ K t : ℝ, 0 < K → 0 < t →
      |cutoffTimeDeriv1 K t| ≤ (C_d / t) * min 1 ((K / t) ^ (-2 : ℝ)) ∧
      |cutoffTimeDeriv2 K t| ≤ (C_d / t ^ 2) * min 1 ((K / t) ^ (-2 : ℝ)))
    {T₁ A B G m1 n1 : ℝ} (hT₁ : 400 ≤ T₁) (hAB : A ≤ B) (hG : 0 < G)
    (hm1 : 0 < m1) (hn1 : 0 < n1) (hq : 1 < n1 / m1) :
    ‖(Complex.I * (Real.log (n1 / m1) : ℂ))⁻¹ *
        ∫ t in (T₁ / 2)..(3 * T₁),
          Complex.exp (Complex.I * (Real.log (n1 / m1) : ℂ) * (t : ℂ)) *
            ((cutoffTimeDeriv1 (2 * Real.pi * (m1 * n1)) t *
              gaussianWindow A B G t : ℝ) : ℂ)‖ ≤
      (60 * C_d) * (3 * T₁)⁻¹ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) /
        (Real.log (n1 / m1)) ^ 2 := by
  set ω : ℝ := Real.log (n1 / m1)
  have hω_pos : 0 < ω := Real.log_pos hq
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_pos.ne')
  set K : ℝ := 2 * Real.pi * (m1 * n1)
  have hK_pos : 0 < K := by positivity
  have hab : T₁ / 2 ≤ 3 * T₁ := by linarith
  let U : ℝ → ℂ := fun t ↦ (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let U' : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let W : ℝ → ℂ := fun t ↦ ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ)
  let W' : ℝ → ℂ := fun t ↦
    ((cutoffTimeDeriv2 K t * gaussianWindow A B G t +
        cutoffTimeDeriv1 K t * gaussianWindowDeriv A B G t : ℝ) : ℂ)
  have hUW_deriv : ∀ t ∈ Set.uIcc (T₁ / 2) (3 * T₁),
      HasDerivAt (fun s ↦ U s * W s) (U' t * W t + U t * W' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hd_U : HasDerivAt U (U' t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
          (Complex.I * (ω : ℂ)) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))
      refine (hlin.cexp.const_mul (Complex.I * (ω : ℂ))⁻¹).congr_deriv ?_
      dsimp only [U']
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hIω, one_mul]
    have hd_W_r := (hasDerivAt_cutoffTimeDeriv1 hK_pos ht_pos).mul
      (hasDerivAt_gaussianWindow A B hG t)
    have hd_W : HasDerivAt W (W' t) t := hd_W_r.ofReal_comp
    exact hd_U.mul hd_W
  have hc_d1 : ContinuousOn (cutoffTimeDeriv1 K) (Set.uIcc (T₁ / 2) (3 * T₁)) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact (hasDerivAt_cutoffTimeDeriv1 hK_pos ht_pos).continuousAt.continuousWithinAt
  have hc_d2 : ContinuousOn (cutoffTimeDeriv2 K) (Set.uIcc (T₁ / 2) (3 * T₁)) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact (continuousAt_cutoffTimeDeriv2 hK_pos ht_pos).continuousWithinAt
  have hc_win : Continuous (gaussianWindow A B G) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gaussianWindow A B hG t).continuousAt
  have hc_wd : Continuous (gaussianWindowDeriv A B G) := by
    have hfun : gaussianWindowDeriv A B G = fun t ↦
        (√Real.pi * G)⁻¹ *
          (Real.exp (-((t - A) ^ 2 / G ^ 2)) - Real.exp (-((t - B) ^ 2 / G ^ 2))) :=
      funext (gaussianWindowDeriv_def A B G)
    rw [hfun]
    fun_prop
  have hint_U'W : IntervalIntegrable (fun t ↦ U' t * W t) volume (T₁ / 2) (3 * T₁) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (by fun_prop : Continuous U').continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (hc_d1.mul hc_win.continuousOn))
  have hint_UW' : IntervalIntegrable (fun t ↦ U t * W' t) volume (T₁ / 2) (3 * T₁) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (by fun_prop : Continuous U).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((hc_d2.mul hc_win.continuousOn).add (hc_d1.mul hc_wd.continuousOn)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hUW_deriv (hint_U'W.add hint_UW')
  rw [intervalIntegral.integral_add hint_U'W hint_UW'] at hftc
  have hibp2 : (∫ t in (T₁ / 2)..(3 * T₁), U' t * W t) =
      (U (3 * T₁) * W (3 * T₁) - U (T₁ / 2) * W (T₁ / 2)) -
        ∫ t in (T₁ / 2)..(3 * T₁), U t * W' t :=
    eq_sub_of_add_eq hftc
  change ‖(Complex.I * (ω : ℂ))⁻¹ * ∫ t in (T₁ / 2)..(3 * T₁), U' t * W t‖ ≤ _
  rw [hibp2, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hω_pos.le]
  set M_min : ℝ := min 1 ((3 * T₁ / (m1 * n1)) ^ 2)
  have hU_norm : ∀ t : ℝ, ‖U t‖ = ω⁻¹ := fun t ↦ by
    dsimp only [U, ω]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hω_pos.le, Complex.norm_exp,
      show (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
  have hd1_on : ∀ t ∈ Set.Icc (T₁ / 2) (3 * T₁),
      |cutoffTimeDeriv1 K t| ≤ (6 * C_d) * (3 * T₁)⁻¹ * M_min := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 := (hd_bd K t hK_pos ht_pos).1
    have h2 : C_d / t ≤ (6 * C_d) * (3 * T₁)⁻¹ := by
      rw [show (6 * C_d) * (3 * T₁)⁻¹ = 2 * C_d / T₁ by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < T₁)]
        ring, div_le_div_iff₀ ht_pos (by linarith)]
      nlinarith [ht.1, hC_d]
    exact h1.trans (mul_le_mul h2 (min_inv_sq_cutoff_le ht_pos ht.2 hm1 hn1)
      (by positivity) (by positivity))
  have hd2_on : ∀ t ∈ Set.Icc (T₁ / 2) (3 * T₁),
      |cutoffTimeDeriv2 K t| ≤ (12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 := (hd_bd K t hK_pos ht_pos).2
    have h2 : C_d / t ^ 2 ≤ (12 * C_d / T₁) * (3 * T₁)⁻¹ := by
      have ht_sq : (T₁ / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht.1 2
      have hdiv : C_d / t ^ 2 ≤ C_d / (T₁ / 2) ^ 2 :=
        div_le_div_of_nonneg_left hC_d.le (by positivity) ht_sq
      refine hdiv.trans_eq ?_
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < T₁)]
      ring
    exact h1.trans (mul_le_mul h2 (min_inv_sq_cutoff_le ht_pos ht.2 hm1 hn1)
      (by positivity) (by positivity))
  have hwin_abs : ∀ t : ℝ, |gaussianWindow A B G t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (gaussianWindow_nonneg hAB hG t)]
    exact gaussianWindow_le_one hAB hG t
  -- Bound boundary difference `‖U (3 * T₁) * W (3 * T₁) - U (T₁ / 2) * W (T₁ / 2)‖`
  have hbdry_le : ‖U (3 * T₁) * W (3 * T₁) - U (T₁ / 2) * W (T₁ / 2)‖ ≤
      ω⁻¹ * ((12 * C_d) * (3 * T₁)⁻¹ * M_min) := by
    have h_end : ∀ t ∈ Set.Icc (T₁ / 2) (3 * T₁),
        ‖U t * W t‖ ≤ ω⁻¹ * ((6 * C_d) * (3 * T₁)⁻¹ * M_min) := by
      intro t ht
      dsimp only [W]
      rw [norm_mul, hU_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc ω⁻¹ * (|cutoffTimeDeriv1 K t| * |gaussianWindow A B G t|)
          ≤ ω⁻¹ * (((6 * C_d) * (3 * T₁)⁻¹ * M_min) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hd1_on t ht) (hwin_abs t) (abs_nonneg _) (by positivity))
              (by positivity)
        _ = ω⁻¹ * ((6 * C_d) * (3 * T₁)⁻¹ * M_min) := by ring
    have h1 := h_end (3 * T₁) ⟨by linarith, le_rfl⟩
    have h2 := h_end (T₁ / 2) ⟨le_rfl, by linarith⟩
    have htri := norm_sub_le (U (3 * T₁) * W (3 * T₁)) (U (T₁ / 2) * W (T₁ / 2))
    linarith
  -- Bound `‖∫ t in (T₁ / 2)..(3 * T₁), U t * W' t‖`
  have hint_W'_le : ‖∫ t in (T₁ / 2)..(3 * T₁), U t * W' t‖ ≤
      ω⁻¹ * ((48 * C_d) * (3 * T₁)⁻¹ * M_min) := by
    have hcont_wd_abs : Continuous (fun t ↦ |gaussianWindowDeriv A B G t|) := hc_wd.abs
    let maj : ℝ → ℝ := fun t ↦
      ω⁻¹ * ((12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min +
        ((6 * C_d) * (3 * T₁)⁻¹ * M_min) * |gaussianWindowDeriv A B G t|)
    have hmaj_int : IntervalIntegrable maj volume (T₁ / 2) (3 * T₁) :=
      (by fun_prop : Continuous maj).intervalIntegrable _ _
    have hle1 : ‖∫ t in (T₁ / 2)..(3 * T₁), U t * W' t‖ ≤
        ∫ t in (T₁ / 2)..(3 * T₁), maj t :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall fun t ht ↦ by
          have ht_Icc := Set.Ioc_subset_Icc_self ht
          dsimp only [W', maj]
          rw [norm_mul, hU_norm, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htri_r : |cutoffTimeDeriv2 K t * gaussianWindow A B G t +
                cutoffTimeDeriv1 K t * gaussianWindowDeriv A B G t| ≤
              |cutoffTimeDeriv2 K t| * |gaussianWindow A B G t| +
                |cutoffTimeDeriv1 K t| * |gaussianWindowDeriv A B G t| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul]
          have hp1 : |cutoffTimeDeriv2 K t| * |gaussianWindow A B G t| ≤
              (12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min := by
            calc |cutoffTimeDeriv2 K t| * |gaussianWindow A B G t|
                ≤ ((12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min) * 1 :=
                  mul_le_mul (hd2_on t ht_Icc) (hwin_abs t) (abs_nonneg _) (by positivity)
              _ = _ := mul_one _
          have hp2 : |cutoffTimeDeriv1 K t| * |gaussianWindowDeriv A B G t| ≤
              ((6 * C_d) * (3 * T₁)⁻¹ * M_min) * |gaussianWindowDeriv A B G t| :=
            mul_le_mul_of_nonneg_right (hd1_on t ht_Icc) (abs_nonneg _)
          exact htri_r.trans (add_le_add hp1 hp2))
        hmaj_int
    dsimp only [maj] at hle1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hcont_wd_abs.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hle1
    have hvar := integral_abs_gaussianWindowDeriv_le A B hG hab
    have hlen : (3 * T₁ - T₁ / 2) * ((12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min) ≤
        (36 * C_d) * (3 * T₁)⁻¹ * M_min := by
      have hsub_le : 3 * T₁ - T₁ / 2 ≤ 3 * T₁ := by linarith
      calc (3 * T₁ - T₁ / 2) * ((12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min)
          ≤ (3 * T₁) * ((12 * C_d / T₁) * (3 * T₁)⁻¹ * M_min) :=
            mul_le_mul_of_nonneg_right hsub_le (by positivity)
        _ = (36 * C_d) * (3 * T₁)⁻¹ * M_min := by
            field_simp [ne_of_gt (by linarith : (0 : ℝ) < T₁)]
            ring
    have hvar_part : ((6 * C_d) * (3 * T₁)⁻¹ * M_min) *
        (∫ x in (T₁ / 2)..(3 * T₁), |gaussianWindowDeriv A B G x|) ≤
        (12 * C_d) * (3 * T₁)⁻¹ * M_min := by
      calc ((6 * C_d) * (3 * T₁)⁻¹ * M_min) *
            (∫ x in (T₁ / 2)..(3 * T₁), |gaussianWindowDeriv A B G x|)
          ≤ ((6 * C_d) * (3 * T₁)⁻¹ * M_min) * 2 :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = (12 * C_d) * (3 * T₁)⁻¹ * M_min := by ring
    exact hle1.trans ((mul_le_mul_of_nonneg_left (add_le_add hlen hvar_part)
      (by positivity)).trans_eq (by ring))
  have hcomb := (norm_sub_le _ _).trans (add_le_add hbdry_le hint_W'_le)
  calc ω⁻¹ * ‖U (3 * T₁) * W (3 * T₁) - U (T₁ / 2) * W (T₁ / 2) -
          ∫ t in (T₁ / 2)..(3 * T₁), U t * W' t‖
      ≤ ω⁻¹ * (ω⁻¹ * ((12 * C_d) * (3 * T₁)⁻¹ * M_min) +
          ω⁻¹ * ((48 * C_d) * (3 * T₁)⁻¹ * M_min)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (60 * C_d) * (3 * T₁)⁻¹ * M_min / ω ^ 2 := by
        rw [div_eq_mul_inv, sq, mul_inv]
        ring

/-- Subconvex bound for the Gaussian-windowed off-diagonal Dirichlet series integral on
`[T₁ / 2, 3 * T₁]` when `3 * T₁ / 4 ≤ A ≤ B ≤ 9 * T₁ / 4`. -/
theorem exists_norm_integral_offDiag_gaussianWindow_le :
    ∃ C_win : ℝ, 0 < C_win ∧ ∀ (T₁ A B G L₁ : ℝ),
      400 ≤ T₁ → 3 * T₁ / 4 ≤ A → A ≤ B → B ≤ 9 * T₁ / 4 →
      1 ≤ G → 1 ≤ L₁ → L₁ / G ≤ 1 / 4 → G * L₁ ≤ T₁ / 8 → 16 * Real.log T₁ ≤ L₁ ^ 2 →
        ‖∫ t in (T₁ / 2)..(3 * T₁),
            ((gaussianWindow A B G t : ℝ) : ℂ) * ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t‖ ≤
          C_win * (√(T₁ * L₁ / G) * Real.log T₁ +
            T₁ ^ (1 / 12 : ℝ) * Real.log T₁ +
            G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁) := by
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := exists_re_gaussianCutoff_le (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C_d, hC_d, hd_bd⟩ := exists_cutoffTimeDeriv_bounds 2 (by norm_num)
  obtain ⟨C_coarse, hC_coarse, hcoarse⟩ := exists_coarse_offDiag_sum_bounds
  obtain ⟨C_sg, hC_sg, hsg_bd⟩ := exists_norm_tsum_singleGaussianTerm_le
  let C_win : ℝ := 2 * C_sg + 16 * C_Φ * C_coarse + 120 * C_d * C_coarse + 1
  refine ⟨C_win, by positivity,
    fun T₁ A B G L₁ hT₁ hA_lo hAB hB_hi hG hL₁ hrat_q hGL hL₁_sq ↦ ?_⟩
  have hT₁_pos : 0 < T₁ := by linarith
  have hG_pos : 0 < G := by linarith
  have hab : T₁ / 2 ≤ 3 * T₁ := by linarith
  have hlog_T₁_ge1 : 1 ≤ Real.log T₁ := by
    have he : Real.exp 1 ≤ T₁ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T₁ := Real.log_le_log (Real.exp_pos 1) he
  -- 1. Interchange `∫ t in (T₁ / 2)..(3 * T₁)` and `∑' p`
  let μ : Measure ℝ := volume.restrict (Set.Ioc (T₁ / 2) (3 * T₁))
  have hc_win : Continuous (gaussianWindow A B G) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gaussianWindow A B hG_pos t).continuousAt
  have hp_cont : ∀ p : ℕ × ℕ, ContinuousOn (offDiagonalCutoffTerm p)
      (Set.Icc (T₁ / 2) (3 * T₁)) := by
    intro p
    by_cases hp : p.1 < p.2
    · have hcongr_on : Set.EqOn (offDiagonalCutoffTerm p)
          (fun t : ℝ ↦
            (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℂ) *
                ((t : ℂ) * Complex.I)) *
              ((cutoffTimeWeight
                (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) t : ℝ) : ℂ))
          (Set.Icc (T₁ / 2) (3 * T₁)) := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hq_pos : 0 < ((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) := by positivity
        rw [offDiagonalCutoffTerm_def]
        simp only [hp, ↓reduceIte]
        have hwt : cutoffTimeWeight
            (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) t =
            (gaussianCutoff
              (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t)).re := rfl
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
          ← Complex.ofReal_log hq_pos.le, hwt,
          ← gaussianCutoff_eq_ofReal_re (by positivity)]
      refine ContinuousOn.congr ?_ hcongr_on
      have hc_wt : ContinuousOn
          (cutoffTimeWeight (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))))
          (Set.Icc (T₁ / 2) (3 * T₁)) :=
        fun t ht ↦ (hasDerivAt_cutoffTimeWeight (by positivity)
          (by linarith [ht.1])).continuousAt.continuousWithinAt
      exact ((by fun_prop : Continuous _).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hc_wt))
    · have h0 : offDiagonalCutoffTerm p = 0 := by
        ext t
        simp [offDiagonalCutoffTerm_def, hp]
      rw [h0]
      exact continuousOn_const
  have hp_int : ∀ p : ℕ × ℕ,
      Integrable (fun t : ℝ ↦ ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t) μ :=
    fun p ↦ ((Complex.continuous_ofReal.comp hc_win).continuousOn.mul
      (hp_cont p)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_rpow52 : Summable (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
    have h1d : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) :=
      (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 5 / 2) (by norm_num)).summable
    exact Summable.mul_of_nonneg h1d h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let M_dom : ℝ := C_Φ * (3 * T₁) ^ 2 / (4 * Real.pi ^ 2)
  have hsum_int_norm : Summable (fun p : ℕ × ℕ ↦
      ∫ t, ‖((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t‖ ∂μ) := by
    refine (hsum_rpow52.mul_left (M_dom * (3 * T₁ - T₁ / 2))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hpt_dom : ∀ t ∈ Set.Ioc (T₁ / 2) (3 * T₁),
        ‖((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t‖ ≤
          M_dom * (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hw_le1 : ‖((gaussianWindow A B G t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (gaussianWindow_nonneg hAB hG_pos t)]
        exact gaussianWindow_le_one hAB hG_pos t
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hw_le1).trans ?_
      rw [offDiagonalCutoffTerm_def]
      split_ifs with hp
      · set m1 : ℝ := (p.1 : ℝ) + 1
        set n1 : ℝ := (p.2 : ℝ) + 1
        have hm1 : 0 < m1 := by positivity
        have hn1 : 0 < n1 := by positivity
        set u : ℝ := 2 * Real.pi * (m1 * n1) / t
        have hu_pos : 0 < u := by positivity
        have hosc : ‖((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn1 hm1),
            show ((t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hosc, mul_one, gaussianCutoff_eq_ofReal_re hu_pos, Complex.norm_real,
          Real.norm_of_nonneg (re_gaussianCutoff_nonneg hu_pos)]
        have h1 := (hΦ_bd u hu_pos).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_Φ.le)
        have halg : (m1 * n1) ^ (-(1 / 2 : ℝ)) * (C_Φ * u ^ (-2 : ℝ)) =
            (C_Φ * t ^ 2 / (4 * Real.pi ^ 2)) *
              (m1 ^ (-(5 / 2 : ℝ)) * n1 ^ (-(5 / 2 : ℝ))) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
            Real.rpow_natCast, Real.mul_rpow hm1.le hn1.le,
            show m1 ^ (-(5 / 2 : ℝ)) = m1 ^ (-(1 / 2 : ℝ)) * (m1 ^ (2 : ℕ))⁻¹ by
              rw [← Real.rpow_natCast m1 2, ← Real.rpow_neg hm1.le, ← Real.rpow_add hm1]
              norm_num,
            show n1 ^ (-(5 / 2 : ℝ)) = n1 ^ (-(1 / 2 : ℝ)) * (n1 ^ (2 : ℕ))⁻¹ by
              rw [← Real.rpow_natCast n1 2, ← Real.rpow_neg hn1.le, ← Real.rpow_add hn1]
              norm_num]
          dsimp only [u]
          field_simp [hm1.ne', hn1.ne', Real.pi_ne_zero, ht_pos.ne']
          ring
        have ht_le : C_Φ * t ^ 2 / (4 * Real.pi ^ 2) ≤ M_dom :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 2) hC_Φ.le)
            (by positivity)
        calc (m1 * n1) ^ (-(1 / 2 : ℝ)) * (gaussianCutoff u).re
            ≤ (m1 * n1) ^ (-(1 / 2 : ℝ)) * (C_Φ * u ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (C_Φ * t ^ 2 / (4 * Real.pi ^ 2)) *
                (m1 ^ (-(5 / 2 : ℝ)) * n1 ^ (-(5 / 2 : ℝ))) := halg
          _ ≤ M_dom * (m1 ^ (-(5 / 2 : ℝ)) * n1 ^ (-(5 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right ht_le (by positivity)
      · rw [norm_zero]
        dsimp only [M_dom]
        positivity
    have hle := setIntegral_mono_on (hp_int p).norm (integrableOn_const (hs := by simp))
      measurableSet_Ioc hpt_dom
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have hswap : (∫ t in (T₁ / 2)..(3 * T₁),
      ((gaussianWindow A B G t : ℝ) : ℂ) * ∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t) =
      ∑' p : ℕ × ℕ, ∫ t in (T₁ / 2)..(3 * T₁),
        ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t := by
    have hmul_tsum : ∀ t : ℝ,
        ((gaussianWindow A B G t : ℝ) : ℂ) * (∑' p : ℕ × ℕ, offDiagonalCutoffTerm p t) =
          ∑' p : ℕ × ℕ, ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t :=
      fun _ ↦ tsum_mul_left.symm
    rw [intervalIntegral.integral_congr fun t _ ↦ hmul_tsum t, intervalIntegral.integral_of_le hab]
    have h := (MeasureTheory.integral_tsum_of_summable_integral_norm hp_int hsum_int_norm).symm
    exact h.trans (tsum_congr fun p ↦ (intervalIntegral.integral_of_le hab).symm)
  rw [hswap]
  -- 2. Decompose each term `p` via `oscillatory_ibp_window`
  let remIBP : ℕ × ℕ → ℂ := fun p ↦
    (∫ t in (T₁ / 2)..(3 * T₁), ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t) +
      singleGaussianTerm T₁ A G p - singleGaussianTerm T₁ B G p
  obtain ⟨hsum_sgA_norm, hsgA_tot⟩ := hsg_bd T₁ A G L₁ hT₁ hA_lo (hAB.trans hB_hi)
    hG hL₁ hrat_q hGL hL₁_sq
  obtain ⟨hsum_sgB_norm, hsgB_tot⟩ := hsg_bd T₁ B G L₁ hT₁ (hA_lo.trans hAB) hB_hi
    hG hL₁ hrat_q hGL hL₁_sq
  have hremIBP_fin : ∀ u : Finset (ℕ × ℕ),
      (∑ p ∈ u, ‖remIBP p‖) ≤
        16 * C_Φ * C_coarse + 120 * C_d * C_coarse * Real.log T₁ := by
    intro u
    have hpt_ibp : ∀ p : ℕ × ℕ,
        ‖remIBP p‖ ≤
          (4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
            (if p.1 < p.2 then
              (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
                Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
            else 0) +
          (60 * C_d) * (3 * T₁)⁻¹ *
            (if p.1 < p.2 then
              (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((3 * T₁ / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
                (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
            else 0) := by
      intro p
      dsimp only [remIBP]
      by_cases hp : p.1 < p.2
      · simp only [hp, ↓reduceIte]
        set m1 : ℝ := (p.1 : ℝ) + 1
        set n1 : ℝ := (p.2 : ℝ) + 1
        have hm1 : 0 < m1 := by positivity
        have hn1 : 0 < n1 := by positivity
        have hq_gt1 : 1 < n1 / m1 := (one_lt_div hm1).mpr (by
          dsimp only [m1, n1]
          exact_mod_cast Nat.succ_lt_succ hp)
        set ω : ℝ := Real.log (n1 / m1)
        have hω_pos : 0 < ω := Real.log_pos hq_gt1
        set K : ℝ := 2 * Real.pi * (m1 * n1)
        have hK_pos : 0 < K := by positivity
        have hcongr_p : (∫ t in (T₁ / 2)..(3 * T₁),
            ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t) =
            (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ∫ t in (T₁ / 2)..(3 * T₁),
                Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                  ((cutoffTimeWeight K t : ℝ) : ℂ) * ((gaussianWindow A B G t : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hab] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [offDiagonalCutoffTerm_def]
          simp only [hp, ↓reduceIte]
          have hcp : ((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn1 hm1).ne'),
              ← Complex.ofReal_log (div_pos hn1 hm1).le]
            congr 1
            dsimp only [ω]
            ring
          dsimp only [m1, n1, K] at hcp ⊢
          have hwt : cutoffTimeWeight (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) t =
              (gaussianCutoff
                (2 * Real.pi * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) / t)).re := rfl
          rw [hcp, gaussianCutoff_eq_ofReal_re (by positivity), ← hwt]
          ring
        have hsg_exp : ∀ t₀ : ℝ, singleGaussianTerm T₁ t₀ G p =
            (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ))⁻¹ *
                ∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeWeight K t : ℝ) : ℂ) *
                    (((√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2)) : ℝ) : ℂ)) := by
          intro t₀
          rw [singleGaussianTerm_def]
          simp only [hp, ↓reduceIte]
          rw [mul_assoc]
          congr 2
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have hcp : ((n1 / m1 : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn1 hm1).ne'),
              ← Complex.ofReal_log (div_pos hn1 hm1).le]
            congr 1
            dsimp only [ω]
            ring
          dsimp only [m1, n1, K] at hcp ⊢
          rw [hcp]
        rw [hcongr_p, oscillatory_ibp_window hω_pos hK_pos hG_pos (by linarith) hab,
          hsg_exp A, hsg_exp B]
        have halg_rem : (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ))⁻¹ *
                (Complex.exp (Complex.I * (ω : ℂ) * ((3 * T₁ : ℝ) : ℂ)) *
                    ((cutoffTimeWeight K (3 * T₁) * gaussianWindow A B G (3 * T₁) : ℝ) : ℂ) -
                  Complex.exp (Complex.I * (ω : ℂ) * ((T₁ / 2 : ℝ) : ℂ)) *
                    ((cutoffTimeWeight K (T₁ / 2) * gaussianWindow A B G (T₁ / 2) : ℝ) : ℂ)) -
              (Complex.I * (ω : ℂ))⁻¹ *
                (∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ)) -
              (Complex.I * (ω : ℂ))⁻¹ *
                (∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeWeight K t : ℝ) : ℂ) *
                    (((√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) : ℝ) : ℂ)) +
              (Complex.I * (ω : ℂ))⁻¹ *
                (∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeWeight K t : ℝ) : ℂ) *
                    (((√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) : ℝ) : ℂ))) +
            (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ))⁻¹ *
                ∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeWeight K t : ℝ) : ℂ) *
                    (((√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) : ℝ) : ℂ)) -
            (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ))⁻¹ *
                ∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeWeight K t : ℝ) : ℂ) *
                    (((√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) : ℝ) : ℂ)) =
            (((m1 * n1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Complex.I * (ω : ℂ))⁻¹ *
                (Complex.exp (Complex.I * (ω : ℂ) * ((3 * T₁ : ℝ) : ℂ)) *
                    ((cutoffTimeWeight K (3 * T₁) * gaussianWindow A B G (3 * T₁) : ℝ) : ℂ) -
                  Complex.exp (Complex.I * (ω : ℂ) * ((T₁ / 2 : ℝ) : ℂ)) *
                    ((cutoffTimeWeight K (T₁ / 2) * gaussianWindow A B G (T₁ / 2) : ℝ) : ℂ)) -
              (Complex.I * (ω : ℂ))⁻¹ *
                ∫ t in (T₁ / 2)..(3 * T₁),
                  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                    ((cutoffTimeDeriv1 K t * gaussianWindow A B G t : ℝ) : ℂ)) := by ring
        rw [halg_rem, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        -- Bound first boundary term using exterior Gaussian tail `gaussianWindow_le_of_dist_ge`
        have hbdry1_le : ‖(Complex.I * (ω : ℂ))⁻¹ *
            (Complex.exp (Complex.I * (ω : ℂ) * ((3 * T₁ : ℝ) : ℂ)) *
                ((cutoffTimeWeight K (3 * T₁) * gaussianWindow A B G (3 * T₁) : ℝ) : ℂ) -
              Complex.exp (Complex.I * (ω : ℂ) * ((T₁ / 2 : ℝ) : ℂ)) *
                ((cutoffTimeWeight K (T₁ / 2) * gaussianWindow A B G (T₁ / 2) : ℝ) : ℂ))‖ ≤
            (4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
              min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω := by
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hω_pos.le]
          have hsqrt2_le : √2 ≤ (2 : ℝ) := by
            rw [← Real.sqrt_sq zero_le_two]
            exact Real.sqrt_le_sqrt (by norm_num)
          have hend_bd : ∀ t : ℝ, 0 < t → t ≤ 3 * T₁ →
              (t ≤ A - G * L₁ ∨ B + G * L₁ ≤ t) →
              ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                ((cutoffTimeWeight K t * gaussianWindow A B G t : ℝ) : ℂ)‖ ≤
              (2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by
            intro t ht_p ht_hi ht_ext
            have hu_p : 0 < K / t := div_pos hK_pos ht_p
            have hwt : cutoffTimeWeight K t = (gaussianCutoff (K / t)).re := rfl
            have hwt_nn : 0 ≤ cutoffTimeWeight K t := by
              rw [hwt]
              exact re_gaussianCutoff_nonneg hu_p
            have hwt_le : cutoffTimeWeight K t ≤ C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by
              rw [hwt]
              exact (hΦ_bd _ hu_p).trans (mul_le_mul_of_nonneg_left
                (min_inv_sq_cutoff_le ht_p ht_hi hm1 hn1) hC_Φ.le)
            have hwin_le : gaussianWindow A B G t ≤ 2 * Real.exp (-(L₁ ^ 2 / 2)) :=
              (gaussianWindow_le_of_dist_ge hAB hG_pos (by linarith) ht_ext).trans
                (mul_le_mul_of_nonneg_right hsqrt2_le (Real.exp_pos _).le)
            rw [norm_mul, Complex.norm_exp,
              show (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
              Complex.norm_real, Real.norm_of_nonneg
                (mul_nonneg hwt_nn (gaussianWindow_nonneg hAB hG_pos t))]
            calc cutoffTimeWeight K t * gaussianWindow A B G t
                ≤ (C_Φ * min 1 ((3 * T₁ / (m1 * n1)) ^ 2)) * (2 * Real.exp (-(L₁ ^ 2 / 2))) :=
                  mul_le_mul hwt_le hwin_le (gaussianWindow_nonneg hAB hG_pos t) (by positivity)
              _ = (2 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
                    min 1 ((3 * T₁ / (m1 * n1)) ^ 2) := by ring
          have hb_hi := hend_bd (3 * T₁) (by linarith) le_rfl (Or.inr (by linarith))
          have hb_lo := hend_bd (T₁ / 2) (by linarith) (by linarith) (Or.inl (by linarith))
          have htri := (norm_sub_le _ _).trans (add_le_add hb_hi hb_lo)
          calc ω⁻¹ * _ ≤ ω⁻¹ * ((4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
                  min 1 ((3 * T₁ / (m1 * n1)) ^ 2)) :=
                mul_le_mul_of_nonneg_left (htri.trans_eq (by ring)) (by positivity)
            _ = (4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
                  min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω := by
                rw [div_eq_mul_inv]
                ring
        have hmid_le := norm_second_ibp_midDeriv_le hC_d hd_bd hT₁ hAB hG_pos hm1 hn1 hq_gt1
        have htri := (norm_sub_le _ _).trans (add_le_add hbdry1_le hmid_le)
        calc (m1 * n1) ^ (-(1 / 2 : ℝ)) * _
            ≤ (m1 * n1) ^ (-(1 / 2 : ℝ)) *
                ((4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
                    min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω +
                  (60 * C_d) * (3 * T₁)⁻¹ *
                    min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω ^ 2) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = (4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
                ((m1 * n1) ^ (-(1 / 2 : ℝ)) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω) +
              (60 * C_d) * (3 * T₁)⁻¹ *
                ((m1 * n1) ^ (-(1 / 2 : ℝ)) * min 1 ((3 * T₁ / (m1 * n1)) ^ 2) / ω ^ 2) := by
              simp only [div_eq_mul_inv]
              ring
      · have h0 : (∫ t in (T₁ / 2)..(3 * T₁),
            ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t) = 0 := by
          simp [offDiagonalCutoffTerm_def, hp]
        simp [h0, singleGaussianTerm_def, hp]
    -- Sum `hpt_ibp` over `u`
    have hc_both := hcoarse (3 * T₁) (by linarith) u
    have hlog3_2 : Real.log (3 * T₁) ≤ 2 * Real.log T₁ := by
      have h3_le : 3 * T₁ ≤ T₁ ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith only [hT₁]) hT₁_pos.le
      calc Real.log (3 * T₁) ≤ Real.log (T₁ ^ 2) := Real.log_le_log (by positivity) h3_le
        _ = 2 * Real.log T₁ := by
            rw [Real.log_pow]
            ring
    have h3T₁_log : (3 * T₁) ^ (1 / 2 : ℝ) * Real.log (3 * T₁) ≤
        4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) := by
      have hsq3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq zero_le_two]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [Real.mul_rpow (by norm_num) hT₁_pos.le]
      calc (3 : ℝ) ^ (1 / 2 : ℝ) * T₁ ^ (1 / 2 : ℝ) * Real.log (3 * T₁)
          ≤ 2 * T₁ ^ (1 / 2 : ℝ) * (2 * Real.log T₁) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsq3 (by positivity))
              hlog3_2 (Real.log_nonneg (by linarith only [hT₁])) (by positivity)
        _ = 4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) := by ring
    have hexp_L2 : Real.exp (-(L₁ ^ 2 / 2)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁) ≤ 1 := by
      have hexp_le : Real.exp (-(L₁ ^ 2 / 2)) ≤ T₁ ^ (-2 : ℝ) := by
        rw [Real.rpow_def_of_pos hT₁_pos]
        exact Real.exp_le_exp.mpr (by linarith only [hL₁_sq, hlog_T₁_ge1])
      have hprod_le : T₁ ^ (1 / 2 : ℝ) * Real.log T₁ ≤ T₁ ^ (2 : ℝ) := by
        have h1 : T₁ ^ (1 / 2 : ℝ) ≤ T₁ := by
          calc T₁ ^ (1 / 2 : ℝ) ≤ T₁ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hT₁]) (by norm_num)
            _ = T₁ := Real.rpow_one T₁
        have h2 : Real.log T₁ ≤ T₁ :=
          (Real.log_le_sub_one_of_pos hT₁_pos).trans (by linarith)
        rw [Real.rpow_two, sq]
        exact mul_le_mul h1 h2 (Real.log_nonneg (by linarith only [hT₁])) hT₁_pos.le
      calc Real.exp (-(L₁ ^ 2 / 2)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁)
          ≤ T₁ ^ (-2 : ℝ) * T₁ ^ (2 : ℝ) :=
            mul_le_mul hexp_le hprod_le (by positivity) (by positivity)
        _ = 1 := by
            rw [← Real.rpow_add hT₁_pos]
            norm_num
    have hsum_u :=
      (Finset.sum_le_sum (s := u) fun p _ ↦ hpt_ibp p).trans (le_of_eq Finset.sum_add_distrib)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_u
    refine hsum_u.trans (add_le_add ?_ ?_)
    · have hc1 := hc_both.1.trans (mul_le_mul_of_nonneg_left h3T₁_log hC_coarse.le)
      calc (4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) * _
          ≤ (4 * C_Φ * Real.exp (-(L₁ ^ 2 / 2))) *
              (C_coarse * (4 * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁))) :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = (16 * C_Φ * C_coarse) *
              (Real.exp (-(L₁ ^ 2 / 2)) * (T₁ ^ (1 / 2 : ℝ) * Real.log T₁)) := by ring
        _ ≤ (16 * C_Φ * C_coarse) * 1 :=
            mul_le_mul_of_nonneg_left hexp_L2 (by positivity)
        _ = 16 * C_Φ * C_coarse := mul_one _
    · rw [mul_assoc]
      have hc2 := hc_both.2.trans (mul_le_mul_of_nonneg_left hlog3_2 hC_coarse.le)
      calc (60 * C_d) * ((3 * T₁)⁻¹ * _)
          ≤ (60 * C_d) * (C_coarse * (2 * Real.log T₁)) :=
            mul_le_mul_of_nonneg_left hc2 (by positivity)
        _ = 120 * C_d * C_coarse * Real.log T₁ := by ring
  have hsum_remIBP_norm : Summable (fun p : ℕ × ℕ ↦ ‖remIBP p‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hremIBP_fin
  have htsum_eq : (∑' p : ℕ × ℕ,
      ∫ t in (T₁ / 2)..(3 * T₁), ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t) =
      (∑' p : ℕ × ℕ, remIBP p) -
        (∑' p : ℕ × ℕ, singleGaussianTerm T₁ A G p) +
        (∑' p : ℕ × ℕ, singleGaussianTerm T₁ B G p) := by
    have hpt : (fun p : ℕ × ℕ ↦
        ∫ t in (T₁ / 2)..(3 * T₁), ((gaussianWindow A B G t : ℝ) : ℂ) * offDiagonalCutoffTerm p t) =
        fun p ↦ remIBP p - singleGaussianTerm T₁ A G p + singleGaussianTerm T₁ B G p := by
      ext p
      dsimp only [remIBP]
      ring
    rw [hpt,
      ((hsum_remIBP_norm.of_norm).sub hsum_sgA_norm.of_norm).tsum_add hsum_sgB_norm.of_norm,
      (hsum_remIBP_norm.of_norm).tsum_sub hsum_sgA_norm.of_norm]
  rw [htsum_eq]
  have hrem_tot : ‖∑' p : ℕ × ℕ, remIBP p‖ ≤
      16 * C_Φ * C_coarse + 120 * C_d * C_coarse * Real.log T₁ :=
    (norm_tsum_le_tsum_norm hsum_remIBP_norm).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hremIBP_fin)
  have htri_all := (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hrem_tot hsgA_tot)) hsgB_tot)
  refine htri_all.trans ?_
  set A₁ : ℝ := √(T₁ * L₁ / G) * Real.log T₁
  set A₂ : ℝ := T₁ ^ (1 / 12 : ℝ) * Real.log T₁
  set A₃ : ℝ := G * T₁ ^ (-(1 / 2 : ℝ)) * Real.log T₁
  set S : ℝ := A₁ + A₂ + A₃
  have h1_t12 : 1 ≤ T₁ ^ (1 / 12 : ℝ) :=
    Real.one_le_rpow (by linarith only [hT₁]) (by norm_num)
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  have hlog_le_A₂ : Real.log T₁ ≤ A₂ := by
    dsimp only [A₂]
    exact le_mul_of_one_le_left (by linarith only [hlog_T₁_ge1]) h1_t12
  have hlog_le_S : Real.log T₁ ≤ S := by
    dsimp only [S]
    linarith only [hA₁, hA₃, hlog_le_A₂]
  have h1_le_S : 1 ≤ S := hlog_T₁_ge1.trans hlog_le_S
  have hc1_le : 16 * C_Φ * C_coarse ≤ (16 * C_Φ * C_coarse) * S :=
    le_mul_of_one_le_right (by positivity) h1_le_S
  have hc2_le : (120 * C_d * C_coarse) * Real.log T₁ ≤ (120 * C_d * C_coarse) * S :=
    mul_le_mul_of_nonneg_left hlog_le_S (by positivity)
  have hexp_C : C_win * S =
      C_sg * S + C_sg * S + (16 * C_Φ * C_coarse) * S +
        (120 * C_d * C_coarse) * S + S := by
    dsimp only [C_win]
    ring
  change _ ≤ C_win * S
  rw [hexp_C]
  linarith only [hc1_le, hc2_le, h1_le_S]

end RiemannZeta
