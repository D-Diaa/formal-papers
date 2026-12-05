/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.GaussianStirling

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Real-Shift Second-Order Stirling Cancellation for `Gammaℝ`

This module establishes conjugate symmetry for `Gammaℝ` and the `O(1 / t ^ 2)` real-shift Stirling
approximation for `(RiemannZeta.gammaRatio t δ)⁻¹` across `t ≥ 200` and `0 ≤ δ ≤ 1 / 4`.

## Main declarations

- `PaperLib.LSeries.Gammaℝ_conj_loc`: `Gammaℝ (conj z) = conj (Gammaℝ z)`.
- `PaperLib.LSeries.norm_inv_gammaRatio_real_sub_rpow_le`: nonvanishing of the shifted `Gammaℝ`
  product and `‖(RiemannZeta.gammaRatio t δ)⁻¹ - (t / (2 * π)) ^ (-δ)‖ ≤ 160 / t ^ 2`.

## References

- A. Selberg, Arch. Math. Naturv. B **48** (1946), no. 5, 89–155, §4.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

/-! ### 1. Real-Shift Second-Order Stirling Cancellation -/
theorem Gammaℝ_conj_loc (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
  have h1 : -conj z / 2 = conj (-z / 2) := by rw [map_div₀, map_neg, map_ofNat]
  have h2 : conj z / 2 = conj (z / 2) := by rw [map_div₀, map_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, h1, h2, Complex.Gamma_conj]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hpi, Complex.cpow_def_of_ne_zero hpi,
    ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma norm_log_one_add_sub_quad_le_loc {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
  let f : ℝ → ℂ := fun τ ↦
    Complex.log (1 + (τ : ℂ) * u) - (τ : ℂ) * u + ((τ : ℂ) ^ 2 * u ^ 2) / 2
  let f' : ℝ → ℂ := fun τ ↦ ((τ : ℂ) ^ 2 * u ^ 3) / (1 + (τ : ℂ) * u)
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 + (τ : ℂ) * u) ∈ Complex.slitPlane := fun τ hτ ↦ by
    refine Or.inl ?_
    have h1 : ‖(τ : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg u]
    have h2 := neg_le_abs ((τ : ℂ) * u).re
    have h3 := Complex.abs_re_le_norm ((τ : ℂ) * u)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 + (τ : ℂ) * u ≠ 0 :=
    fun τ hτ ↦ Complex.slitPlane_ne_zero (hmem τ hτ)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' τ) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const u
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * u) u τ := h1.const_add (1 : ℂ)
    have h3 : HasDerivAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ) * u))
        (u / (1 + (τ : ℂ) * u)) τ := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
        (Complex.hasDerivAt_log (hmem τ hτ)).comp τ h2
    have h4 : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ 2 * u ^ 2) / 2) ((τ : ℂ) * u ^ 2) τ := by
      refine ((h1.mul h1).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun x : ℝ ↦ by simp only [Pi.mul_apply]; ring) |>.congr_deriv ?_
      ring
    refine ((h3.sub h1).add h4).congr_deriv ?_
    dsimp only [f']
    refine mul_right_cancel₀ (hne τ hτ) ?_
    calc (u / (1 + (τ : ℂ) * u) - u + (τ : ℂ) * u ^ 2) * (1 + (τ : ℂ) * u)
        = u + (-u + (τ : ℂ) * u ^ 2) * (1 + (τ : ℂ) * u) := by
            rw [add_mul, sub_mul, div_mul_cancel₀ _ (hne τ hτ)]; ring
      _ = (τ : ℂ) ^ 2 * u ^ 3 := by ring
      _ = ((τ : ℂ) ^ 2 * u ^ 3 / (1 + (τ : ℂ) * u)) * (1 + (τ : ℂ) * u) :=
          (div_mul_cancel₀ _ (hne τ hτ)).symm
  have hcont : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hf_ends : f 1 - f 0 = Complex.log (1 + u) - (u - u ^ 2 / 2) := by
    simp only [f, Complex.ofReal_one, Complex.ofReal_zero, one_mul, one_pow, zero_mul,
      zero_pow two_ne_zero, add_zero, zero_div, Complex.log_one, sub_zero]
    ring
  rw [hf_ends] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (f := f') zero_le_one
    (Eventually.of_forall fun τ hτ ↦ by
      have hden : (1 / 2 : ℝ) ≤ ‖1 + (τ : ℂ) * u‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) * u))
        simp only [norm_one, sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hτ.1.le] at htri
        nlinarith [hτ.2, norm_nonneg u]
      dsimp only [f']
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.1.le]
      calc τ ^ 2 * ‖u‖ ^ 3 / ‖1 + (τ : ℂ) * u‖
          ≤ τ ^ 2 * ‖u‖ ^ 3 / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 2 * ‖u‖ ^ 3 * τ ^ 2 := by ring)
    (((continuous_pow 2).const_mul (2 * ‖u‖ ^ 3)).intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_const_mul, integral_pow] at hle
  exact hle.trans (by nlinarith [pow_nonneg (norm_nonneg u) 3])

private lemma abs_re_logGamma_imag_shift_le {a y : ℝ} (ha0 : 1 / 4 ≤ a) (ha1 : a ≤ 1 / 2)
    (hy : 100 ≤ y) :
    |(TauCeti.logGamma ((a : ℂ) + (y : ℂ) * Complex.I)).re -
      ((a - 1 / 2) * Real.log y - (Real.pi / 2) * y + Real.log (2 * Real.pi) / 2)| ≤
      5 / y ^ 2 := by
  have hy_pos : 0 < y := by linarith
  have ha_pos : 0 < a := by linarith
  set z : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  set u : ℂ := -((a / y : ℝ) : ℂ) * Complex.I
  have hy_le_norm : y ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    simpa [z, abs_of_pos hy_pos] using h
  have hu_norm : ‖u‖ = a / y := by
    dsimp only [u]
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hu_le_inv : ‖u‖ ≤ 1 / y := by
    rw [hu_norm]; exact div_le_div_of_nonneg_right (by linarith) hy_pos.le
  have hu_half : ‖u‖ ≤ 1 / 2 := hu_le_inv.trans (by
    rw [div_le_div_iff₀ hy_pos two_pos]; linarith)
  have hz_mul : z = (Complex.I * (y : ℂ)) * (1 + u) := by
    dsimp only [z, u]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    push_cast; field_simp [hy0]; ring_nf; simp only [Complex.I_sq]; ring
  have hlog_z : Complex.log z =
      (Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log (1 + u) := by
    have h1u_re : 0 < (1 + u).re := by simp [u]
    have h1u_ne : 1 + u ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h1u_re)
    have ha0_c : Complex.I * (y : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne')
    have harg_a : (Complex.I * (y : ℂ)).arg = Real.pi / 2 := by
      rw [mul_comm, Complex.arg_real_mul Complex.I hy_pos, Complex.arg_I]
    have harg_b : |(1 + u).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1u_re)
    have hmem_arg : (Complex.I * (y : ℂ)).arg + (1 + u).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_a]
      exact ⟨by linarith [(abs_lt.mp harg_b).1, Real.pi_pos], by linarith [(abs_lt.mp harg_b).2]⟩
    have hlog_a : Complex.log (Complex.I * (y : ℂ)) =
        (Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re, abs_of_pos hy_pos]
      · rw [Complex.log_im, harg_a]; simp
    rw [hz_mul, Complex.log_mul ha0_c h1u_ne hmem_arg, hlog_a]
  let S : ℂ := (z - 1 / 2) * Complex.log z - z +
    ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) + (12 * z)⁻¹
  let E_st : ℂ := TauCeti.logGamma z - S
  let E_log : ℂ := (z - 1 / 2) * (Complex.log (1 + u) - (u - u ^ 2 / 2))
  have hre_core : ((z - 1 / 2) * ((Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
      (u - u ^ 2 / 2)) - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)).re =
      ((a - 1 / 2) * Real.log y - (Real.pi / 2) * y + Real.log (2 * Real.pi) / 2) +
        (a - 1 / 2) * a ^ 2 / (2 * y ^ 2) := by
    have hu2 : u ^ 2 = -(((a / y) ^ 2 : ℝ) : ℂ) := by
      dsimp only [u]; rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [hu2]
    dsimp only [z, u]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    field_simp [hy_pos.ne']
    ring
  have hdecomp : (TauCeti.logGamma z).re -
      ((a - 1 / 2) * Real.log y - (Real.pi / 2) * y + Real.log (2 * Real.pi) / 2) =
      E_st.re + E_log.re + (a - 1 / 2) * a ^ 2 / (2 * y ^ 2) + ((12 * z)⁻¹).re := by
    have hS_eq : TauCeti.logGamma z = E_st + E_log +
        ((z - 1 / 2) * ((Real.log y : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
          (u - u ^ 2 / 2)) - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) + (12 * z)⁻¹ := by
      dsimp only [E_st, E_log, S]
      rw [hlog_z]
      ring
    have hre := congrArg Complex.re hS_eq
    simp only [Complex.add_re, hre_core] at hre
    linarith
  rw [hdecomp]
  have h1 : |E_st.re| ≤ 1 / y ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hst := Nat.ExplicitPrimeAbundancy.norm_logGamma_sub_asymp_le_of_re_pos
      (s := z) (by simp [z, ha_pos])
    refine hst.trans ?_
    have hsq : y ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hy_pos.le hy_le_norm 2
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : |E_log.re| ≤ 2 / y ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    dsimp only [E_log]
    rw [norm_mul]
    have hz_ub : ‖z - 1 / 2‖ ≤ 2 * y := by
      have heq : z - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        dsimp only [z]; push_cast; ring
      rw [heq]
      have htri := norm_add_le ((a - 1 / 2 : ℝ) : ℂ) ((y : ℂ) * Complex.I)
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one] at htri
      have habs_a : |a - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_pos hy_pos] at htri
      linarith
    have hq := (norm_log_one_add_sub_quad_le_loc hu_half).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu_le_inv 3)
    calc ‖z - 1 / 2‖ * ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖
        ≤ (2 * y) * ((1 / y) ^ 3) := mul_le_mul hz_ub hq (norm_nonneg _) (by positivity)
      _ = 2 / y ^ 2 := by field_simp [hy_pos.ne']
  have h3 : |(a - 1 / 2) * a ^ 2 / (2 * y ^ 2)| ≤ 1 / y ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by positivity : 0 < 2 * y ^ 2)]
    have habs_a : |a - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
    calc |a - 1 / 2| * a ^ 2 / (2 * y ^ 2)
        ≤ (1 / 4 * (1 / 4)) / (2 * y ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul habs_a ha2 (sq_nonneg a) (by norm_num))
            (by positivity)
      _ ≤ 1 / y ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have h4 : |((12 * z)⁻¹).re| ≤ 1 / y ^ 2 := by
    rw [Complex.inv_re]
    have hre12 : (12 * z).re = 12 * a := by simp [z]
    have hnsq : 144 * y ^ 2 ≤ Complex.normSq (12 * z) := by
      rw [← Complex.sq_norm, norm_mul, Complex.norm_ofNat, mul_pow]
      have hsq := pow_le_pow_left₀ hy_pos.le hy_le_norm 2
      nlinarith
    have hnsq_pos : 0 < Complex.normSq (12 * z) := lt_of_lt_of_le (by positivity) hnsq
    rw [hre12, abs_div, abs_of_pos (by positivity), abs_of_pos hnsq_pos]
    calc 12 * a / Complex.normSq (12 * z)
        ≤ (12 * (1 / 2)) / (144 * y ^ 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity) hnsq
      _ ≤ 1 / y ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have htri : |E_st.re + E_log.re + (a - 1 / 2) * a ^ 2 / (2 * y ^ 2) + ((12 * z)⁻¹).re| ≤
      |E_st.re| + |E_log.re| + |(a - 1 / 2) * a ^ 2 / (2 * y ^ 2)| + |((12 * z)⁻¹).re| := by
    have ht1 := abs_add_le
      (E_st.re + E_log.re + (a - 1 / 2) * a ^ 2 / (2 * y ^ 2)) (((12 * z)⁻¹).re)
    have ht2 := abs_add_le (E_st.re + E_log.re) ((a - 1 / 2) * a ^ 2 / (2 * y ^ 2))
    have ht3 := abs_add_le E_st.re E_log.re
    linarith
  exact (htri.trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)).trans_eq (by ring)

theorem norm_inv_gammaRatio_real_sub_rpow_le {t δ : ℝ} (ht : 200 ≤ t) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) :
    Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
        Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ)) ≠ 0 ∧
      ‖(RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ - (((t / (2 * Real.pi)) ^ (-δ) : ℝ) : ℂ)‖ ≤
        160 / t ^ 2 := by
  have ht_pos : 0 < t := by linarith
  set y : ℝ := t / 2
  have hy : 100 ≤ y := by dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hprod_eval : ∀ u : ℝ, 0 ≤ u →
      Gammaℝ (RiemannZeta.critPt t + (u : ℂ)) *
        Gammaℝ (1 - RiemannZeta.critPt t + (u : ℂ)) =
        ((Real.pi ^ (-(1 / 2 + u)) *
          Real.exp (2 * (TauCeti.logGamma
            (((1 / 4 + u / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re) : ℝ) : ℂ) := by
    intro u hu0
    have hconj_arg : 1 - RiemannZeta.critPt t + (u : ℂ) =
        conj (RiemannZeta.critPt t + (u : ℂ)) := by
      apply Complex.ext <;> simp [RiemannZeta.critPt_def]; ring
    rw [hconj_arg, Gammaℝ_conj_loc, Complex.mul_conj', ← Complex.ofReal_pow]
    congr 1
    set z : ℂ := ((1 / 4 + u / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hz_eq : (RiemannZeta.critPt t + (u : ℂ)) / 2 = z := by
      dsimp only [z, y]; rw [RiemannZeta.critPt_def]; push_cast; ring
    have hz_slit : z ∈ Complex.slitPlane := Or.inl (by simp [z]; linarith)
    rw [Gammaℝ_def, hz_eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      ← TauCeti.exp_logGamma hz_slit, Complex.norm_exp, mul_pow,
      ← Real.rpow_natCast (Real.pi ^ _) 2, ← Real.rpow_mul Real.pi_pos.le, Nat.cast_ofNat,
      ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 2
    simp only [RiemannZeta.critPt_def, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im]
    ring
  have hnum := hprod_eval δ hδ0
  have hden := hprod_eval 0 le_rfl
  rw [Complex.ofReal_zero, add_zero, add_zero] at hden
  set z₁ : ℂ := ((1 / 4 + δ / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  set z₀ : ℂ := ((1 / 4 + 0 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hne_num : Gammaℝ (RiemannZeta.critPt t + (δ : ℂ)) *
      Gammaℝ (1 - RiemannZeta.critPt t + (δ : ℂ)) ≠ 0 := by
    rw [hnum]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨hne_num, ?_⟩
  have hinv_eq : (RiemannZeta.gammaRatio t (δ : ℂ))⁻¹ =
      (((t / (2 * Real.pi)) ^ (-δ) *
        Real.exp (2 * ((TauCeti.logGamma z₀).re - (TauCeti.logGamma z₁).re +
          (δ / 2) * Real.log y)) : ℝ) : ℂ) := by
    rw [RiemannZeta.gammaRatio_def, inv_div, hden, hnum, ← Complex.ofReal_div]
    congr 1
    have hpi : Real.pi ^ (-(1 / 2 + (0 : ℝ))) / Real.pi ^ (-(1 / 2 + δ)) = Real.pi ^ δ := by
      rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring
    have hexp_d : Real.exp (2 * (TauCeti.logGamma z₀).re) /
        Real.exp (2 * (TauCeti.logGamma z₁).re) =
        Real.exp (2 * ((TauCeti.logGamma z₀).re - (TauCeti.logGamma z₁).re)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hrpow_t : (t / (2 * Real.pi)) ^ (-δ) = Real.pi ^ δ * Real.exp (-δ * Real.log y) := by
      have ht2π : t / (2 * Real.pi) = y / Real.pi := by dsimp [y]; ring
      rw [ht2π, div_eq_mul_inv, Real.mul_rpow hy_pos.le (by positivity),
        Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le, neg_neg,
        Real.rpow_def_of_pos hy_pos, mul_comm (Real.pi ^ δ), mul_comm (Real.log y)]
    rw [mul_div_mul_comm, hpi, hexp_d, hrpow_t, mul_assoc, ← Real.exp_add]
    congr 2; ring
  set R : ℝ := 2 * ((TauCeti.logGamma z₀).re - (TauCeti.logGamma z₁).re + (δ / 2) * Real.log y)
  have hR_abs : |R| ≤ 80 / t ^ 2 := by
    have hb1 := abs_re_logGamma_imag_shift_le (a := 1 / 4 + δ / 2) (y := y)
      (by linarith) (by linarith) hy
    have hb0 := abs_re_logGamma_imag_shift_le (a := 1 / 4 + 0 / 2) (y := y)
      (by norm_num) (by norm_num) hy
    change |(TauCeti.logGamma z₁).re -
      ((1 / 4 + δ / 2 - 1 / 2) * Real.log y - (Real.pi / 2) * y +
        Real.log (2 * Real.pi) / 2)| ≤ 5 / y ^ 2 at hb1
    change |(TauCeti.logGamma z₀).re -
      ((1 / 4 + 0 / 2 - 1 / 2) * Real.log y - (Real.pi / 2) * y +
        Real.log (2 * Real.pi) / 2)| ≤ 5 / y ^ 2 at hb0
    have hid : R = 2 * (((TauCeti.logGamma z₀).re -
          ((1 / 4 + 0 / 2 - 1 / 2) * Real.log y - (Real.pi / 2) * y +
            Real.log (2 * Real.pi) / 2)) -
        ((TauCeti.logGamma z₁).re -
          ((1 / 4 + δ / 2 - 1 / 2) * Real.log y - (Real.pi / 2) * y +
            Real.log (2 * Real.pi) / 2))) := by dsimp only [R]; ring
    rw [hid, abs_mul, abs_of_pos two_pos]
    have htri := abs_sub_le ((TauCeti.logGamma z₀).re -
        ((1 / 4 + 0 / 2 - 1 / 2) * Real.log y - (Real.pi / 2) * y +
          Real.log (2 * Real.pi) / 2)) 0
      ((TauCeti.logGamma z₁).re -
        ((1 / 4 + δ / 2 - 1 / 2) * Real.log y - (Real.pi / 2) * y +
          Real.log (2 * Real.pi) / 2))
    rw [sub_zero, zero_sub, abs_neg] at htri
    have hy2 : 5 / y ^ 2 = 20 / t ^ 2 := by dsimp [y]; field_simp [ht_pos.ne']; ring
    rw [hy2] at hb0 hb1
    exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hb0 hb1)) zero_le_two).trans_eq
      (by ring)
  have hR_le1 : ‖(R : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hR_abs.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have hexp_R : |Real.exp R - 1| ≤ 160 / t ^ 2 := by
    have h := Complex.norm_exp_sub_one_le hR_le1
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hR_abs zero_le_two).trans_eq (by ring))
  have hrp_le1 : (t / (2 * Real.pi)) ^ (-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
  rw [hinv_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show (t / (2 * Real.pi)) ^ (-δ) * Real.exp R - (t / (2 * Real.pi)) ^ (-δ) =
      (t / (2 * Real.pi)) ^ (-δ) * (Real.exp R - 1) by ring,
    abs_mul, abs_of_pos (by positivity)]
  calc (t / (2 * Real.pi)) ^ (-δ) * |Real.exp R - 1|
      ≤ 1 * (160 / t ^ 2) := mul_le_mul hrp_le1 hexp_R (abs_nonneg _) zero_le_one
    _ = 160 / t ^ 2 := one_mul _

end PaperLib.LSeries
