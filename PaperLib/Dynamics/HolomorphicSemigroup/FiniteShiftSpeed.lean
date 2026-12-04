/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HolomorphicSemigroup.FiniteShift
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Logarithmic Total Speed for Finite-Shift Semigroups

This module proves the logarithmic asymptotic total speed theorem for holomorphic semigroups of
finite shift: for every finite-shift semigroup `φ` on the unit disk and every
`z ∈ Metric.ball (0 : ℂ) 1`,
`Tendsto (fun t ↦ TauCeti.hyperbolicDist z (φ t z) / Real.log t) atTop (𝓝 1)`.
It also provides concrete positive and negative witnesses for `IsFiniteShiftSemigroup` and
`IsInfiniteShiftSemigroup`.

## Main theorems

* `Complex.IsFiniteShiftSemigroup.tendsto_hyperbolicDist_div_log`: for every finite-shift semigroup
  `φ` and every `z ∈ Metric.ball (0 : ℂ) 1`,
  `Tendsto (fun t ↦ TauCeti.hyperbolicDist z (φ t z) / Real.log t) atTop (𝓝 1)`.
* `Complex.exists_finiteShift_and_infiniteShift_semigroups`: existence of concrete finite-shift and
  infinite-shift semigroups on `Metric.ball (0 : ℂ) 1`.
-/

public section

open Filter Metric Set Topology Complex

namespace Complex

/-! ### Section 1: Sectorial Hyperbolic Distance Upper Bound -/

section SectorSpeed

private lemma halfPlane_sector_cayley_power_props {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    let p : ℝ := θ / Real.pi
    let M : ℂ → ℂ := fun u ↦ I * ((1 + u) / (1 - u))
    let Minv : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
    let P : ℂ → ℂ := fun w ↦ Complex.exp ((p : ℂ) * Complex.log w)
    let Pinv : ℂ → ℂ := fun v ↦ Complex.exp (((p⁻¹ : ℝ) : ℂ) * Complex.log v)
    (∀ {u : ℂ}, u ∈ ball (0 : ℂ) 1 → 0 < (M u).im) ∧
    (∀ {w : ℂ}, 0 < w.im → P w ∈ openAngleSector 0 θ) ∧
    (∀ {v : ℂ}, v ∈ openAngleSector 0 θ → 0 < (Pinv v).im) ∧
    (∀ {v : ℂ}, v ∈ openAngleSector 0 θ → P (Pinv v) = v) ∧
    (∀ {w : ℂ}, 0 < w.im → Minv w ∈ ball (0 : ℂ) 1) ∧
    (∀ {w : ℂ}, 0 < w.im → M (Minv w) = w) := by
  intro p M Minv P Pinv
  have hp_pos : 0 < p := div_pos hθ.1 Real.pi_pos
  refine ⟨fun {u} hu ↦ ?_, fun {w} hw ↦ ?_, fun {v} hv ↦ ?_, fun {v} hv ↦ ?_,
    fun {w} hw ↦ ?_, fun {w} hw ↦ ?_⟩
  · have h1 := re_cayley_eq_div_norm_sq (τ := 1) norm_one hu
    have hlt := mem_ball_zero_iff.mp hu
    have h1u : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hne : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      rw [← h0, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpos : 0 < ((1 + u) / (1 - u)).re := by rw [h1]; positivity
    simpa [M] using hpos
  · have hw_sec := mem_openAngleSector_iff.mp (mem_openAngleSector_zero_pi_iff.mpr hw)
    have hlog_im : ((p : ℂ) * Complex.log w).im = p * w.arg := by
      rw [im_ofReal_mul, Complex.log_im]
    have harg_lt : p * w.arg < θ := by
      dsimp [p]
      calc (θ / Real.pi) * w.arg < (θ / Real.pi) * Real.pi :=
            mul_lt_mul_of_pos_left hw_sec.2.2 (div_pos hθ.1 Real.pi_pos)
        _ = θ := div_mul_cancel₀ θ Real.pi_pos.ne'
    have harg_pos : 0 < p * w.arg := mul_pos hp_pos hw_sec.2.1
    have hPw_arg : (P w).arg = p * w.arg := by
      dsimp [P]
      rw [Complex.arg_exp, hlog_im]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [Real.pi_pos], by linarith [harg_lt, hθ.2]⟩
    exact mem_openAngleSector_iff.mpr ⟨Complex.exp_ne_zero _, by rw [hPw_arg]; exact harg_pos,
      by rw [hPw_arg]; exact harg_lt⟩
  · obtain ⟨_, harg_pos, harg_lt⟩ := mem_openAngleSector_iff.mp hv
    have hlog_im : (((p⁻¹ : ℝ) : ℂ) * Complex.log v).im = p⁻¹ * v.arg := by
      rw [im_ofReal_mul, Complex.log_im]
    have harg_in : p⁻¹ * v.arg ∈ Ioo 0 Real.pi := by
      refine ⟨mul_pos (inv_pos.mpr hp_pos) harg_pos, ?_⟩
      have h1 : p⁻¹ = Real.pi / θ := by dsimp [p]; rw [inv_div]
      rw [h1]
      calc (Real.pi / θ) * v.arg < (Real.pi / θ) * θ :=
            mul_lt_mul_of_pos_left harg_lt (div_pos Real.pi_pos hθ.1)
        _ = Real.pi := div_mul_cancel₀ Real.pi hθ.1.ne'
    dsimp [Pinv]
    rw [Complex.exp_im, hlog_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi harg_in.1 harg_in.2)
  · obtain ⟨hv_ne, harg_pos, harg_lt⟩ := mem_openAngleSector_iff.mp hv
    have harg_in : p⁻¹ * v.arg ∈ Ioo (-Real.pi) Real.pi := by
      have h1 : p⁻¹ = Real.pi / θ := by dsimp [p]; rw [inv_div]
      refine ⟨by linarith [mul_pos (inv_pos.mpr hp_pos) harg_pos, Real.pi_pos], ?_⟩
      rw [h1]
      calc (Real.pi / θ) * v.arg < (Real.pi / θ) * θ :=
            mul_lt_mul_of_pos_left harg_lt (div_pos Real.pi_pos hθ.1)
        _ = Real.pi := div_mul_cancel₀ Real.pi hθ.1.ne'
    have hlog_Pinv : Complex.log (Pinv v) = ((p⁻¹ : ℝ) : ℂ) * Complex.log v := by
      refine Complex.log_exp ?_ ?_
      · rw [im_ofReal_mul, Complex.log_im]; exact harg_in.1
      · rw [im_ofReal_mul, Complex.log_im]; exact harg_in.2.le
    dsimp [P]
    rw [hlog_Pinv, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hp_pos.ne', ofReal_one, one_mul,
      Complex.exp_log hv_ne]
  · rw [mem_ball_zero_iff]
    have hadd : w + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    have hlt : Complex.normSq (w - I) < Complex.normSq (w + I) := by
      simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]; nlinarith
    have hnorm : ‖w - I‖ < ‖w + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      exact hlt
    dsimp [Minv]; rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hadd)).mpr hnorm
  · have hadd : w + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    dsimp [M, Minv]; field_simp [hadd]; ring_nf

private lemma sector_ray_add_mem {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (t : ℝ) (ht : 0 ≤ t) :
    let v₀ : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
    v₀ + (t : ℂ) ∈ openAngleSector 0 θ := by
  intro v₀
  have hv₀_arg : v₀.arg = θ / 2 := by
    dsimp [v₀]; rw [Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hv₀_mem : v₀ ∈ openAngleSector 0 θ :=
    mem_openAngleSector_iff.mpr ⟨Complex.exp_ne_zero _, by rw [hv₀_arg]; linarith [hθ.1],
      by rw [hv₀_arg]; linarith [hθ.1]⟩
  have hv₀_im : 0 < v₀.im := by
    dsimp [v₀]; rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have him : 0 < (v₀ + (t : ℂ)).im := by simpa using hv₀_im
  have hv_mem := mem_openAngleSector_iff.mp hv₀_mem
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv_mem.1
  have hre_v : v₀.re = ‖v₀‖ * Real.cos v₀.arg := by
    rw [Complex.cos_arg hv_mem.1]; field_simp [hnorm_pos.ne']
  have him_v : v₀.im = ‖v₀‖ * Real.sin v₀.arg := by
    rw [Complex.sin_arg]; field_simp [hnorm_pos.ne']
  have hslope0 : v₀.im * Real.cos θ < v₀.re * Real.sin θ := by
    have hdiff : v₀.re * Real.sin θ - v₀.im * Real.cos θ = ‖v₀‖ * Real.sin (θ - v₀.arg) := by
      rw [hre_v, him_v, Real.sin_sub]; ring
    have hsin_pos : 0 < Real.sin (θ - v₀.arg) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hv_mem.2.2]) (by linarith [hv_mem.2.1, hθ.2])
    linarith [mul_pos hnorm_pos hsin_pos]
  have hslope_t : (v₀ + (t : ℂ)).im * Real.cos θ < (v₀ + (t : ℂ)).re * Real.sin θ := by
    simp only [add_im, add_re, ofReal_im, ofReal_re, add_zero]; nlinarith
  have hvt_sec := mem_openAngleSector_iff.mp (mem_openAngleSector_zero_pi_iff.mpr him)
  have harg_lt : (v₀ + (t : ℂ)).arg < θ := by
    by_contra hge; push Not at hge
    have hnorm_t : 0 < ‖v₀ + (t : ℂ)‖ := norm_pos_iff.mpr hvt_sec.1
    have hre_t : (v₀ + (t : ℂ)).re = ‖v₀ + (t : ℂ)‖ * Real.cos (v₀ + (t : ℂ)).arg := by
      rw [Complex.cos_arg hvt_sec.1]; field_simp [hnorm_t.ne']
    have him_t : (v₀ + (t : ℂ)).im = ‖v₀ + (t : ℂ)‖ * Real.sin (v₀ + (t : ℂ)).arg := by
      rw [Complex.sin_arg]; field_simp [hnorm_t.ne']
    have hdiff : (v₀ + (t : ℂ)).re * Real.sin θ - (v₀ + (t : ℂ)).im * Real.cos θ =
        -‖v₀ + (t : ℂ)‖ * Real.sin ((v₀ + (t : ℂ)).arg - θ) := by
      rw [hre_t, him_t, Real.sin_sub]; ring
    have hsin_nn : 0 ≤ Real.sin ((v₀ + (t : ℂ)).arg - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1, hvt_sec.2.2])
    nlinarith [mul_nonneg hnorm_t.le hsin_nn]
  exact mem_openAngleSector_iff.mpr ⟨hvt_sec.1, hvt_sec.2.1, harg_lt⟩

private lemma sector_ray_p_root_bounds {θ t : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (ht_ge2 : 2 ≤ t)
    (ht_v0 : 2 * ‖Complex.exp (((θ / 2 : ℝ) : ℂ) * I)‖ ≤ t)
    (ht_θ : 8 * (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)).im / θ ≤ t)
    (ht_w0 : 2 * ‖Complex.exp (((Real.pi / θ : ℝ) : ℂ) *
      Complex.log (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)))‖ ^ (θ / Real.pi) ≤ t) :
    let p : ℝ := θ / Real.pi
    let v₀ : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
    let Pinv : ℂ → ℂ := fun v ↦ Complex.exp (((p⁻¹ : ℝ) : ℂ) * Complex.log v)
    let w₀ : ℂ := Pinv v₀
    let w_t : ℂ := Pinv (v₀ + (t : ℂ))
    ‖w_t - w₀‖ ≤ 2 * (2 * t) ^ p⁻¹ ∧ (t / 2) ^ p⁻¹ * (v₀.im / (θ * t)) ≤ w_t.im := by
  intro p v₀ Pinv w₀ w_t
  have hp_pos : 0 < p := div_pos hθ.1 Real.pi_pos
  have ht_pos : 0 < t := by linarith
  have hvt_mem : v₀ + (t : ℂ) ∈ openAngleSector 0 θ := sector_ray_add_mem hθ t ht_pos.le
  have hv₀_im : 0 < v₀.im := by
    dsimp [v₀]; rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hvt_norm_lo : t / 2 ≤ ‖v₀ + (t : ℂ)‖ := by
    have h1 := norm_sub_norm_le (t : ℂ) (-v₀)
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h1
    linarith
  have hvt_norm_hi : ‖v₀ + (t : ℂ)‖ ≤ 2 * t := by
    calc ‖v₀ + (t : ℂ)‖ ≤ ‖v₀‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ = ‖v₀‖ + t := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      _ ≤ 2 * t := by linarith
  have hvt_norm_pos : 0 < ‖v₀ + (t : ℂ)‖ := by linarith
  have hwt_norm : ‖w_t‖ = ‖v₀ + (t : ℂ)‖ ^ p⁻¹ := by
    dsimp [w_t, Pinv]
    rw [Complex.norm_exp, re_ofReal_mul, Complex.log_re,
      Real.rpow_def_of_pos hvt_norm_pos, mul_comm]
  have hwt_norm_hi : ‖w_t‖ ≤ (2 * t) ^ p⁻¹ := by
    rw [hwt_norm]
    exact Real.rpow_le_rpow hvt_norm_pos.le hvt_norm_hi (inv_nonneg.mpr hp_pos.le)
  have hwt_norm_lo : (t / 2) ^ p⁻¹ ≤ ‖w_t‖ := by
    rw [hwt_norm]
    exact Real.rpow_le_rpow (by positivity) hvt_norm_lo (inv_nonneg.mpr hp_pos.le)
  have hw0_le_wt : ‖w₀‖ ≤ (2 * t) ^ p⁻¹ := by
    by_cases hw0_z : ‖w₀‖ = 0
    · rw [hw0_z]; positivity
    · have hw0_pos : 0 < ‖w₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0_z)
      have h1 : ‖w₀‖ ^ p ≤ 2 * t := by
        have ht_w0' : 2 * ‖w₀‖ ^ p ≤ t := by simpa [w₀, Pinv, p, v₀, inv_div] using ht_w0
        linarith
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hw0_pos.le p) h1 (inv_nonneg.mpr hp_pos.le)
      rwa [← Real.rpow_mul hw0_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h2
  have hdiff_norm : ‖w_t - w₀‖ ≤ 2 * (2 * t) ^ p⁻¹ := by
    calc ‖w_t - w₀‖ ≤ ‖w_t‖ + ‖w₀‖ := norm_sub_le _ _
      _ ≤ (2 * t) ^ p⁻¹ + (2 * t) ^ p⁻¹ := add_le_add hwt_norm_hi hw0_le_wt
      _ = 2 * (2 * t) ^ p⁻¹ := by ring
  have hvt_re_pos : 0 < (v₀ + (t : ℂ)).re := by
    have h1 := Complex.abs_re_le_norm v₀
    rw [abs_le] at h1
    simp only [add_re, ofReal_re]; linarith
  have hvt_im_eq : (v₀ + (t : ℂ)).im = v₀.im := by simp
  have hvt_arg_pos : 0 < (v₀ + (t : ℂ)).arg := (mem_openAngleSector_iff.mp hvt_mem).2.1
  have hvt_arg_lo : v₀.im / (2 * t) ≤ (v₀ + (t : ℂ)).arg := by
    have hsin : Real.sin (v₀ + (t : ℂ)).arg = v₀.im / ‖v₀ + (t : ℂ)‖ := by
      rw [Complex.sin_arg, hvt_im_eq]
    have h1 : v₀.im / (2 * t) ≤ v₀.im / ‖v₀ + (t : ℂ)‖ :=
      div_le_div_of_nonneg_left hv₀_im.le hvt_norm_pos hvt_norm_hi
    linarith [Real.sin_le hvt_arg_pos.le]
  have hvt_arg_hi : (v₀ + (t : ℂ)).arg ≤ θ / 2 := by
    have harg_le_pi2 : (v₀ + (t : ℂ)).arg ≤ Real.pi / 2 :=
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hvt_re_pos)).le
    have hsin_ge : (2 / Real.pi) * (v₀ + (t : ℂ)).arg ≤ Real.sin (v₀ + (t : ℂ)).arg :=
      Real.mul_le_sin hvt_arg_pos.le harg_le_pi2
    have hsin_le : Real.sin (v₀ + (t : ℂ)).arg ≤ 2 * v₀.im / t := by
      rw [Complex.sin_arg, hvt_im_eq]
      calc v₀.im / ‖v₀ + (t : ℂ)‖ ≤ v₀.im / (t / 2) :=
            div_le_div_of_nonneg_left hv₀_im.le (by positivity) hvt_norm_lo
        _ = 2 * v₀.im / t := by field_simp [ht_pos.ne']
    have harg_le1 : (v₀ + (t : ℂ)).arg ≤ Real.pi * v₀.im / t := by
      have h1 : (2 / Real.pi) * (v₀ + (t : ℂ)).arg ≤ 2 * v₀.im / t := hsin_ge.trans hsin_le
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      have hl : (2 / Real.pi) * (v₀ + (t : ℂ)).arg * (Real.pi / 2) = (v₀ + (t : ℂ)).arg := by
        field_simp [Real.pi_pos.ne']
      have hr : (2 * v₀.im / t) * (Real.pi / 2) = Real.pi * v₀.im / t := by field_simp [ht_pos.ne']
      linarith
    have h4_le : 4 * v₀.im / t ≤ θ / 2 := by
      rw [div_le_iff₀ ht_pos]; linarith [(div_le_iff₀ hθ.1).mp ht_θ]
    have hpi_le4 : Real.pi * v₀.im / t ≤ 4 * v₀.im / t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hv₀_im.le) ht_pos.le
    linarith
  have hwt_im_lo : (t / 2) ^ p⁻¹ * (v₀.im / (θ * t)) ≤ w_t.im := by
    have hlog_im : (((p⁻¹ : ℝ) : ℂ) * Complex.log (v₀ + (t : ℂ))).im =
        p⁻¹ * (v₀ + (t : ℂ)).arg := by
      rw [im_ofReal_mul, Complex.log_im]
    have hwtim_eq : w_t.im = ‖w_t‖ * Real.sin (p⁻¹ * (v₀ + (t : ℂ)).arg) := by
      dsimp [w_t, Pinv]; rw [Complex.exp_im, Complex.norm_exp, hlog_im]
    have harg_le_pi2 : p⁻¹ * (v₀ + (t : ℂ)).arg ≤ Real.pi / 2 := by
      have h1 : p⁻¹ = Real.pi / θ := by dsimp [p]; rw [inv_div]
      rw [h1]
      calc (Real.pi / θ) * (v₀ + (t : ℂ)).arg ≤ (Real.pi / θ) * (θ / 2) :=
            mul_le_mul_of_nonneg_left hvt_arg_hi (div_nonneg Real.pi_pos.le hθ.1.le)
        _ = Real.pi / 2 := by field_simp [hθ.1.ne']
    have hsin_lo : v₀.im / (θ * t) ≤ Real.sin (p⁻¹ * (v₀ + (t : ℂ)).arg) := by
      have h1 := Real.mul_le_sin (mul_nonneg (inv_nonneg.mpr hp_pos.le) hvt_arg_pos.le) harg_le_pi2
      have h2 : (2 / Real.pi) * (p⁻¹ * (v₀ + (t : ℂ)).arg) ≥ v₀.im / (θ * t) := by
        have hp_inv : p⁻¹ = Real.pi / θ := by dsimp [p]; rw [inv_div]
        rw [hp_inv]
        have hmul := mul_le_mul_of_nonneg_left hvt_arg_lo
          (show (0 : ℝ) ≤ (2 / Real.pi) * (Real.pi / θ) by have := hθ.1; positivity)
        have hsimp1 : (2 / Real.pi) * (Real.pi / θ) * (v₀.im / (2 * t)) = v₀.im / (θ * t) := by
          field_simp [Real.pi_pos.ne', hθ.1.ne', ht_pos.ne']
        linarith
      linarith
    rw [hwtim_eq]
    have hθ_pos : 0 < θ := hθ.1
    exact mul_le_mul hwt_norm_lo hsin_lo (by positivity) (norm_nonneg _)
  exact ⟨hdiff_norm, hwt_im_lo⟩

private lemma cosh_hyperbolicDist_sector_ray_le {θ t : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (ht_ge2 : 2 ≤ t)
    {w₀ w_t : ℂ} (hw₀_im : 0 < w₀.im) (hwt_im : 0 < w_t.im)
    {v₀ : ℂ} (hv₀_im : 0 < v₀.im)
    (hdiff_norm : ‖w_t - w₀‖ ≤ 2 * (2 * t) ^ (θ / Real.pi)⁻¹)
    (hwt_im_lo : (t / 2) ^ (θ / Real.pi)⁻¹ * (v₀.im / (θ * t)) ≤ w_t.im) :
    let p : ℝ := θ / Real.pi
    let Minv : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
    let K : ℝ := 2 * (2 : ℝ) ^ (2 * p⁻¹) * (2 : ℝ) ^ p⁻¹ * θ / (w₀.im * v₀.im)
    Real.cosh (2 * TauCeti.hyperbolicDist (Minv w₀) (Minv w_t)) ≤ (1 + K) * t ^ (p⁻¹ + 1) := by
  intro p Minv K
  have ht_pos : 0 < t := by linarith
  have hp_pos : 0 < p := div_pos hθ.1 Real.pi_pos
  have hu₀_ball : Minv w₀ ∈ ball (0 : ℂ) 1 :=
    (halfPlane_sector_cayley_power_props hθ).2.2.2.2.1 hw₀_im
  have hut_ball : Minv w_t ∈ ball (0 : ℂ) 1 :=
    (halfPlane_sector_cayley_power_props hθ).2.2.2.2.1 hwt_im
  have h1_cayley : ∀ {w : ℂ}, 0 < w.im → ((1 : ℂ) + Minv w) / ((1 : ℂ) - Minv w) = -I * w :=
    fun {w} hw ↦ by
      have hadd : w + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
      dsimp [Minv]; field_simp [hadd]; ring_nf; simp
  rw [cosh_two_mul_hyperbolicDist_eq_cayley (τ := 1) norm_one hu₀_ball hut_ball,
    h1_cayley hw₀_im, h1_cayley hwt_im]
  have hnorm_sub : ‖-I * w_t - -I * w₀‖ = ‖w_t - w₀‖ := by
    rw [show -I * w_t - -I * w₀ = (-I) * (w_t - w₀) by ring, norm_mul, norm_neg,
      Complex.norm_I, one_mul]
  rw [hnorm_sub]
  simp only [neg_mul, neg_re, I_mul_re, neg_neg]
  have hnum_le : ‖w_t - w₀‖ ^ 2 ≤ 4 * (2 * t) ^ (2 * p⁻¹) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
    have h2 : (2 * (2 * t) ^ p⁻¹) ^ 2 = 4 * (2 * t) ^ (2 * p⁻¹) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 * t) ^ p⁻¹) 2, ← Real.rpow_mul (by positivity)]
      push_cast; ring_nf
    linarith
  have hden_ge : 2 * (w₀.im * ((t / 2) ^ p⁻¹ * (v₀.im / (θ * t)))) ≤ 2 * (w₀.im * w_t.im) := by
    nlinarith [hw₀_im]
  have hθ_pos : 0 < θ := hθ.1
  have hfrac_le : ‖w_t - w₀‖ ^ 2 / (2 * (w₀.im * w_t.im)) ≤ K * t ^ (p⁻¹ + 1) := by
    calc ‖w_t - w₀‖ ^ 2 / (2 * (w₀.im * w_t.im))
        ≤ (4 * (2 * t) ^ (2 * p⁻¹)) / (2 * (w₀.im * ((t / 2) ^ p⁻¹ * (v₀.im / (θ * t))))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = K * t ^ (p⁻¹ + 1) := by
          have h2t : (2 * t) ^ (2 * p⁻¹) = (2 : ℝ) ^ (2 * p⁻¹) * t ^ (2 * p⁻¹) :=
            Real.mul_rpow (by positivity) ht_pos.le
          have ht2 : (t / 2) ^ p⁻¹ = t ^ p⁻¹ / (2 : ℝ) ^ p⁻¹ :=
            Real.div_rpow ht_pos.le (by positivity) p⁻¹
          have hpow : t ^ (2 * p⁻¹) / t ^ p⁻¹ * t = t ^ (p⁻¹ + 1) := by
            rw [← Real.rpow_sub ht_pos, show 2 * p⁻¹ - p⁻¹ = p⁻¹ by ring,
              Real.rpow_add ht_pos, Real.rpow_one]
          rw [h2t, ht2]
          dsimp [K]
          have h2p_ne : (2 : ℝ) ^ p⁻¹ ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          have htp_ne : t ^ p⁻¹ ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
          have hrew : (4 * ((2 : ℝ) ^ (2 * p⁻¹) * t ^ (2 * p⁻¹))) /
              (2 * (w₀.im * (t ^ p⁻¹ / (2 : ℝ) ^ p⁻¹ * (v₀.im / (θ * t))))) =
              (2 * (2 : ℝ) ^ (2 * p⁻¹) * (2 : ℝ) ^ p⁻¹ * θ / (w₀.im * v₀.im)) *
                (t ^ (2 * p⁻¹) / t ^ p⁻¹ * t) := by
            field_simp [hw₀_im.ne', hv₀_im.ne', hθ.1.ne', ht_pos.ne', h2p_ne, htp_ne]
            ring
          rw [hrew, hpow]
  have h1_le_tp : 1 ≤ t ^ (p⁻¹ + 1) := Real.one_le_rpow (by linarith) (by positivity)
  linarith

/-- **Hyperbolic distance upper bound for a semigroup whose Koenigs domain contains a translated
open angular sector**: if `(q + ·) '' openAngleSector 0 θ ⊆ koenigsDomain φ` for some
`θ ∈ Ioo 0 π`, then `limsup_{t → ∞} hyperbolicDist 0 (φ t 0) / log t ≤ (π / θ + 1) / 2`. -/
private lemma limsup_hyperbolicDist_le_of_sector_subset {φ : ℝ → ℂ → ℂ}
    (hne : IsNonEllipticSemigroup φ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    {q : ℂ} (hsub : (q + ·) '' openAngleSector 0 θ ⊆ koenigsDomain φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      TauCeti.hyperbolicDist 0 (φ t 0) / Real.log t ≤ (Real.pi / θ + 1) / 2 + ε := by
  have hsemi := hne.isHolomorphicSemigroup
  set h := koenigsMap φ
  set Ω := koenigsDomain φ
  obtain ⟨hh_diff, hh_inj, hh_conj⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let hinv : ℂ → ℂ := Function.invFunOn h (ball (0 : ℂ) 1)
  have hinv_mem : ∀ {ζ : ℂ}, ζ ∈ Ω → hinv ζ ∈ ball (0 : ℂ) 1 := fun {ζ} ⟨z, hz, hhz⟩ ↦ by
    rw [← hhz, show hinv (h z) = z from hh_inj.leftInvOn_invFunOn hz]; exact hz
  have hinv_h : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → hinv (h z) = z := fun {z} hz ↦
    hh_inj.leftInvOn_invFunOn hz
  have hinv_diff : DifferentiableOn ℂ hinv Ω := hh_diff.invFunOn isOpen_ball hh_inj
  set p : ℝ := θ / Real.pi
  have hp_pos : 0 < p := div_pos hθ.1 Real.pi_pos
  set v₀ : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
  have hv₀_mem : v₀ ∈ openAngleSector 0 θ := by
    have h0 := sector_ray_add_mem hθ 0 le_rfl
    simpa [v₀] using h0
  have hv₀_im : 0 < v₀.im := by
    dsimp [v₀]; rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hqv₀_mem : q + v₀ ∈ Ω := hsub ⟨v₀, hv₀_mem, rfl⟩
  set z₀ : ℂ := hinv (q + v₀)
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := hinv_mem hqv₀_mem
  have hhz₀ : h z₀ = q + v₀ := by
    obtain ⟨w, hw, hw_eq⟩ := hqv₀_mem; dsimp [z₀]; rw [← hw_eq, hinv_h hw]
  let M : ℂ → ℂ := fun u ↦ I * ((1 + u) / (1 - u))
  let Minv : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  let P : ℂ → ℂ := fun w ↦ Complex.exp ((p : ℂ) * Complex.log w)
  let Pinv : ℂ → ℂ := fun v ↦ Complex.exp (((p⁻¹ : ℝ) : ℂ) * Complex.log v)
  obtain ⟨hM_im, hP_mem, hPinv_im, hP_Pinv, hMinv_mem, hM_Minv⟩ :=
    halfPlane_sector_cayley_power_props hθ
  let F : ℂ → ℂ := fun u ↦ hinv (q + P (M u))
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) := by
    have hM_diff : DifferentiableOn ℂ M (ball (0 : ℂ) 1) :=
      ((differentiableOn_id.const_add 1).div (differentiableOn_id.const_sub 1) fun u hu h0 ↦ by
        have hlt := mem_ball_zero_iff.mp hu
        rw [← sub_eq_zero.mp h0, norm_one] at hlt; exact lt_irrefl 1 hlt).const_mul I
    have hP_diff : DifferentiableOn ℂ P {w : ℂ | 0 < w.im} := fun w hw ↦ by
      have hw_pos : 0 < w.im := hw
      exact (((Complex.differentiableAt_log (Or.inr fun h0 ↦ by linarith)).const_mul
        (p : ℂ)).cexp).differentiableWithinAt
    exact hinv_diff.comp ((hP_diff.comp hM_diff fun u hu ↦ hM_im hu).const_add q)
      fun u hu ↦ hsub ⟨P (M u), hP_mem (hM_im hu), rfl⟩
  have hF_maps : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun u hu ↦
    hinv_mem (hsub ⟨P (M u), hP_mem (hM_im hu), rfl⟩)
  set w₀ : ℂ := Pinv v₀
  have hw₀_im : 0 < w₀.im := hPinv_im hv₀_mem
  set u₀ : ℂ := Minv w₀
  have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := hMinv_mem hw₀_im
  have hF_u₀ : F u₀ = z₀ := by
    have h1 := hM_Minv hw₀_im
    have h2 := hP_Pinv hv₀_mem
    dsimp [F, u₀, w₀, z₀, M, Minv, P, Pinv] at h1 h2 ⊢
    rw [h1, h2]
  set C₀ : ℝ := 2 * TauCeti.hyperbolicDist 0 z₀
  set K : ℝ := 2 * (2 : ℝ) ^ (2 * p⁻¹) * (2 : ℝ) ^ p⁻¹ * θ / (w₀.im * v₀.im)
  have hK_pos : 0 < K := by
    have h1 : 0 < (2 : ℝ) ^ (2 * p⁻¹) := Real.rpow_pos_of_pos two_pos _
    have h2 : 0 < (2 : ℝ) ^ p⁻¹ := Real.rpow_pos_of_pos two_pos _
    have hθ_pos : 0 < θ := hθ.1
    positivity
  have herr_lim : Tendsto (fun t : ℝ ↦ (C₀ + Real.log (2 * (1 + K)) / 2) / Real.log t)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hev_err := herr_lim.eventually (Iio_mem_nhds hε)
  set T₀ : ℝ := max (max 2 (2 * ‖v₀‖ + 2 * ‖w₀‖ + 2))
    (max (8 * v₀.im / θ + 2) (2 * ‖w₀‖ ^ p + 2))
  filter_upwards [eventually_ge_atTop T₀, hev_err] with t ht ht_err
  have ht_ge2 : 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have ht_v0 : 2 * ‖v₀‖ ≤ t := by
    have h1 : 2 * ‖v₀‖ + 2 * ‖w₀‖ + 2 ≤ t :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    linarith [norm_nonneg w₀]
  have ht_θ : 8 * v₀.im / θ ≤ t := by
    have h1 : 8 * v₀.im / θ + 2 ≤ t :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    linarith
  have ht_w0 : 2 * ‖w₀‖ ^ p ≤ t := by
    have h1 : 2 * ‖w₀‖ ^ p + 2 ≤ t :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    linarith
  have hvt_mem : v₀ + (t : ℂ) ∈ openAngleSector 0 θ := sector_ray_add_mem hθ t ht_pos.le
  set w_t : ℂ := Pinv (v₀ + (t : ℂ))
  have hwt_im : 0 < w_t.im := hPinv_im hvt_mem
  set u_t : ℂ := Minv w_t
  have hut_ball : u_t ∈ ball (0 : ℂ) 1 := hMinv_mem hwt_im
  have hF_ut : F u_t = φ t z₀ := by
    have h1 := hM_Minv hwt_im
    have h2 := hP_Pinv hvt_mem
    dsimp [F, u_t, w_t, M, Minv, P, Pinv] at h1 h2 ⊢
    rw [h1, h2, ← add_assoc, ← hhz₀, ← hh_conj t ht_pos.le z₀ hz₀_ball,
      hinv_h (hsemi.mapsTo ht_pos.le hz₀_ball)]
  have htri_main : TauCeti.hyperbolicDist 0 (φ t 0) ≤ C₀ + TauCeti.hyperbolicDist u₀ u_t := by
    have htri1 := TauCeti.hyperbolicDist_triangle h0_ball (hsemi.mapsTo ht_pos.le h0_ball) hz₀_ball
    have htri2 := TauCeti.hyperbolicDist_triangle hz₀_ball (hsemi.mapsTo ht_pos.le h0_ball)
      (hsemi.mapsTo ht_pos.le hz₀_ball)
    have hsp1 := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn ht_pos.le)
      (hsemi.mapsTo ht_pos.le) h0_ball hz₀_ball
    have hsp2 := TauCeti.hyperbolicDist_map_le hF_diff hF_maps hu₀_ball hut_ball
    rw [hF_u₀, hF_ut] at hsp2
    have hc1 := TauCeti.hyperbolicDist_comm (φ t 0) (φ t z₀)
    have hc2 := TauCeti.hyperbolicDist_comm z₀ (φ t 0)
    have hc3 := TauCeti.hyperbolicDist_comm (φ t 0) 0
    have hc4 := TauCeti.hyperbolicDist_comm z₀ 0
    dsimp [C₀]; linarith
  have ht_w0' : 2 * ‖Complex.exp (((Real.pi / θ : ℝ) : ℂ) *
      Complex.log (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)))‖ ^ (θ / Real.pi) ≤ t := by
    simpa [w₀, Pinv, p, v₀, inv_div] using ht_w0
  obtain ⟨hdiff_norm, hwt_im_lo⟩ := sector_ray_p_root_bounds hθ ht_ge2 ht_v0 ht_θ ht_w0'
  have hcosh_le := cosh_hyperbolicDist_sector_ray_le hθ ht_ge2 hw₀_im hwt_im hv₀_im
    hdiff_norm hwt_im_lo
  have hexp_le : Real.exp (2 * TauCeti.hyperbolicDist u₀ u_t) ≤
      2 * (1 + K) * t ^ (p⁻¹ + 1) := by
    have h1 : Real.exp (2 * TauCeti.hyperbolicDist u₀ u_t) / 2 ≤
        Real.cosh (2 * TauCeti.hyperbolicDist u₀ u_t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * TauCeti.hyperbolicDist u₀ u_t))]
    linarith
  have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht_pos _).ne',
    Real.log_rpow ht_pos] at hlog_le
  have hp_inv : p⁻¹ = Real.pi / θ := by dsimp [p]; rw [inv_div]
  rw [hp_inv] at hlog_le
  rw [div_le_iff₀ hlog_pos]
  have herr_lt := (div_lt_iff₀ hlog_pos).mp ht_err
  linarith

end SectorSpeed

/-! ### Section 2: Logarithmic Total Speed for Finite-Shift Semigroups -/

section LogarithmicSpeed

/-- Conjugation of a semigroup `φ` by complex conjugation
`z ↦ starRingEnd ℂ (φ t (starRingEnd ℂ z))` preserves non-ellipticity, finite shift, and hyperbolic
distance, while reflecting the Koenigs domain across the real axis. -/
private lemma conj_semigroup_properties {φ : ℝ → ℂ → ℂ} (hφ : IsFiniteShiftSemigroup φ) :
    let ψ : ℝ → ℂ → ℂ := fun t z ↦ starRingEnd ℂ (φ t (starRingEnd ℂ z))
    IsFiniteShiftSemigroup ψ ∧
      (∀ t : ℝ, TauCeti.hyperbolicDist 0 (ψ t 0) = TauCeti.hyperbolicDist 0 (φ t 0)) ∧
      (BddAbove (koenigsImRange (koenigsDomain φ)) →
        BddBelow (koenigsImRange (koenigsDomain ψ))) := by
  intro ψ
  have hne := hφ.1
  have hsemi := hne.isHolomorphicSemigroup
  have hdiff_conj : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (ball (0 : ℂ) 1) := by
    intro f hf z hz
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt
    refine (HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ z)))
      ?_).differentiableWithinAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    have hconj_zero : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          simpa using hcont.tendsto (0 : ℂ)
        exact h0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht ↦
          (map_ne_zero (starRingEnd ℂ)).mpr ht
    have hcomp := (hcont.tendsto _).comp (hd.comp hconj_zero)
    refine hcomp.congr fun t ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
      Complex.conj_conj]
  have hψ_semi : IsHolomorphicSemigroup ψ := by
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦
      ⟨hdiff_conj (hsemi.differentiableOn ht), fun z hz ↦ by
        have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
        simpa [ψ, mem_ball_zero_iff] using hsemi.mapsTo ht hz'⟩,
      fun z hz ↦ by
        have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
        simp [ψ, hsemi.zero_apply hz'],
      fun t ht s hs z hz ↦ by
        have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
        simp [ψ, hsemi.add_apply ht hs hz'],
      ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_cpt
    have hK'_cpt : IsCompact (starRingEnd ℂ '' K) := hK_cpt.image Complex.continuous_conj
    have hK'_sub : starRingEnd ℂ '' K ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩; simpa [mem_ball_zero_iff] using hK_sub hz
    have hlim := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hsemi.tendstoLocallyUniformlyOn _ hK'_sub hK'_cpt
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with t ht z hz
    have h1 := ht (starRingEnd ℂ z) ⟨z, hz, rfl⟩
    rw [dist_eq_norm] at h1 ⊢
    dsimp only [id_eq] at h1 ⊢
    have hnorm : ‖z - ψ t z‖ = ‖starRingEnd ℂ z - φ t (starRingEnd ℂ z)‖ := by
      dsimp [ψ]
      rw [← Complex.norm_conj (z - starRingEnd ℂ (φ t (starRingEnd ℂ z))), map_sub,
        Complex.conj_conj]
    rwa [hnorm]
  have hψ_ne : IsNonEllipticSemigroup ψ := by
    refine isNonEllipticSemigroup_iff.mpr ⟨hψ_semi, fun z hz ↦ ?_⟩
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    obtain ⟨t, ht, hne_t⟩ := (isNonEllipticSemigroup_iff.mp hne).2 (starRingEnd ℂ z) hz'
    refine ⟨t, ht, fun heq ↦ hne_t ?_⟩
    have h1 := congrArg (starRingEnd ℂ) heq
    simpa [ψ] using h1
  have hτ_ψ : denjoyWolffPt ψ = starRingEnd ℂ (denjoyWolffPt φ) := by
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h1 := hψ_ne.tendsto_denjoyWolffPt h0_ball
    have h2 : Tendsto (fun t : ℝ ↦ ψ t 0) atTop (𝓝 (starRingEnd ℂ (denjoyWolffPt φ))) := by
      have h3 := (Complex.continuous_conj.tendsto _).comp (hne.tendsto_denjoyWolffPt h0_ball)
      refine h3.congr fun t ↦ ?_
      dsimp only [Function.comp_apply, ψ]
      rw [map_zero]
    exact tendsto_nhds_unique h1 h2
  have hψ_fs : IsFiniteShiftSemigroup ψ := by
    obtain ⟨_, z₀, hz₀, R, hR, havoid⟩ := hφ
    refine ⟨hψ_ne, starRingEnd ℂ z₀, by simpa [mem_ball_zero_iff] using hz₀, R, hR,
      fun t ht hmem ↦ ?_⟩
    apply havoid t ht
    rw [mem_horodisk_iff] at hmem ⊢
    refine ⟨hsemi.mapsTo ht hz₀, ?_⟩
    have hnorm_sub : ‖denjoyWolffPt φ - φ t z₀‖ = ‖denjoyWolffPt ψ - ψ t (starRingEnd ℂ z₀)‖ := by
      rw [hτ_ψ]; dsimp [ψ]
      rw [Complex.conj_conj, ← map_sub, Complex.norm_conj]
    have hnorm_val : ‖φ t z₀‖ = ‖ψ t (starRingEnd ℂ z₀)‖ := by
      dsimp [ψ]; rw [Complex.conj_conj, Complex.norm_conj]
    rw [hnorm_sub, hnorm_val]
    exact hmem.2
  have hK_ψ : IsKoenigsMap ψ (fun z ↦ starRingEnd ℂ (koenigsMap φ (starRingEnd ℂ z))) := by
    obtain ⟨hh_diff, hh_inj, hh_conj⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
    refine isKoenigsMap_iff.mpr ⟨hdiff_conj hh_diff, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun t ht z hz ↦ ?_⟩
    · have hz₁' : starRingEnd ℂ z₁ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz₁
      have hz₂' : starRingEnd ℂ z₂ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz₂
      have h1 : koenigsMap φ (starRingEnd ℂ z₁) = koenigsMap φ (starRingEnd ℂ z₂) :=
        (starRingEnd ℂ).injective heq
      exact (starRingEnd ℂ).injective (hh_inj hz₁' hz₂' h1)
    · have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
      dsimp [ψ]
      rw [Complex.conj_conj, hh_conj t ht _ hz', map_add, Complex.conj_ofReal]
  refine ⟨hψ_fs, fun t ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · dsimp [ψ]
    rw [map_zero, TauCeti.hyperbolicDist_comm 0 (starRingEnd ℂ (φ t 0)),
      TauCeti.hyperbolicDist_comm 0 (φ t 0),
      TauCeti.hyperbolicDist_zero_right, TauCeti.hyperbolicDist_zero_right, Complex.norm_conj]
  · obtain ⟨a₀, ha₀⟩ := hK_ψ.exists_add_const_of_isNonEllipticSemigroup hψ_ne
      hψ_ne.isKoenigsMap_koenigsMap.1
    refine ⟨-c + a₀.im, ?_⟩
    rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hle : (koenigsMap φ (starRingEnd ℂ z)).im ≤ c :=
      hc ⟨koenigsMap φ (starRingEnd ℂ z), ⟨starRingEnd ℂ z, hz', rfl⟩, rfl⟩
    have h2 := congrArg Complex.im (ha₀ z hz)
    simp only [add_im, conj_im] at h2
    linarith

/-- Hyperbolic distance upper bound for a finite-shift semigroup:
`limsup d(0, φ t 0) / log t ≤ 1`. -/
private lemma limsup_hyperbolicDist_le_one_of_finiteShift {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, TauCeti.hyperbolicDist 0 (φ t 0) / Real.log t ≤ 1 + ε := by
  have hphs := hφ.isParabolicPHS
  set θ : ℝ := Real.pi / (1 + ε)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_lt : θ < Real.pi := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
  have hθ_val : (Real.pi / θ + 1) / 2 = 1 + ε / 2 := by
    dsimp [θ]; field_simp [Real.pi_pos.ne', (show 1 + ε ≠ 0 by linarith)]; ring
  rcases hphs.2 with hbb | hba
  · obtain ⟨q, hq⟩ := hφ.exists_translate_openAngleSector_subset_of_bddBelow hbb ⟨hθ_pos, hθ_lt⟩
    have hev := limsup_hyperbolicDist_le_of_sector_subset hφ.1 ⟨hθ_pos, hθ_lt⟩ hq (half_pos hε)
    filter_upwards [hev] with t ht
    linarith [hθ_val]
  · obtain ⟨hψ_fs, hdist_eq, hψ_bb⟩ := conj_semigroup_properties hφ
    obtain ⟨q, hq⟩ :=
      hψ_fs.exists_translate_openAngleSector_subset_of_bddBelow (hψ_bb hba) ⟨hθ_pos, hθ_lt⟩
    have hev := limsup_hyperbolicDist_le_of_sector_subset hψ_fs.1 ⟨hθ_pos, hθ_lt⟩ hq (half_pos hε)
    filter_upwards [hev] with t ht
    rw [hdist_eq t] at ht
    linarith [hθ_val]

private lemma finiteShift_hyperbolicDist_div_log_lower {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, 1 - ε ≤ TauCeti.hyperbolicDist 0 (φ t 0) / Real.log t := by
  have hne := hφ.1
  have hsemi := hne.isHolomorphicSemigroup
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hphs := hφ.isParabolicPHS
  set h := koenigsMap φ
  obtain ⟨hh_diff, _, hh_conj⟩ := isKoenigsMap_iff.mp hne.isKoenigsMap_koenigsMap.1
  have hex_g : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, 0 < (g w).im) ∧
      (∀ t : ℝ, 0 ≤ t → ‖g (φ t 0) - g 0‖ = t ∧ (g (φ t 0)).im = (g 0).im) := by
    rcases hphs.2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨fun w ↦ h w - ((c - 1 : ℝ) : ℂ) * I,
        hh_diff.sub (differentiableOn_const _), fun w hw ↦ ?_, fun t ht ↦ ?_⟩
      · have hc_le : c ≤ (h w).im := hc ⟨h w, ⟨w, hw, rfl⟩, rfl⟩
        simp; linarith
      · dsimp only
        change ‖koenigsMap φ (φ t 0) - ↑(c - 1) * I - (koenigsMap φ 0 - ↑(c - 1) * I)‖ = t ∧
          (koenigsMap φ (φ t 0) - ↑(c - 1) * I).im = (koenigsMap φ 0 - ↑(c - 1) * I).im
        rw [hh_conj t ht 0 h0_ball]
        have hsub : koenigsMap φ 0 + (t : ℂ) - ((c - 1 : ℝ) : ℂ) * I -
            (koenigsMap φ 0 - ((c - 1 : ℝ) : ℂ) * I) = (t : ℂ) := by ring
        rw [hsub, Complex.norm_real, Real.norm_of_nonneg ht]
        exact ⟨rfl, by simp⟩
    · refine ⟨fun w ↦ -h w + ((c + 1 : ℝ) : ℂ) * I,
        hh_diff.neg.add (differentiableOn_const _), fun w hw ↦ ?_, fun t ht ↦ ?_⟩
      · have hc_le : (h w).im ≤ c := hc ⟨h w, ⟨w, hw, rfl⟩, rfl⟩
        simp; linarith
      · dsimp only
        change ‖-koenigsMap φ (φ t 0) + ↑(c + 1) * I - (-koenigsMap φ 0 + ↑(c + 1) * I)‖ = t ∧
          (-koenigsMap φ (φ t 0) + ↑(c + 1) * I).im = (-koenigsMap φ 0 + ↑(c + 1) * I).im
        rw [hh_conj t ht 0 h0_ball]
        have hsub : -(koenigsMap φ 0 + (t : ℂ)) + ((c + 1 : ℝ) : ℂ) * I -
            (-koenigsMap φ 0 + ((c + 1 : ℝ) : ℂ) * I) = -(t : ℂ) := by ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
        exact ⟨rfl, by simp⟩
  obtain ⟨g, hg_diff, hg_im, hg_t⟩ := hex_g
  set y₀ : ℝ := (g 0).im
  have hy₀_pos : 0 < y₀ := hg_im 0 h0_ball
  let Cinv : ℂ → ℂ := fun u ↦ (u - I) / (u + I)
  have hCinv_mem : ∀ {u : ℂ}, 0 < u.im → Cinv u ∈ ball (0 : ℂ) 1 := fun {u} hu ↦ by
    rw [mem_ball_zero_iff]
    have hadd : u + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    have hlt : Complex.normSq (u - I) < Complex.normSq (u + I) := by
      simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]; nlinarith
    have hnorm : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      exact hlt
    dsimp [Cinv]; rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hadd)).mpr hnorm
  have hCinv_diff : DifferentiableOn ℂ Cinv {u : ℂ | 0 < u.im} :=
    (differentiableOn_id.sub (differentiableOn_const I)).div
      (differentiableOn_id.add (differentiableOn_const I)) fun u hu h0 ↦ by
      have hu_pos : 0 < u.im := hu
      have := congrArg Complex.im h0; simp at this; linarith
  have hCg_diff : DifferentiableOn ℂ (Cinv ∘ g) (ball (0 : ℂ) 1) :=
    hCinv_diff.comp hg_diff (fun w hw ↦ hg_im w hw)
  have hCg_maps : MapsTo (Cinv ∘ g) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun w hw ↦ hCinv_mem (hg_im w hw)
  have hlim_err : Tendsto (fun t : ℝ ↦ (Real.log (2 * y₀ ^ 2) / 2) / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hev_err := hlim_err.eventually (Iio_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_err] with t ht ht_err
  have ht_nn : 0 ≤ t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hsp := TauCeti.hyperbolicDist_map_le hCg_diff hCg_maps h0_ball (hsemi.mapsTo ht_nn h0_ball)
  have h1 : ∀ {w : ℂ}, 0 < w.im → ((1 : ℂ) + Cinv w) / ((1 : ℂ) - Cinv w) = -I * w :=
    fun {w} hw ↦ by
      have hadd : w + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
      dsimp [Cinv]; field_simp [hadd]; ring_nf; simp
  have hcosh_eq : Real.cosh (2 * TauCeti.hyperbolicDist (Cinv (g 0)) (Cinv (g (φ t 0)))) =
      1 + t ^ 2 / (2 * y₀ ^ 2) := by
    rw [cosh_two_mul_hyperbolicDist_eq_cayley (τ := 1) norm_one
      (hCinv_mem (hg_im 0 h0_ball))
      (hCinv_mem (hg_im (φ t 0) (hsemi.mapsTo ht_nn h0_ball))),
      h1 (hg_im 0 h0_ball), h1 (hg_im (φ t 0) (hsemi.mapsTo ht_nn h0_ball))]
    have hnorm : ‖-I * g (φ t 0) - -I * g 0‖ = t := by
      rw [show -I * g (φ t 0) - -I * g 0 = (-I) * (g (φ t 0) - g 0) by ring, norm_mul, norm_neg,
        Complex.norm_I, one_mul, (hg_t t ht_nn).1]
    rw [hnorm]
    simp [(hg_t t ht_nn).2, y₀, sq]
  have hcosh_ge : t ^ 2 / (2 * y₀ ^ 2) ≤ Real.exp (2 * TauCeti.hyperbolicDist 0 (φ t 0)) := by
    have hmono : Real.cosh (2 * TauCeti.hyperbolicDist (Cinv (g 0)) (Cinv (g (φ t 0)))) ≤
        Real.cosh (2 * TauCeti.hyperbolicDist 0 (φ t 0)) := by
      have h1' : 0 ≤ 2 * TauCeti.hyperbolicDist (Cinv (g 0)) (Cinv (g (φ t 0))) :=
        mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg _ _)
      rw [Real.cosh_eq, Real.cosh_eq]
      set a₁ := 2 * TauCeti.hyperbolicDist (Cinv (g 0)) (Cinv (g (φ t 0)))
      set a₂ := 2 * TauCeti.hyperbolicDist 0 (φ t 0)
      have ha₁₂ : a₁ ≤ a₂ := by
        dsimp [a₁, a₂]
        change 2 * TauCeti.hyperbolicDist ((Cinv ∘ g) 0) ((Cinv ∘ g) (φ t 0)) ≤
          2 * TauCeti.hyperbolicDist 0 (φ t 0)
        linarith
      have hEA : Real.exp a₁ ≤ Real.exp a₂ := Real.exp_le_exp.mpr ha₁₂
      have hdiff : (Real.exp a₂ + Real.exp (-a₂)) - (Real.exp a₁ + Real.exp (-a₁)) =
          (Real.exp a₂ - Real.exp a₁) * (1 - Real.exp (-a₁) * Real.exp (-a₂)) := by
        rw [Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos a₁).ne', (Real.exp_pos a₂).ne']
        ring
      have hprod_le1 : Real.exp (-a₁) * Real.exp (-a₂) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
      have hnn : 0 ≤ (Real.exp a₂ - Real.exp a₁) * (1 - Real.exp (-a₁) * Real.exp (-a₂)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hcosh_le_exp : Real.cosh (2 * TauCeti.hyperbolicDist 0 (φ t 0)) ≤
        Real.exp (2 * TauCeti.hyperbolicDist 0 (φ t 0)) := by
      rw [Real.cosh_eq]
      have h1' : Real.exp (-(2 * TauCeti.hyperbolicDist 0 (φ t 0))) ≤
          Real.exp (2 * TauCeti.hyperbolicDist 0 (φ t 0)) :=
        Real.exp_le_exp.mpr (by linarith [TauCeti.hyperbolicDist_nonneg 0 (φ t 0)])
      linarith
    linarith
  have hlog_le := Real.log_le_log (by positivity) hcosh_ge
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog_le
  push_cast at hlog_le
  rw [le_div_iff₀ hlog_pos]
  have herr_lt := (div_lt_iff₀ hlog_pos).mp ht_err
  linarith

/-- **Logarithmic Total Speed Theorem for finite-shift semigroups**: for every finite-shift
semigroup `φ` on `Metric.ball (0 : ℂ) 1` and every `z ∈ Metric.ball (0 : ℂ) 1`,
`Tendsto (fun t ↦ TauCeti.hyperbolicDist z (φ t z) / Real.log t) atTop (𝓝 1)`. -/
theorem IsFiniteShiftSemigroup.tendsto_hyperbolicDist_div_log {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun t : ℝ ↦ TauCeti.hyperbolicDist z (φ t z) / Real.log t) atTop (𝓝 1) := by
  have hne := hφ.1
  have hsemi := hne.isHolomorphicSemigroup
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices h0_lim : Tendsto (fun t : ℝ ↦ TauCeti.hyperbolicDist 0 (φ t 0) / Real.log t)
      atTop (𝓝 1) by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have h1 := Metric.tendsto_nhds.mp h0_lim (ε / 2) (half_pos hε)
    have h2 : Tendsto (fun t : ℝ ↦ (2 * TauCeti.hyperbolicDist z 0) / Real.log t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2' := Metric.tendsto_nhds.mp h2 (ε / 2) (half_pos hε)
    filter_upwards [eventually_gt_atTop (1 : ℝ), h1, h2'] with t ht hd0 hd2
    have ht_nn : 0 ≤ t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht
    have htri1 := TauCeti.hyperbolicDist_triangle hz (hsemi.mapsTo ht_nn hz) h0_ball
    have htri2 := TauCeti.hyperbolicDist_triangle h0_ball (hsemi.mapsTo ht_nn hz)
      (hsemi.mapsTo ht_nn h0_ball)
    have htri3 := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo ht_nn h0_ball) h0_ball
      (hsemi.mapsTo ht_nn hz)
    have htri4 := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo ht_nn hz) h0_ball hz
    have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn ht_nn)
      (hsemi.mapsTo ht_nn) hz h0_ball
    have habs : |TauCeti.hyperbolicDist z (φ t z) - TauCeti.hyperbolicDist 0 (φ t 0)| ≤
        2 * TauCeti.hyperbolicDist z 0 := by
      rw [abs_le]
      have hs1 := TauCeti.hyperbolicDist_comm 0 (φ t z)
      have hs2 := TauCeti.hyperbolicDist_comm (φ t z) (φ t 0)
      have hs3 := TauCeti.hyperbolicDist_comm 0 z
      have hs4 := TauCeti.hyperbolicDist_comm (φ t 0) 0
      have hs5 := TauCeti.hyperbolicDist_comm (φ t z) z
      constructor <;> linarith
    have hdiv_le : |TauCeti.hyperbolicDist z (φ t z) / Real.log t -
        TauCeti.hyperbolicDist 0 (φ t 0) / Real.log t| ≤
        (2 * TauCeti.hyperbolicDist z 0) / Real.log t := by
      rw [← sub_div, abs_div, abs_of_pos hlog_pos]
      exact div_le_div_of_nonneg_right habs hlog_pos.le
    rw [Real.dist_eq] at hd0 hd2 ⊢
    have hnn : 0 ≤ 2 * TauCeti.hyperbolicDist z 0 / Real.log t :=
      div_nonneg (mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg z 0)) hlog_pos.le
    rw [sub_zero, abs_of_nonneg hnn] at hd2
    linarith [abs_sub_le (TauCeti.hyperbolicDist z (φ t z) / Real.log t)
      (TauCeti.hyperbolicDist 0 (φ t 0) / Real.log t) 1]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [finiteShift_hyperbolicDist_div_log_lower hφ (half_pos hε),
    limsup_hyperbolicDist_le_one_of_finiteShift hφ (half_pos hε)] with t hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end LogarithmicSpeed

/-! ### Section 3: Concrete Finite-Shift and Infinite-Shift Witnesses -/

section Witnesses

/-- Positive and negative witnesses: there exists a finite-shift semigroup (parabolic translation
automorphism group on the upper half-plane, conjugated to the unit disk) and an infinite-shift
semigroup (any hyperbolic semigroup). -/
theorem exists_finiteShift_and_infiniteShift_semigroups :
    (∃ φ : ℝ → ℂ → ℂ, IsFiniteShiftSemigroup φ) ∧
      (∃ φ : ℝ → ℂ → ℂ, IsInfiniteShiftSemigroup φ) := by
  constructor
  · let C : ℂ → ℂ := fun z ↦ I * ((1 + z) / (1 - z))
    let Cinv : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
    let φ : ℝ → ℂ → ℂ := fun t z ↦ Cinv (C z + (t : ℂ))
    have hC_im : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → 0 < (C z).im := fun {z} hz ↦ by
      have h1 := re_cayley_eq_div_norm_sq (τ := 1) norm_one hz
      have hlt := mem_ball_zero_iff.mp hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
        rw [← h0, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hpos : 0 < ((1 + z) / (1 - z)).re := by rw [h1]; positivity
      simpa [C] using hpos
    have hCinv_mem : ∀ {w : ℂ}, 0 < w.im → Cinv w ∈ ball (0 : ℂ) 1 := fun {w} hw ↦ by
      rw [mem_ball_zero_iff]
      have hadd : w + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
      have hlt : Complex.normSq (w - I) < Complex.normSq (w + I) := by
        simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]; nlinarith
      have hnorm : ‖w - I‖ < ‖w + I‖ := by
        rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        exact hlt
      dsimp [Cinv]; rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hadd)).mpr hnorm
    have hC_Cinv : ∀ {w : ℂ}, 0 < w.im → C (Cinv w) = w := fun {w} hw ↦ by
      have hadd : w + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
      dsimp [C, Cinv]; field_simp [hadd]; ring_nf
    have hCinv_C : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → Cinv (C z) = z := fun {z} hz ↦ by
      have hlt := mem_ball_zero_iff.mp hz
      have hden : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
        rw [← h0, norm_one] at hlt; exact lt_irrefl 1 hlt
      dsimp [C, Cinv]; field_simp [hden]; ring
    have hφ_semi : IsHolomorphicSemigroup φ := by
      have hC_diff : DifferentiableOn ℂ C (ball (0 : ℂ) 1) :=
        ((differentiableOn_id.const_add 1).div (differentiableOn_id.const_sub 1) fun z hz h0 ↦ by
          have hlt := mem_ball_zero_iff.mp hz
          rw [← sub_eq_zero.mp h0, norm_one] at hlt; exact lt_irrefl 1 hlt).const_mul I
      have hCinv_diff : DifferentiableOn ℂ Cinv {w : ℂ | 0 < w.im} :=
        (differentiableOn_id.sub (differentiableOn_const I)).div
          (differentiableOn_id.add (differentiableOn_const I)) fun w hw h0 ↦ by
          have hw_pos : 0 < w.im := hw
          have := congrArg Complex.im h0; simp at this; linarith
      refine isHolomorphicSemigroup_iff.mpr ⟨fun t _ ↦
        ⟨hCinv_diff.comp (hC_diff.add (differentiableOn_const (t : ℂ))) fun z hz ↦ by
          simpa using hC_im hz,
        fun z hz ↦ hCinv_mem (by simpa using hC_im hz)⟩,
        fun z hz ↦ by dsimp [φ]; rw [add_zero, hCinv_C hz],
        fun t _ s _ z hz ↦ by
          dsimp [φ]; rw [hC_Cinv (by simpa using hC_im hz)]; push_cast; ring_nf, ?_⟩
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hK_sub hK_cpt
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ φ p.1 p.2) (Icc 0 1 ×ˢ K) := by
        have h1 : ContinuousOn (fun p : ℝ × ℂ ↦ C p.2 + (p.1 : ℂ)) (Icc 0 1 ×ˢ K) :=
          (hC_diff.continuousOn.comp continuous_snd.continuousOn
            (fun (p : ℝ × ℂ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ K) ↦ hK_sub hp.2)).add
            (Complex.continuous_ofReal.comp continuous_fst).continuousOn
        exact hCinv_diff.continuousOn.comp h1 fun p hp ↦ by simpa using hC_im (hK_sub hp.2)
      have huc := (isCompact_Icc.prod hK_cpt).uniformContinuousOn_of_continuous hcont
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
      filter_upwards [Ico_mem_nhdsGE (lt_min one_pos hδ)] with t ht z hz
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
      have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hdist : dist ((0 : ℝ), z) (t, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1])]
        exact lt_of_lt_of_le (by linarith [ht.2]) (min_le_right _ _)
      have h1 := hδ_spec (0, z) ⟨h0_Icc, hz⟩ (t, z) ⟨ht_Icc, hz⟩ hdist
      simpa [φ, hCinv_C (hK_sub hz)] using h1
    have hφ_ne : IsNonEllipticSemigroup φ := by
      refine isNonEllipticSemigroup_iff.mpr ⟨hφ_semi, fun z hz ↦ ⟨1, one_pos, fun heq ↦ ?_⟩⟩
      have h1 := congrArg C heq
      dsimp [φ] at h1
      rw [hC_Cinv (by simpa using hC_im hz)] at h1
      simp at h1
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hφ_0 : ∀ t : ℝ, φ t 0 = (t : ℂ) / ((t : ℂ) + 2 * I) := fun t ↦ by
      dsimp [φ, C, Cinv]; simp; ring_nf
    have hτ_eq : denjoyWolffPt φ = 1 := by
      have h1 := hφ_ne.tendsto_denjoyWolffPt h0_ball
      have h2 : Tendsto (fun t : ℝ ↦ φ t 0) atTop (𝓝 (1 : ℂ)) := by
        have hdiv : Tendsto (fun t : ℝ ↦ (1 : ℂ) / (1 + (2 * I) / (t : ℂ))) atTop
            (𝓝 ((1 : ℂ) / (1 + 0))) := by
          refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by simp)
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
          exact tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)
        rw [add_zero, div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hφ_0 t]
        have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
        have hden : (t : ℂ) + 2 * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; simp at this
        field_simp [ht_ne, hden]
      exact tendsto_nhds_unique h1 h2
    refine ⟨φ, hφ_ne, 0, h0_ball, 1 / 2, by norm_num, fun t ht ↦ ?_⟩
    rw [hτ_eq, notMem_horodisk_iff_re_cayley_le norm_one (hφ_semi.mapsTo ht h0_ball) (by norm_num)]
    have hcalc : ((1 : ℂ) + φ t 0) / ((1 : ℂ) - φ t 0) = 1 - (t : ℂ) * I := by
      have hC_eq : C (φ t 0) = I + (t : ℂ) := by
        dsimp [φ]; rw [hC_Cinv (by simpa using hC_im h0_ball)]; simp [C]
      have h1 : ((1 : ℂ) + φ t 0) / ((1 : ℂ) - φ t 0) = -I * C (φ t 0) := by
        dsimp [C]; rw [← mul_assoc]; simp
      rw [h1, hC_eq]; ring_nf; simp [I_sq]; ring
    rw [hcalc]
    simp
  · obtain ⟨⟨φ, hhyp, _, _⟩, _⟩ := exists_hyperbolic_and_parabolic_semigroups
    have hne_φ : IsNonEllipticSemigroup φ := hhyp.1
    refine ⟨φ, ?_⟩
    rcases hne_φ.finiteShift_or_infiniteShift.1 with hfs | hinf
    · exact (hhyp.2.ne' hfs.isParabolicSemigroup.2).elim
    · exact hinf

end Witnesses

end Complex
