/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.MellinContour

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Kober–Atkinson Laplace Second-Moment Asymptotic

This module proves the Kober–Atkinson asymptotic formula for the Laplace transform
`RiemannZeta.zetaLaplaceSq` of $\lvert \zeta(1/2 + it) \rvert^2$ as $\delta \to 0^+$ under standard
Lean axioms, following Titchmarsh (*The Theory of the Riemann Zeta-Function*, §7.15):

1. Functional-equation decomposition of $\lvert \zeta(1/2 + it) \rvert^2 e^{-\delta t}$ on
   $s = 1/2 + it$ into oscillatory and exponentially damped Mellin kernels.
2. Lipschitz $O(\delta)$ regularity at $\delta = 0$ for the exponentially damped side integrals on
   $(0, \infty)$.
3. Periodicity bridge on $\mathrm{Re}(s) = 2$ identifying
   $z_\delta = 2\pi(\sin\delta + i\cos\delta)$
   with $w_\delta = z_\delta - 2\pi i = 4\pi\sin(\delta/2)e^{-i\delta/2}$ via
   `RiemannZeta.integral_two_line_zeta_sq_eq_tsum`.
4. Leftward shift of the $w_\delta$ contour to $\mathrm{Re}(s) = -5/4$ across $s = 1, 0, -1$,
   extracting $(\gamma - \log(2\pi\delta)) / \delta + c_0 + O(\delta\log(1/\delta))$.

## Main declarations

- `RiemannZeta.exists_zetaLaplaceSq_sub_main_isBigO`: Kober–Atkinson Laplace second-moment
  asymptotic on the critical line.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology

namespace RiemannZeta

/-! ### 1. Logarithmic Parameters and $2\pi i$-Periodicity Bridge on $\mathrm{Re}(s) = 2$ -/

private noncomputable def laplaceLogZ (δ : ℝ) : ℂ :=
  (Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I

private noncomputable def laplaceZ (δ : ℝ) : ℂ :=
  Complex.exp (laplaceLogZ δ)

private noncomputable def laplaceLogW (δ : ℝ) : ℂ :=
  (Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ) - ((δ / 2 : ℝ) : ℂ) * Complex.I

private noncomputable def laplaceW (δ : ℝ) : ℂ :=
  Complex.exp (laplaceLogW δ)

private lemma laplaceZ_eq_trig (δ : ℝ) :
    laplaceZ δ = (2 * Real.pi : ℂ) * ((Real.sin δ : ℂ) + (Real.cos δ : ℂ) * Complex.I) := by
  dsimp only [laplaceZ, laplaceLogZ]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity),
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  push_cast; ring

private lemma laplaceW_eq_trig {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    laplaceW δ =
      (2 * Real.pi : ℂ) * ((Real.sin δ : ℂ) - ((1 - Real.cos δ : ℝ) : ℂ) * Complex.I) := by
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.two_le_pi])
  dsimp only [laplaceW, laplaceLogW]
  rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity),
    show -(((δ / 2 : ℝ) : ℂ) * Complex.I) = (((-(δ / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hsin2 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (δ / 2)
  have hcos2 : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (δ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  rw [hsin2, hcos2]
  push_cast; ring

private lemma re_laplaceZ_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (laplaceZ δ).re := by
  rw [laplaceZ_eq_trig]
  have hsin : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.two_le_pi])
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hre : ((2 * Real.pi : ℂ) * ((Real.sin δ : ℂ) + (Real.cos δ : ℂ) * Complex.I)).re =
      2 * Real.pi * Real.sin δ := by
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero]; ring
  rw [hre]; positivity

private lemma re_laplaceW_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (laplaceW δ).re := by
  rw [laplaceW_eq_trig hδ0 hδ1]
  have hsin : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.two_le_pi])
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hre : ((2 * Real.pi : ℂ) *
      ((Real.sin δ : ℂ) - ((1 - Real.cos δ : ℝ) : ℂ) * Complex.I)).re =
      2 * Real.pi * Real.sin δ := by
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero]; ring
  rw [hre]; positivity

private lemma integral_two_line_laplaceLogZ_eq_laplaceLogW {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogZ δ) ((2 : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ) ((2 : ℂ) + (y : ℂ) * Complex.I) := by
  have hZ_im : |(laplaceLogZ δ).im| < Real.pi / 2 := by
    have him : (laplaceLogZ δ).im = Real.pi / 2 - δ := by simp [laplaceLogZ]
    rw [him, abs_of_pos (by linarith [Real.two_le_pi])]; linarith
  have hW_im : |(laplaceLogW δ).im| < Real.pi / 2 := by
    have him : (laplaceLogW δ).im = -(δ / 2) := by simp [laplaceLogW]
    rw [him, abs_neg, abs_of_pos (half_pos hδ0)]; linarith [Real.two_le_pi]
  rw [integral_two_line_zeta_sq_eq_tsum hZ_im (re_laplaceZ_pos hδ0 hδ1),
    integral_two_line_zeta_sq_eq_tsum hW_im (re_laplaceW_pos hδ0 hδ1)]
  congr 1
  refine tsum_congr fun p ↦ ?_
  change Complex.exp (-((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) * laplaceZ δ) =
    Complex.exp (-((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ)) * laplaceW δ)
  have hdiff : laplaceZ δ = laplaceW δ + 2 * (Real.pi : ℂ) * Complex.I := by
    rw [laplaceZ_eq_trig, laplaceW_eq_trig hδ0 hδ1]; push_cast; ring
  set k : ℕ := (p.1 + 1) * (p.2 + 1)
  rw [hdiff, mul_add, Complex.exp_add]
  have hper : Complex.exp (-(k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    have : -(k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, mul_one]

/-! ### 2. Functional-Equation Kernel Split and Damped Side Integrals -/

private noncomputable def laplaceKernelPos (δ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(δ : ℂ) * Complex.I / 2) * mellinZetaSqIntegrand (laplaceLogZ δ) s

private noncomputable def laplaceKernelNeg (δ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(δ : ℂ) * Complex.I / 2) *
    mellinZetaSqIntegrand
      ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 + δ : ℝ) : ℂ) * Complex.I) s

private lemma norm_zeta_sq_mul_exp_eq_kernels (δ t : ℝ) :
    ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-δ * t) : ℝ) : ℂ) =
      laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_conj : 1 - s = starRingEnd ℂ s := by
    dsimp only [s]; apply Complex.ext
    · simp; norm_num
    · simp
  have hnorm_sq : ((‖riemannZeta s‖ ^ 2 : ℝ) : ℂ) = riemannZeta s * riemannZeta (1 - s) := by
    rw [hs_conj, riemannZeta_conj, Complex.mul_conj', Complex.ofReal_pow]
  have hnot_neg : ∀ n : ℕ, s ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hfe := riemannZeta_one_sub hnot_neg hs_ne1
  have h2pi_cpow : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) =
      Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  have hexp_δt : ((Real.exp (-δ * t) : ℝ) : ℂ) =
      Complex.exp (-(δ : ℂ) * Complex.I / 2 + (δ : ℂ) * Complex.I * s) := by
    rw [Complex.ofReal_exp]
    congr 1; dsimp only [s]; apply Complex.ext
    · simp
    · simp; ring
  rw [Complex.ofReal_mul, hnorm_sq, hfe, h2pi_cpow, Complex.cos, hexp_δt]
  dsimp only [laplaceKernelPos, laplaceKernelNeg, laplaceLogZ]
  rw [mellinZetaSqIntegrand_def, mellinZetaSqIntegrand_def]
  have hexp_pos : Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I) *
      Complex.exp (-(δ : ℂ) * Complex.I / 2 + (δ : ℂ) * Complex.I * s) =
      Complex.exp (-(δ : ℂ) * Complex.I / 2) *
        Complex.exp (-s * ((Real.log (2 * Real.pi) : ℂ) +
          ((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp_neg : Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
      Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I) *
      Complex.exp (-(δ : ℂ) * Complex.I / 2 + (δ : ℂ) * Complex.I * s) =
      Complex.exp (-(δ : ℂ) * Complex.I / 2) *
        Complex.exp (-s * ((Real.log (2 * Real.pi) : ℂ) -
          ((Real.pi / 2 + δ : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination
    (Complex.Gamma s * riemannZeta s ^ 2) * hexp_pos +
    (Complex.Gamma s * riemannZeta s ^ 2) * hexp_neg

private lemma norm_laplaceKernel_zero_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ u : ℝ, 0 < u →
        ‖laplaceKernelPos 0 ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ ≤
          C₀ * (1 + u ^ 2) * Real.exp (-Real.pi * u)) ∧
      (∀ t : ℝ, 0 < t →
        ‖laplaceKernelNeg 0 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₀ * (1 + t ^ 2) * Real.exp (-Real.pi * t)) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 1 / 2) (by norm_num)
  have h_zeta_bd : ∀ t : ℝ, 0 ≤ t →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 72 * (1 + t ^ 2) := by
    intro t ht
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_riemannZeta_half_add_mul_I_le t) 2
    rw [abs_of_nonneg ht] at h1
    nlinarith [sq_nonneg (t - 1)]
  have h2pi : Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      linarith)
  refine ⟨72 * c₂, by positivity, fun u hu ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [laplaceKernelPos, laplaceLogZ]
    rw [mellinZetaSqIntegrand_def]
    have hG := (hst ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) (by simp; norm_num) (by simp)).2
    have hre : ((1 / 2 : ℂ) - (u : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him : |((1 / 2 : ℂ) - (u : ℂ) * Complex.I).im| = u := by simp [abs_of_pos hu]
    rw [hre, him, sub_self, Real.rpow_zero, mul_one] at hG
    have hζ : ‖riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2‖ ≤ 72 * (1 + u ^ 2) := by
      have hc : (1 / 2 : ℂ) - (u : ℂ) * Complex.I =
          starRingEnd ℂ ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [norm_pow, hc, riemannZeta_conj, Complex.norm_conj]
      exact h_zeta_bd u hu.le
    rw [norm_mul, norm_mul, show -((0 : ℝ) : ℂ) * Complex.I / 2 = 0 by simp,
      Complex.exp_zero, norm_one, one_mul, Complex.norm_exp]
    have hexp_re : (-((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
        ((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 - 0 : ℝ) : ℂ) * Complex.I)).re =
        -(1 / 2) * Real.log (2 * Real.pi) + (-Real.pi * u / 2) := by
      simp [Complex.mul_re]; ring
    rw [hexp_re, Real.exp_add]
    calc ‖Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
            riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2‖ *
          (Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) * Real.exp (-Real.pi * u / 2))
        ≤ (c₂ * Real.exp (-Real.pi * u / 2) * (72 * (1 + u ^ 2))) *
            (1 * Real.exp (-Real.pi * u / 2)) := by
          rw [norm_mul]; gcongr
      _ = (72 * c₂) * (1 + u ^ 2) *
            (Real.exp (-Real.pi * u / 2) * Real.exp (-Real.pi * u / 2)) := by ring
      _ = (72 * c₂) * (1 + u ^ 2) * Real.exp (-Real.pi * u) := by
          rw [← Real.exp_add]; congr 2; ring
  · dsimp only [laplaceKernelNeg]
    rw [mellinZetaSqIntegrand_def]
    have hG := (hst ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)).2
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him : |((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im| = t := by simp [abs_of_pos ht]
    rw [hre, him, sub_self, Real.rpow_zero, mul_one] at hG
    have hζ := h_zeta_bd t ht.le
    rw [norm_mul, norm_mul, norm_mul, norm_pow, show -((0 : ℝ) : ℂ) * Complex.I / 2 = 0 by simp,
      Complex.exp_zero, norm_one, one_mul, Complex.norm_exp]
    have hexp_re : (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 + 0 : ℝ) : ℂ) * Complex.I)).re =
        -(1 / 2) * Real.log (2 * Real.pi) + (-Real.pi * t / 2) := by
      simp [Complex.mul_re]; ring
    rw [hexp_re, Real.exp_add]
    calc ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          (Real.exp (-(1 / 2) * Real.log (2 * Real.pi)) * Real.exp (-Real.pi * t / 2))
        ≤ c₂ * Real.exp (-Real.pi * t / 2) * (72 * (1 + t ^ 2)) *
            (1 * Real.exp (-Real.pi * t / 2)) := by gcongr
      _ = (72 * c₂) * (1 + t ^ 2) *
            (Real.exp (-Real.pi * t / 2) * Real.exp (-Real.pi * t / 2)) := by ring
      _ = (72 * c₂) * (1 + t ^ 2) * Real.exp (-Real.pi * t) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma laplaceKernel_rel_zero (δ u : ℝ) :
    laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) =
      laplaceKernelPos 0 ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) * (Real.exp (δ * u) : ℂ) ∧
    laplaceKernelNeg δ ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) =
      laplaceKernelNeg 0 ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) * (Real.exp (-δ * u) : ℂ) := by
  dsimp only [laplaceKernelPos, laplaceKernelNeg, laplaceLogZ]
  rw [mellinZetaSqIntegrand_def, mellinZetaSqIntegrand_def,
    mellinZetaSqIntegrand_def, mellinZetaSqIntegrand_def,
    Complex.ofReal_exp, Complex.ofReal_exp]
  constructor
  · have hexp_eq : Complex.exp (-(δ : ℂ) * Complex.I / 2) *
        Complex.exp (-((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
          ((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-((0 : ℝ) : ℂ) * Complex.I / 2) *
          Complex.exp (-((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
            ((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 - 0 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((δ * u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp <;> ring
    linear_combination (Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
      riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2) * hexp_eq
  · have hexp_eq : Complex.exp (-(δ : ℂ) * Complex.I / 2) *
        Complex.exp (-((1 / 2 : ℂ) + (u : ℂ) * Complex.I) *
          ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 + δ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-((0 : ℝ) : ℂ) * Complex.I / 2) *
          Complex.exp (-((1 / 2 : ℂ) + (u : ℂ) * Complex.I) *
            ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 + 0 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((-δ * u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp <;> ring
    linear_combination (Complex.Gamma ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) *
      riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ^ 2) * hexp_eq

private lemma exists_side_integrals_lip :
    ∃ (c_side C_side : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      |((-(∫ u in Set.Ioi (0 : ℝ),
            laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
          (∫ t in Set.Ioi (0 : ℝ),
            laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).re) - c_side| ≤
        C_side * δ := by
  obtain ⟨C₀, hC₀, hf_pos0_bd, hf_neg0_bd⟩ := norm_laplaceKernel_zero_le
  let f_pos0 : ℝ → ℂ := fun u ↦ laplaceKernelPos 0 ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)
  let f_neg0 : ℝ → ℂ := fun t ↦ laplaceKernelNeg 0 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have hdom_wt : IntegrableOn
      (fun u : ℝ ↦ C₀ * (u * Real.exp (-2 * u) + u ^ 3 * Real.exp (-2 * u))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (1 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one two_pos
    have h3 : IntegrableOn (fun u : ℝ ↦ u ^ (3 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one two_pos
    have hc3 : ∀ u ∈ Set.Ioi (0 : ℝ),
        u ^ (3 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ)) = u ^ 3 * Real.exp (-2 * u) := fun u _ ↦ by
      rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact ((h1.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi).add
      (h3.congr_fun hc3 measurableSet_Ioi)).const_mul C₀
  have hdom0 : IntegrableOn
      (fun u : ℝ ↦ C₀ * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u))) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (0 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one two_pos
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (2 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one two_pos
    have hc2 : ∀ u ∈ Set.Ioi (0 : ℝ),
        u ^ (2 : ℝ) * Real.exp (-2 * u ^ (1 : ℝ)) = u ^ 2 * Real.exp (-2 * u) := fun u _ ↦ by
      rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact ((h0.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi).add
      (h2.congr_fun hc2 measurableSet_Ioi)).const_mul C₀
  have hcont_pos : ∀ δ : ℝ, Continuous
      (fun u : ℝ ↦ laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) := by
    intro δ
    have heq : (fun u : ℝ ↦ laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) =
        fun u : ℝ ↦ Complex.exp (-(δ : ℂ) * Complex.I / 2) *
          (Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) *
            riemannZeta ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) ^ 2 *
            Complex.exp (-((1 / 2 : ℂ) - (u : ℂ) * Complex.I) * laplaceLogZ δ)) := by
      ext u; dsimp only [laplaceKernelPos]; rw [mellinZetaSqIntegrand_def]
    rw [heq]
    refine continuous_const.mul (((continuous_iff_continuousAt.mpr fun u ↦ ?_).mul
      (((continuous_riemannZeta_half_add_mul_I.comp continuous_neg).congr fun u ↦ by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring).pow 2)).mul (by fun_prop))
    have hnot : ∀ m : ℕ, (1 / 2 : ℂ) - (u : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun v : ℝ ↦ (1 / 2 : ℂ) - (v : ℂ) * Complex.I) (by fun_prop)
  have hcont_neg : ∀ δ : ℝ, Continuous
      (fun t : ℝ ↦ laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro δ
    have heq : (fun t : ℝ ↦ laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (-(δ : ℂ) * Complex.I / 2) *
          (Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            Complex.exp (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 + δ : ℝ) : ℂ) * Complex.I))) := by
      ext t; dsimp only [laplaceKernelNeg]; rw [mellinZetaSqIntegrand_def]
    rw [heq]
    refine continuous_const.mul (((continuous_iff_continuousAt.mpr fun t ↦ ?_).mul
      (continuous_riemannZeta_half_add_mul_I.pow 2)).mul (by fun_prop))
    have hnot : ∀ m : ℕ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun v : ℝ ↦ (1 / 2 : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  have hint_pos : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / 2 → IntegrableOn
      (fun u : ℝ ↦ laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) (Set.Ioi 0) := by
    intro δ _ hδ1
    refine hdom0.mono' (hcont_pos δ).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [(laplaceKernel_rel_zero δ u).1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_2 : Real.exp (-Real.pi * u) * Real.exp (δ * u) ≤ Real.exp (-2 * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu.le])
    calc ‖f_pos0 u‖ * Real.exp (δ * u)
        ≤ C₀ * (1 + u ^ 2) * Real.exp (-Real.pi * u) * Real.exp (δ * u) :=
          mul_le_mul_of_nonneg_right (hf_pos0_bd u hu) (Real.exp_pos _).le
      _ = C₀ * (1 + u ^ 2) * (Real.exp (-Real.pi * u) * Real.exp (δ * u)) := by ring
      _ ≤ C₀ * (1 + u ^ 2) * Real.exp (-2 * u) := by gcongr
      _ = C₀ * (Real.exp (-2 * u) + u ^ 2 * Real.exp (-2 * u)) := by ring
  have hint_neg : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / 2 → IntegrableOn
      (fun t : ℝ ↦ laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi 0) := by
    intro δ hδ0 _
    refine hdom0.mono' (hcont_neg δ).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [(laplaceKernel_rel_zero δ t).2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_2 : Real.exp (-Real.pi * t) * Real.exp (-δ * t) ≤ Real.exp (-2 * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, ht.le])
    calc ‖f_neg0 t‖ * Real.exp (-δ * t)
        ≤ C₀ * (1 + t ^ 2) * Real.exp (-Real.pi * t) * Real.exp (-δ * t) :=
          mul_le_mul_of_nonneg_right (hf_neg0_bd t ht) (Real.exp_pos _).le
      _ = C₀ * (1 + t ^ 2) * (Real.exp (-Real.pi * t) * Real.exp (-δ * t)) := by ring
      _ ≤ C₀ * (1 + t ^ 2) * Real.exp (-2 * t) := by gcongr
      _ = C₀ * (Real.exp (-2 * t) + t ^ 2 * Real.exp (-2 * t)) := by ring
  let I_wt : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    C₀ * (u * Real.exp (-2 * u) + u ^ 3 * Real.exp (-2 * u))
  refine ⟨(-(∫ u in Set.Ioi (0 : ℝ), f_pos0 u) + (∫ t in Set.Ioi (0 : ℝ), f_neg0 t)).re,
    2 * I_wt, fun δ hδ0 hδ1 ↦ ?_⟩
  have h1 : ‖(∫ u in Set.Ioi (0 : ℝ),
        laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) -
      (∫ u in Set.Ioi (0 : ℝ), f_pos0 u)‖ ≤ I_wt * δ := by
    rw [← integral_sub (hint_pos δ hδ0.le hδ1) (hint_pos 0 le_rfl (by norm_num))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hsub_int := (hint_pos δ hδ0.le hδ1).sub (hint_pos 0 le_rfl (by norm_num))
    refine (setIntegral_mono_on hsub_int.norm (hdom_wt.const_mul δ) measurableSet_Ioi
      fun u hu ↦ ?_).trans_eq (by rw [integral_const_mul]; ring)
    have hrel : laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) - f_pos0 u =
        f_pos0 u * (((Real.exp (δ * u) - 1 : ℝ)) : ℂ) := by
      dsimp only [f_pos0]; rw [(laplaceKernel_rel_zero δ u).1]; push_cast; ring
    dsimp only [Pi.sub_apply]
    change ‖laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) - f_pos0 u‖ ≤ _
    rw [hrel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ0.le hu.le)))]
    have hexp_diff : Real.exp (δ * u) - 1 ≤ δ * u * Real.exp (δ * u) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(δ * u)))
        (Real.exp_pos (δ * u)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    have hexp_comb : Real.exp (-Real.pi * u) * Real.exp (δ * u) ≤ Real.exp (-2 * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu.le])
    have hu_pos : 0 < u := hu
    calc ‖f_pos0 u‖ * (Real.exp (δ * u) - 1)
        ≤ (C₀ * (1 + u ^ 2) * Real.exp (-Real.pi * u)) * (δ * u * Real.exp (δ * u)) :=
          mul_le_mul (hf_pos0_bd u hu) hexp_diff
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ0.le hu_pos.le))) (by positivity)
      _ = δ * C₀ * (u + u ^ 3) * (Real.exp (-Real.pi * u) * Real.exp (δ * u)) := by ring
      _ ≤ δ * C₀ * (u + u ^ 3) * Real.exp (-2 * u) := by gcongr
      _ = δ * (C₀ * (u * Real.exp (-2 * u) + u ^ 3 * Real.exp (-2 * u))) := by ring
  have h2 : ‖(∫ t in Set.Ioi (0 : ℝ),
        laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in Set.Ioi (0 : ℝ), f_neg0 t)‖ ≤ I_wt * δ := by
    rw [← integral_sub (hint_neg δ hδ0.le hδ1) (hint_neg 0 le_rfl (by norm_num))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hsub_int := (hint_neg δ hδ0.le hδ1).sub (hint_neg 0 le_rfl (by norm_num))
    refine (setIntegral_mono_on hsub_int.norm (hdom_wt.const_mul δ) measurableSet_Ioi
      fun t ht ↦ ?_).trans_eq (by rw [integral_const_mul]; ring)
    have ht_pos : 0 < t := ht
    have hrel : laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - f_neg0 t =
        f_neg0 t * (((Real.exp (-δ * t) - 1 : ℝ)) : ℂ) := by
      dsimp only [f_neg0]; rw [(laplaceKernel_rel_zero δ t).2]; push_cast; ring
    dsimp only [Pi.sub_apply]
    change ‖laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - f_neg0 t‖ ≤ _
    rw [hrel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp_le1 : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht_pos.le])
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le1), neg_sub]
    have hexp_diff : 1 - Real.exp (-δ * t) ≤ δ * t := by
      have := Real.add_one_le_exp (-δ * t); linarith
    have hexp_comb : Real.exp (-Real.pi * t) ≤ Real.exp (-2 * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, ht_pos.le])
    calc ‖f_neg0 t‖ * (1 - Real.exp (-δ * t))
        ≤ (C₀ * (1 + t ^ 2) * Real.exp (-Real.pi * t)) * (δ * t) :=
          mul_le_mul (hf_neg0_bd t ht) hexp_diff (sub_nonneg.mpr hexp_le1) (by positivity)
      _ = δ * C₀ * (t + t ^ 3) * Real.exp (-Real.pi * t) := by ring
      _ ≤ δ * C₀ * (t + t ^ 3) * Real.exp (-2 * t) := by gcongr
      _ = δ * (C₀ * (t * Real.exp (-2 * t) + t ^ 3 * Real.exp (-2 * t))) := by ring
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hrew : (-(∫ u in Set.Ioi (0 : ℝ),
        laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
      (∫ t in Set.Ioi (0 : ℝ),
        laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) -
      (-(∫ u in Set.Ioi (0 : ℝ), f_pos0 u) + (∫ t in Set.Ioi (0 : ℝ), f_neg0 t)) =
      -((∫ u in Set.Ioi (0 : ℝ),
          laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) -
          (∫ u in Set.Ioi (0 : ℝ), f_pos0 u)) +
      ((∫ t in Set.Ioi (0 : ℝ),
          laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t in Set.Ioi (0 : ℝ), f_neg0 t)) := by ring
  rw [hrew]
  have hsum_le := norm_add_le
    (-((∫ u in Set.Ioi (0 : ℝ),
        laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) -
        (∫ u in Set.Ioi (0 : ℝ), f_pos0 u)))
    ((∫ t in Set.Ioi (0 : ℝ),
        laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in Set.Ioi (0 : ℝ), f_neg0 t))
  rw [norm_neg] at hsum_le
  linarith

/-! ### 3. Pole-Residue Main Term, Smooth Perturbation, and $\sigma = -5/4$ Tail -/

private lemma re_laplaceW_pole_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Complex.exp (-(δ : ℂ) * Complex.I / 2) *
      (2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogW δ) *
        Complex.exp (-laplaceLogW δ)))).re =
    (Real.eulerMascheroniConstant - Real.log (4 * Real.pi * Real.sin (δ / 2))) /
      (2 * Real.sin (δ / 2)) := by
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.two_le_pi])
  dsimp only [laplaceLogW]
  have hexp_cancel : Complex.exp (-(δ : ℂ) * Complex.I / 2) *
      Complex.exp (-((Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ) -
        ((δ / 2 : ℝ) : ℂ) * Complex.I)) =
      (((4 * Real.pi * Real.sin (δ / 2))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.exp_add]
    have harg : -(δ : ℂ) * Complex.I / 2 +
        -((Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ) -
          ((δ / 2 : ℝ) : ℂ) * Complex.I) =
        -((Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ)) := by push_cast; ring
    rw [harg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log (by positivity)]
  have hrearr : Complex.exp (-(δ : ℂ) * Complex.I / 2) *
      (2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) -
        ((Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ) - ((δ / 2 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-((Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ) -
          ((δ / 2 : ℝ) : ℂ) * Complex.I)))) =
      (2 * (Real.pi : ℂ)) * (Complex.exp (-(δ : ℂ) * Complex.I / 2) *
        Complex.exp (-((Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℂ) -
          ((δ / 2 : ℝ) : ℂ) * Complex.I))) *
        (((Real.eulerMascheroniConstant -
          Real.log (4 * Real.pi * Real.sin (δ / 2)) : ℝ) : ℂ) +
          ((δ / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hrearr, hexp_cancel]
  have h2pi_mul : (2 * (Real.pi : ℂ)) * (((4 * Real.pi * Real.sin (δ / 2))⁻¹ : ℝ) : ℂ) =
      (((2 * Real.sin (δ / 2))⁻¹ : ℝ) : ℂ) := by
    have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_mul]
    congr 1; field_simp [Real.pi_ne_zero, hsin_pos.ne']; ring
  rw [h2pi_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp [div_eq_mul_inv, mul_comm]

private lemma abs_trig_main_sub_main_le {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hlog1 : 1 ≤ Real.log (1 / δ)) :
    |(Real.eulerMascheroniConstant - Real.log (4 * Real.pi * Real.sin (δ / 2))) /
        (2 * Real.sin (δ / 2)) -
      (Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)) / δ| ≤
    (2 + |Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1) *
      (δ * Real.log (1 / δ)) := by
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.two_le_pi])
  have hsin_lo : δ / 4 ≤ Real.sin (δ / 2) := by
    have hcube := Real.sin_ge_sub_cube (half_pos hδ0).le
    have hsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
    have : (δ / 2) ^ 3 / 6 ≤ δ / 4 := by
      calc (δ / 2) ^ 3 / 6 = δ * (δ ^ 2 / 48) := by ring
        _ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        _ = δ / 4 := by ring
    linarith
  have hsin_hi : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (half_pos hδ0).le
  have h4pi : 4 * Real.pi * Real.sin (δ / 2) =
      (2 * Real.pi * δ) * (Real.sin (δ / 2) / (δ / 2)) := by field_simp [hδ0.ne']; ring
  have hratio_pos : 0 < Real.sin (δ / 2) / (δ / 2) := div_pos hsin_pos (half_pos hδ0)
  have hratio_le1 : Real.sin (δ / 2) / (δ / 2) ≤ 1 := (div_le_one (half_pos hδ0)).mpr hsin_hi
  have hlog_ratio_abs : |Real.log (Real.sin (δ / 2) / (δ / 2))| ≤ δ ^ 2 := by
    rw [abs_of_nonpos (Real.log_nonpos hratio_pos.le hratio_le1)]
    have h1 := Real.one_sub_inv_le_log_of_pos hratio_pos
    have hinv_le : (Real.sin (δ / 2) / (δ / 2))⁻¹ - 1 ≤ δ ^ 2 := by
      rw [inv_div, sub_le_iff_le_add, div_le_iff₀ hsin_pos]
      have hcube := Real.sin_ge_sub_cube (half_pos hδ0).le
      nlinarith
    linarith
  rw [h4pi, Real.log_mul (by positivity) hratio_pos.ne']
  have hsplit_alg :
      (Real.eulerMascheroniConstant -
        (Real.log (2 * Real.pi * δ) + Real.log (Real.sin (δ / 2) / (δ / 2)))) /
          (2 * Real.sin (δ / 2)) -
        (Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)) / δ =
      -(Real.log (Real.sin (δ / 2) / (δ / 2)) / (2 * Real.sin (δ / 2))) +
        (Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)) *
          (1 / (2 * Real.sin (δ / 2)) - 1 / δ) := by ring
  rw [hsplit_alg]
  have hpart1 : |-(Real.log (Real.sin (δ / 2) / (δ / 2)) / (2 * Real.sin (δ / 2)))| ≤
      2 * δ := by
    rw [abs_neg, abs_div, abs_of_pos (mul_pos two_pos hsin_pos)]
    calc |Real.log (Real.sin (δ / 2) / (δ / 2))| / (2 * Real.sin (δ / 2))
        ≤ δ ^ 2 / (2 * (δ / 4)) :=
          div_le_div₀ (sq_nonneg δ) hlog_ratio_abs (by positivity) (by linarith)
      _ = 2 * δ := by field_simp [hδ0.ne']; ring
  have hinv_diff : |1 / (2 * Real.sin (δ / 2)) - 1 / δ| ≤ δ := by
    have hge0 : 0 ≤ 1 / (2 * Real.sin (δ / 2)) - 1 / δ :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos two_pos hsin_pos) (by linarith))
    rw [abs_of_nonneg hge0, div_sub_div _ _ (mul_pos two_pos hsin_pos).ne' hδ0.ne',
      one_mul, mul_one]
    have hnum : δ - 2 * Real.sin (δ / 2) ≤ δ ^ 3 / 24 := by
      have := Real.sin_ge_sub_cube (half_pos hδ0).le; linarith
    calc (δ - 2 * Real.sin (δ / 2)) / (2 * Real.sin (δ / 2) * δ)
        ≤ (δ ^ 3 / 24) / (2 * (δ / 4) * δ) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) hδ0.le)
      _ = δ / 12 := by field_simp [hδ0.ne']; ring
      _ ≤ δ := by linarith
  have hnum_main : |Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)| ≤
      (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1) *
        Real.log (1 / δ) := by
    have h2pi_log : Real.log (2 * Real.pi * δ) = Real.log (2 * Real.pi) - Real.log (1 / δ) := by
      rw [Real.log_mul (by positivity) hδ0.ne', Real.log_div one_ne_zero hδ0.ne',
        Real.log_one, zero_sub]; ring
    rw [h2pi_log, show Real.eulerMascheroniConstant -
        (Real.log (2 * Real.pi) - Real.log (1 / δ)) =
        (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) + Real.log (1 / δ) by ring]
    calc |(Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) + Real.log (1 / δ)|
        ≤ (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)|) + |Real.log (1 / δ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)|) * 1 +
            Real.log (1 / δ) := by
          rw [abs_of_nonneg (a := Real.log (1 / δ)) (by linarith)]; ring
      _ ≤ (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)|) * Real.log (1 / δ) +
            Real.log (1 / δ) := by gcongr
      _ = (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1) *
            Real.log (1 / δ) := by ring
  have hd_le : δ ≤ δ * Real.log (1 / δ) := le_mul_of_one_le_right hδ0.le hlog1
  have hmul_part2 : |Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)| *
      |1 / (2 * Real.sin (δ / 2)) - 1 / δ| ≤
      (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1) *
        (δ * Real.log (1 / δ)) := by
    calc |Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)| *
            |1 / (2 * Real.sin (δ / 2)) - 1 / δ|
        ≤ ((|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1) *
            Real.log (1 / δ)) * δ :=
          mul_le_mul hnum_main hinv_diff (abs_nonneg _) (by positivity)
      _ = (|Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1) *
            (δ * Real.log (1 / δ)) := by ring
  have hadd := abs_add_le (-(Real.log (Real.sin (δ / 2) / (δ / 2)) / (2 * Real.sin (δ / 2))))
    ((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)) *
      (1 / (2 * Real.sin (δ / 2)) - 1 / δ))
  rw [abs_mul] at hadd
  linarith

private lemma abs_smooth_poles_lip :
    ∃ (c_z0 C_z0 : ℝ), 0 ≤ C_z0 ∧ ∀ δ : ℝ, 0 < δ →
      |(Complex.exp (-(δ : ℂ) * Complex.I / 2) *
          (-(2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogZ δ) *
              Complex.exp (-laplaceLogZ δ))) +
            2 * (Real.pi : ℂ) * (1 / 4 : ℂ))).re - c_z0| ≤ C_z0 * δ := by
  let z0 : ℂ := -(2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogZ 0) *
      Complex.exp (-laplaceLogZ 0))) + 2 * (Real.pi : ℂ) * (1 / 4 : ℂ)
  let C_z0 : ℝ := 4 + |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + 2 * Real.pi
  have hC_nn : 0 ≤ C_z0 := by
    dsimp only [C_z0]
    have : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    positivity
  refine ⟨z0.re, C_z0, hC_nn, fun δ hδ0 ↦ ?_⟩
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hexp_i_lip : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := fun θ ↦ by
    simpa [mul_comm Complex.I (θ : ℂ), Real.norm_eq_abs] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have h2pi : (2 * (Real.pi : ℂ)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  have hsimp : ∀ x : ℝ,
      Complex.exp (-(x : ℂ) * Complex.I / 2) *
        (-(2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogZ x) *
          Complex.exp (-laplaceLogZ x)))) =
      Complex.I * (((Real.eulerMascheroniConstant : ℂ) -
        (Real.log (2 * Real.pi) : ℂ) - ((Real.pi / 2 - x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I)) := by
    intro x
    dsimp only [laplaceLogZ]
    have hexp : Complex.exp (-((Real.log (2 * Real.pi) : ℂ) +
        ((Real.pi / 2 - x : ℝ) : ℂ) * Complex.I)) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by
      have harg : -((Real.log (2 * Real.pi) : ℂ) + ((Real.pi / 2 - x : ℝ) : ℂ) * Complex.I) =
          -((Real.log (2 * Real.pi) : ℂ)) +
            (-((Real.pi / 2 : ℂ) * Complex.I) + (x : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
        Real.exp_log (by positivity), Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [hpi, Complex.I_ne_zero]; simp
    have hexp_half : Complex.exp (-(x : ℂ) * Complex.I / 2) * Complex.exp ((x : ℂ) * Complex.I) =
        Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    calc _ = (2 * (Real.pi : ℂ)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I *
          ((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
            ((Real.pi / 2 - x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-(x : ℂ) * Complex.I / 2) * Complex.exp ((x : ℂ) * Complex.I)) := by
            push_cast; ring
      _ = _ := by rw [h2pi, hexp_half]; ring
  have h0_id : z0 = Complex.exp (-((0 : ℝ) : ℂ) * Complex.I / 2) * z0 := by simp
  rw [h0_id, mul_add, mul_add, hsimp δ, hsimp 0]
  set A₀ : ℂ := (Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
    ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hrew :
      (Complex.I * (((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
            ((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.exp (-(δ : ℂ) * Complex.I / 2) * (2 * (Real.pi : ℂ) * (1 / 4 : ℂ))) -
      (Complex.I * (((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
            ((Real.pi / 2 - 0 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((0 / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.exp (-((0 : ℝ) : ℂ) * Complex.I / 2) * (2 * (Real.pi : ℂ) * (1 / 4 : ℂ))) =
      Complex.I * (A₀ * (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) - 1)) +
        Complex.I * ((δ : ℂ) * Complex.I * Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I)) +
        ((Real.pi / 2 : ℝ) : ℂ) * (Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) - 1) := by
    dsimp only [A₀]; simp only [zero_div, ofReal_zero, zero_mul, Complex.exp_zero, neg_zero]
    rw [show -(δ : ℂ) * Complex.I / 2 = (((-(δ / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    push_cast; ring
  rw [hrew]
  have hnorm_A0 : ‖A₀‖ ≤ |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi := by
    dsimp only [A₀]
    have hlog_pos : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    calc ‖(Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * Real.pi) : ℂ) -
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ +
            ‖((Real.pi / 2 : ℝ) : ℂ) * Complex.I‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = |Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi / 2 := by
          simp [Complex.norm_real, abs_of_nonneg hlog_pos, abs_of_pos Real.pi_pos]
      _ ≤ _ := by linarith [Real.pi_pos]
  have h1 := hexp_i_lip (δ / 2)
  have h2 := hexp_i_lip (-(δ / 2))
  rw [abs_of_pos (half_pos hδ0)] at h1
  rw [abs_neg, abs_of_pos (half_pos hδ0)] at h2
  have hnorm_t1 : ‖Complex.I * (A₀ * (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) - 1))‖ ≤
      (|Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi) * δ := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
    calc ‖A₀‖ * ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ (|Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi) * (δ / 2) :=
          mul_le_mul hnorm_A0 h1 (norm_nonneg _) (norm_nonneg A₀ |>.trans hnorm_A0)
      _ ≤ (|Real.eulerMascheroniConstant| + Real.log (2 * Real.pi) + Real.pi) * δ :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg A₀ |>.trans hnorm_A0)
  have hnorm_t2 :
      ‖Complex.I * ((δ : ℂ) * Complex.I * Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I))‖ = δ := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ0, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hnorm_t3 :
      ‖((Real.pi / 2 : ℝ) : ℂ) * (Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
      Real.pi * δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos Real.pi_pos)]
    calc (Real.pi / 2) * ‖Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ (Real.pi / 2) * (δ / 2) := mul_le_mul_of_nonneg_left h2 (half_pos Real.pi_pos).le
      _ ≤ Real.pi * δ := by nlinarith [Real.pi_pos]
  set T1 := Complex.I * (A₀ * (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) - 1))
  set T2 := Complex.I * ((δ : ℂ) * Complex.I * Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I))
  set T3 := ((Real.pi / 2 : ℝ) : ℂ) * (Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) - 1)
  have htri : ‖T1 + T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  dsimp only [C_z0]
  linarith

private lemma exists_left_tail_bound :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      |(Complex.exp (-(δ : ℂ) * Complex.I / 2) *
          (2 * (Real.pi : ℂ) * (-riemannZeta (-1) ^ 2 * Complex.exp (laplaceLogW δ)) +
            ∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ)
              ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I))).re| ≤ C_tail * δ := by
  obtain ⟨C_st, A_st, _, _, hstrip⟩ := exists_norm_Gamma_mul_zeta_sq_le_on_strip
  let η₀ : ℝ := Real.pi / 2 - 1 / 4
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; linarith [Real.two_le_pi]
  obtain ⟨B_st, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := A_st) (η := η₀ / 2) (half_pos hη₀)
  have hcont_base : Continuous (fun y : ℝ ↦
      Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
        riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set s : ℂ := (-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I
    have hs1 : s ≠ 1 := fun h ↦ by
      have hre : s.re = 1 := congrArg Complex.re h; simp [s] at hre; norm_num at hre
    have hnot : ∀ m : ℕ, s ≠ -m := fun m h ↦ by
      have hre : -(5 / 4 : ℝ) = -(m : ℝ) := by simpa [s] using congrArg Complex.re h
      rcases m with _ | _ | m
      · norm_num at hre
      · norm_num at hre
      · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma s hnot).mul
      ((differentiableAt_riemannZeta hs1).pow 2)).continuousAt.comp
      (f := fun u : ℝ ↦ (-(5 / 4 : ℂ)) + (u : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M_left0, hM_left0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont_base.continuousOn
  let K_left : ℝ := max (max M_left0 0 * Real.exp (η₀ / 2 + 1 / 4)) (C_st * B_st)
  have hint_dom : Integrable (fun y : ℝ ↦ K_left * Real.exp (-(η₀ / 2) * |y|)) volume := by
    have h1 := TauCeti.integrable_exp_neg_mul_abs (half_pos hη₀)
    exact (h1.congr (Eventually.of_forall fun y ↦ by rw [neg_mul])).const_mul K_left
  let I_left : ℝ := ∫ y : ℝ, K_left * Real.exp (-(η₀ / 2) * |y|)
  have hI_nn : 0 ≤ I_left := integral_nonneg fun _ ↦ by positivity
  let C_tail : ℝ := 4 * Real.pi ^ 2 * ‖riemannZeta (-1) ^ 2‖ + (2 * Real.pi) ^ (5 / 4 : ℝ) * I_left
  refine ⟨C_tail, by positivity, fun δ hδ0 hδ4 ↦ ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  have hexp_norm : ‖Complex.exp (-(δ : ℂ) * Complex.I / 2)‖ = 1 := by
    rw [show -(δ : ℂ) * Complex.I / 2 = (((-δ / 2 : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp_norm, one_mul]
  refine (norm_add_le _ _).trans ?_
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [Real.two_le_pi])
  have hsin_hi : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (half_pos hδ0).le
  set r_w : ℝ := 4 * Real.pi * Real.sin (δ / 2)
  have hr_w_pos : 0 < r_w := by positivity
  have hr_w_le : r_w ≤ 2 * Real.pi * δ := by dsimp only [r_w]; nlinarith [Real.pi_pos, hsin_hi]
  have hsm1 : ‖2 * (Real.pi : ℂ) * (-riemannZeta (-1) ^ 2 * Complex.exp (laplaceLogW δ))‖ ≤
      (4 * Real.pi ^ 2 * ‖riemannZeta (-1) ^ 2‖) * δ := by
    have hw_norm : ‖Complex.exp (laplaceLogW δ)‖ ≤ 2 * Real.pi * δ := by
      dsimp only [laplaceLogW]
      rw [sub_eq_add_neg, Complex.exp_add, norm_mul, ← Complex.ofReal_exp,
        Real.exp_log hr_w_pos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_w_pos,
        show -(((δ / 2 : ℝ) : ℂ) * Complex.I) = (((-(δ / 2)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_w_le
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc 2 * Real.pi * (‖riemannZeta (-1) ^ 2‖ * ‖Complex.exp (laplaceLogW δ)‖)
        ≤ 2 * Real.pi * (‖riemannZeta (-1) ^ 2‖ * (2 * Real.pi * δ)) := by gcongr
      _ = (4 * Real.pi ^ 2 * ‖riemannZeta (-1) ^ 2‖) * δ := by ring
  have hW_im : |(laplaceLogW δ).im| < Real.pi / 2 := by
    have him : (laplaceLogW δ).im = -(δ / 2) := by simp [laplaceLogW]
    rw [him, abs_neg, abs_of_pos (half_pos hδ0)]; linarith [Real.two_le_pi]
  have hint_l : Integrable (fun y : ℝ ↦
      mellinZetaSqIntegrand (laplaceLogW δ) ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)) volume :=
    (integrable_mellinZetaSqIntegrand_vertical hW_im (σ := -(5 / 4))
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun y ↦ by push_cast; rfl)
  have hleft : ‖∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ)
      ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖ ≤
      ((2 * Real.pi) ^ (5 / 4 : ℝ) * I_left) * δ := by
    have hpt : ∀ y : ℝ,
        ‖mellinZetaSqIntegrand (laplaceLogW δ) ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖ ≤
          r_w ^ (5 / 4 : ℝ) * (K_left * Real.exp (-(η₀ / 2) * |y|)) := by
      intro y
      rw [mellinZetaSqIntegrand_def, norm_mul, Complex.norm_exp]
      have hexp_re : (-((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) * laplaceLogW δ).re =
          (5 / 4 : ℝ) * Real.log r_w - y * (δ / 2) := by
        dsimp only [laplaceLogW, r_w]; simp [Complex.mul_re]
      rw [hexp_re, Real.exp_sub, show Real.exp ((5 / 4 : ℝ) * Real.log r_w) = r_w ^ (5 / 4 : ℝ) by
        rw [Real.rpow_def_of_pos hr_w_pos, mul_comm], div_eq_mul_inv]
      have hy_exp : (Real.exp (y * (δ / 2)))⁻¹ ≤ Real.exp ((1 / 4 : ℝ) * |y|) := by
        rw [← Real.exp_neg]; apply Real.exp_le_exp.mpr
        have : -y * (δ / 2) ≤ |-y * (δ / 2)| := le_abs_self _
        rw [abs_mul, abs_neg, abs_of_pos (half_pos hδ0)] at this
        nlinarith [abs_nonneg y]
      have hfactor : ‖Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
            riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2‖ *
          Real.exp ((1 / 4 : ℝ) * |y|) ≤ K_left * Real.exp (-(η₀ / 2) * |y|) := by
        rcases le_or_gt (1 : ℝ) |y| with hy | hy
        · have h1 := hstrip ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)
            (by simp) (by simp; norm_num) (by simpa)
          have him : |((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I).im| = |y| := by simp
          rw [him] at h1
          have hexp_eq : Real.exp (-Real.pi * |y| / 2) * Real.exp ((1 / 4 : ℝ) * |y|) =
              Real.exp (-(η₀ / 2) * |y|) * Real.exp (-(η₀ / 2) * |y|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [η₀]; ring
          calc ‖Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
                  riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2‖ *
                Real.exp ((1 / 4 : ℝ) * |y|)
              ≤ C_st * (1 + |y|) ^ A_st * Real.exp (-Real.pi * |y| / 2) *
                  Real.exp ((1 / 4 : ℝ) * |y|) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = C_st * ((1 + |y|) ^ A_st * Real.exp (-(η₀ / 2) * |y|)) *
                  Real.exp (-(η₀ / 2) * |y|) := by
                rw [mul_assoc (C_st * (1 + |y|) ^ A_st), hexp_eq]; ring
            _ ≤ (C_st * B_st) * Real.exp (-(η₀ / 2) * |y|) := by
                have hC_pos : 0 ≤ C_st := by
                  have := (norm_nonneg _).trans (hstrip ((2 : ℂ) + Complex.I)
                    (by simp; norm_num) (by simp) (by simp))
                  nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + 1) A_st,
                    Real.exp_pos (-Real.pi * 1 / 2)]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hB_bd |y| (abs_nonneg y)) hC_pos)
                  (Real.exp_pos _).le
            _ ≤ K_left * Real.exp (-(η₀ / 2) * |y|) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        · have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_lt.mp hy |> fun h ↦ ⟨h.1.le, h.2.le⟩
          have hexp1 : Real.exp ((1 / 4 : ℝ) * |y|) ≤
              Real.exp (η₀ / 2 + 1 / 4) * Real.exp (-(η₀ / 2) * |y|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y])
          calc ‖Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
                  riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2‖ *
                Real.exp ((1 / 4 : ℝ) * |y|)
              ≤ max M_left0 0 * (Real.exp (η₀ / 2 + 1 / 4) * Real.exp (-(η₀ / 2) * |y|)) :=
                mul_le_mul ((hM_left0 y hy_Icc).trans (le_max_left _ _)) hexp1
                  (Real.exp_pos _).le (by positivity)
            _ = (max M_left0 0 * Real.exp (η₀ / 2 + 1 / 4)) * Real.exp (-(η₀ / 2) * |y|) := by ring
            _ ≤ K_left * Real.exp (-(η₀ / 2) * |y|) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      calc ‖Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
              riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2‖ *
            (r_w ^ (5 / 4 : ℝ) * (Real.exp (y * (δ / 2)))⁻¹)
          = r_w ^ (5 / 4 : ℝ) * (‖Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
                riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2‖ *
                (Real.exp (y * (δ / 2)))⁻¹) := by ring
        _ ≤ r_w ^ (5 / 4 : ℝ) * (‖Complex.Gamma ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) *
              riemannZeta ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I) ^ 2‖ *
              Real.exp ((1 / 4 : ℝ) * |y|)) := by gcongr
        _ ≤ r_w ^ (5 / 4 : ℝ) * (K_left * Real.exp (-(η₀ / 2) * |y|)) := by gcongr
    have hint_le : (∫ y : ℝ,
        ‖mellinZetaSqIntegrand (laplaceLogW δ) ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖) ≤
        r_w ^ (5 / 4 : ℝ) * I_left := by
      have h := integral_mono hint_l.norm (hint_dom.const_mul (r_w ^ (5 / 4 : ℝ))) hpt
      rwa [integral_const_mul] at h
    have hrpow_w : r_w ^ (5 / 4 : ℝ) ≤ (2 * Real.pi) ^ (5 / 4 : ℝ) * δ := by
      calc r_w ^ (5 / 4 : ℝ)
          ≤ (2 * Real.pi * δ) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow hr_w_pos.le hr_w_le (by norm_num)
        _ = (2 * Real.pi) ^ (5 / 4 : ℝ) * δ ^ (5 / 4 : ℝ) :=
            Real.mul_rpow (by positivity) hδ0.le
        _ ≤ (2 * Real.pi) ^ (5 / 4 : ℝ) * δ ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith) (by norm_num)) (by positivity)
        _ = (2 * Real.pi) ^ (5 / 4 : ℝ) * δ := by rw [Real.rpow_one]
    calc ‖∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ)
            ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖
        ≤ ∫ y : ℝ,
            ‖mellinZetaSqIntegrand (laplaceLogW δ) ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ r_w ^ (5 / 4 : ℝ) * I_left := hint_le
      _ ≤ ((2 * Real.pi) ^ (5 / 4 : ℝ) * δ) * I_left :=
          mul_le_mul_of_nonneg_right hrpow_w hI_nn
      _ = ((2 * Real.pi) ^ (5 / 4 : ℝ) * I_left) * δ := by ring
  dsimp only [C_tail]
  linarith

/-! ### 4. Proof of the Kober–Atkinson Laplace Second-Moment Formula -/

/-- **Kober / Atkinson Laplace second moment on the critical line** (proved under standard Lean
axioms): there exists a real constant $c_0$ such that
$\int_0^\infty \lvert \zeta(1/2 + it) \rvert^2 e^{-\delta t}\,dt =
\frac{\gamma - \log(2\pi\delta)}{\delta} + c_0 + O(\delta \log(1/\delta))$ as $\delta \to 0^+$. -/
theorem exists_zetaLaplaceSq_sub_main_isBigO :
    ∃ c₀ : ℝ,
      (fun δ : ℝ ↦
        zetaLaplaceSq δ -
          ((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)) / δ + c₀)) =O[𝓝[>] (0 : ℝ)]
        fun δ : ℝ ↦ δ * Real.log (1 / δ) := by
  obtain ⟨c_side, C_side, hside⟩ := exists_side_integrals_lip
  obtain ⟨c_z0, C_z0, hC_z0_nn, hz0⟩ := abs_smooth_poles_lip
  obtain ⟨C_tail, hC_tail_nn, htail⟩ := exists_left_tail_bound
  refine ⟨c_z0 + c_side, ?_⟩
  have hC_side_nn : 0 ≤ C_side := by
    have := (abs_nonneg _).trans (hside (1 / 4) (by norm_num) (by norm_num)); linarith
  let C_main : ℝ := 2 + |Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_z0 + C_main + C_tail + C_side, ?_⟩
  have hmem : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) (1 / (4 * Real.exp 1)) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
  filter_upwards [hmem] with δ ⟨hδ0, hδ_top⟩
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hδ4 : δ < 1 / 4 := hδ_top.trans_le (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hlog1 : 1 ≤ Real.log (1 / δ) := by
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have := mul_lt_mul_of_pos_right hδ_top (by positivity : 0 < 4 * Real.exp 1)
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he_ne] at this; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 1) h1
  have hZ_im : |(laplaceLogZ δ).im| < Real.pi / 2 := by
    have him : (laplaceLogZ δ).im = Real.pi / 2 - δ := by simp [laplaceLogZ]
    rw [him, abs_of_pos (by linarith [Real.two_le_pi])]; linarith
  have hW_im : |(laplaceLogW δ).im| < Real.pi / 2 := by
    have him : (laplaceLogW δ).im = -(δ / 2) := by simp [laplaceLogW]
    rw [him, abs_neg, abs_of_pos (half_pos hδ0)]; linarith [Real.two_le_pi]
  have hint_pos_full : Integrable
      (fun t : ℝ ↦ laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) volume :=
    ((integrable_mellinZetaSqIntegrand_vertical hZ_im (σ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun y ↦ by push_cast; rfl)).const_mul _
  have hint_L_real := integrableOn_norm_riemannZeta_sq_mul_exp hδ0
  have hsplit_real : ((zetaLaplaceSq δ : ℝ) : ℂ) =
      (∫ t : ℝ, laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ u in Set.Ioi (0 : ℝ), laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
        (∫ t in Set.Ioi (0 : ℝ), laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [zetaLaplaceSq_def]
    have hofReal : ((∫ t in Set.Ioi (0 : ℝ),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-δ * t) : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-δ * t) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))
        (f := fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          Real.exp (-δ * t))).symm
    rw [hofReal]
    have hcongr_Ioi : ∫ t in Set.Ioi (0 : ℝ),
        ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-δ * t) : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          (laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) +
            laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ norm_zeta_sq_mul_exp_eq_kernels δ t
    have hint_L_c : IntegrableOn
        (fun t : ℝ ↦
          ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-δ * t) : ℝ) : ℂ))
        (Set.Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hint_L_real
    have hint_neg_Ioi : IntegrableOn
        (fun t : ℝ ↦ laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi 0) :=
      (hint_L_c.sub hint_pos_full.integrableOn).congr_fun
        (fun t _ ↦ by dsimp only [Pi.sub_apply]; rw [norm_zeta_sq_mul_exp_eq_kernels]; ring)
        measurableSet_Ioi
    rw [hcongr_Ioi, integral_add hint_pos_full.integrableOn hint_neg_Ioi]
    have hfull_eq : (∫ t : ℝ, laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in Set.Iic (0 : ℝ), laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
          (∫ t in Set.Ioi (0 : ℝ), laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_pos_full.integrableOn hint_pos_full.integrableOn]
    have hIic_eq : (∫ t in Set.Iic (0 : ℝ),
        laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ u in Set.Ioi (0 : ℝ), laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg] using (integral_comp_neg_Ioi (0 : ℝ)
        (fun t : ℝ ↦ laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).symm
    rw [hfull_eq, hIic_eq]; ring
  have h_pos_full : (∫ t : ℝ, laplaceKernelPos δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.exp (-(δ : ℂ) * Complex.I / 2) *
        ((-(2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogZ δ) *
              Complex.exp (-laplaceLogZ δ))) +
            2 * (Real.pi : ℂ) * (1 / 4 : ℂ)) +
          (2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogW δ) *
              Complex.exp (-laplaceLogW δ))) +
          (2 * (Real.pi : ℂ) * (-riemannZeta (-1) ^ 2 * Complex.exp (laplaceLogW δ)) +
            ∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ)
              ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I))) := by
    dsimp only [laplaceKernelPos]
    rw [integral_const_mul]; congr 1
    have hA := integral_two_sub_half_mellinZetaSqIntegrand hZ_im
    have hP := integral_two_line_laplaceLogZ_eq_laplaceLogW hδ0 (by linarith)
    have hB1 := integral_two_sub_half_mellinZetaSqIntegrand hW_im
    have hB2 := integral_half_sub_neg_half_mellinZetaSqIntegrand hW_im
    have hB3 := integral_neg_half_sub_neg_five_fourths_mellinZetaSqIntegrand hW_im
    linear_combination -hA + hP + hB1 + hB2 + hB3
  have hre_eq : zetaLaplaceSq δ =
      (Complex.exp (-(δ : ℂ) * Complex.I / 2) *
          (-(2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogZ δ) *
              Complex.exp (-laplaceLogZ δ))) +
            2 * (Real.pi : ℂ) * (1 / 4 : ℂ))).re +
      (Real.eulerMascheroniConstant - Real.log (4 * Real.pi * Real.sin (δ / 2))) /
          (2 * Real.sin (δ / 2)) +
      (Complex.exp (-(δ : ℂ) * Complex.I / 2) *
          (2 * (Real.pi : ℂ) * (-riemannZeta (-1) ^ 2 * Complex.exp (laplaceLogW δ)) +
            ∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ)
              ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I))).re +
      (-(∫ u in Set.Ioi (0 : ℝ), laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
        (∫ t in Set.Ioi (0 : ℝ), laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).re := by
    have hre := congrArg Complex.re hsplit_real
    simp only [Complex.ofReal_re] at hre
    rw [hre, h_pos_full, ← re_laplaceW_pole_one hδ0 (by linarith)]
    simp only [mul_add, Complex.add_re, Complex.sub_re, Complex.neg_re]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hδ0.le (by linarith)), hre_eq]
  have h1 := hz0 δ hδ0
  have h2 := abs_trig_main_sub_main_le hδ0 hδ4 hlog1
  have h3 := htail δ hδ0 hδ4
  have h4 := hside δ hδ0 (by linarith)
  have hδ_le : δ ≤ δ * Real.log (1 / δ) := le_mul_of_one_le_right hδ0.le hlog1
  set S1 := (Complex.exp (-(δ : ℂ) * Complex.I / 2) *
    (-(2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - laplaceLogZ δ) *
        Complex.exp (-laplaceLogZ δ))) + 2 * (Real.pi : ℂ) * (1 / 4 : ℂ))).re
  set S2 := (Real.eulerMascheroniConstant - Real.log (4 * Real.pi * Real.sin (δ / 2))) /
    (2 * Real.sin (δ / 2))
  set S3 := (Complex.exp (-(δ : ℂ) * Complex.I / 2) *
    (2 * (Real.pi : ℂ) * (-riemannZeta (-1) ^ 2 * Complex.exp (laplaceLogW δ)) +
      ∫ y : ℝ, mellinZetaSqIntegrand (laplaceLogW δ)
        ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I))).re
  set S4 := (-(∫ u in Set.Ioi (0 : ℝ), laplaceKernelPos δ ((1 / 2 : ℂ) - (u : ℂ) * Complex.I)) +
    (∫ t in Set.Ioi (0 : ℝ), laplaceKernelNeg δ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).re
  set M := (Real.eulerMascheroniConstant - Real.log (2 * Real.pi * δ)) / δ
  have hrew : S1 + S2 + S3 + S4 - (M + (c_z0 + c_side)) =
      (S1 - c_z0) + (S2 - M) + S3 + (S4 - c_side) := by ring
  rw [hrew]
  have htri : |(S1 - c_z0) + (S2 - M) + S3 + (S4 - c_side)| ≤
      |S1 - c_z0| + |S2 - M| + |S3| + |S4 - c_side| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine htri.trans ?_
  dsimp only [C_main] at h2 ⊢
  nlinarith

end RiemannZeta
