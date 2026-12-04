/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.Poisson.CauchyLattice
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Horizontal Strip Contour Shifting, Exponential Fourier Decay, and Trapezoidal Quadrature

This module develops horizontal-strip complex-analytic methods for Fourier integrals and the
Trefethen--Weideman exponential convergence bound for the infinite trapezoidal rule:

1. **Vertical integral vanishing and horizontal strip contour shifting**:
   for functions continuous on the closed strip `{z : ℂ | |z.im| ≤ y}` and complex
   differentiable on `{z : ℂ | |z.im| < y}` with integrable horizontal traces and vanishing
   vertical-segment integrals at `±∞`, `∫ x : ℝ, v (x : ℂ) = ∫ x : ℝ, v (x + I * b)` for every
   `b ∈ [-y, y]` (`Complex.integral_eq_integral_add_mul_I_of_strip`), together with helpers
   deriving vertical-segment vanishing from uniform strip decay `‖v (x + I * t)‖ ≤ g x → 0`
   (`Complex.tendsto_intervalIntegral_norm_add_mul_I_of_eventually_le`,
   `Complex.tendsto_intervalIntegral_norm_add_mul_I_of_le`).
2. **Exponential Fourier transform decay**:
   contour shifting to `±y` yields exponential decay in both the `exp (-I * u * x)` and
   `exp (I * u * x)` conventions as well as Mathlib's `Real.fourierIntegral` (`𝓕`), with
   boundary $L^1$ constants `J₊ = ∫ x, ‖v (x + I * y)‖` and `J₋ = ∫ x, ‖v (x - I * y)‖`.
3. **Trefethen--Weideman exponential trapezoidal quadrature bound**:
   rescaling `g x := v (h * x)` (`h > 0`) and applying Poisson summation
   (`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`) with `v =O[cocompact ℝ] (|·| ^ (-b))`
   (`1 < b`) gives the geometric error estimate
   `‖h * ∑' k : ℤ, v (k * h) - ∫ x : ℝ, v x‖ ≤ (J₊ + J₋) / (Real.exp (2 * π * y / h) - 1)`.
4. **Positive and sharpness witnesses**:
   explicit verification on the Gaussian `v z = cexp (-z ^ 2 / 2)` for every `y > 0`, `h > 0`, and
   sharpness counterexample `v z = (z ^ 2 + 1)⁻¹` showing that when `y > 1` (so the pole `I` lies
   inside `{z : ℂ | |z.im| < y}`), all non-holomorphicity hypotheses hold while contour shifting,
   exponential Fourier decay, and the trapezoidal error bound fail.

## Main declarations

* `Complex.tendsto_intervalIntegral_norm_add_mul_I_of_eventually_le`,
  `Complex.tendsto_intervalIntegral_norm_add_mul_I_of_le`: vertical-segment vanishing from uniform
  horizontal strip decay.
* `Complex.integral_eq_integral_add_mul_I_of_strip`,
  `Complex.integral_eq_integral_add_mul_I_of_strip_decay`: horizontal strip contour shifting on
  `{z : ℂ | |z.im| ≤ y}`.
* `Complex.norm_integral_exp_neg_mul_I_smul_le_of_mem_Icc`,
  `Complex.norm_integral_exp_neg_mul_I_smul_le_lower`,
  `Complex.norm_integral_exp_neg_mul_I_smul_le_upper`,
  `Complex.norm_integral_exp_neg_mul_I_smul_le`,
  `Complex.norm_integral_exp_mul_I_smul_le_upper`,
  `Complex.norm_integral_exp_mul_I_smul_le_lower`,
  `Complex.norm_integral_exp_mul_I_smul_le`,
  `Complex.norm_integral_mul_exp_neg_mul_I_le`,
  `Complex.norm_integral_mul_exp_mul_I_le`,
  `Complex.norm_fourier_le_of_strip_lower`,
  `Complex.norm_fourier_le_of_strip_upper`,
  `Complex.norm_fourier_le_of_strip`,
  `Complex.norm_fourier_le_max_of_strip`: exponential decay bounds for Fourier integrals in both
  sign conventions and for `𝓕`.
* `Complex.summable_comp_int_mul_of_isBigO_rpow`,
  `Complex.norm_mul_tsum_sub_integral_le_of_strip`,
  `Complex.norm_mul_tsum_sub_integral_le_of_strip_le`,
  `Complex.norm_mul_tsum_sub_integral_le_of_strip_decay`: Trefethen--Weideman exponential
  trapezoidal quadrature error bounds.
* `Complex.integral_norm_cexp_neg_sq_div_two_add_mul_I`,
  `Complex.abs_trapezoidal_gaussian_le`,
  `Complex.norm_fourier_gaussian_le`: concrete Gaussian witness (`z ↦ cexp (-z ^ 2 / 2)`).
* `Complex.not_continuousAt_inv_sq_add_one_I`,
  `Complex.not_differentiableAt_inv_sq_add_one_I`,
  `Complex.inv_sq_add_one_contour_shift_ne`,
  `Complex.inv_sq_add_one_fourier_decay_fails`,
  `Complex.inv_sq_add_one_trapezoidal_bound_fails`,
  `Complex.inv_sq_add_one_non_pole_hypotheses`: rational pole sharpness witness
  (`z ↦ (z ^ 2 + 1)⁻¹` for `y > 1`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

namespace Complex

/-! ### 1. Vertical integral vanishing and horizontal strip contour shifting -/

section ContourShift

private lemma tendsto_intervalIntegral_norm_add_mul_I_aux {E : Type*} [NormedAddCommGroup E]
    {v : ℂ → E} {y b : ℝ} {g : ℝ → ℝ} (hb : b ∈ Icc (-y) y)
    (hbound : ∀ᶠ x : ℝ in cocompact ℝ, ∀ t ∈ Icc (-y) y,
      ‖v ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ g x)
    (hg : Tendsto g (cocompact ℝ) (𝓝 0)) {s : ℝ → ℝ} (hs : Tendsto s atTop (cocompact ℝ)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((s R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0) := by
  have hy0 : 0 ≤ y := by linarith [hb.1, hb.2]
  have hsub : Ι (0 : ℝ) b ⊆ Icc (-y) y :=
    uIoc_subset_uIcc.trans ((convex_Icc (-y) y).ordConnected.uIcc_subset
      ⟨neg_nonpos.mpr hy0, hy0⟩ hb)
  have hlim : Tendsto (fun R : ℝ ↦ g (s R) * |b - 0|) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (hg.comp hs).mul_const |b - 0|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hs.eventually hbound] with R hR
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hR t (hsub ht)

/-- **Vertical-segment vanishing from uniform strip decay (eventually along `cocompact ℝ`).**
If `‖v (x + I * t)‖ ≤ g x` uniformly for `t ∈ [-y, y]` and `x` outside a compact set, where
`g x → 0` along `cocompact ℝ`, then the vertical side integrals on `[0, b]` (`b ∈ [-y, y]`)
vanish as `R → +∞` at both `+R` and `-R`. -/
theorem tendsto_intervalIntegral_norm_add_mul_I_of_eventually_le {E : Type*} [NormedAddCommGroup E]
    {v : ℂ → E} {y b : ℝ} {g : ℝ → ℝ} (hb : b ∈ Icc (-y) y)
    (hbound : ∀ᶠ x : ℝ in cocompact ℝ, ∀ t ∈ Icc (-y) y,
      ‖v ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ g x)
    (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0) := by
  refine ⟨tendsto_intervalIntegral_norm_add_mul_I_aux hb hbound hg atTop_le_cocompact, ?_⟩
  simpa only [ofReal_neg] using tendsto_intervalIntegral_norm_add_mul_I_aux hb hbound hg
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

/-- **Vertical-segment vanishing from uniform strip decay.** If `‖v (x + I * t)‖ ≤ g x` for all
`x : ℝ` and `t ∈ [-y, y]` with `g x → 0` along `cocompact ℝ`, then the vertical side integrals on
`[0, b]` (`b ∈ [-y, y]`) vanish as `R → +∞` at both `+R` and `-R`. -/
theorem tendsto_intervalIntegral_norm_add_mul_I_of_le {E : Type*} [NormedAddCommGroup E]
    {v : ℂ → E} {y b : ℝ} {g : ℝ → ℝ} (hb : b ∈ Icc (-y) y)
    (hbound : ∀ x : ℝ, ∀ t ∈ Icc (-y) y, ‖v ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ g x)
    (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0) :=
  tendsto_intervalIntegral_norm_add_mul_I_of_eventually_le hb (Eventually.of_forall hbound) hg

/-- **Horizontal strip contour shifting.** Let `v : ℂ → E` be continuous on the closed strip
`{z : ℂ | |z.im| ≤ y}` and complex differentiable on `{z : ℂ | |z.im| < y}`. If `b ∈ [-y, y]`,
both horizontal traces `x ↦ v x` and `x ↦ v (x + I * b)` are integrable on `ℝ`, and the vertical
side integrals `∫ t in 0..b, ‖v (±R + I * t)‖` vanish as `R → +∞`, then shifting the line of
integration from `ℝ` to `ℝ + I * b` preserves the integral. -/
theorem integral_eq_integral_add_mul_I_of_strip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y b : ℝ} (hb : b ∈ Icc (-y) y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y})
    (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hintb : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (b : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0)) :
    ∫ x : ℝ, v (x : ℂ) = ∫ x : ℝ, v ((x : ℂ) + Complex.I * (b : ℂ)) := by
  have hy0 : 0 ≤ y := by linarith [hb.1, hb.2]
  have h0_mem : (0 : ℝ) ∈ Icc (-y) y := ⟨neg_nonpos.mpr hy0, hy0⟩
  have hlim₀ := intervalIntegral_tendsto_integral hint₀ tendsto_neg_atTop_atBot tendsto_id
  have hlimb := intervalIntegral_tendsto_integral hintb tendsto_neg_atTop_atBot tendsto_id
  have hside (s : ℝ → ℝ)
      (hv : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((s R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0)) :
      Tendsto (fun R : ℝ ↦ Complex.I • ∫ t in (0 : ℝ)..b, v ((s R : ℂ) + Complex.I * (t : ℂ)))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ ?_) (by simpa only [abs_zero] using hv.abs)
    rw [norm_smul, norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hrect : ∀ R : ℝ,
      (∫ x in (-R)..R, v (x : ℂ)) =
        (∫ x in (-R)..R, v ((x : ℂ) + Complex.I * (b : ℂ))) -
          Complex.I • (∫ t in (0 : ℝ)..b, v ((R : ℂ) + Complex.I * (t : ℂ))) +
          Complex.I • (∫ t in (0 : ℝ)..b, v ((-R : ℂ) + Complex.I * (t : ℂ))) := by
    intro R
    let z : ℂ := (-R : ℂ)
    let w : ℂ := (R : ℂ) + Complex.I * (b : ℂ)
    have hcl_sub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ {ζ : ℂ | |ζ.im| ≤ y} := by
      rintro ζ ⟨_, hζ_im⟩
      have hzim : z.im = 0 := by simp [z]
      have hwim : w.im = b := by simp [w]
      rw [hzim, hwim] at hζ_im
      exact abs_le.mpr ((convex_Icc (-y) y).ordConnected.uIcc_subset h0_mem hb hζ_im)
    have hop_sub :
        Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) ⊆
          {ζ : ℂ | |ζ.im| < y} := by
      rintro ζ ⟨_, hζ_im⟩
      have hzim : z.im = 0 := by simp [z]
      have hwim : w.im = b := by simp [w]
      rw [hzim, hwim] at hζ_im
      exact abs_lt.mpr
        ⟨lt_of_le_of_lt (le_min (neg_nonpos.mpr hy0) hb.1) hζ_im.1,
         lt_of_lt_of_le hζ_im.2 (max_le hy0 hb.2)⟩
    have hcg := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      v z w (hc.mono hcl_sub) (hd.mono hop_sub)
    have hre_z : z.re = -R := by simp [z]
    have him_z : z.im = 0 := by simp [z]
    have hre_w : w.re = R := by simp [w]
    have him_w : w.im = b := by simp [w]
    rw [hre_z, him_z, hre_w, him_w] at hcg
    have heq :
        (∫ x in (-R)..R, v (x : ℂ)) -
            (∫ x in (-R)..R, v ((x : ℂ) + Complex.I * (b : ℂ))) +
            Complex.I • (∫ t in (0 : ℝ)..b, v ((R : ℂ) + Complex.I * (t : ℂ))) -
            Complex.I • (∫ t in (0 : ℝ)..b, v ((-R : ℂ) + Complex.I * (t : ℂ))) = 0 := by
      simpa only [ofReal_zero, zero_mul, add_zero, ofReal_neg, mul_comm Complex.I _] using hcg
    rw [← sub_eq_zero, ← heq]
    abel
  have hcomb := ((hlimb.sub (hside id hvert_pos)).add
    (hside Neg.neg (by simpa only [ofReal_neg] using hvert_neg)))
  simp only [sub_zero, add_zero, ofReal_neg] at hcomb
  exact tendsto_nhds_unique hlim₀ (hcomb.congr fun R ↦ (hrect R).symm)

/-- **Horizontal strip contour shifting under uniform strip decay.** Derives the vertical
vanishing condition in `Complex.integral_eq_integral_add_mul_I_of_strip` from a uniform decay
bound `‖v (x + I * t)‖ ≤ g x` (`t ∈ [-y, y]`, `g x → 0` along `cocompact ℝ`). -/
theorem integral_eq_integral_add_mul_I_of_strip_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y b : ℝ} {g : ℝ → ℝ} (hb : b ∈ Icc (-y) y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y})
    (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hintb : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (b : ℂ)))
    (hbound : ∀ x : ℝ, ∀ t ∈ Icc (-y) y, ‖v ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ g x)
    (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    ∫ x : ℝ, v (x : ℂ) = ∫ x : ℝ, v ((x : ℂ) + Complex.I * (b : ℂ)) :=
  have ⟨hp, hn⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_le hb hbound hg
  integral_eq_integral_add_mul_I_of_strip hb hc hd hint₀ hintb hp hn

end ContourShift

/-! ### 2. Exponential Fourier transform decay on a horizontal strip -/

section FourierDecay

private lemma norm_cexp_neg_mul_I_mul_add_mul_I (u x t : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * ((x : ℂ) + Complex.I * (t : ℂ)))‖ =
      Real.exp (u * t) := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (u : ℂ) * ((x : ℂ) + Complex.I * (t : ℂ))).re = u * t := by
    simp [mul_add, mul_re, mul_im, add_re]
  rw [hre]

private lemma integrable_exp_neg_mul_I_smul_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {b : ℝ} (u : ℝ)
    (hintb : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (b : ℂ))) :
    Integrable fun x : ℝ ↦
      Complex.exp (-Complex.I * (u : ℂ) * ((x : ℂ) + Complex.I * (b : ℂ))) •
        v ((x : ℂ) + Complex.I * (b : ℂ)) := by
  refine (hintb.norm.const_mul (Real.exp (u * b))).mono' ?_ ?_
  · have hcexp : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (u : ℂ) * ((x : ℂ) + Complex.I * (b : ℂ))) := by fun_prop
    exact hcexp.aestronglyMeasurable.smul hintb.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_smul, norm_cexp_neg_mul_I_mul_add_mul_I]

private lemma abs_integral_norm_exp_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y b R : ℝ} (hy : 0 ≤ y) (hb : b ∈ Icc (-y) y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (u : ℝ) :
    |∫ t in (0 : ℝ)..b,
        ‖Complex.exp (-Complex.I * (u : ℂ) * ((R : ℂ) + Complex.I * (t : ℂ))) •
          v ((R : ℂ) + Complex.I * (t : ℂ))‖| ≤
      Real.exp (|u| * y) * |∫ t in (0 : ℝ)..b, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖| := by
  have h0_mem : (0 : ℝ) ∈ Icc (-y) y := ⟨neg_nonpos.mpr hy, hy⟩
  have hsub : ∀ t ∈ uIcc 0 b, ((R : ℂ) + Complex.I * (t : ℂ)) ∈ {z : ℂ | |z.im| ≤ y} :=
    fun t ht ↦
      abs_le.mpr ((convex_Icc (-y) y).ordConnected.uIcc_subset h0_mem hb (by simpa using ht))
  have hint : IntervalIntegrable (fun t : ℝ ↦ ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖) volume 0 b :=
    (hc.comp (by fun_prop) hsub).norm.intervalIntegrable
  have hint_f : IntervalIntegrable (fun t : ℝ ↦
      ‖Complex.exp (-Complex.I * (u : ℂ) * ((R : ℂ) + Complex.I * (t : ℂ))) •
        v ((R : ℂ) + Complex.I * (t : ℂ))‖) volume 0 b :=
    (((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * (u : ℂ) * ((R : ℂ) + Complex.I * (t : ℂ)))).continuousOn.smul
      (hc.comp (by fun_prop) hsub)).norm).intervalIntegrable
  have hpt : ∀ t ∈ uIcc 0 b,
      ‖Complex.exp (-Complex.I * (u : ℂ) * ((R : ℂ) + Complex.I * (t : ℂ))) •
          v ((R : ℂ) + Complex.I * (t : ℂ))‖ ≤
        Real.exp (|u| * y) * ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖ := fun t ht ↦ by
    have ht_mem := (convex_Icc (-y) y).ordConnected.uIcc_subset h0_mem hb ht
    rw [norm_smul, norm_cexp_neg_mul_I_mul_add_mul_I]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc u * t ≤ |u * t| := le_abs_self _
      _ = |u| * |t| := abs_mul u t
      _ ≤ |u| * y := mul_le_mul_of_nonneg_left (abs_le.mpr ht_mem) (abs_nonneg u)
  rcases le_total 0 b with hb0 | hb0
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hb0 fun _ _ ↦ norm_nonneg _),
      abs_of_nonneg (intervalIntegral.integral_nonneg hb0 fun _ _ ↦ norm_nonneg _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb0 hint_f (hint.const_mul _) fun t ht ↦
      hpt t (uIcc_of_le hb0 ▸ ht)
  · rw [intervalIntegral.integral_symm b 0, intervalIntegral.integral_symm b 0, abs_neg, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hb0 fun _ _ ↦ norm_nonneg _),
      abs_of_nonneg (intervalIntegral.integral_nonneg hb0 fun _ _ ↦ norm_nonneg _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb0 hint_f.symm (hint.symm.const_mul _) fun t ht ↦
      hpt t (uIcc_of_ge hb0 ▸ ht)

/-- **Shifted-contour bound for `∫ x, exp (-I * u * x) • v x`.** For any `b ∈ [-y, y]` and
frequency `u : ℝ`, shifting onto `ℝ + I * b` bounds its norm by
`(∫ x : ℝ, ‖v (x + I * b)‖) * Real.exp (u * b)`. -/
theorem norm_integral_exp_neg_mul_I_smul_le_of_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y b : ℝ} (hb : b ∈ Icc (-y) y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hintb : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (b : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (b : ℂ))‖) * Real.exp (u * b) := by
  have hy0 : 0 ≤ y := by linarith [hb.1, hb.2]
  let f : ℂ → E := fun z ↦ Complex.exp (-Complex.I * (u : ℂ) * z) • v z
  have hf_cont : ContinuousOn f {z : ℂ | |z.im| ≤ y} :=
    ((by fun_prop : Continuous fun z : ℂ ↦
      Complex.exp (-Complex.I * (u : ℂ) * z)).continuousOn).smul hc
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < y} :=
    ((Differentiable.cexp ((differentiable_const _).mul differentiable_id)).differentiableOn).smul
      hd
  have hf_int₀ : Integrable fun x : ℝ ↦ f (x : ℂ) := by
    simpa [f] using integrable_exp_neg_mul_I_smul_shift (b := 0) u (by simpa using hint₀)
  have hf_intb : Integrable fun x : ℝ ↦ f ((x : ℂ) + Complex.I * (b : ℂ)) :=
    integrable_exp_neg_mul_I_smul_shift u hintb
  have hf_vpos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖f ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ ?_)
      (by simpa using hvert_pos.abs.const_mul (Real.exp (|u| * y)))
    rw [Real.norm_eq_abs]
    exact abs_integral_norm_exp_mul_le hy0 hb hc u
  have hf_vneg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..b, ‖f ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ ?_)
      (by simpa using hvert_neg.abs.const_mul (Real.exp (|u| * y)))
    rw [Real.norm_eq_abs]
    simpa only [ofReal_neg] using abs_integral_norm_exp_mul_le (R := -R) hy0 hb hc u
  have hshift := integral_eq_integral_add_mul_I_of_strip hb hf_cont hf_diff hf_int₀ hf_intb
    hf_vpos hf_vneg
  calc ‖∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖
      = ‖∫ x : ℝ, f ((x : ℂ) + Complex.I * (b : ℂ))‖ := by simpa [f] using congrArg norm hshift
    _ ≤ ∫ x : ℝ, ‖f ((x : ℂ) + Complex.I * (b : ℂ))‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, Real.exp (u * b) * ‖v ((x : ℂ) + Complex.I * (b : ℂ))‖ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [f]; rw [norm_smul, norm_cexp_neg_mul_I_mul_add_mul_I])
    _ = (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (b : ℂ))‖) * Real.exp (u * b) := by
        rw [integral_const_mul, mul_comm]

/-- **Lower-boundary exponential decay in the `exp (-I * u * x)` convention** (decaying for
`u ≥ 0`): shifting to `ℝ - I * y` gives `‖∫ x, exp (-I * u * x) • v x‖ ≤ J₋ * exp (-u * y)`. -/
theorem norm_integral_exp_neg_mul_I_smul_le_lower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) * Real.exp (-u * y) := by
  have hint_neg' : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) := by
    simpa [sub_eq_add_neg, mul_neg] using hint_neg
  simpa [sub_eq_add_neg, mul_neg] using norm_integral_exp_neg_mul_I_smul_le_of_mem_Icc
    ⟨le_rfl, by linarith⟩ hc hd hint₀ hint_neg' hvert_pos hvert_neg u

/-- **Upper-boundary exponential decay in the `exp (-I * u * x)` convention** (decaying for
`u ≤ 0`): shifting to `ℝ + I * y` gives `‖∫ x, exp (-I * u * x) • v x‖ ≤ J₊ * exp (u * y)`. -/
theorem norm_integral_exp_neg_mul_I_smul_le_upper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) * Real.exp (u * y) :=
  norm_integral_exp_neg_mul_I_smul_le_of_mem_Icc ⟨by linarith, le_rfl⟩ hc hd hint₀ hint_pos
    hvert_pos hvert_neg u

/-- **Two-sided exponential decay in the `exp (-I * u * x)` convention:**
`‖∫ x, exp (-I * u * x) • v x‖ ≤ (if 0 ≤ u then J₋ else J₊) * exp (-|u| * y)`. -/
theorem norm_integral_exp_neg_mul_I_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (if 0 ≤ u then ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖
       else ∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) * Real.exp (-|u| * y) := by
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte, abs_of_nonneg hu]
    exact norm_integral_exp_neg_mul_I_smul_le_lower hy hc hd hint₀ hint_neg
      hvert_pos_bot hvert_neg_bot u
  · have hu' : u ≤ 0 := le_of_not_ge hu
    simp only [hu, ↓reduceIte, abs_of_nonpos hu', neg_neg]
    exact norm_integral_exp_neg_mul_I_smul_le_upper hy hc hd hint₀ hint_pos
      hvert_pos_top hvert_neg_top u

/-- **Upper-boundary exponential decay in the `exp (I * u * x)` convention** (decaying for
`u ≥ 0`): shifting to `ℝ + I * y` gives `‖∫ x, exp (I * u * x) • v x‖ ≤ J₊ * exp (-u * y)`. -/
theorem norm_integral_exp_mul_I_smul_le_upper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) * Real.exp (-u * y) := by
  simpa [ofReal_neg, neg_mul] using
    norm_integral_exp_neg_mul_I_smul_le_upper hy hc hd hint₀ hint_pos hvert_pos hvert_neg (-u)

/-- **Lower-boundary exponential decay in the `exp (I * u * x)` convention** (decaying for
`u ≤ 0`): shifting to `ℝ - I * y` gives `‖∫ x, exp (I * u * x) • v x‖ ≤ J₋ * exp (u * y)`. -/
theorem norm_integral_exp_mul_I_smul_le_lower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) * Real.exp (u * y) := by
  simpa [ofReal_neg, neg_mul] using
    norm_integral_exp_neg_mul_I_smul_le_lower hy hc hd hint₀ hint_neg hvert_pos hvert_neg (-u)

/-- **Two-sided exponential decay in the `exp (I * u * x)` convention:**
`‖∫ x, exp (I * u * x) • v x‖ ≤ (if 0 ≤ u then J₊ else J₋) * exp (-|u| * y)`. -/
theorem norm_integral_exp_mul_I_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) • v (x : ℂ)‖ ≤
      (if 0 ≤ u then ∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖
       else ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) * Real.exp (-|u| * y) := by
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte, abs_of_nonneg hu]
    exact norm_integral_exp_mul_I_smul_le_upper hy hc hd hint₀ hint_pos
      hvert_pos_top hvert_neg_top u
  · have hu' : u ≤ 0 := le_of_not_ge hu
    simp only [hu, ↓reduceIte, abs_of_nonpos hu', neg_neg]
    exact norm_integral_exp_mul_I_smul_le_lower hy hc hd hint₀ hint_neg
      hvert_pos_bot hvert_neg_bot u

/-- **Two-sided `ℂ`-valued exponential decay in the `v x * exp (-I * u * x)` convention.** -/
theorem norm_integral_mul_exp_neg_mul_I_le {v : ℂ → ℂ} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, v (x : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ))‖ ≤
      (if 0 ≤ u then ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖
       else ∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) * Real.exp (-|u| * y) := by
  simpa only [smul_eq_mul, mul_comm (Complex.exp _)] using
    norm_integral_exp_neg_mul_I_smul_le hy hc hd hint₀ hint_pos hint_neg
      hvert_pos_top hvert_neg_top hvert_pos_bot hvert_neg_bot u

/-- **Two-sided `ℂ`-valued exponential decay in the `v x * exp (I * u * x)` convention.** -/
theorem norm_integral_mul_exp_mul_I_le {v : ℂ → ℂ} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (u : ℝ) :
    ‖∫ x : ℝ, v (x : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ ≤
      (if 0 ≤ u then ∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖
       else ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) * Real.exp (-|u| * y) := by
  simpa only [smul_eq_mul, mul_comm (Complex.exp _)] using
    norm_integral_exp_mul_I_smul_le hy hc hd hint₀ hint_pos hint_neg
      hvert_pos_top hvert_neg_top hvert_pos_bot hvert_neg_bot u

private lemma fourier_ofReal_eq_integral_exp_neg_mul_I {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v : ℂ → E) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ v (x : ℂ)) ξ =
      ∫ x : ℝ, Complex.exp (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) • v (x : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [show (↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I =
      -Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]

/-- **Lower-boundary exponential decay for Mathlib's `𝓕` (`Real.fourierIntegral`):**
`‖𝓕 (fun x ↦ v x) ξ‖ ≤ (∫ x, ‖v (x - I * y)‖) * exp (-2 * π * ξ * y)` (decaying for `0 ≤ ξ`). -/
theorem norm_fourier_le_of_strip_lower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ v (x : ℂ)) ξ‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) * Real.exp (-(2 * Real.pi * ξ * y)) := by
  rw [fourier_ofReal_eq_integral_exp_neg_mul_I]
  simpa [neg_mul] using norm_integral_exp_neg_mul_I_smul_le_lower hy hc hd hint₀ hint_neg
    hvert_pos hvert_neg (2 * Real.pi * ξ)

/-- **Upper-boundary exponential decay for Mathlib's `𝓕` (`Real.fourierIntegral`):**
`‖𝓕 (fun x ↦ v x) ξ‖ ≤ (∫ x, ‖v (x + I * y)‖) * exp (2 * π * ξ * y)` (decaying for `ξ ≤ 0`). -/
theorem norm_fourier_le_of_strip_upper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hvert_pos : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ v (x : ℂ)) ξ‖ ≤
      (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) * Real.exp (2 * Real.pi * ξ * y) := by
  rw [fourier_ofReal_eq_integral_exp_neg_mul_I]
  exact norm_integral_exp_neg_mul_I_smul_le_upper hy hc hd hint₀ hint_pos hvert_pos hvert_neg
    (2 * Real.pi * ξ)

/-- **Two-sided exponential decay for Mathlib's `𝓕`:**
`‖𝓕 (fun x ↦ v x) ξ‖ ≤ (if 0 ≤ ξ then J₋ else J₊) * exp (-2 * π * |ξ| * y)`. -/
theorem norm_fourier_le_of_strip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ v (x : ℂ)) ξ‖ ≤
      (if 0 ≤ ξ then ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖
       else ∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) *
        Real.exp (-(2 * Real.pi * |ξ| * y)) := by
  by_cases hξ : 0 ≤ ξ
  · simp only [hξ, ↓reduceIte, abs_of_nonneg hξ]
    exact norm_fourier_le_of_strip_lower hy hc hd hint₀ hint_neg hvert_pos_bot hvert_neg_bot ξ
  · have hξ' : ξ ≤ 0 := le_of_not_ge hξ
    simp only [hξ, ↓reduceIte, abs_of_nonpos hξ']
    rw [show -(2 * Real.pi * -ξ * y) = 2 * Real.pi * ξ * y by ring]
    exact norm_fourier_le_of_strip_upper hy hc hd hint₀ hint_pos hvert_pos_top hvert_neg_top ξ

/-- **Symmetric exponential decay for Mathlib's `𝓕`:**
`‖𝓕 (fun x ↦ v x) ξ‖ ≤ max J₊ J₋ * exp (-2 * π * |ξ| * y)`. -/
theorem norm_fourier_le_max_of_strip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : ℂ → E} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y}) (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ v (x : ℂ)) ξ‖ ≤
      max (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖)
          (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) *
        Real.exp (-(2 * Real.pi * |ξ| * y)) := by
  refine (norm_fourier_le_of_strip hy hc hd hint₀ hint_pos hint_neg hvert_pos_top hvert_neg_top
    hvert_pos_bot hvert_neg_bot ξ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]

end FourierDecay

/-! ### 3. Trefethen--Weideman exponential trapezoidal quadrature bound -/

section TrapezoidalRule

private lemma isBigO_comp_mul_left_rpow {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {h b : ℝ} (hh : 0 < h) (hf : f =O[cocompact ℝ] (|·| ^ (-b))) :
    (fun x : ℝ ↦ f (h * x)) =O[cocompact ℝ] (|·| ^ (-b)) := by
  have htend : Tendsto (fun x : ℝ ↦ h * x) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ h hh.ne').toCocompactMap.cocompact_tendsto'
  refine (hf.comp_tendsto htend).trans
    (IsBigO.of_bound (h ^ (-b)) (Eventually.of_forall fun x ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    abs_mul, abs_of_pos hh, Real.mul_rpow hh.le (abs_nonneg x)]

private lemma integrable_of_continuous_of_isBigO_rpow {f : ℝ → ℂ} {b : ℝ}
    (hc : Continuous f) (hb : 1 < b) (hf : f =O[cocompact ℝ] (|·| ^ (-b))) :
    Integrable f := by
  let fC : C(ℝ, ℂ) := ⟨f, hc⟩
  exact Real.integrable_of_summable_norm_Icc (f := fC) <|
    summable_of_isBigO (Real.summable_abs_int_rpow hb)
      ((isBigO_norm_restrict_cocompact fC (zero_lt_one.trans hb) hf
        ⟨Icc 0 1, isCompact_Icc⟩).comp_tendsto Int.tendsto_coe_cofinite)

/-- **Absolute summability of the trapezoidal samples.** If `v : ℂ → ℂ` satisfies
`(fun x : ℝ ↦ v (x : ℂ)) =O[cocompact ℝ] (|·| ^ (-b))` with `1 < b`, then `k ↦ v (k * h)` is
summable over `ℤ` for every `h > 0`. -/
theorem summable_comp_int_mul_of_isBigO_rpow {v : ℂ → ℂ} {h b : ℝ} (hh : 0 < h) (hb : 1 < b)
    (hbigO : (fun x : ℝ ↦ v (x : ℂ)) =O[cocompact ℝ] (|·| ^ (-b))) :
    Summable fun k : ℤ ↦ v ((k : ℂ) * (h : ℂ)) := by
  have hg := isBigO_comp_mul_left_rpow hh hbigO
  refine summable_of_isBigO (Real.summable_abs_int_rpow hb) ?_
  simpa only [Function.comp_def, ofReal_mul, ofReal_intCast, mul_comm (h : ℂ)] using
    hg.comp_tendsto Int.tendsto_coe_cofinite

private lemma fourier_comp_mul_left_eq {v : ℂ → ℂ} {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ v (((h * x : ℝ) : ℂ))) ξ =
      (h : ℂ)⁻¹ * 𝓕 (fun t : ℝ ↦ v (t : ℂ)) (ξ / h) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun x : ℝ ↦
      Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • v (((h * x : ℝ) : ℂ))) =
      fun x : ℝ ↦
        Complex.exp (((-2 * Real.pi * (h * x) * (ξ / h) : ℝ) : ℂ) * Complex.I) •
          v (((h * x : ℝ) : ℂ)) := by
    ext x; congr 3; field_simp [hh.ne']
  rw [heq]
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (((-2 * Real.pi * t * (ξ / h) : ℝ) : ℂ) * Complex.I) • v (t : ℂ)) h
  rw [hsub, abs_of_pos (inv_pos.mpr hh), Complex.real_smul, ofReal_inv]

private lemma tsum_succ_exp_neg_eq (a : ℝ) (ha : 0 < a) :
    (∑' k : ℕ, Real.exp (-a * ((k + 1 : ℕ) : ℝ))) = (Real.exp a - 1)⁻¹ := by
  let q : ℝ := Real.exp (-a)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hterm : (fun k : ℕ ↦ Real.exp (-a * ((k + 1 : ℕ) : ℝ))) = fun k : ℕ ↦ q ^ k * q := by
    ext k; dsimp only [q]; rw [← pow_succ, ← Real.exp_nat_mul]; congr 1; ring
  rw [hterm, tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  have hexp_pos : 0 < Real.exp a := Real.exp_pos a
  have hne1 : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hne2 : Real.exp a - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
  dsimp only [q]; rw [Real.exp_neg]; field_simp [hexp_pos.ne', hne1, hne2]

private lemma summable_exp_neg_mul_succ {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ ↦ Real.exp (-a * ((k + 1 : ℕ) : ℝ)) := by
  have h1 := (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).mul_right (Real.exp (-a))
  exact h1.congr fun k ↦ by rw [← pow_succ, ← Real.exp_nat_mul]; congr 1; ring

private lemma norm_mul_tsum_fourier_tail_le {h a J : ℝ} (hh : 0 < h) (ha : 0 < a)
    {f : ℕ → ℂ} (hgeom : Summable fun k : ℕ ↦ Real.exp (-a * ((k + 1 : ℕ) : ℝ)))
    (hsum : Summable fun k : ℕ ↦ ‖f k‖)
    (hb : ∀ k : ℕ, ‖f k‖ ≤ (J / h) * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) :
    ‖(h : ℂ) * ∑' k : ℕ, f k‖ ≤ J * (Real.exp a - 1)⁻¹ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  calc h * ‖∑' k : ℕ, f k‖ ≤ h * ∑' k : ℕ, ‖f k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) hh.le
    _ ≤ h * ∑' k : ℕ, (J / h) * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hb (hgeom.mul_left _)) hh.le
    _ = J * ∑' k : ℕ, Real.exp (-a * ((k + 1 : ℕ) : ℝ)) := by
        rw [tsum_mul_left]; field_simp [hh.ne']
    _ = J * (Real.exp a - 1)⁻¹ := by rw [tsum_succ_exp_neg_eq a ha]

/-- **Trefethen--Weideman exponential trapezoidal quadrature bound.**
Let `v : ℂ → ℂ` be continuous on `{z : ℂ | |z.im| ≤ y}` and complex differentiable on
`{z : ℂ | |z.im| < y}` (`y > 0`), with `x ↦ v (x : ℂ)` decaying as `O(|x| ^ (-b))` (`b > 1`),
integrable boundary traces `x ↦ v (x ± I * y)`, and vanishing vertical side integrals as
`R → +∞`. Then for every step size `h > 0`,
`‖h * ∑' k : ℤ, v (k * h) - ∫ x : ℝ, v x‖ ≤ (J₊ + J₋) / (Real.exp (2 * π * y / h) - 1)`,
where `J₊ = ∫ x : ℝ, ‖v (x + I * y)‖` and `J₋ = ∫ x : ℝ, ‖v (x - I * y)‖`. -/
theorem norm_mul_tsum_sub_integral_le_of_strip {v : ℂ → ℂ} {y h b : ℝ} (hy : 0 < y) (hh : 0 < h)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y})
    (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hb : 1 < b) (hbigO : (fun x : ℝ ↦ v (x : ℂ)) =O[cocompact ℝ] (|·| ^ (-b)))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0)) :
    ‖(h : ℂ) * (∑' k : ℤ, v ((k : ℂ) * (h : ℂ))) - ∫ x : ℝ, v (x : ℂ)‖ ≤
      ((∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) +
        ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) /
          (Real.exp (2 * Real.pi * y / h) - 1) := by
  let g : ℝ → ℂ := fun x ↦ v (((h * x : ℝ) : ℂ))
  have hv_cont : Continuous fun x : ℝ ↦ v (x : ℂ) :=
    hc.comp_continuous Complex.continuous_ofReal fun x ↦ by simp [hy.le]
  have hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ) :=
    integrable_of_continuous_of_isBigO_rpow hv_cont hb hbigO
  have hg_cont : Continuous g :=
    hc.comp_continuous (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      fun x ↦ by simp [hy.le]
  have hg_bigO : g =O[cocompact ℝ] (|·| ^ (-b)) := isBigO_comp_mul_left_rpow hh hbigO
  let Jp : ℝ := ∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖
  let Jm : ℝ := ∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖
  let a : ℝ := 2 * Real.pi * y / h
  have ha : 0 < a := by positivity
  let Fℤ : ℤ → ℂ := fun n ↦ 𝓕 g (n : ℝ)
  have hbound_pos : ∀ k : ℕ, ‖Fℤ (k + 1 : ℤ)‖ ≤ (Jm / h) * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) := by
    intro k
    dsimp only [Fℤ]
    rw [show ((k + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
      fourier_comp_mul_left_eq hh, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
    have hF := norm_fourier_le_of_strip_lower hy.le hc hd hint₀ hint_neg
      hvert_pos_bot hvert_neg_bot (((k + 1 : ℕ) : ℝ) / h)
    have hexp : -(2 * Real.pi * (((k + 1 : ℕ) : ℝ) / h) * y) = -a * ((k + 1 : ℕ) : ℝ) := by
      dsimp only [a]; ring
    rw [hexp] at hF
    calc h⁻¹ * ‖𝓕 (fun t : ℝ ↦ v (t : ℂ)) (((k + 1 : ℕ) : ℝ) / h)‖
        ≤ h⁻¹ * (Jm * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hh.le)
      _ = (Jm / h) * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) := by ring
  have hbound_neg :
      ∀ k : ℕ, ‖Fℤ (-(k + 1 : ℤ))‖ ≤ (Jp / h) * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) := by
    intro k
    dsimp only [Fℤ]
    rw [show ((-(k + 1 : ℤ) : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) by push_cast; rfl,
      fourier_comp_mul_left_eq hh, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
    have hF := norm_fourier_le_of_strip_upper hy.le hc hd hint₀ hint_pos
      hvert_pos_top hvert_neg_top (-((k + 1 : ℕ) : ℝ) / h)
    have hexp : 2 * Real.pi * (-((k + 1 : ℕ) : ℝ) / h) * y = -a * ((k + 1 : ℕ) : ℝ) := by
      dsimp only [a]; ring
    rw [hexp] at hF
    calc h⁻¹ * ‖𝓕 (fun t : ℝ ↦ v (t : ℂ)) (-((k + 1 : ℕ) : ℝ) / h)‖
        ≤ h⁻¹ * (Jp * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
          simpa [neg_div] using hF
      _ = (Jp / h) * Real.exp (-a * ((k + 1 : ℕ) : ℝ)) := by ring
  have hgeom := summable_exp_neg_mul_succ ha
  have hsum_pos_norm : Summable fun k : ℕ ↦ ‖Fℤ (k + 1 : ℤ)‖ :=
    (hgeom.mul_left (Jm / h)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_pos
  have hsum_neg_norm : Summable fun k : ℕ ↦ ‖Fℤ (-(k + 1 : ℤ))‖ :=
    (hgeom.mul_left (Jp / h)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_neg
  have hsum_Fg : Summable Fℤ :=
    Summable.of_nat_of_neg_add_one
      ((summable_nat_add_iff 1).mp (by simpa using hsum_pos_norm.of_norm))
      hsum_neg_norm.of_norm
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hg_cont hb hg_bigO hsum_Fg 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
  have hsplit := tsum_of_add_one_of_neg_add_one hsum_pos_norm.of_norm hsum_neg_norm.of_norm
  have hFg0 : Fℤ 0 = (h : ℂ)⁻¹ * ∫ x : ℝ, v (x : ℂ) := by
    dsimp only [Fℤ]
    rw [Int.cast_zero, fourier_comp_mul_left_eq hh, zero_div,
      Real.fourier_real_eq_integral_exp_smul]
    simp
  have hlhs_sum : (∑' k : ℤ, v ((k : ℂ) * (h : ℂ))) = ∑' n : ℤ, Fℤ n := by
    refine Eq.trans ?_ hpois
    exact tsum_congr fun k ↦ by simp only [g, ofReal_mul, ofReal_intCast, mul_comm (h : ℂ)]
  set Spos : ℂ := ∑' k : ℕ, Fℤ (k + 1 : ℤ)
  set Sneg : ℂ := ∑' k : ℕ, Fℤ (-(k + 1 : ℤ))
  have hdiff :
      (h : ℂ) * (∑' k : ℤ, v ((k : ℂ) * (h : ℂ))) - ∫ x : ℝ, v (x : ℂ) =
        (h : ℂ) * Spos + (h : ℂ) * Sneg := by
    have hh_ne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    rw [hlhs_sum, hsplit, hFg0, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul]
    ring
  rw [hdiff]
  have hpos_le := norm_mul_tsum_fourier_tail_le hh ha hgeom hsum_pos_norm hbound_pos
  have hneg_le := norm_mul_tsum_fourier_tail_le hh ha hgeom hsum_neg_norm hbound_neg
  calc ‖(h : ℂ) * Spos + (h : ℂ) * Sneg‖ ≤ ‖(h : ℂ) * Spos‖ + ‖(h : ℂ) * Sneg‖ := norm_add_le _ _
    _ ≤ Jm * (Real.exp a - 1)⁻¹ + Jp * (Real.exp a - 1)⁻¹ := add_le_add hpos_le hneg_le
    _ = (Jp + Jm) / (Real.exp a - 1) := by rw [div_eq_mul_inv]; ring

/-- **Trefethen--Weideman exponential trapezoidal quadrature bound (upper-bound constants).**
Variant of `Complex.norm_mul_tsum_sub_integral_le_of_strip` accepting any constants `J₊` and `J₋`
majorizing the boundary $L^1$ norms `∫ x, ‖v (x ± I * y)‖`. -/
theorem norm_mul_tsum_sub_integral_le_of_strip_le {v : ℂ → ℂ} {y h b Jp Jm : ℝ}
    (hy : 0 < y) (hh : 0 < h)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y})
    (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hb : 1 < b) (hbigO : (fun x : ℝ ↦ v (x : ℂ)) =O[cocompact ℝ] (|·| ^ (-b)))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hJp : (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) ≤ Jp)
    (hJm : (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) ≤ Jm)
    (hvert_pos_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_neg_top : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
      atTop (𝓝 0))
    (hvert_pos_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0))
    (hvert_neg_bot :
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖v ((-R : ℂ) + Complex.I * (t : ℂ))‖)
        atTop (𝓝 0)) :
    ‖(h : ℂ) * (∑' k : ℤ, v ((k : ℂ) * (h : ℂ))) - ∫ x : ℝ, v (x : ℂ)‖ ≤
      (Jp + Jm) / (Real.exp (2 * Real.pi * y / h) - 1) := by
  refine (norm_mul_tsum_sub_integral_le_of_strip hy hh hc hd hb hbigO hint_pos hint_neg
    hvert_pos_top hvert_neg_top hvert_pos_bot hvert_neg_bot).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add hJp hJm)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

/-- **Trefethen--Weideman exponential trapezoidal quadrature bound (uniform strip decay).**
Derives the four vertical vanishing limits in `Complex.norm_mul_tsum_sub_integral_le_of_strip_le`
from a uniform bound `‖v (x + I * t)‖ ≤ g x` (`t ∈ [-y, y]`, `g x → 0` along `cocompact ℝ`). -/
theorem norm_mul_tsum_sub_integral_le_of_strip_decay {v : ℂ → ℂ} {y h b Jp Jm : ℝ} {g : ℝ → ℝ}
    (hy : 0 < y) (hh : 0 < h)
    (hc : ContinuousOn v {z : ℂ | |z.im| ≤ y})
    (hd : DifferentiableOn ℂ v {z : ℂ | |z.im| < y})
    (hb : 1 < b) (hbigO : (fun x : ℝ ↦ v (x : ℂ)) =O[cocompact ℝ] (|·| ^ (-b)))
    (hint_pos : Integrable fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ)))
    (hint_neg : Integrable fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ)))
    (hJp : (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) ≤ Jp)
    (hJm : (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) ≤ Jm)
    (hbound : ∀ x : ℝ, ∀ t ∈ Icc (-y) y, ‖v ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ g x)
    (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    ‖(h : ℂ) * (∑' k : ℤ, v ((k : ℂ) * (h : ℂ))) - ∫ x : ℝ, v (x : ℂ)‖ ≤
      (Jp + Jm) / (Real.exp (2 * Real.pi * y / h) - 1) := by
  have ⟨hpt, hnt⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_le
    (b := y) ⟨by linarith, le_rfl⟩ hbound hg
  have ⟨hpb, hnb⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_le
    (b := -y) ⟨le_rfl, by linarith⟩ hbound hg
  exact norm_mul_tsum_sub_integral_le_of_strip_le hy hh hc hd hb hbigO hint_pos hint_neg
    hJp hJm hpt hnt hpb hnb

end TrapezoidalRule

/-! ### 4. Positive Gaussian witness and rational pole sharpness witness -/

section Witnesses

private lemma norm_cexp_neg_sq_div_two_add_mul_I (x t : ℝ) :
    ‖Complex.exp (-((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 / 2)‖ =
      Real.exp (t ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
  rw [Complex.norm_exp]
  have hre : (-((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 / 2).re = t ^ 2 / 2 - x ^ 2 / 2 := by
    simp [sq, mul_add, add_mul, div_eq_mul_inv]; ring
  rw [hre, sub_eq_add_neg, Real.exp_add]

private lemma integrable_cexp_neg_sq_div_two_add_mul_I (t : ℝ) :
    Integrable fun x : ℝ ↦ Complex.exp (-((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 / 2) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.exp (t ^ 2 / 2))).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_cexp_neg_sq_div_two_add_mul_I, show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) by ring]

private lemma isBigO_cexp_neg_sq_div_two_rpow_neg_two :
    (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (-1 : ℝ) 1)] with x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (by subst h; norm_num)
  have hnorm : ‖Complex.exp (-(x : ℂ) ^ 2 / 2)‖ = Real.exp (-(x ^ 2 / 2)) := by
    rw [Complex.norm_exp]; simp [sq, div_eq_mul_inv]
  rw [hnorm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs, Real.exp_neg]
  have hle : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  calc (Real.exp (x ^ 2 / 2))⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hle
    _ = 2 * (x ^ 2)⁻¹ := by ring

private lemma tendsto_exp_neg_half_sq_cocompact :
    Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨?_, tendsto_pow_atTop (by decide : 2 ≠ 0)⟩
    simpa only [Function.comp_def, neg_sq] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
      fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ext x; ring_nf
  rw [heq]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (by norm_num : (-(1 / 2 : ℝ)) < 0) hsq)

/-- **Exact Gaussian boundary $L^1$ norm on a shifted horizontal line:**
`∫ x : ℝ, ‖Complex.exp (-(x + I * y) ^ 2 / 2)‖ = Real.sqrt (2 * π) * Real.exp (y ^ 2 / 2)`. -/
theorem integral_norm_cexp_neg_sq_div_two_add_mul_I (y : ℝ) :
    ∫ x : ℝ, ‖Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 / 2)‖ =
      Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2) := by
  simp_rw [norm_cexp_neg_sq_div_two_add_mul_I, integral_const_mul,
    show ∀ x : ℝ, -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 from fun x ↦ by ring,
    integral_gaussian (1 / 2), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, mul_comm]

private lemma gaussian_strip_bounds {y : ℝ} (hy : 0 ≤ y) :
    let v : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2 / 2)
    Differentiable ℂ v ∧
      (∀ x : ℝ, ∀ t ∈ Icc (-y) y,
        ‖v ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ Real.exp (y ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) ∧
      Integrable (fun x : ℝ ↦ v ((x : ℂ) + Complex.I * (y : ℂ))) ∧
      Integrable (fun x : ℝ ↦ v ((x : ℂ) - Complex.I * (y : ℂ))) ∧
      (∫ x : ℝ, ‖v ((x : ℂ) + Complex.I * (y : ℂ))‖) =
        Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2) ∧
      (∫ x : ℝ, ‖v ((x : ℂ) - Complex.I * (y : ℂ))‖) =
        Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2) := by
  refine ⟨((differentiable_pow 2).neg.div_const 2).cexp, fun x t ht ↦ ?_,
    integrable_cexp_neg_sq_div_two_add_mul_I y,
    by simpa [sub_eq_add_neg, mul_neg] using integrable_cexp_neg_sq_div_two_add_mul_I (-y),
    integral_norm_cexp_neg_sq_div_two_add_mul_I y, ?_⟩
  · dsimp only
    rw [norm_cexp_neg_sq_div_two_add_mul_I]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have habs : |t| ≤ |y| := (abs_le.mpr ht).trans_eq (abs_of_nonneg hy).symm
    have ht_sq : t ^ 2 ≤ y ^ 2 := sq_le_sq.mpr habs
    linarith
  · have heq : (fun x : ℝ ↦ ‖Complex.exp (-((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 / 2)‖) =
        fun x : ℝ ↦ ‖Complex.exp (-((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) ^ 2 / 2)‖ := by
      ext x; simp [sub_eq_add_neg, mul_neg]
    rw [heq, integral_norm_cexp_neg_sq_div_two_add_mul_I (-y), neg_sq]

/-- **Positive Gaussian witness for the Trefethen--Weideman trapezoidal bound:** for every `h > 0`
and `y > 0`, `|h * ∑' k : ℤ, Real.exp (-(k * h) ^ 2 / 2) - Real.sqrt (2 * π)|` is at most
`2 * Real.sqrt (2 * π) * Real.exp (y ^ 2 / 2) / (Real.exp (2 * π * y / h) - 1)`. -/
theorem abs_trapezoidal_gaussian_le {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    |h * (∑' k : ℤ, Real.exp (-(((k : ℝ) * h) ^ 2 / 2))) - Real.sqrt (2 * Real.pi)| ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2) /
        (Real.exp (2 * Real.pi * y / h) - 1) := by
  let v : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2 / 2)
  obtain ⟨hv_diff, hbound, hint_pos, hint_neg, hJp, hJm⟩ := gaussian_strip_bounds hy.le
  have hg_lim : Tendsto (fun x : ℝ ↦ Real.exp (y ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_exp_neg_half_sq_cocompact.const_mul (Real.exp (y ^ 2 / 2))
  have hquad := norm_mul_tsum_sub_integral_le_of_strip_decay hy hh hv_diff.continuous.continuousOn
    hv_diff.differentiableOn one_lt_two isBigO_cexp_neg_sq_div_two_rpow_neg_two
    hint_pos hint_neg hJp.le hJm.le hbound hg_lim
  have htsum_eq : (∑' k : ℤ, v ((k : ℂ) * (h : ℂ))) =
      ((∑' k : ℤ, Real.exp (-(((k : ℝ) * h) ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k ↦ by dsimp only [v]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hint_eq : ∫ x : ℝ, v (x : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hre_fn : (fun x : ℝ ↦ v (x : ℂ)) = fun x : ℝ ↦ (Real.exp (-(1 / 2 : ℝ) * x ^ 2) : ℂ) := by
      ext x; dsimp only [v]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hre_fn, integral_complex_ofReal, integral_gaussian (1 / 2)]
    congr 2; ring
  rw [htsum_eq, hint_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hquad
  refine hquad.trans_eq ?_; ring

/-- **Positive Gaussian witness for exponential Fourier decay:** for every `y ≥ 0` and `ξ : ℝ`,
`‖𝓕 (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)) ξ‖ ≤
  Real.sqrt (2 * π) * Real.exp (y ^ 2 / 2) * Real.exp (-2 * π * |ξ| * y)`. -/
theorem norm_fourier_gaussian_le {y : ℝ} (hy : 0 ≤ y) (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)) ξ‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2) * Real.exp (-(2 * Real.pi * |ξ| * y)) := by
  let v : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2 / 2)
  obtain ⟨hv_diff, hbound, hint_pos, hint_neg, hJp, hJm⟩ := gaussian_strip_bounds hy
  have hint₀ : Integrable fun x : ℝ ↦ v (x : ℂ) := by
    simpa [v] using integrable_cexp_neg_sq_div_two_add_mul_I 0
  have hg_lim : Tendsto (fun x : ℝ ↦ Real.exp (y ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_half_sq_cocompact.const_mul (Real.exp (y ^ 2 / 2))
  have ⟨hpt, hnt⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_le (v := v)
    (b := y) ⟨by linarith, le_rfl⟩ hbound hg_lim
  have ⟨hpb, hnb⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_le (v := v)
    (b := -y) ⟨le_rfl, by linarith⟩ hbound hg_lim
  have hdec := norm_fourier_le_max_of_strip hy hv_diff.continuous.continuousOn
    hv_diff.differentiableOn hint₀ hint_pos hint_neg hpt hnt hpb hnb ξ
  simpa [v, hJp, hJm] using hdec

/-- **Sharpness witness pole failure (continuity):** `z ↦ (z ^ 2 + 1)⁻¹` is not continuous at
`Complex.I`, which lies inside `{z : ℂ | |z.im| < y}` whenever `1 < y`. -/
theorem not_continuousAt_inv_sq_add_one_I :
    ¬ ContinuousAt (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) Complex.I := by
  intro hc
  have hlim : Tendsto (fun t : ℝ ↦ (((1 + t : ℝ) : ℂ) * Complex.I)) (𝓝[≠] 0) (𝓝 Complex.I) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      continuous_const).tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
  have hcomp := (hc.tendsto.comp hlim).norm
  have hval : ‖(Complex.I ^ 2 + 1)⁻¹‖ = 0 := by simp
  rw [hval] at hcomp
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, (1 : ℝ) ≤ ‖((((1 + t : ℝ) : ℂ) * Complex.I) ^ 2 + 1)⁻¹‖ := by
    have hmem : ({0} : Set ℝ)ᶜ ∩ Set.Ioo (-1 / 3 : ℝ) (1 / 3) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem_nhdsWithin _
        (Ioo_mem_nhds (by norm_num : (-1 / 3 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [hmem] with t ⟨ht0, ht⟩
    have hne : t ≠ 0 := ht0
    have halg : (((1 + t : ℝ) : ℂ) * Complex.I) ^ 2 + 1 = -(((t * (2 + t) : ℝ) : ℂ)) := by
      simp [Complex.ext_iff, sq]; ring
    rw [halg, norm_inv, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < |t * (2 + t)| := abs_pos.mpr (mul_ne_zero hne (by linarith [ht.1]))
    have hlt : |t * (2 + t)| < 1 := by
      rw [abs_mul]
      have ht1 : |t| < 1 / 3 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht2 : |2 + t| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith [abs_nonneg t, abs_nonneg (2 + t)]
    exact (one_le_inv₀ hpos).mpr hlt.le
  have hle0 := ge_of_tendsto hcomp hbound
  linarith

/-- **Sharpness witness pole failure (differentiability):** `z ↦ (z ^ 2 + 1)⁻¹` is not complex
differentiable at `Complex.I`. -/
theorem not_differentiableAt_inv_sq_add_one_I :
    ¬ DifferentiableAt ℂ (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) Complex.I :=
  fun hd ↦ not_continuousAt_inv_sq_add_one_I hd.continuousAt

private lemma integrable_inv_sq_add_const_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun x : ℝ ↦ (x ^ 2 + a ^ 2)⁻¹ := by
  let c : ℝ := min 1 (a ^ 2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos ha)
  refine (integrable_inv_one_add_sq.const_mul c⁻¹).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  have hden : c * (1 + x ^ 2) ≤ x ^ 2 + a ^ 2 := by
    have h1 : c ≤ 1 := min_le_left _ _; have h2 : c ≤ a ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg x]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact (inv_anti₀ (mul_pos hc (by positivity)) hden).trans_eq (mul_inv _ _)

private lemma integral_div_sq_add_const_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, a / (x ^ 2 + a ^ 2) = Real.pi := by
  have heq : (fun x : ℝ ↦ a / (x ^ 2 + a ^ 2)) =
      fun x : ℝ ↦ a⁻¹ * (1 + (a⁻¹ * x) ^ 2)⁻¹ := by ext x; field_simp [ha.ne']; ring
  rw [heq, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) a⁻¹
  rw [inv_inv, abs_of_pos ha, smul_eq_mul, integral_univ_inv_one_add_sq] at hcomp
  rw [hcomp]; field_simp [ha.ne']

private lemma integral_inv_sq_add_const_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (x ^ 2 + a ^ 2)⁻¹ = Real.pi / a := by
  have heq : (fun x : ℝ ↦ (x ^ 2 + a ^ 2)⁻¹) = fun x : ℝ ↦ a⁻¹ * (a / (x ^ 2 + a ^ 2)) := by
    ext x; field_simp [ha.ne']
  rw [heq, integral_const_mul, integral_div_sq_add_const_sq ha, div_eq_mul_inv, mul_comm]

private lemma integrable_odd_lorentzian_diff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Integrable fun x : ℝ ↦ x / (x ^ 2 + a ^ 2) - x / (x ^ 2 + c ^ 2) := by
  let m : ℝ := min 1 (min (a ^ 2) (c ^ 2))
  have hm : 0 < m := lt_min zero_lt_one (lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hc))
  let C : ℝ := |c ^ 2 - a ^ 2| / (2 * m ^ 2)
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  have heq : x / (x ^ 2 + a ^ 2) - x / (x ^ 2 + c ^ 2) =
      (c ^ 2 - a ^ 2) * x / ((x ^ 2 + a ^ 2) * (x ^ 2 + c ^ 2)) := by
    field_simp [show x ^ 2 + a ^ 2 ≠ 0 by positivity, show x ^ 2 + c ^ 2 ≠ 0 by positivity]; ring
  rw [heq, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (mul_pos (by positivity : 0 < x ^ 2 + a ^ 2) (by positivity : 0 < x ^ 2 + c ^ 2))]
  have hx_le : |x| ≤ (1 + x ^ 2) / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h1 : m * (1 + x ^ 2) ≤ x ^ 2 + a ^ 2 := by
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ a ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [sq_nonneg x]
  have h2 : m * (1 + x ^ 2) ≤ x ^ 2 + c ^ 2 := by
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ c ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [sq_nonneg x]
  have hden : m ^ 2 * (1 + x ^ 2) ^ 2 ≤ (x ^ 2 + a ^ 2) * (x ^ 2 + c ^ 2) := by
    nlinarith [mul_le_mul h1 h2 (mul_nonneg hm.le (by positivity)) (by positivity)]
  calc |c ^ 2 - a ^ 2| * |x| / ((x ^ 2 + a ^ 2) * (x ^ 2 + c ^ 2))
      ≤ |c ^ 2 - a ^ 2| * ((1 + x ^ 2) / 2) / (m ^ 2 * (1 + x ^ 2) ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx_le (abs_nonneg _))
          (mul_pos (sq_pos_of_pos hm) (by positivity)) hden
    _ = C * (1 + x ^ 2)⁻¹ := by
        dsimp only [C]; field_simp [hm.ne', show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]

private lemma inv_ofReal_add_I_mul (x r : ℝ) (hr : r ≠ 0) :
    ((x : ℂ) + Complex.I * (r : ℂ))⁻¹ =
      ((x : ℂ) - Complex.I * (r : ℂ)) / ((x ^ 2 + r ^ 2 : ℝ) : ℂ) := by
  have hne : (x : ℂ) + Complex.I * (r : ℂ) ≠ 0 := fun h0 ↦
    hr (by simpa only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
      add_zero, zero_add, zero_im] using congrArg Complex.im h0)
  have hd : ((x ^ 2 + r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine eq_div_of_mul_eq hd ((inv_mul_eq_iff_eq_mul₀ hne).mpr ?_)
  have hm : ((x : ℂ) + Complex.I * (r : ℂ)) * ((x : ℂ) - Complex.I * (r : ℂ)) =
      ((x ^ 2 + r ^ 2 : ℝ) : ℂ) := by simp [Complex.ext_iff, sq]; ring
  rw [← hm]

private lemma inv_sq_add_one_shift_decomp {y : ℝ} (hy : 1 < y) (x : ℝ) :
    (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ =
      -(Complex.I / 2) * ((x / (x ^ 2 + (y - 1) ^ 2) - x / (x ^ 2 + (y + 1) ^ 2) : ℝ) : ℂ) -
        (1 / 2 : ℂ) *
          (((y - 1) / (x ^ 2 + (y - 1) ^ 2) - (y + 1) / (x ^ 2 + (y + 1) ^ 2) : ℝ) : ℂ) := by
  have h1 : (x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
      zero_add, zero_im] at this
    linarith
  have h2 : (x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
      zero_add, zero_im] at this
    linarith
  have hfac : ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1 =
      ((x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ)) *
        ((x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ)) := by
    simp [Complex.ext_iff, sq]; constructor <;> ring
  have hprod : (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ =
      (2 * Complex.I)⁻¹ *
        (((x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ))⁻¹ -
          ((x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ))⁻¹) := by
    symm; refine eq_inv_of_mul_eq_one_left ?_
    have hmul : (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1) *
          (((x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ))⁻¹ -
            ((x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ))⁻¹) = 2 * Complex.I := by
      rw [hfac, mul_sub, mul_comm ((x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ)) _, mul_assoc,
        mul_inv_cancel₀ h1, mul_one, mul_comm ((x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ)) _,
        mul_assoc, mul_inv_cancel₀ h2, mul_one]
      push_cast; ring
    rw [mul_assoc, mul_comm (_ - _), hmul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  rw [hprod, inv_ofReal_add_I_mul x (y - 1) (by linarith),
    inv_ofReal_add_I_mul x (y + 1) (by linarith),
    inv_eq_of_mul_eq_one_right (by simp [Complex.ext_iff] : (2 * Complex.I) * -(Complex.I / 2) = 1)]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma norm_inv_sq_add_one_shift_le {y : ℝ} (hy : 1 < y) (x : ℝ) :
    ‖(((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖ ≤ (x ^ 2 + (y - 1) ^ 2)⁻¹ := by
  have hfac : ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1 =
      ((x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ)) *
        ((x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ)) := by
    simp [Complex.ext_iff, sq]; constructor <;> ring
  have hn1 : ‖(x : ℂ) + Complex.I * ((y - 1 : ℝ) : ℂ)‖ ^ 2 = x ^ 2 + (y - 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hn2 : ‖(x : ℂ) + Complex.I * ((y + 1 : ℝ) : ℂ)‖ ^ 2 = x ^ 2 + (y + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hsq_le : (x ^ 2 + (y - 1) ^ 2) ^ 2 ≤ ‖((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1‖ ^ 2 := by
    rw [hfac, norm_mul, mul_pow, hn1, hn2]
    nlinarith [show (y - 1) ^ 2 ≤ (y + 1) ^ 2 by nlinarith,
      show (0 : ℝ) ≤ x ^ 2 + (y - 1) ^ 2 by positivity]
  rw [norm_inv]
  exact inv_anti₀ (by positivity) (le_of_sq_le_sq hsq_le (norm_nonneg _))

private lemma norm_inv_sq_add_one_sub_shift_le {y : ℝ} (hy : 1 < y) (x : ℝ) :
    ‖(((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖ ≤ (x ^ 2 + (y - 1) ^ 2)⁻¹ := by
  have hconj : star ((((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹) =
      (((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ := by simp [sub_eq_add_neg]
  rw [← hconj, norm_star]
  exact norm_inv_sq_add_one_shift_le hy x

private lemma integrable_inv_sq_add_one_shift {y : ℝ} (hy : 1 < y) :
    Integrable fun x : ℝ ↦ (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ :=
  (integrable_inv_sq_add_const_sq (sub_pos.mpr hy)).mono' (by fun_prop)
    (Eventually.of_forall (norm_inv_sq_add_one_shift_le hy))

private lemma integrable_inv_sq_add_one_sub_shift {y : ℝ} (hy : 1 < y) :
    Integrable fun x : ℝ ↦ (((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ :=
  (integrable_inv_sq_add_const_sq (sub_pos.mpr hy)).mono' (by fun_prop)
    (Eventually.of_forall (norm_inv_sq_add_one_sub_shift_le hy))

private lemma integral_norm_inv_sq_add_one_shift_le {y : ℝ} (hy : 1 < y) :
    (∫ x : ℝ, ‖(((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) ≤ Real.pi / (y - 1) ∧
      (∫ x : ℝ, ‖(((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) ≤ Real.pi / (y - 1) := by
  have ha : 0 < y - 1 := sub_pos.mpr hy
  exact ⟨(integral_mono (integrable_inv_sq_add_one_shift hy).norm
      (integrable_inv_sq_add_const_sq ha) (norm_inv_sq_add_one_shift_le hy)).trans_eq
      (integral_inv_sq_add_const_sq ha),
    (integral_mono (integrable_inv_sq_add_one_sub_shift hy).norm
      (integrable_inv_sq_add_const_sq ha) (norm_inv_sq_add_one_sub_shift_le hy)).trans_eq
      (integral_inv_sq_add_const_sq ha)⟩

private lemma integral_inv_sq_add_one_eq_pi :
    ∫ x : ℝ, ((x : ℂ) ^ 2 + 1)⁻¹ = (Real.pi : ℂ) := by
  have hre : (fun x : ℝ ↦ ((x : ℂ) ^ 2 + 1)⁻¹) = fun x : ℝ ↦ (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
    ext x; push_cast; ring_nf
  rw [hre, integral_complex_ofReal]
  exact congrArg Complex.ofReal integral_univ_inv_one_add_sq

/-- **Sharpness witness contour-shift failure:** for `y > 1`, `w(z) = (z ^ 2 + 1)⁻¹` has
integrable horizontal traces on `ℝ` and `ℝ + I * y`, yet the shifted integral drops from `π` to
`0` across the pole `I`. -/
theorem inv_sq_add_one_contour_shift_ne {y : ℝ} (hy : 1 < y) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) ^ 2 + 1)⁻¹) ∧
      Integrable (fun x : ℝ ↦ (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹) ∧
      ∫ x : ℝ, ((x : ℂ) ^ 2 + 1)⁻¹ = (Real.pi : ℂ) ∧
      ∫ x : ℝ, (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ = 0 ∧
      (∫ x : ℝ, ((x : ℂ) ^ 2 + 1)⁻¹) ≠
        ∫ x : ℝ, (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ := by
  have ha : 0 < y - 1 := sub_pos.mpr hy
  have hc : 0 < y + 1 := by linarith
  have hint0 : Integrable (fun x : ℝ ↦ ((x : ℂ) ^ 2 + 1)⁻¹) := by
    have hre : (fun x : ℝ ↦ ((x : ℂ) ^ 2 + 1)⁻¹) = fun x : ℝ ↦ (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext x; push_cast; ring_nf
    rw [hre]; exact integrable_inv_one_add_sq.ofReal
  have hodd_val : ∫ x : ℝ, (x / (x ^ 2 + (y - 1) ^ 2) - x / (x ^ 2 + (y + 1) ^ 2)) = 0 := by
    have hneg := (integral_neg_eq_self
      (fun x : ℝ ↦ x / (x ^ 2 + (y - 1) ^ 2) - x / (x ^ 2 + (y + 1) ^ 2)) volume).symm
    have hneg' :
        (fun x : ℝ ↦ (-x) / ((-x) ^ 2 + (y - 1) ^ 2) - (-x) / ((-x) ^ 2 + (y + 1) ^ 2)) =
          fun x : ℝ ↦ -(x / (x ^ 2 + (y - 1) ^ 2) - x / (x ^ 2 + (y + 1) ^ 2)) := by ext x; ring
    rw [hneg', integral_neg] at hneg; linarith
  have heven_int1 : Integrable fun x : ℝ ↦ (y - 1) / (x ^ 2 + (y - 1) ^ 2) := by
    simpa only [div_eq_mul_inv] using (integrable_inv_sq_add_const_sq ha).const_mul (y - 1)
  have heven_int2 : Integrable fun x : ℝ ↦ (y + 1) / (x ^ 2 + (y + 1) ^ 2) := by
    simpa only [div_eq_mul_inv] using (integrable_inv_sq_add_const_sq hc).const_mul (y + 1)
  have heven_val :
      ∫ x : ℝ, ((y - 1) / (x ^ 2 + (y - 1) ^ 2) - (y + 1) / (x ^ 2 + (y + 1) ^ 2)) = 0 := by
    rw [integral_sub heven_int1 heven_int2, integral_div_sq_add_const_sq ha,
      integral_div_sq_add_const_sq hc, sub_self]
  have hval_y : ∫ x : ℝ, (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹ = 0 := by
    simp_rw [inv_sq_add_one_shift_decomp hy]
    have h1 : Integrable fun x : ℝ ↦
        -(Complex.I / 2) * ((x / (x ^ 2 + (y - 1) ^ 2) - x / (x ^ 2 + (y + 1) ^ 2) : ℝ) : ℂ) :=
      (integrable_odd_lorentzian_diff ha hc).ofReal.const_mul _
    have h2 : Integrable fun x : ℝ ↦
        (1 / 2 : ℂ) *
          (((y - 1) / (x ^ 2 + (y - 1) ^ 2) - (y + 1) / (x ^ 2 + (y + 1) ^ 2) : ℝ) : ℂ) :=
      (heven_int1.sub heven_int2).ofReal.const_mul _
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, hodd_val, heven_val]
    simp
  refine ⟨hint0, integrable_inv_sq_add_one_shift hy, integral_inv_sq_add_one_eq_pi, hval_y, ?_⟩
  rw [integral_inv_sq_add_one_eq_pi, hval_y]
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- **Sharpness witness Fourier-decay failure:** for `w(z) = (z ^ 2 + 1)⁻¹` and `y > 1`, the
boundary $L^1$ norm satisfies `J₋ ≤ π / (y - 1)`, yet for every `u > (y - 1) ^ (-2 : ℝ)` (and for
every `u > 0` when `2 ≤ y`), `J₋ * exp (-u * y) < ‖∫ x, exp (-I * u * x) * w x‖ = π * exp (-u)`. -/
theorem inv_sq_add_one_fourier_decay_fails {y u : ℝ} (hy : 1 < y)
    (hu : 0 < u) (hregime : 2 ≤ y ∨ (y - 1) ^ (-2 : ℝ) < u) :
    (∫ x : ℝ, ‖(((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) * Real.exp (-u * y) <
      ‖∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * ((x : ℂ) ^ 2 + 1)⁻¹‖ := by
  have ha : 0 < y - 1 := sub_pos.mpr hy
  have hJm := (integral_norm_inv_sq_add_one_shift_le hy).2
  have hF_eval :
      ∫ x : ℝ, Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * ((x : ℂ) ^ 2 + 1)⁻¹ =
        ((Real.pi * Real.exp (-u) : ℝ) : ℂ) := by
    have hC := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc
      (γ := 1) one_ne_zero (-u)
    have hC' : ∫ x : ℝ, Complex.exp ((-u : ℂ) * (x : ℂ) * Complex.I) *
        ((Real.pi : ℂ)⁻¹ * (((x : ℂ) ^ 2 + 1)⁻¹)) = (Real.exp (-u) : ℂ) := by
      simpa [ProbabilityTheory.cauchyPDFReal_def, abs_of_pos hu] using hC
    have hcongr : (fun x : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ) * (x : ℂ)) * ((x : ℂ) ^ 2 + 1)⁻¹) =
        fun x : ℝ ↦ (Real.pi : ℂ) * (Complex.exp ((-u : ℂ) * (x : ℂ) * Complex.I) *
          ((Real.pi : ℂ)⁻¹ * (((x : ℂ) ^ 2 + 1)⁻¹))) := by
      ext x
      rw [show -Complex.I * (u : ℂ) * (x : ℂ) = (-u : ℂ) * (x : ℂ) * Complex.I by ring]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [hcongr, integral_const_mul, hC', ← Complex.ofReal_mul]
  rw [hF_eval, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)]
  have hprod_gt : 1 < (y - 1) * Real.exp (u * (y - 1)) := by
    rcases hregime with hy2 | hu_big
    · nlinarith [show (1 : ℝ) ≤ y - 1 by linarith, Real.one_lt_exp_iff.mpr (mul_pos hu ha)]
    · have hinv_lt : (y - 1)⁻¹ < u * (y - 1) := by
        have heq : (y - 1) ^ (-2 : ℝ) * (y - 1) = (y - 1)⁻¹ := by
          rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add ha,
            Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
        nlinarith [mul_lt_mul_of_pos_right hu_big ha]
      calc 1 = (y - 1) * (y - 1)⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ < (y - 1) * Real.exp (u * (y - 1)) := mul_lt_mul_of_pos_left
            (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (u * (y - 1)))) ha
  have hexp_split : Real.exp (-u) = Real.exp (u * (y - 1)) * Real.exp (-u * y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (∫ x : ℝ, ‖(((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) * Real.exp (-u * y)
      ≤ (Real.pi / (y - 1)) * Real.exp (-u * y) :=
        mul_le_mul_of_nonneg_right hJm (Real.exp_pos _).le
    _ < (Real.pi * Real.exp (u * (y - 1))) * Real.exp (-u * y) := by
        refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
        rw [div_lt_iff₀ ha]
        nlinarith [Real.pi_pos]
    _ = Real.pi * Real.exp (-u) := by rw [mul_assoc, ← hexp_split]

/-- **Sharpness witness trapezoidal-bound failure:** for `w(z) = (z ^ 2 + 1)⁻¹` and `y > 1`, the
boundary $L^1$ norms satisfy `J₊, J₋ ≤ π / (y - 1)`, yet for every `h > 0` with
`h ≤ 2 * π * (y - 1) ^ 2` (and for every `h > 0` when `2 ≤ y`), the exact trapezoidal error
`2 * π / (Real.exp (2 * π / h) - 1)` strictly exceeds `(J₊ + J₋) / (Real.exp (2 * π * y / h) - 1)`.
-/
theorem inv_sq_add_one_trapezoidal_bound_fails {y h : ℝ} (hy : 1 < y) (hh : 0 < h)
    (hregime : 2 ≤ y ∨ h ≤ 2 * Real.pi * (y - 1) ^ 2) :
    ((∫ x : ℝ, ‖(((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) +
        ∫ x : ℝ, ‖(((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) /
          (Real.exp (2 * Real.pi * y / h) - 1) <
      ‖(h : ℂ) * (∑' k : ℤ, (((k : ℂ) * (h : ℂ)) ^ 2 + 1)⁻¹) -
        ∫ x : ℝ, ((x : ℂ) ^ 2 + 1)⁻¹‖ := by
  have ha : 0 < y - 1 := sub_pos.mpr hy
  obtain ⟨hJp, hJm⟩ := integral_norm_inv_sq_add_one_shift_le hy
  have htsum_eq :
      (h : ℂ) * (∑' k : ℤ, (((k : ℂ) * (h : ℂ)) ^ 2 + 1)⁻¹) =
        ((Real.pi * ((1 + Real.exp (-(2 * Real.pi / h))) /
          (1 - Real.exp (-(2 * Real.pi / h)))) : ℝ) : ℂ) := by
    have hlat := TauCeti.tsum_int_inv_sq_add_sq (one_div_pos.mpr hh)
    have heq_sum : (∑' k : ℤ, (((k : ℂ) * (h : ℂ)) ^ 2 + 1)⁻¹) =
        (((h : ℝ)⁻¹ ^ 2 * ∑' k : ℤ, ((1 / h) ^ 2 + (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      have hterm : (fun k : ℤ ↦ (((k : ℂ) * (h : ℂ)) ^ 2 + 1)⁻¹) =
          fun k : ℤ ↦ (((h : ℝ)⁻¹ ^ 2 * ((1 / h) ^ 2 + (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        ext k; push_cast; field_simp [hh.ne']; ring
      rw [hterm, ← tsum_mul_left, Complex.ofReal_tsum]
    rw [heq_sum, hlat, ← Complex.ofReal_mul]
    congr 1; rw [show 2 * Real.pi * (1 / h) = 2 * Real.pi / h by ring]
    field_simp [hh.ne', Real.pi_ne_zero]
  let X : ℝ := Real.exp (2 * Real.pi / h)
  let Y : ℝ := Real.exp (2 * Real.pi * (y - 1) / h)
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (by positivity)
  have hY : 1 < Y := Real.one_lt_exp_iff.mpr (div_pos (mul_pos (by positivity) ha) hh)
  have hXY : Real.exp (2 * Real.pi * y / h) = X * Y := by
    dsimp only [X, Y]; rw [← Real.exp_add]; congr 1; ring
  have herr_eq :
      ‖(h : ℂ) * (∑' k : ℤ, (((k : ℂ) * (h : ℂ)) ^ 2 + 1)⁻¹) -
          ∫ x : ℝ, ((x : ℂ) ^ 2 + 1)⁻¹‖ = 2 * Real.pi / (X - 1) := by
    rw [htsum_eq, integral_inv_sq_add_one_eq_pi, ← Complex.ofReal_sub, Complex.norm_real]
    have h1_neg : 1 - X⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hX)).ne'
    have hval : Real.pi * ((1 + Real.exp (-(2 * Real.pi / h))) /
          (1 - Real.exp (-(2 * Real.pi / h)))) - Real.pi = 2 * Real.pi / (X - 1) := by
      rw [Real.exp_neg]
      change Real.pi * ((1 + X⁻¹) / (1 - X⁻¹)) - Real.pi = 2 * Real.pi / (X - 1)
      field_simp [h1_neg, (show X ≠ 0 by linarith), (show X - 1 ≠ 0 by linarith)]
      ring
    rw [hval, Real.norm_of_nonneg (div_pos (by positivity) (by linarith)).le]
  rw [herr_eq]
  have haY : 1 ≤ (y - 1) * Y := by
    rcases hregime with hy2 | hh_small
    · nlinarith [show (1 : ℝ) ≤ y - 1 by linarith, hY]
    · have hrate : (y - 1)⁻¹ ≤ 2 * Real.pi * (y - 1) / h := by
        rw [le_div_iff₀ hh]
        have heq : (y - 1)⁻¹ * (2 * Real.pi * (y - 1) ^ 2) = 2 * Real.pi * (y - 1) := by
          field_simp [ha.ne']
        calc (y - 1)⁻¹ * h ≤ (y - 1)⁻¹ * (2 * Real.pi * (y - 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hh_small (inv_nonneg.mpr ha.le)
          _ = 2 * Real.pi * (y - 1) := heq
      have hY_ge : (y - 1)⁻¹ ≤ Y := by
        dsimp only [Y]; linarith [Real.add_one_le_exp (2 * Real.pi * (y - 1) / h)]
      calc 1 = (y - 1) * (y - 1)⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ (y - 1) * Y := mul_le_mul_of_nonneg_left hY_ge ha.le
  have hden_cmp : X - 1 < (y - 1) * (X * Y - 1) := by
    have h1 : (X - 1) * Y < X * Y - 1 := by
      linarith [show X * Y - 1 = (X - 1) * Y + (Y - 1) by ring]
    have h2 : X - 1 ≤ (y - 1) * ((X - 1) * Y) := by nlinarith
    exact lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left h1 ha)
  calc ((∫ x : ℝ, ‖(((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) +
          ∫ x : ℝ, ‖(((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹‖) /
            (Real.exp (2 * Real.pi * y / h) - 1)
      ≤ (Real.pi / (y - 1) + Real.pi / (y - 1)) / (Real.exp (2 * Real.pi * y / h) - 1) :=
        div_le_div_of_nonneg_right (add_le_add hJp hJm)
          (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    _ = 2 * Real.pi / ((y - 1) * (X * Y - 1)) := by
        rw [hXY]; field_simp [ha.ne', (show X * Y - 1 ≠ 0 by nlinarith [hX, hY])]; ring
    _ < 2 * Real.pi / (X - 1) :=
        div_lt_div_of_pos_left (by positivity) (by linarith) hden_cmp

/-- **Sharpness witness verification of all non-holomorphicity hypotheses:** for `y > 1`,
`w(z) = (z ^ 2 + 1)⁻¹` satisfies `(fun x : ℝ ↦ w (x : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ))`,
integrability on `ℝ ± I * y`, and vertical-segment integral vanishing at both `+y` and `-y`. -/
theorem inv_sq_add_one_non_pole_hypotheses {y : ℝ} (hy : 1 < y) :
    (fun x : ℝ ↦ ((x : ℂ) ^ 2 + 1)⁻¹) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) ∧
      Integrable (fun x : ℝ ↦ (((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹) ∧
      Integrable (fun x : ℝ ↦ (((x : ℂ) - Complex.I * (y : ℂ)) ^ 2 + 1)⁻¹) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖(((R : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1)⁻¹‖)
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..y, ‖(((-R : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1)⁻¹‖)
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖(((R : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1)⁻¹‖)
        atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(-y), ‖(((-R : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1)⁻¹‖)
        atTop (𝓝 0) := by
  have hbigO : (fun x : ℝ ↦ ((x : ℂ) ^ 2 + 1)⁻¹) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (-1 : ℝ) 1)] with x hx
    have hx1 : 1 < |x| := by by_contra hle; exact hx (abs_le.mp (le_of_not_gt hle))
    have hre : ((x : ℂ) ^ 2 + 1) = (((x ^ 2 + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hre, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.rpow_neg (abs_nonneg x),
      Real.rpow_two, sq_abs, one_mul]
    exact inv_anti₀ (by nlinarith [hx1, sq_abs x]) (by linarith)
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 - y ^ 2 + 1)⁻¹
  have hbound : ∀ᶠ x : ℝ in cocompact ℝ, ∀ t ∈ Icc (-y) y,
      ‖(((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1)⁻¹‖ ≤ g x := by
    filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (-y) y)] with x hx t ht
    have hxy : y < |x| := by by_contra hle; exact hx (abs_le.mp (le_of_not_gt hle))
    have hx2 : y ^ 2 < x ^ 2 := by nlinarith [sq_abs x]
    have ht2 : t ^ 2 ≤ y ^ 2 :=
      sq_le_sq.mpr ((abs_le.mpr ht).trans_eq (abs_of_pos (by linarith)).symm)
    have hre_pos : 0 < x ^ 2 - y ^ 2 + 1 := by linarith
    have hre_le : x ^ 2 - y ^ 2 + 1 ≤ ‖((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1‖ := by
      have hre_eq : (((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1).re = x ^ 2 - t ^ 2 + 1 := by
        simp [sq, mul_add, add_mul]; ring
      calc x ^ 2 - y ^ 2 + 1 ≤ x ^ 2 - t ^ 2 + 1 := by linarith
        _ ≤ |(((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1).re| := hre_eq ▸ le_abs_self _
        _ ≤ ‖((x : ℂ) + Complex.I * (t : ℂ)) ^ 2 + 1‖ := Complex.abs_re_le_norm _
    rw [norm_inv]
    exact inv_anti₀ hre_pos hre_le
  have hg : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (cocompact ℝ) atTop := by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      refine ⟨?_, tendsto_pow_atTop (by decide : 2 ≠ 0)⟩
      simpa only [Function.comp_def, neg_sq] using
        (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    exact tendsto_inv_atTop_zero.comp
      ((hsq.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have ⟨hp1, hn1⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_eventually_le
    (v := fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) (b := y) ⟨by linarith, le_rfl⟩ hbound hg
  have ⟨hp2, hn2⟩ := tendsto_intervalIntegral_norm_add_mul_I_of_eventually_le
    (v := fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) (b := -y) ⟨le_rfl, by linarith⟩ hbound hg
  exact ⟨hbigO, integrable_inv_sq_add_one_shift hy, integrable_inv_sq_add_one_sub_shift hy,
    hp1, hn1, hp2, hn2⟩

end Witnesses

end Complex
