/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.SphereFourier.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth Squared-Argument Spherical Sinc Kernel in Dimension Three

This module constructs the $C^1$ extension `PaperLib.MeasureTheory.sinc3Sq` on $\mathbb{R}$ of the
three-dimensional radial spherical Fourier transform $s \mapsto \sin(2\pi\sqrt{s}) / (2\pi\sqrt{s})$
across $s = 0$ via its Taylor continuation $1 - \frac{2\pi^2}{3} s$, and proves its exact match
with `MeasureTheory.sphereMeasureFourier 3`, uniform $L^\infty$ bound, quadratic decay
$O((1 + s)^{-1})$, explicit derivative formula, and global $C^1$ regularity.

## Main definitions

* `PaperLib.MeasureTheory.sinc3Sq`: $C^1$ extension to $\mathbb{R}$ of
  $s \mapsto \sin(2\pi \sqrt{s}) / (2\pi \sqrt{s})$.
* `PaperLib.MeasureTheory.sinc3SqDeriv`: global first derivative of `sinc3Sq` on $\mathbb{R}$.

## Main results

* `PaperLib.MeasureTheory.sinc3Sq_eq_sphereMeasureFourier_re`: agreement of `sinc3Sq (‖v‖ ^ 2)`
  with `(sphereMeasureFourier 3 v).re` for all $v \in \mathbb{R}^3$.
* `PaperLib.MeasureTheory.abs_sinc3Sq_le_one`, `PaperLib.MeasureTheory.sinc3Sq_sq_le`: uniform
  bound and quadratic high-frequency decay on $[0, \infty)$.
* `PaperLib.MeasureTheory.hasDerivAt_sinc3Sq`, `PaperLib.MeasureTheory.abs_sinc3SqDeriv_le`,
  `PaperLib.MeasureTheory.contDiff_sinc3Sq`: Fréchet differentiability, uniform derivative bound,
  and $C^1$ smoothness on $\mathbb{R}$.

## References

* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Real Set
open scoped ContDiff Topology

namespace PaperLib.MeasureTheory

/-- Smooth $C^1$ extension to $\mathbb{R}$ of $s \mapsto \sin(2\pi\sqrt{s}) / (2\pi\sqrt{s})$. -/
def sinc3Sq (s : ℝ) : ℝ :=
  if 0 < s then
    Real.sin (2 * Real.pi * Real.sqrt s) / (2 * Real.pi * Real.sqrt s)
  else
    1 - 2 * Real.pi ^ 2 / 3 * s

/-- First derivative of `sinc3Sq` on $\mathbb{R}$. -/
def sinc3SqDeriv (s : ℝ) : ℝ :=
  if 0 < s then
    let u := 2 * Real.pi * Real.sqrt s
    2 * Real.pi ^ 2 * (u * Real.cos u - Real.sin u) / u ^ 3
  else
    -(2 * Real.pi ^ 2 / 3)

private lemma sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · exact (Real.sin_lt hpos).le

private lemma neg_self_le_sin_of_nonneg {u : ℝ} (hu : 0 ≤ u) : -u ≤ Real.sin u := by
  have habs : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hu] at habs
  exact (abs_le.mp habs).1

private lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have h : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (u / 2)
    rw [show 2 * (u / 2) = u by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  have hs : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := sq_le_sq.mpr hs
  linarith

private lemma sub_sin_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 3 / 6 := by
  refine ⟨by linarith [sin_le_self_of_nonneg hu], ?_⟩
  let g : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - (t - Real.sin t)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt g (t ^ 2 / 2 - (1 - Real.cos t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
      simpa [(by ring : 3 * t ^ 2 / 6 = t ^ 2 / 2)] using (hasDerivAt_pow 3 t).div_const 6
    have h2 : HasDerivAt (fun x : ℝ ↦ x - Real.sin x) (1 - Real.cos t) t :=
      (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
    exact h1.sub h2
  have hmono : MonotoneOn g (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ sub_nonneg.mpr (one_sub_cos_le_half_sq t))
  have h0 : g 0 ≤ g u := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  dsimp [g] at h0
  linarith [Real.sin_zero]

private lemma cos_taylor_four {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.cos u - 1 + u ^ 2 / 2 ∧ Real.cos u - 1 + u ^ 2 / 2 ≤ u ^ 4 / 24 := by
  refine ⟨by linarith [one_sub_cos_le_half_sq u], ?_⟩
  let g : ℝ → ℝ := fun t ↦ t ^ 4 / 24 - (Real.cos t - 1 + t ^ 2 / 2)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt g (t ^ 3 / 6 - (t - Real.sin t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 24) (t ^ 3 / 6) t := by
      simpa [(by ring : 4 * t ^ 3 / 24 = t ^ 3 / 6)] using (hasDerivAt_pow 4 t).div_const 24
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos x - 1 + x ^ 2 / 2) (-Real.sin t + t) t := by
      have hc := (Real.hasDerivAt_cos t).sub_const 1
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hc.add hp
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (sub_sin_bounds (interior_subset ht).1).2)
  have h0 : g 0 ≤ g u := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  dsimp [g] at h0
  linarith [Real.cos_zero]

private lemma sin_taylor_five {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.sin u - u + u ^ 3 / 6 ∧ Real.sin u - u + u ^ 3 / 6 ≤ u ^ 5 / 120 := by
  refine ⟨by linarith [(sub_sin_bounds hu).2], ?_⟩
  let g : ℝ → ℝ := fun t ↦ t ^ 5 / 120 - (Real.sin t - t + t ^ 3 / 6)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt g (t ^ 4 / 24 - (Real.cos t - 1 + t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 120) (t ^ 4 / 24) t := by
      simpa [(by ring : 5 * t ^ 4 / 120 = t ^ 4 / 24)] using (hasDerivAt_pow 5 t).div_const 120
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin x - x + x ^ 3 / 6)
        (Real.cos t - 1 + t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa [(by ring : 3 * t ^ 2 / 6 = t ^ 2 / 2)] using (hasDerivAt_pow 3 t).div_const 6
      exact ((Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)).add hp
    exact h1.sub h2
  have hmono : MonotoneOn g (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (cos_taylor_four (interior_subset ht).1).2)
  have h0 : g 0 ≤ g u := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  dsimp [g] at h0
  linarith [Real.sin_zero]

private lemma u_cos_sub_sin_bounds {u : ℝ} (hu : 0 ≤ u) :
    |u * Real.cos u - Real.sin u| ≤ u ^ 3 / 3 ∧
      |u * Real.cos u - Real.sin u + u ^ 3 / 3| ≤ u ^ 5 / 30 := by
  have h2_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x * Real.cos x - Real.sin x)
      (-t * Real.sin t) t := fun t ↦ by
    have hm : HasDerivAt (fun x : ℝ ↦ x * Real.cos x) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert hm.sub (Real.hasDerivAt_sin t) using 1
    ring
  let g₁ : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - (t * Real.cos t - Real.sin t)
  have hg₁_deriv : ∀ t, HasDerivAt g₁ (t * (t + Real.sin t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const 3
    convert h1.sub (h2_deriv t) using 1
    ring
  have hm₁ : MonotoneOn g₁ (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t _ ↦ (hg₁_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₁_deriv t).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (interior_subset ht).1
        (by linarith [neg_self_le_sin_of_nonneg (interior_subset ht).1]))
  have hle_pos : u * Real.cos u - Real.sin u ≤ u ^ 3 / 3 := by
    have h0 := hm₁ (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    dsimp [g₁] at h0; linarith [Real.sin_zero]
  let g₂ : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t + t ^ 3 / 3
  have hg₂_deriv : ∀ t, HasDerivAt g₂ (t * (t - Real.sin t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const 3
    convert (h2_deriv t).add h1 using 1
    ring
  have hm₂ : MonotoneOn g₂ (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t _ ↦ (hg₂_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₂_deriv t).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (interior_subset ht).1 (sub_sin_bounds (interior_subset ht).1).1)
  have hge_neg : 0 ≤ u * Real.cos u - Real.sin u + u ^ 3 / 3 := by
    have h0 := hm₂ (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    dsimp [g₂] at h0; linarith [Real.sin_zero]
  let g₃ : ℝ → ℝ := fun t ↦ t ^ 5 / 30 - g₂ t
  have hg₃_deriv : ∀ t, HasDerivAt g₃ (t * (t ^ 3 / 6 - (t - Real.sin t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 30) (t ^ 4 / 6) t := by
      simpa [(by ring : 5 * t ^ 4 / 30 = t ^ 4 / 6)] using (hasDerivAt_pow 5 t).div_const 30
    convert h1.sub (hg₂_deriv t) using 1
    ring
  have hm₃ : MonotoneOn g₃ (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t _ ↦ (hg₃_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₃_deriv t).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (interior_subset ht).1
        (sub_nonneg.mpr (sub_sin_bounds (interior_subset ht).1).2))
  have hrem : u * Real.cos u - Real.sin u + u ^ 3 / 3 ≤ u ^ 5 / 30 := by
    have h0 := hm₃ (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    dsimp [g₃, g₂] at h0; linarith [Real.sin_zero]
  exact ⟨abs_le.mpr ⟨by linarith, hle_pos⟩, abs_le.mpr ⟨by linarith, hrem⟩⟩

/-- On $\mathbb{R}^3$, `(sphereMeasureFourier 3 v).re` equals `sinc3Sq (‖v‖ ^ 2)`. -/
theorem sinc3Sq_eq_sphereMeasureFourier_re (v : EuclideanSpace ℝ (Fin 3)) :
    (sphereMeasureFourier 3 v).re = sinc3Sq (‖v‖ ^ 2) := by
  by_cases hv : v = 0
  · subst hv
    simp [sinc3Sq, sphereMeasureFourier_zero (by decide : 0 < 3)]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hpos
    rw [sphereMeasureFourier_three hv, Complex.ofReal_re, sinc3Sq]
    simp only [hsq_pos, ↓reduceIte, Real.sqrt_sq hpos.le]

/-- Pointwise bound `|sinc3Sq s| ≤ 1` for `0 ≤ s`. -/
theorem abs_sinc3Sq_le_one {s : ℝ} (hs : 0 ≤ s) : |sinc3Sq s| ≤ 1 := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [sinc3Sq]
  · rw [sinc3Sq]
    simp only [hpos, ↓reduceIte, abs_div]
    have hu_pos : 0 < 2 * Real.pi * Real.sqrt s := by positivity
    rw [div_le_one (abs_pos.mpr hu_pos.ne')]
    exact Real.abs_sin_le_abs

/-- Quadratic decay `sinc3Sq s ^ 2 ≤ 2 * (1 + 4 * π ^ 2 * s)⁻¹` for `0 ≤ s`. -/
theorem sinc3Sq_sq_le {s : ℝ} (hs : 0 ≤ s) :
    sinc3Sq s ^ 2 ≤ 2 * (1 + 4 * Real.pi ^ 2 * s)⁻¹ := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · norm_num [sinc3Sq]
  · rw [sinc3Sq]
    simp only [hpos, ↓reduceIte, div_pow]
    set u := 2 * Real.pi * Real.sqrt s
    have hu_pos : 0 < u := by positivity
    have hu_sq : u ^ 2 = 4 * Real.pi ^ 2 * s := by
      calc u ^ 2 = 4 * Real.pi ^ 2 * Real.sqrt s ^ 2 := by dsimp [u]; ring
        _ = 4 * Real.pi ^ 2 * s := by rw [Real.sq_sqrt hs]
    rw [← hu_sq, le_mul_inv_iff₀ (by positivity)]
    by_cases h1 : u ≤ 1
    · have hsin : Real.sin u ^ 2 ≤ u ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
      have hdiv : Real.sin u ^ 2 / u ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hu_pos)).mpr hsin
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · have hsin : Real.sin u ^ 2 ≤ 1 := by
        simpa using sq_le_sq.mpr (show |Real.sin u| ≤ |1| by simpa using Real.abs_sin_le_one u)
      have hdiv : Real.sin u ^ 2 / u ^ 2 ≤ 1 / u ^ 2 :=
        div_le_div_of_nonneg_right hsin (sq_nonneg u)
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 1 + u ^ 2)
      have hsimpl : 1 / u ^ 2 * (1 + u ^ 2) ≤ 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (sq_pos_of_pos hu_pos)]
        linarith
      exact hmul.trans hsimpl

/-- `sinc3Sq` has derivative `sinc3SqDeriv s` at every `s : ℝ`. -/
theorem hasDerivAt_sinc3Sq (s : ℝ) : HasDerivAt sinc3Sq (sinc3SqDeriv s) s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 2 * Real.pi ^ 2 / 3 * x)
        (-(2 * Real.pi ^ 2 / 3)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 * Real.pi ^ 2 / 3)).const_sub 1
    have hev : sinc3Sq =ᶠ[𝓝 s] fun x : ℝ ↦ 1 - 2 * Real.pi ^ 2 / 3 * x := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      simp [sinc3Sq, not_lt.mpr hx.le]
    simpa [sinc3SqDeriv, not_lt.mpr hneg.le] using hlin.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hδ_pos : 0 < c / (Real.pi ^ 4 + 1) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, sinc3Sq, lt_irrefl, ↓reduceIte, mul_zero, sub_zero, sinc3SqDeriv,
      smul_eq_mul, Real.norm_eq_abs]
    by_cases hh_pos : 0 < h
    · simp only [hh_pos, ↓reduceIte]
      set u := 2 * Real.pi * Real.sqrt h
      have hu_pos : 0 < u := by positivity
      have hu2_eq : u ^ 2 = 4 * Real.pi ^ 2 * h := by
        calc u ^ 2 = 4 * Real.pi ^ 2 * Real.sqrt h ^ 2 := by dsimp [u]; ring
          _ = 4 * Real.pi ^ 2 * h := by rw [Real.sq_sqrt hh_pos.le]
      have hh_eq : h = u ^ 2 / (4 * Real.pi ^ 2) := by
        rw [hu2_eq]; field_simp [Real.pi_ne_zero]
      have hrem := sin_taylor_five hu_pos.le
      have hident : Real.sin u / u - 1 - h * -(2 * Real.pi ^ 2 / 3) =
          4 * Real.pi ^ 2 * h * ((Real.sin u - u + u ^ 3 / 6) / u ^ 3) := by
        rw [hh_eq]
        field_simp [hu_pos.ne', Real.pi_ne_zero]
        ring
      rw [hident, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2 * h),
        abs_div, abs_of_pos (pow_pos hu_pos 3), abs_of_nonneg hrem.1]
      have hdiv_le : (Real.sin u - u + u ^ 3 / 6) / u ^ 3 ≤ u ^ 2 / 120 := by
        rw [div_le_div_iff₀ (pow_pos hu_pos 3) (by norm_num)]
        nlinarith [hrem.2, pow_pos hu_pos 3]
      have hbound : 4 * Real.pi ^ 2 * h * (u ^ 2 / 120) =
          (2 * Real.pi ^ 4 / 15 * h) * h := by rw [hu2_eq]; ring
      have hh_abs : |h| = h := abs_of_pos hh_pos
      have hsmall : 2 * Real.pi ^ 4 / 15 * h ≤ c := by
        have hlt1 : h < c / (Real.pi ^ 4 + 1) := by simpa [hh_abs] using hh
        have h1 : 2 * Real.pi ^ 4 / 15 ≤ Real.pi ^ 4 + 1 := by
          nlinarith [sq_nonneg (Real.pi ^ 2)]
        calc 2 * Real.pi ^ 4 / 15 * h
            ≤ (Real.pi ^ 4 + 1) * (c / (Real.pi ^ 4 + 1)) :=
              mul_le_mul h1 hlt1.le hh_pos.le (by positivity)
          _ = c := mul_div_cancel₀ c (by positivity)
      rw [hh_abs]
      calc 4 * Real.pi ^ 2 * h * ((Real.sin u - u + u ^ 3 / 6) / u ^ 3)
          ≤ 4 * Real.pi ^ 2 * h * (u ^ 2 / 120) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (2 * Real.pi ^ 4 / 15 * h) * h := hbound
        _ ≤ c * h := mul_le_mul_of_nonneg_right hsmall hh_pos.le
    · simp only [hh_pos, ↓reduceIte]
      have hzero : 1 - 2 * Real.pi ^ 2 / 3 * h - 1 - h * -(2 * Real.pi ^ 2 / 3) = 0 := by ring
      rw [hzero, abs_zero]
      positivity
  · have hu_deriv : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * Real.sqrt x)
        (Real.pi / Real.sqrt s) s := by
      convert (Real.hasDerivAt_sqrt hpos.ne').const_mul (2 * Real.pi) using 1
      ring
    set u := 2 * Real.pi * Real.sqrt s with hu_def
    have hu_pos : 0 < u := by positivity
    have hsin_deriv : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * Real.sqrt x))
        (Real.cos u * (Real.pi / Real.sqrt s)) s :=
      show HasDerivAt (Real.sin ∘ fun x : ℝ ↦ 2 * Real.pi * Real.sqrt x)
          (Real.cos u * (Real.pi / Real.sqrt s)) s from
        (Real.hasDerivAt_sin u).comp s hu_deriv
    have hq : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * Real.sqrt x) /
          (2 * Real.pi * Real.sqrt x))
        ((Real.cos u * (Real.pi / Real.sqrt s) * u -
          Real.sin u * (Real.pi / Real.sqrt s)) / u ^ 2) s :=
      hsin_deriv.div hu_deriv hu_pos.ne'
    have hev : sinc3Sq =ᶠ[𝓝 s] fun x : ℝ ↦
        Real.sin (2 * Real.pi * Real.sqrt x) / (2 * Real.pi * Real.sqrt x) := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      simp [sinc3Sq, mem_Ioi.mp hx]
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [sinc3SqDeriv]
    simp only [hpos, ↓reduceIte, ← hu_def]
    have hsq : Real.sqrt s = u / (2 * Real.pi) := by
      rw [hu_def]; field_simp [Real.pi_ne_zero]
    have hpi_div : Real.pi / Real.sqrt s = 2 * Real.pi ^ 2 / u := by
      rw [hsq]; field_simp [Real.pi_ne_zero, hu_pos.ne']
    rw [hpi_div]
    field_simp [hu_pos.ne']

/-- Uniform bound `|sinc3SqDeriv s| ≤ 2 * π ^ 2 / 3` on $\mathbb{R}$. -/
theorem abs_sinc3SqDeriv_le (s : ℝ) : |sinc3SqDeriv s| ≤ 2 * Real.pi ^ 2 / 3 := by
  by_cases hs : 0 < s
  · rw [sinc3SqDeriv]
    simp only [hs, ↓reduceIte]
    set u := 2 * Real.pi * Real.sqrt s
    have hu_pos : 0 < u := by positivity
    have hb := (u_cos_sub_sin_bounds hu_pos.le).1
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2),
      abs_of_pos (pow_pos hu_pos 3), div_le_div_iff₀ (pow_pos hu_pos 3) (by norm_num)]
    nlinarith [hb]
  · rw [sinc3SqDeriv]
    simp only [hs, ↓reduceIte, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 / 3),
      le_rfl]

/-- Continuity of `sinc3SqDeriv` on $\mathbb{R}$. -/
theorem continuous_sinc3SqDeriv : Continuous sinc3SqDeriv := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rcases lt_trichotomy s₀ 0 with hneg | rfl | hpos
  · refine (continuousAt_const (y := -(2 * Real.pi ^ 2 / 3))).congr ?_
    filter_upwards [Iio_mem_nhds hneg] with s hs
    simp [sinc3SqDeriv, not_lt.mpr hs.le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (Real.pi ^ 4 + 1), by positivity, fun s hs ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hs
    simp only [sinc3SqDeriv, lt_irrefl, ↓reduceIte, Real.dist_eq]
    by_cases hs_pos : 0 < s
    · simp only [hs_pos, ↓reduceIte]
      set u := 2 * Real.pi * Real.sqrt s
      have hu_pos : 0 < u := by positivity
      have hb := (u_cos_sub_sin_bounds hu_pos.le).2
      have hdiff : 2 * Real.pi ^ 2 * (u * Real.cos u - Real.sin u) / u ^ 3 -
            -(2 * Real.pi ^ 2 / 3) =
          2 * Real.pi ^ 2 * (u * Real.cos u - Real.sin u + u ^ 3 / 3) / u ^ 3 := by
        field_simp [hu_pos.ne']; ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2),
        abs_of_pos (pow_pos hu_pos 3)]
      have h1 : 2 * Real.pi ^ 2 * |u * Real.cos u - Real.sin u + u ^ 3 / 3| / u ^ 3 ≤
          2 * Real.pi ^ 2 * (u ^ 2 / 30) := by
        rw [div_le_iff₀ (pow_pos hu_pos 3)]
        have : (u ^ 5 / 30) = (u ^ 2 / 30) * u ^ 3 := by ring
        nlinarith [hb]
      have hu2 : u ^ 2 = 4 * Real.pi ^ 2 * s := by
        calc u ^ 2 = 4 * Real.pi ^ 2 * Real.sqrt s ^ 2 := by dsimp [u]; ring
          _ = 4 * Real.pi ^ 2 * s := by rw [Real.sq_sqrt hs_pos.le]
      have hs_lt : s < ε / (Real.pi ^ 4 + 1) := by simpa [abs_of_pos hs_pos] using hs
      calc 2 * Real.pi ^ 2 * |u * Real.cos u - Real.sin u + u ^ 3 / 3| / u ^ 3
          ≤ 2 * Real.pi ^ 2 * (u ^ 2 / 30) := h1
        _ = 4 * Real.pi ^ 4 / 15 * s := by rw [hu2]; ring
        _ < (Real.pi ^ 4 + 1) * (ε / (Real.pi ^ 4 + 1)) := by
            have hcoef : 4 * Real.pi ^ 4 / 15 ≤ Real.pi ^ 4 + 1 := by
              nlinarith [sq_nonneg (Real.pi ^ 2)]
            exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcoef hs_lt (by positivity)
              (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · simp only [hs_pos, ↓reduceIte, sub_self, abs_zero]
      exact hε
  · have hfn : (fun s : ℝ ↦
        let u := 2 * Real.pi * Real.sqrt s
        2 * Real.pi ^ 2 * (u * Real.cos u - Real.sin u) / u ^ 3) =ᶠ[𝓝 s₀] sinc3SqDeriv := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      simp [sinc3SqDeriv, mem_Ioi.mp hs]
    refine ContinuousAt.congr ?_ hfn
    have hu_ne : 2 * Real.pi * Real.sqrt s₀ ≠ 0 := by positivity
    fun_prop (disch := positivity)

/-- `sinc3Sq` is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_sinc3Sq : ContDiff ℝ 1 sinc3Sq :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_sinc3Sq s).differentiableAt, by
    have heq : deriv sinc3Sq = sinc3SqDeriv := funext fun s ↦ (hasDerivAt_sinc3Sq s).deriv
    rw [heq]; exact continuous_sinc3SqDeriv⟩

end PaperLib.MeasureTheory
