module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Holomorphic Gluing Across the Real Axis in a Vertical Strip

This module proves a (under standard Lean axioms) complex-analytic gluing theorem across an open
interval `(-a, a)` of
the real axis inside the infinite vertical strip `Ω = {z : ℂ | |z.re| < a}`: if `HPlus` and
`HMinus` are holomorphic on the upper and lower half-strips `{|z.re| < a ∧ 0 < z.im}` and
`{|z.re| < a ∧ z.im < 0}`, satisfy the one-sided boundary growth bound `O(1 + |z.im|⁻¹)` near `ℝ`,
and have zero distributional jump across `(-a, a)` against smooth compactly supported test
functions, then they glue into a single holomorphic function `H` on `Ω`.

The proof integrates twice vertically to obtain continuous boundary primitives `F₂, G₂`, transfers
the zero-jump condition via two integrations by parts to show that the boundary difference
`f₂ - g₂` is affine on `(-a, a)`, glues `F₂` and `G₂ + c₁ z + c₀` continuously across `(-a, a)`,
applies Morera's theorem across the real axis, and differentiates twice.

## Main declarations

* `Complex.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero`: Morera gluing across
  the real axis for a continuous function holomorphic off `ℝ`.
* `Complex.isExactOn_reProdIm`: Every holomorphic function on an open Cartesian product of real
  intervals admits a global complex primitive.
* `Complex.exists_differentiableOn_strip_of_tendsto_jump_zero`: Under standard Lean axioms,
  holomorphic strip gluing
  across `(-a, a) ⊆ ℝ` under `O(1 + |Im z|⁻¹)` growth and zero distributional jump.
* `Complex.stripGlue_witness_inv_sub_two`: Non-vacuity positive witness `(z - 2)⁻¹` on
  `{|z.re| < 1}`.
* `Complex.not_tendsto_jump_zero_const_one_neg_one`: Sharpness counterexample showing the `±1`
  jump across `ℝ` satisfies differentiability and growth but fails zero-jump and gluing.
* `Complex.not_exists_strip_glue_inv`: Sharpness counterexample showing `z⁻¹` satisfies
  differentiability on both half-strips and the `O(1 + |Im z|⁻¹)` bound yet admits no holomorphic
  gluing across `(-1, 1)` (and hence fails the zero-jump condition).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Complex

/-! ### Morera gluing across the real axis and primitives on products of intervals -/

private lemma integral_boundary_rect_eq_zero_of_im_sign {f : ℂ → ℂ} {U : Set ℂ}
    (hc : ContinuousOn f U) (hd : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0})
    {z w : ℂ} (hR : Rectangle z w ⊆ U)
    (hsign : 0 ≤ min z.im w.im ∨ max z.im w.im ≤ 0) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = 0 := by
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w (hc.mono hR) ?_
  refine hd.mono ?_
  rintro u ⟨hu_re, hu_im⟩
  refine ⟨hR ⟨Ioo_subset_Icc_self hu_re, Ioo_subset_Icc_self hu_im⟩, ?_⟩
  rcases hsign with hpos | hneg
  · exact ne_of_gt (lt_of_le_of_lt hpos hu_im.1)
  · exact ne_of_lt (lt_of_lt_of_le hu_im.2 hneg)

/-- **Morera gluing across the real axis**: if `f : ℂ → ℂ` is continuous on an open set `U` and
complex differentiable at every point of `U` with nonzero imaginary part, then `f` is complex
differentiable on all of `U`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hd : DifferentiableOn ℂ f {z ∈ U | z.im ≠ 0}) :
    DifferentiableOn ℂ f U := by
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  refine ⟨fun z w hR ↦ ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  by_cases h0 : (0 : ℝ) ∈ [[z.im, w.im]]
  · have hR₁ : Rectangle z (w.re : ℂ) ⊆ U := fun u hu ↦ hR ⟨by simpa using hu.1,
      (ordConnected_uIcc (a := z.im) (b := w.im)).uIcc_subset left_mem_uIcc h0
        (by simpa using hu.2)⟩
    have hR₂ : Rectangle (z.re : ℂ) w ⊆ U := fun u hu ↦ hR ⟨by simpa using hu.1,
      (ordConnected_uIcc (a := z.im) (b := w.im)).uIcc_subset h0 right_mem_uIcc
        (by simpa using hu.2)⟩
    have h1 := integral_boundary_rect_eq_zero_of_im_sign hc hd hR₁ (by
      simp only [ofReal_im]
      exact (le_total z.im 0).elim (fun hz ↦ Or.inr (max_le hz le_rfl))
        fun hz ↦ Or.inl (le_min hz le_rfl))
    have h2 := integral_boundary_rect_eq_zero_of_im_sign hc hd hR₂ (by
      simp only [ofReal_im]
      exact (le_total w.im 0).elim (fun hw ↦ Or.inr (max_le le_rfl hw))
        fun hw ↦ Or.inl (le_min le_rfl hw))
    have hvert : ∀ r ∈ [[z.re, w.re]],
        (∫ y : ℝ in z.im..0, f (r + y * I)) + (∫ y : ℝ in (0 : ℝ)..w.im, f (r + y * I)) =
          ∫ y : ℝ in z.im..w.im, f (r + y * I) := fun r hr ↦
      intervalIntegral.integral_add_adjacent_intervals
        (((hc.mono hR).comp (by fun_prop) fun y hy ↦ ⟨by simpa using hr, by
          simpa using (ordConnected_uIcc (a := z.im) (b := w.im)).uIcc_subset
            left_mem_uIcc h0 hy⟩).intervalIntegrable)
        (((hc.mono hR).comp (by fun_prop) fun y hy ↦ ⟨by simpa using hr, by
          simpa using (ordConnected_uIcc (a := z.im) (b := w.im)).uIcc_subset
            h0 right_mem_uIcc hy⟩).intervalIntegrable)
    simp only [ofReal_re, ofReal_im, ofReal_zero, zero_mul, add_zero] at h1 h2
    have hvw := hvert w.re right_mem_uIcc
    have hvz := hvert z.re left_mem_uIcc
    rw [← hvw, ← hvz, smul_add, smul_add]
    simp only [smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  · refine integral_boundary_rect_eq_zero_of_im_sign hc hd hR ?_
    rw [mem_uIcc, not_or] at h0
    rcases le_total z.im w.im with hzw | hwz
    · rw [min_eq_left hzw, max_eq_right hzw]
      exact (lt_or_ge 0 z.im).elim (fun hz ↦ Or.inl hz.le)
        fun hz ↦ Or.inr (le_of_not_ge fun hw ↦ h0.1 ⟨hz, hw⟩)
    · rw [min_eq_right hwz, max_eq_left hwz]
      exact (lt_or_ge 0 w.im).elim (fun hw ↦ Or.inl hw.le)
        fun hw ↦ Or.inr (le_of_not_ge fun hz ↦ h0.2 ⟨hw, hz⟩)

/-- Every complex differentiable function on an open Cartesian product of two real intervals
admits a global complex primitive on that product. -/
theorem isExactOn_reProdIm {f : ℂ → ℂ} {S₁ S₂ : Set ℝ}
    (hS₁_open : IsOpen S₁) (hS₂_open : IsOpen S₂)
    (hS₁_conv : Convex ℝ S₁) (hS₂_conv : Convex ℝ S₂)
    (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hf : DifferentiableOn ℂ f (S₁ ×ℂ S₂)) :
    IsExactOn f (S₁ ×ℂ S₂) := by
  obtain ⟨x₀, hx₀⟩ := hS₁_ne
  obtain ⟨y₀, hy₀⟩ := hS₂_ne
  set z₀ : ℂ := x₀ + y₀ * I
  have hz₀ : z₀ ∈ S₁ ×ℂ S₂ := by simp [z₀, mem_reProdIm, hx₀, hy₀]
  have hcons : IsConservativeOn f (S₁ ×ℂ S₂) := hf.isConservativeOn
  have hcont : ContinuousOn f (S₁ ×ℂ S₂) := hf.continuousOn
  refine ⟨fun w ↦ wedgeIntegral z₀ w f, fun z hz ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hS₁_open.reProdIm hS₂_open) z hz
  have hderiv : HasDerivAt (fun w ↦ wedgeIntegral z₀ z f + wedgeIntegral z w f) (f z) z :=
    ((hcons.mono hball).hasDerivAt_wedgeIntegral (hcont.mono hball) (mem_ball_self hr)).const_add _
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  have hwU : w ∈ S₁ ×ℂ S₂ := hball hw
  have hHoriz (a₁ a₂ b : ℝ) (ha₁ : a₁ ∈ S₁) (ha₂ : a₂ ∈ S₁) (hb : b ∈ S₂) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + b * I)) volume a₁ a₂ := by
    refine (hcont.comp (by fun_prop) fun x hx ↦ ?_).intervalIntegrable
    exact ⟨by simpa using hS₁_conv.ordConnected.uIcc_subset ha₁ ha₂ hx, by simpa using hb⟩
  have hVert (a b₁ b₂ : ℝ) (ha : a ∈ S₁) (hb₁ : b₁ ∈ S₂) (hb₂ : b₂ ∈ S₂) :
      IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) volume b₁ b₂ := by
    refine (hcont.comp (by fun_prop) fun y hy ↦ ?_).intervalIntegrable
    exact ⟨by simpa using ha, by simpa using hS₂_conv.ordConnected.uIcc_subset hb₁ hb₂ hy⟩
  have hI₁ : (∫ x in z₀.re..w.re, f (x + z₀.im * I)) =
      (∫ x in z₀.re..z.re, f (x + z₀.im * I)) + (∫ x in z.re..w.re, f (x + z₀.im * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hHoriz z₀.re z.re z₀.im hz₀.1 hz.1 hz₀.2) (hHoriz z.re w.re z₀.im hz.1 hwU.1 hz₀.2)).symm
  have hI₂ : I • (∫ y in z₀.im..w.im, f (w.re + y * I)) =
      I • (∫ y in z₀.im..z.im, f (w.re + y * I)) + I • (∫ y in z.im..w.im, f (w.re + y * I)) := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (hVert w.re z₀.im z.im hwU.1 hz₀.2 hz.2) (hVert w.re z.im w.im hwU.1 hz.2 hwU.2)]
  have hRect : Rectangle (z.re + z₀.im * I) (w.re + z.im * I) ⊆ S₁ ×ℂ S₂ := by
    rintro u ⟨hu_re, hu_im⟩
    exact ⟨hS₁_conv.ordConnected.uIcc_subset hz.1 hwU.1 (by simpa using hu_re),
      hS₂_conv.ordConnected.uIcc_subset hz₀.2 hz.2 (by simpa using hu_im)⟩
  have hI₀ := hcons (z.re + z₀.im * I) (w.re + z.im * I) hRect
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] at hI₀
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hI₀
  simp only [wedgeIntegral]
  linear_combination hI₁ + hI₂ + hI₀

/-! ### Two vertical primitives and uniform boundary limit on an upper half-strip -/

private lemma hasDerivAt_comp_add_mul_I_im {F f : ℂ → ℂ} {x y : ℝ}
    (hF : HasDerivAt F (f (x + y * I)) (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ F (x + t * I)) (I * f (x + y * I)) y := by
  have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
  have hcomp : HasDerivAt (F ∘ fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (I * f (x + y * I)) y := by
    simpa [smul_eq_mul] using hF.scomp y hline
  exact hcomp

private lemma hasDerivAt_comp_add_mul_I_re {F f : ℂ → ℂ} {x y : ℝ}
    (hF : HasDerivAt F (f (x + y * I)) (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ F (t + y * I)) (f (x + y * I)) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
  have hcomp : HasDerivAt (F ∘ fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) (f (x + y * I)) x := by
    simpa [smul_eq_mul] using hF.scomp x hline
  exact hcomp

private lemma integral_const_sub_mul_log {A C y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ ≤ y₂) :
    (∫ t : ℝ in y₁..y₂, (A + C * (-Real.log t))) =
      ((A + C) * y₂ - C * (y₂ * Real.log y₂)) - ((A + C) * y₁ - C * (y₁ * Real.log y₁)) := by
  have hderiv : ∀ t ∈ uIcc y₁ y₂,
      HasDerivAt (fun s : ℝ ↦ (A + C) * s - C * (s * Real.log s)) (A + C * (-Real.log t)) t := by
    intro t ht
    rw [uIcc_of_le hy₁₂] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hy₁ ht.1).ne'
    have hlog : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
      have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      have h' : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t := h
      simpa [mul_inv_cancel₀ ht0, add_comm] using h'
    have h1 := ((hasDerivAt_id t).const_mul (A + C)).sub (hlog.const_mul C)
    have h1' : HasDerivAt (fun s : ℝ ↦ (A + C) * s - C * (s * Real.log s))
        ((A + C) * 1 - C * (Real.log t + 1)) t := h1
    convert h1' using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ A + C * (-Real.log t)) volume y₁ y₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hy₁₂]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hy₁ ht.1).ne'
    exact (continuousAt_const.add
      (continuousAt_const.mul (Real.continuousAt_log ht0).neg)).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma vertical_cauchy_bound_upper_strip {a C : ℝ} (hC : 0 ≤ C) {f F₁ F₂ : ℂ → ℂ}
    (hf' : DifferentiableOn ℂ f (Ioo (-a) a ×ℂ Ioi (0 : ℝ)))
    (hF₁_diff : DifferentiableOn ℂ F₁ (Ioo (-a) a ×ℂ Ioi (0 : ℝ)))
    (hF₁' : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₁ (f z) z)
    (hF₂' : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₂ (F₁ z) z)
    (hBound : ∀ z : ℂ, |z.re| < a → 0 < z.im → z.im ≤ 1 → ‖f z‖ ≤ C * (1 + z.im⁻¹))
    {r : ℝ} (hra : r < a) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y₁ ∈ Ioc (0 : ℝ) 1, ∀ y₂ ∈ Ioc (0 : ℝ) 1, y₁ ≤ y₂ →
        ‖F₂ (x + y₂ * I) - F₂ (x + y₁ * I)‖ ≤
          ((A + C) * y₂ - C * (y₂ * Real.log y₂)) - ((A + C) * y₁ - C * (y₁ * Real.log y₁)) := by
  have hF₁_cont : ContinuousOn (fun x : ℝ ↦ F₁ (x + I)) (Icc (-r) r) :=
    hF₁_diff.continuousOn.comp (by fun_prop) fun x hx ↦ by
      simp [mem_reProdIm, lt_of_lt_of_le (neg_lt_neg hra) hx.1, lt_of_le_of_lt hx.2 hra]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₁_cont
  set A := max M₁ 0 + C
  refine ⟨A, add_nonneg (le_max_right _ _) hC, fun x hx y₁ hy₁ y₂ hy₂ hy₁₂ ↦ ?_⟩
  have hx_lt : |x| < a := lt_of_le_of_lt (abs_le.mpr hx) hra
  have hF₁_bd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F₁ (x + t * I)‖ ≤ A + C * (-Real.log t) := by
    intro t ht
    have hftc : (∫ s : ℝ in t..1, I * f (x + s * I)) =
        F₁ (x + (1 : ℝ) * I) - F₁ (x + t * I) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ F₁ (x + s * I))
        (fun s hs ↦ ?_) ?_
      · rw [uIcc_of_le ht.2] at hs
        exact hasDerivAt_comp_add_mul_I_im (hF₁' _ (by simpa using hx_lt)
          (by simpa using lt_of_lt_of_le ht.1 hs.1))
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.2]
        exact continuousOn_const.mul (hf'.continuousOn.comp (by fun_prop) fun s hs ↦ by
          simp [mem_reProdIm, abs_lt.mp hx_lt, lt_of_lt_of_le ht.1 hs.1])
    have hint_bd : IntervalIntegrable (fun s : ℝ ↦ C * (1 + s⁻¹)) volume t 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.2]
      exact fun s hs ↦ (continuousAt_const.mul (continuousAt_const.add
        (continuousAt_inv₀ (lt_of_lt_of_le ht.1 hs.1).ne'))).continuousWithinAt
    have hnorm_int : ‖∫ s : ℝ in t..1, I * f (x + s * I)‖ ≤ ∫ s : ℝ in t..1, C * (1 + s⁻¹) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.2
        (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_bd
      rw [norm_mul, norm_I, one_mul]
      simpa using hBound (x + s * I) (by simpa using hx_lt) (by simpa using lt_trans ht.1 hs.1)
        (by simpa using hs.2)
    have hcalc : (∫ s : ℝ in t..1, C * (1 + s⁻¹)) = C * (1 - t - Real.log t) := by
      have hint_inv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume t 1 :=
        intervalIntegral.intervalIntegrable_inv (fun s hs ↦ by
          rw [uIcc_of_le ht.2] at hs; exact (lt_of_lt_of_le ht.1 hs.1).ne') continuousOn_id
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hint_inv,
        intervalIntegral.integral_const, smul_eq_mul, mul_one,
        integral_inv_of_pos ht.1 zero_lt_one, Real.log_div one_ne_zero ht.1.ne', Real.log_one,
        zero_sub]
      ring
    have htri : ‖F₁ (x + t * I)‖ ≤ ‖F₁ (x + I)‖ + ‖F₁ (x + (1 : ℝ) * I) - F₁ (x + t * I)‖ := by
      have : F₁ (x + t * I) = F₁ (x + I) - (F₁ (x + (1 : ℝ) * I) - F₁ (x + t * I)) := by simp
      calc ‖F₁ (x + t * I)‖ = ‖F₁ (x + I) - (F₁ (x + (1 : ℝ) * I) - F₁ (x + t * I))‖ :=
          congrArg norm this
        _ ≤ ‖F₁ (x + I)‖ + ‖F₁ (x + (1 : ℝ) * I) - F₁ (x + t * I)‖ := norm_sub_le _ _
    have hM : ‖F₁ (x + I)‖ ≤ max M₁ 0 := le_trans (hM₁ x hx) (le_max_left _ _)
    rw [← hftc] at htri
    have hsub : C * (1 - t - Real.log t) ≤ C + C * (-Real.log t) := by nlinarith [ht.1]
    linarith
  have hftc₂ : (∫ t : ℝ in y₁..y₂, I * F₁ (x + t * I)) = F₂ (x + y₂ * I) - F₂ (x + y₁ * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ F₂ (x + t * I))
      (fun t ht ↦ ?_) ?_
    · rw [uIcc_of_le hy₁₂] at ht
      exact hasDerivAt_comp_add_mul_I_im (hF₂' _ (by simpa using hx_lt)
        (by simpa using lt_of_lt_of_le hy₁.1 ht.1))
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hy₁₂]
      exact continuousOn_const.mul (hF₁_diff.continuousOn.comp (by fun_prop) fun t ht ↦ by
        simp [mem_reProdIm, abs_lt.mp hx_lt, lt_of_lt_of_le hy₁.1 ht.1])
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ A + C * (-Real.log t)) volume y₁ y₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hy₁₂]
    exact fun t ht ↦ (continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log (lt_of_lt_of_le hy₁.1 ht.1).ne').neg)).continuousWithinAt
  rw [← hftc₂, ← integral_const_sub_mul_log hy₁.1 hy₁₂]
  refine intervalIntegral.norm_integral_le_of_norm_le hy₁₂
    (Filter.Eventually.of_forall fun t ht ↦ ?_) hint₂
  rw [norm_mul, norm_I, one_mul]
  exact hF₁_bd t ⟨lt_trans hy₁.1 ht.1, le_trans ht.2 hy₂.2⟩

private lemma continuousOn_boundary_of_unif_log_bound {a C : ℝ} {F₂ : ℂ → ℂ} {f₂ : ℝ → ℂ}
    (hF₂_cont : ∀ x₀ ∈ Ioo (-a) a, ∀ y ∈ Ioc (0 : ℝ) 1,
      ContinuousAt (fun x : ℝ ↦ F₂ (x + y * I)) x₀)
    (hUnif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖F₂ (x + y * I) - f₂ x‖ ≤ (A + C) * y - C * (y * Real.log y)) :
    ContinuousOn f₂ (Ioo (-a) a) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro x₀ hx₀
  let r := (|x₀| + a) / 2
  have hr : 0 < r := by
    have := abs_lt.mpr hx₀; change 0 < (|x₀| + a) / 2; linarith [abs_nonneg x₀]
  have hra : r < a := by have := abs_lt.mpr hx₀; change (|x₀| + a) / 2 < a; linarith
  obtain ⟨A, _, hA⟩ := hUnif r hr hra
  have hphi_cont : Continuous (fun y : ℝ ↦ (A + C) * y - C * (y * Real.log y)) :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
  have hphi_tendsto : Tendsto (fun y : ℝ ↦ (A + C) * y - C * (y * Real.log y)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hphi_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨y, hy_mem, hy_small⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioc_mem_nhdsGT zero_lt_one) ((Metric.tendsto_nhds.mp hphi_tendsto) (ε / 3) (by positivity)))
  obtain ⟨δ₁, hδ₁, hF₂_δ⟩ := Metric.continuousAt_iff.mp (hF₂_cont x₀ hx₀ y hy_mem)
    (ε / 3) (by positivity)
  let δ := min δ₁ (r - |x₀|)
  have hδ : 0 < δ :=
    lt_min hδ₁ (by have := abs_lt.mpr hx₀; change 0 < (|x₀| + a) / 2 - |x₀|; linarith)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Icc (-r) r := by
    have h1 : |x - x₀| < r - |x₀| :=
      lt_of_lt_of_le (Real.dist_eq x x₀ ▸ hx) (min_le_right _ _)
    have htri : |x| ≤ |x - x₀| + |x₀| := by simpa using abs_add_le (x - x₀) x₀
    exact abs_le.mp (by linarith)
  have hx₀_mem : x₀ ∈ Icc (-r) r :=
    abs_le.mp (by have := abs_lt.mpr hx₀; change |x₀| ≤ (|x₀| + a) / 2; linarith)
  have hphi_bd : (A + C) * y - C * (y * Real.log y) < ε / 3 := by
    have : |(A + C) * y - C * (y * Real.log y)| < ε / 3 := by simpa [Real.dist_eq] using hy_small
    linarith [le_abs_self ((A + C) * y - C * (y * Real.log y))]
  have h1 := hA x hx_mem y hy_mem
  have h2 := hA x₀ hx₀_mem y hy_mem
  have h3 : ‖F₂ (x + y * I) - F₂ (x₀ + y * I)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hF₂_δ (lt_of_lt_of_le hx (min_le_left _ _))
  rw [dist_eq_norm]
  calc ‖f₂ x - f₂ x₀‖
      = ‖-(F₂ (x + y * I) - f₂ x) + (F₂ (x + y * I) - F₂ (x₀ + y * I)) +
          (F₂ (x₀ + y * I) - f₂ x₀)‖ := by ring_nf
    _ ≤ ‖-(F₂ (x + y * I) - f₂ x) + (F₂ (x + y * I) - F₂ (x₀ + y * I))‖ +
          ‖F₂ (x₀ + y * I) - f₂ x₀‖ := norm_add_le _ _
    _ ≤ ‖F₂ (x + y * I) - f₂ x‖ + ‖F₂ (x + y * I) - F₂ (x₀ + y * I)‖ +
          ‖F₂ (x₀ + y * I) - f₂ x₀‖ := by
        linarith [norm_add_le (-(F₂ (x + y * I) - f₂ x)) (F₂ (x + y * I) - F₂ (x₀ + y * I)),
          norm_neg (F₂ (x + y * I) - f₂ x)]
    _ < ε := by linarith

private lemma exists_two_primitives_upper_strip {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | |z.re| < a ∧ 0 < z.im})
    (hBound : ∀ z : ℂ, |z.re| < a → 0 < z.im → z.im ≤ 1 → ‖f z‖ ≤ C * (1 + z.im⁻¹)) :
    ∃ (F₁ F₂ : ℂ → ℂ) (f₂ : ℝ → ℂ),
      (∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₁ (f z) z) ∧
      (∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₂ (F₁ z) z) ∧
      ContinuousOn f₂ (Ioo (-a) a) ∧
      ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
        ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
          ‖F₂ (x + y * I) - f₂ x‖ ≤ (A + C) * y - C * (y * Real.log y) := by
  have hU_eq : {z : ℂ | |z.re| < a ∧ 0 < z.im} = Ioo (-a) a ×ℂ Ioi (0 : ℝ) := by
    ext z; simp [mem_reProdIm, abs_lt]
  have hf' : DifferentiableOn ℂ f (Ioo (-a) a ×ℂ Ioi (0 : ℝ)) := hU_eq ▸ hf
  obtain ⟨F₁, hF₁⟩ := isExactOn_reProdIm isOpen_Ioo isOpen_Ioi (convex_Ioo _ _) (convex_Ioi _)
    ⟨0, by simp [ha]⟩ ⟨1, by simp⟩ hf'
  have hF₁_diff : DifferentiableOn ℂ F₁ (Ioo (-a) a ×ℂ Ioi (0 : ℝ)) :=
    fun z hz ↦ (hF₁ z hz).differentiableAt.differentiableWithinAt
  obtain ⟨F₂, hF₂⟩ := isExactOn_reProdIm isOpen_Ioo isOpen_Ioi (convex_Ioo _ _) (convex_Ioi _)
    ⟨0, by simp [ha]⟩ ⟨1, by simp⟩ hF₁_diff
  have hF₁' : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₁ (f z) z :=
    fun z hre him ↦ hF₁ z (by simp [mem_reProdIm, abs_lt.mp hre, him])
  have hF₂' : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₂ (F₁ z) z :=
    fun z hre him ↦ hF₂ z (by simp [mem_reProdIm, abs_lt.mp hre, him])
  have hCauchyBound : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y₁ ∈ Ioc (0 : ℝ) 1, ∀ y₂ ∈ Ioc (0 : ℝ) 1, y₁ ≤ y₂ →
        ‖F₂ (x + y₂ * I) - F₂ (x + y₁ * I)‖ ≤
          ((A + C) * y₂ - C * (y₂ * Real.log y₂)) - ((A + C) * y₁ - C * (y₁ * Real.log y₁)) :=
    fun _ _ hra ↦ vertical_cauchy_bound_upper_strip hC hf' hF₁_diff hF₁' hF₂' hBound hra
  let f₂ : ℝ → ℂ := fun x ↦ limUnder (𝓝[>] (0 : ℝ)) (fun y ↦ F₂ (x + y * I))
  have hphi_tendsto : ∀ A : ℝ,
      Tendsto (fun y : ℝ ↦ (A + C) * y - C * (y * Real.log y)) (𝓝[>] 0) (𝓝 0) := by
    intro A
    have hcont : Continuous (fun y : ℝ ↦ (A + C) * y - C * (y * Real.log y)) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htendsto : ∀ x ∈ Ioo (-a) a, Tendsto (fun y : ℝ ↦ F₂ (x + y * I)) (𝓝[>] 0) (𝓝 (f₂ x)) := by
    intro x hx
    let r := (|x| + a) / 2
    have hr : 0 < r := by positivity
    have hra : r < a := by have := abs_lt.mpr hx; change (|x| + a) / 2 < a; linarith
    obtain ⟨A, _, hA⟩ := hCauchyBound r hr hra
    have hx_mem : x ∈ Icc (-r) r :=
      abs_le.mp (by have := abs_lt.mpr hx; change |x| ≤ (|x| + a) / 2; linarith)
    have hcauchy : Cauchy (Filter.map (fun y : ℝ ↦ F₂ (x + y * I)) (𝓝[>] 0)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      have h0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc (0 : ℝ) 1 ∧
          |(A + C) * y - C * (y * Real.log y)| < ε / 2 := by
        have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
        have h2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), |(A + C) * y - C * (y * Real.log y)| < ε / 2 := by
          simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hphi_tendsto A) (ε / 2) (half_pos hε)
        exact h1.and h2
      refine ⟨(fun y : ℝ ↦ F₂ (x + y * I)) '' {y : ℝ | y ∈ Ioc (0 : ℝ) 1 ∧
          |(A + C) * y - C * (y * Real.log y)| < ε / 2}, Filter.image_mem_map h0, ?_⟩
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      rw [dist_eq_norm]
      rcases le_total y₁ y₂ with h12 | h21
      · calc ‖F₂ (x + y₁ * I) - F₂ (x + y₂ * I)‖
            = ‖F₂ (x + y₂ * I) - F₂ (x + y₁ * I)‖ := norm_sub_rev _ _
          _ ≤ ((A + C) * y₂ - C * (y₂ * Real.log y₂)) - ((A + C) * y₁ - C * (y₁ * Real.log y₁)) :=
              hA x hx_mem y₁ hy₁.1 y₂ hy₂.1 h12
          _ ≤ |(A + C) * y₂ - C * (y₂ * Real.log y₂)| +
                |(A + C) * y₁ - C * (y₁ * Real.log y₁)| := by
              linarith [le_abs_self ((A + C) * y₂ - C * (y₂ * Real.log y₂)),
                neg_le_abs ((A + C) * y₁ - C * (y₁ * Real.log y₁))]
          _ < ε := by linarith [hy₁.2, hy₂.2]
      · calc ‖F₂ (x + y₁ * I) - F₂ (x + y₂ * I)‖
            ≤ ((A + C) * y₁ - C * (y₁ * Real.log y₁)) - ((A + C) * y₂ - C * (y₂ * Real.log y₂)) :=
              hA x hx_mem y₂ hy₂.1 y₁ hy₁.1 h21
          _ ≤ |(A + C) * y₁ - C * (y₁ * Real.log y₁)| +
                |(A + C) * y₂ - C * (y₂ * Real.log y₂)| := by
              linarith [le_abs_self ((A + C) * y₁ - C * (y₁ * Real.log y₁)),
                neg_le_abs ((A + C) * y₂ - C * (y₂ * Real.log y₂))]
          _ < ε := by linarith [hy₁.2, hy₂.2]
    exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy)
  have hUnif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖F₂ (x + y * I) - f₂ x‖ ≤ (A + C) * y - C * (y * Real.log y) := by
    intro r hr hra
    obtain ⟨A, hA0, hA⟩ := hCauchyBound r hr hra
    refine ⟨A, hA0, fun x hx y hy ↦ ?_⟩
    have hx_oo : x ∈ Ioo (-a) a := ⟨lt_of_lt_of_le (neg_lt_neg hra) hx.1, lt_of_le_of_lt hx.2 hra⟩
    have hL : Tendsto (fun t : ℝ ↦ ‖F₂ (x + y * I) - F₂ (x + t * I)‖)
        (𝓝[>] 0) (𝓝 ‖F₂ (x + y * I) - f₂ x‖) :=
      ((tendsto_const_nhds.sub (htendsto x hx_oo)).norm)
    have hR : Tendsto (fun t : ℝ ↦
        ((A + C) * y - C * (y * Real.log y)) - ((A + C) * t - C * (t * Real.log t)))
        (𝓝[>] 0) (𝓝 ((A + C) * y - C * (y * Real.log y))) := by
      simpa using tendsto_const_nhds.sub (hphi_tendsto A)
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [Ioc_mem_nhdsGT hy.1] with t ht
    exact hA x hx t ⟨ht.1, le_trans ht.2 hy.2⟩ y hy ht.2
  have hf₂_cont : ContinuousOn f₂ (Ioo (-a) a) :=
    continuousOn_boundary_of_unif_log_bound (fun x₀ hx₀ y hy ↦ (hasDerivAt_comp_add_mul_I_re
      (hF₂' (x₀ + y * I) (by simpa using abs_lt.mpr hx₀) (by simpa using hy.1))).continuousAt)
      hUnif
  exact ⟨F₁, F₂, f₂, hF₁', hF₂', hf₂_cont, hUnif⟩

/-! ### Twice integration by parts and affine boundary difference -/

private lemma exists_subinterval_of_tsupport_subset_Ioo {E : Type*} [Zero E]
    {a : ℝ} (ha : 0 < a) {η : ℝ → E}
    (hsupp : HasCompactSupport η) (htsupp : tsupport η ⊆ Ioo (-a) a) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ tsupport η ⊆ Ioo (-r) r := by
  by_cases hne : (tsupport η).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hsupp.exists_isMaxOn hne continuous_abs.continuousOn
    have hx₀_lt : |x₀| < a := abs_lt.mpr (htsupp hx₀)
    refine ⟨(|x₀| + a) / 2, by positivity, by linarith, fun x hx ↦ ?_⟩
    have hle : |x| ≤ |x₀| := hmax hx
    exact abs_lt.mp (by linarith)
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨a / 2, half_pos ha, half_lt_self ha, by simp [hne]⟩

private lemma tsupport_deriv_subset' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ → E) : tsupport (deriv η) ⊆ tsupport η := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hnot
  apply hx
  have hev : η =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simpa using hev.deriv_eq

private lemma integral_mul_eq_integral_deriv_deriv_mul {a r s : ℝ} (hr : 0 < r) (hra : r < a)
    {f F₁ F₂ : ℂ → ℂ} {η : ℝ → ℂ}
    (hη_smooth : ContDiff ℝ ∞ η) (hη_tsupp : tsupport η ⊆ Ioo (-r) r)
    (hf_cont : ContinuousOn (fun x : ℝ ↦ f (x + s * I)) (Ioo (-a) a))
    (hF₁ : ∀ x ∈ Icc (-r) r, HasDerivAt F₁ (f (x + s * I)) (x + s * I))
    (hF₂ : ∀ x ∈ Icc (-r) r, HasDerivAt F₂ (F₁ (x + s * I)) (x + s * I)) :
    (∫ x : ℝ, η x * f (x + s * I)) =
      ∫ x : ℝ in (-r)..r, deriv (deriv η) x * F₂ (x + s * I) := by
  have hη_zero : ∀ x, x ∉ Ioo (-r) r → η x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hη_tsupp h))
  have hdη_zero : ∀ x, x ∉ Ioo (-r) r → deriv η x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (hη_tsupp (tsupport_deriv_subset' η h)))
  have hle : -r ≤ r := by linarith
  have hfull : (∫ x : ℝ, η x * f (x + s * I)) = ∫ x : ℝ in (-r)..r, η x * f (x + s * I) := by
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc (-r) r)]
    intro x hx
    have : x ∉ Ioo (-r) r := fun h ↦ hx ⟨h.1, h.2.le⟩
    simp [hη_zero x this]
  rw [hfull]
  have hF₁_deriv : ∀ x ∈ uIcc (-r) r,
      HasDerivAt (fun t : ℝ ↦ F₁ (t + s * I)) (f (x + s * I)) x := by
    intro x hx; rw [uIcc_of_le hle] at hx
    exact hasDerivAt_comp_add_mul_I_re (hF₁ x hx)
  have hF₂_deriv : ∀ x ∈ uIcc (-r) r,
      HasDerivAt (fun t : ℝ ↦ F₂ (t + s * I)) (F₁ (x + s * I)) x := by
    intro x hx; rw [uIcc_of_le hle] at hx
    exact hasDerivAt_comp_add_mul_I_re (hF₂ x hx)
  have hη_deriv : ∀ x ∈ uIcc (-r) r, HasDerivAt η (deriv η x) x :=
    fun x _ ↦ (hη_smooth.differentiable (by simp) x).hasDerivAt
  have hdη_smooth : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη_smooth).2
  have hdη_deriv : ∀ x ∈ uIcc (-r) r, HasDerivAt (deriv η) (deriv (deriv η) x) x :=
    fun x _ ↦ (hdη_smooth.differentiable (by simp) x).hasDerivAt
  have hddη_cont : Continuous (deriv (deriv η)) :=
    (contDiff_infty_iff_deriv.mp hdη_smooth).2.continuous
  have hf_int : IntervalIntegrable (fun x : ℝ ↦ f (x + s * I)) volume (-r) r := by
    refine (hf_cont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hle]
    exact fun x hx ↦ ⟨lt_of_lt_of_le (neg_lt_neg hra) hx.1, lt_of_le_of_lt hx.2 hra⟩
  have hF₁_int : IntervalIntegrable (fun x : ℝ ↦ F₁ (x + s * I)) volume (-r) r :=
    ContinuousOn.intervalIntegrable fun x hx ↦
      (hF₁_deriv x hx).continuousAt.continuousWithinAt
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hη_deriv hF₁_deriv (hdη_smooth.continuous.intervalIntegrable (-r) r) hf_int
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hdη_deriv hF₂_deriv (hddη_cont.intervalIntegrable (-r) r) hF₁_int
  have hnr : -r ∉ Ioo (-r) r := by simp
  have hpr : r ∉ Ioo (-r) r := by simp
  rw [h1, hη_zero r hpr, hη_zero (-r) hnr, h2, hdη_zero r hpr, hdη_zero (-r) hnr]
  simp

private lemma exists_contDiff_deriv_eq_of_integral_eq_zero {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ}
    (hu_smooth : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u)
    (hu_tsupp : tsupport u ⊆ Ioo (-a) a) (hu_int : ∫ t : ℝ, u t = 0) :
    ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ Ioo (-a) a ∧ deriv U = u := by
  obtain ⟨r, hr, hra, hsub⟩ := exists_subinterval_of_tsupport_subset_Ioo ha hu_supp hu_tsupp
  let U : ℝ → ℝ := fun x ↦ ∫ t : ℝ in (-r)..x, u t
  have hU_deriv : ∀ x : ℝ, HasDerivAt U (u x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hu_smooth.continuous.intervalIntegrable _ _)
      (hu_smooth.continuous.stronglyMeasurableAtFilter _ _) hu_smooth.continuous.continuousAt
  have hdU : deriv U = u := funext fun x ↦ (hU_deriv x).deriv
  have hU_smooth : ContDiff ℝ ∞ U :=
    contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hU_deriv x).differentiableAt, hdU ▸ hu_smooth⟩
  have hu_zero : ∀ x, x ∉ Ioo (-r) r → u x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub h))
  have hU_zero : ∀ x, x ∉ Icc (-r) r → U x = 0 := by
    intro x hx
    simp only [U]
    rcases lt_or_ge x (-r) with hlt | hge
    · rw [intervalIntegral.integral_symm]
      have : ∫ t : ℝ in x..(-r), u t = 0 :=
        intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le hlt.le] at ht
          exact hu_zero t (fun h ↦ not_lt_of_ge ht.2 h.1))
      simp [this]
    · have hgt : r < x := lt_of_not_ge fun hle ↦ hx ⟨hge, hle⟩
      have h1 : (∫ t : ℝ in (-r)..r, u t) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact hu_int
        · intro t ht; exact hu_zero t (fun h ↦ ht ⟨h.1, h.2.le⟩)
      have h2 : (∫ t : ℝ in r..x, u t) = 0 :=
        intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le hgt.le] at ht
          exact hu_zero t (fun h ↦ not_lt_of_ge ht.1.le h.2))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hu_smooth.continuous.intervalIntegrable (-r) r)
        (hu_smooth.continuous.intervalIntegrable r x), h1, h2, add_zero]
  have hsupp_sub : tsupport U ⊆ Icc (-r) r :=
    closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (hU_zero x h)) isClosed_Icc
  refine ⟨U, hU_smooth, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans hsupp_sub), hsupp_sub.trans fun x hx ↦
    ⟨lt_of_lt_of_le (neg_lt_neg hra) hx.1, lt_of_le_of_lt hx.2 hra⟩, hdU⟩

private lemma exists_dual_moment_bump_pair {a : ℝ} (ha : 0 < a) :
    ∃ φ₀ φ₁ : ℝ → ℝ,
      ContDiff ℝ ∞ φ₀ ∧ HasCompactSupport φ₀ ∧ tsupport φ₀ ⊆ Ioo (-a) a ∧
      (∫ x : ℝ, φ₀ x = 1) ∧ (∫ x : ℝ, x * φ₀ x = 0) ∧
      ContDiff ℝ ∞ φ₁ ∧ HasCompactSupport φ₁ ∧ tsupport φ₁ ⊆ Ioo (-a) a ∧
      (∫ x : ℝ, φ₁ x = 0) ∧ (∫ x : ℝ, x * φ₁ x = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨a / 4, a / 2, by positivity, by linarith⟩
  let φ₀ : ℝ → ℝ := b.normed volume
  let φ₁ : ℝ → ℝ := fun x ↦ -deriv φ₀ x
  have hφ₀_smooth : ContDiff ℝ ∞ φ₀ := b.contDiff_normed
  have hφ₀_supp : HasCompactSupport φ₀ := b.hasCompactSupport_normed
  have hφ₀_tsupp : tsupport φ₀ ⊆ Ioo (-a) a := by
    rw [b.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    exact abs_lt.mp (lt_of_le_of_lt hx (by change a / 2 < a; linarith))
  have hφ₀_int : ∫ x : ℝ, φ₀ x = 1 := b.integral_normed
  have hφ₀_mom : ∫ x : ℝ, x * φ₀ x = 0 := by
    have hneg : (∫ x : ℝ, x * φ₀ x) = ∫ x : ℝ, (-x) * φ₀ (-x) :=
      (integral_neg_eq_self (fun x : ℝ ↦ x * φ₀ x) volume).symm
    have heven : ∀ x : ℝ, (-x) * φ₀ (-x) = -(x * φ₀ x) := fun x ↦ by
      dsimp only [φ₀]; rw [b.normed_neg x]; ring
    simp_rw [heven, integral_neg] at hneg
    linarith
  have hφ₁_smooth : ContDiff ℝ ∞ φ₁ := (contDiff_infty_iff_deriv.mp hφ₀_smooth).2.neg
  have hφ₁_tsupp : tsupport φ₁ ⊆ tsupport φ₀ :=
    closure_minimal (fun x hx ↦ tsupport_deriv_subset' φ₀ (subset_closure (by simpa [φ₁] using hx)))
      isClosed_closure
  have hφ₁_supp : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact hφ₀_supp (subset_closure.trans hφ₁_tsupp)
  obtain ⟨r, _, _, hsub⟩ := exists_subinterval_of_tsupport_subset_Ioo ha hφ₀_supp hφ₀_tsupp
  have h0 : ∀ x, x ∉ Ioo (-r) r → φ₀ x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub hm))
  have h1 : ∀ x, x ∉ Ioo (-r) r → φ₁ x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub (hφ₁_tsupp hm)))
  have hd_cont : Continuous (deriv φ₀) := (contDiff_infty_iff_deriv.mp hφ₀_smooth).2.continuous
  have hφ₁_int : ∫ x : ℝ, φ₁ x = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-r) r)
      (fun x hx ↦ h1 x (fun hm ↦ hx ⟨hm.1, hm.2.le⟩)),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    simp only [φ₁, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ₀_smooth.differentiable (by simp) x).hasDerivAt)
      (hd_cont.intervalIntegrable (-r) r), h0 r (by simp), h0 (-r) (by simp)]
    simp
  have hφ₁_mom : ∫ x : ℝ, x * φ₁ x = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-r) r)
      (fun x hx ↦ by simp [h1 x (fun hm ↦ hx ⟨hm.1, hm.2.le⟩)]),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    have hneg : (∫ x : ℝ in (-r)..r, x * φ₁ x) = -(∫ x : ℝ in (-r)..r, x * deriv φ₀ x) := by
      simp [φ₁, intervalIntegral.integral_neg]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ (hφ₀_smooth.differentiable (by simp) x).hasDerivAt)
      intervalIntegrable_const (hd_cont.intervalIntegrable (-r) r)
    simp only [id_eq, h0 r (by simp), h0 (-r) (by simp), mul_zero, sub_self, one_mul,
      zero_sub] at hibp
    rw [hneg, hibp, neg_neg, intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [h0 x (fun hm ↦ hx ⟨hm.1, hm.2.le⟩)]).trans hφ₀_int
  exact ⟨φ₀, φ₁, hφ₀_smooth, hφ₀_supp, hφ₀_tsupp, hφ₀_int, hφ₀_mom,
    hφ₁_smooth, hφ₁_supp, hφ₁_tsupp.trans hφ₀_tsupp, hφ₁_int, hφ₁_mom⟩

private lemma integral_smul_sub_affine_eq_zero {a : ℝ} (ha : 0 < a) {h : ℝ → ℂ}
    {φ₀ φ₁ g : ℝ → ℝ}
    (hφ₀_smooth : ContDiff ℝ ∞ φ₀) (hφ₀_supp : HasCompactSupport φ₀)
    (hφ₀_tsupp : tsupport φ₀ ⊆ Ioo (-a) a) (hφ₀_int : ∫ x : ℝ, φ₀ x = 1)
    (hφ₀_mom : ∫ x : ℝ, x * φ₀ x = 0)
    (hφ₁_smooth : ContDiff ℝ ∞ φ₁) (hφ₁_supp : HasCompactSupport φ₁)
    (hφ₁_tsupp : tsupport φ₁ ⊆ Ioo (-a) a) (hφ₁_int : ∫ x : ℝ, φ₁ x = 0)
    (hφ₁_mom : ∫ x : ℝ, x * φ₁ x = 1)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_tsupp : tsupport g ⊆ Ioo (-a) a)
    (horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-a) a →
      ∫ x : ℝ, deriv (deriv η) x • h x = 0)
    (hgh_int : Integrable (fun x : ℝ ↦ g x • h x) volume)
    (hφ₀h_int : Integrable (fun x : ℝ ↦ φ₀ x • h x) volume)
    (hφ₁h_int : Integrable (fun x : ℝ ↦ φ₁ x • h x) volume) :
    ∫ x : ℝ, g x • (h x - ((∫ y : ℝ, φ₁ y • h y) * x + ∫ y : ℝ, φ₀ y • h y)) = 0 := by
  let c₀ : ℂ := ∫ x : ℝ, φ₀ x • h x
  let c₁ : ℂ := ∫ x : ℝ, φ₁ x • h x
  let m₀ : ℝ := ∫ t : ℝ, g t
  let m₁ : ℝ := ∫ t : ℝ, t * g t
  let w : ℝ → ℝ := fun x ↦ g x - m₀ * φ₀ x - m₁ * φ₁ x
  have hw_smooth : ContDiff ℝ ∞ w :=
    (hg_smooth.sub (contDiff_const.mul hφ₀_smooth)).sub (contDiff_const.mul hφ₁_smooth)
  have hw_tsupp : tsupport w ⊆ Ioo (-a) a := by
    have h1 : tsupport (fun x ↦ g x - m₀ * φ₀ x) ⊆ tsupport g ∪ tsupport φ₀ :=
      (tsupport_sub _ _).trans (union_subset_union_right _
        (tsupport_mul_subset_right (f := fun _ ↦ m₀) (g := φ₀)))
    have h2 : tsupport w ⊆ tsupport (fun x ↦ g x - m₀ * φ₀ x) ∪ tsupport φ₁ :=
      (tsupport_sub _ _).trans (union_subset_union_right _
        (tsupport_mul_subset_right (f := fun _ ↦ m₁) (g := φ₁)))
    exact h2.trans (union_subset (h1.trans (union_subset hg_tsupp hφ₀_tsupp)) hφ₁_tsupp)
  have hw_supp : HasCompactSupport w := (hg_supp.sub hφ₀_supp.mul_left).sub hφ₁_supp.mul_left
  have hg_int : Integrable g volume := hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  have hxg_int : Integrable (fun x : ℝ ↦ x * g x) volume :=
    (continuous_id.mul hg_smooth.continuous).integrable_of_hasCompactSupport hg_supp.mul_left
  have hφ₀_ig : Integrable φ₀ volume :=
    hφ₀_smooth.continuous.integrable_of_hasCompactSupport hφ₀_supp
  have hxφ₀_ig : Integrable (fun x : ℝ ↦ x * φ₀ x) volume :=
    (continuous_id.mul hφ₀_smooth.continuous).integrable_of_hasCompactSupport hφ₀_supp.mul_left
  have hφ₁_ig : Integrable φ₁ volume :=
    hφ₁_smooth.continuous.integrable_of_hasCompactSupport hφ₁_supp
  have hxφ₁_ig : Integrable (fun x : ℝ ↦ x * φ₁ x) volume :=
    (continuous_id.mul hφ₁_smooth.continuous).integrable_of_hasCompactSupport hφ₁_supp.mul_left
  have hw_int : ∫ x : ℝ, w x = 0 := by
    have h1 : (∫ x : ℝ, g x - m₀ * φ₀ x) = (∫ x : ℝ, g x) - m₀ * (∫ x : ℝ, φ₀ x) := by
      simpa [Pi.sub_apply, integral_const_mul] using integral_sub hg_int (hφ₀_ig.const_mul m₀)
    have h2 : (∫ x : ℝ, (g x - m₀ * φ₀ x) - m₁ * φ₁ x) =
        (∫ x : ℝ, g x - m₀ * φ₀ x) - m₁ * (∫ x : ℝ, φ₁ x) := by
      simpa [Pi.sub_apply, integral_const_mul] using
        integral_sub (hg_int.sub (hφ₀_ig.const_mul m₀)) (hφ₁_ig.const_mul m₁)
    change (∫ x : ℝ, (g x - m₀ * φ₀ x) - m₁ * φ₁ x) = 0
    rw [h2, h1, hφ₀_int, hφ₁_int]; simp [m₀]
  have hw_mom : ∫ x : ℝ, x * w x = 0 := by
    have heq : (fun x : ℝ ↦ x * w x) =
        fun x ↦ (x * g x - m₀ * (x * φ₀ x)) - m₁ * (x * φ₁ x) := by
      ext x; simp [w]; ring
    have h1 : (∫ x : ℝ, x * g x - m₀ * (x * φ₀ x)) =
        (∫ x : ℝ, x * g x) - m₀ * (∫ x : ℝ, x * φ₀ x) := by
      simpa [Pi.sub_apply, integral_const_mul] using integral_sub hxg_int (hxφ₀_ig.const_mul m₀)
    have h2 : (∫ x : ℝ, (x * g x - m₀ * (x * φ₀ x)) - m₁ * (x * φ₁ x)) =
        (∫ x : ℝ, x * g x - m₀ * (x * φ₀ x)) - m₁ * (∫ x : ℝ, x * φ₁ x) := by
      simpa [Pi.sub_apply, integral_const_mul] using
        integral_sub (hxg_int.sub (hxφ₀_ig.const_mul m₀)) (hxφ₁_ig.const_mul m₁)
    rw [heq, h2, h1, hφ₀_mom, hφ₁_mom]; simp [m₁]
  obtain ⟨W₁, hW₁_smooth, hW₁_supp, hW₁_tsupp, hW₁_deriv⟩ :=
    exists_contDiff_deriv_eq_of_integral_eq_zero ha hw_smooth hw_supp hw_tsupp hw_int
  have hW₁_int : ∫ x : ℝ, W₁ x = 0 := by
    obtain ⟨r, _, _, hsub⟩ := exists_subinterval_of_tsupport_subset_Ioo ha hW₁_supp hW₁_tsupp
    have h0 : ∀ x, x ∉ Ioo (-r) r → W₁ x = 0 :=
      fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub hm))
    have hw0 : ∀ x, x ∉ Ioo (-r) r → w x = 0 := fun x hx ↦ hW₁_deriv ▸
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsub (tsupport_deriv_subset' W₁ hm)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-r) r)
      (fun x hx ↦ h0 x (fun hm ↦ hx ⟨hm.1, hm.2.le⟩)),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -r) (b := r)
      (fun x _ ↦ hasDerivAt_id x)
      (fun x _ ↦ hW₁_deriv ▸ (hW₁_smooth.differentiable (by simp) x).hasDerivAt)
      intervalIntegrable_const (hw_smooth.continuous.intervalIntegrable (-r) r)
    simp only [id_eq, h0 r (by simp), h0 (-r) (by simp), mul_zero, sub_self, one_mul,
      zero_sub] at hibp
    have : ∫ x : ℝ in (-r)..r, x * w x = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ by simp [hw0 x (fun hm ↦ hx ⟨hm.1, hm.2.le⟩)]), hw_mom]
    linarith
  obtain ⟨W₂, hW₂_smooth, hW₂_supp, hW₂_tsupp, hW₂_deriv⟩ :=
    exists_contDiff_deriv_eq_of_integral_eq_zero ha hW₁_smooth hW₁_supp hW₁_tsupp hW₁_int
  have hw_orth : ∫ x : ℝ, w x • h x = 0 := by
    have hdd : deriv (deriv W₂) = w := by rw [hW₂_deriv, hW₁_deriv]
    simpa [hdd] using horth W₂ hW₂_smooth hW₂_supp hW₂_tsupp
  have hdecomp : (∫ x : ℝ, w x • h x) = (∫ x : ℝ, g x • h x) - m₀ • c₀ - m₁ • c₁ := by
    have hfn : (fun x : ℝ ↦ w x • h x) =
        fun x ↦ (g x • h x - m₀ • (φ₀ x • h x)) - m₁ • (φ₁ x • h x) := by
      ext x; simp [w, sub_smul, mul_smul]
    have h1 : (∫ x : ℝ, g x • h x - m₀ • (φ₀ x • h x)) = (∫ x : ℝ, g x • h x) - m₀ • c₀ := by
      have hs := integral_sub hgh_int (hφ₀h_int.smul m₀)
      simp only [Pi.smul_apply, integral_smul] at hs
      exact hs
    have h2 : (∫ x : ℝ, (g x • h x - m₀ • (φ₀ x • h x)) - m₁ • (φ₁ x • h x)) =
        (∫ x : ℝ, g x • h x - m₀ • (φ₀ x • h x)) - m₁ • c₁ := by
      have hs := integral_sub (hgh_int.sub (hφ₀h_int.smul m₀)) (hφ₁h_int.smul m₁)
      simp only [Pi.smul_apply, integral_smul] at hs
      exact hs
    rw [hfn, h2, h1]
  have haff_fn : (fun x : ℝ ↦ g x • (c₁ * x + c₀)) = fun x ↦ (x * g x) • c₁ + g x • c₀ := by
    ext x; simp [real_smul]; ring
  have haff_int : (∫ x : ℝ, g x • (c₁ * x + c₀)) = m₁ • c₁ + m₀ • c₀ := by
    rw [haff_fn, integral_add (hxg_int.smul_const c₁) (hg_int.smul_const c₀),
      integral_smul_const, integral_smul_const]
  have hg_aff_int : Integrable (fun x : ℝ ↦ g x • (c₁ * x + c₀)) volume := by
    rw [haff_fn]; exact (hxg_int.smul_const c₁).add (hg_int.smul_const c₀)
  have hsub_fn : (fun x : ℝ ↦ g x • (h x - (c₁ * x + c₀))) =
      fun x ↦ g x • h x - g x • (c₁ * x + c₀) := by ext x; simp [smul_sub]
  change ∫ x : ℝ, g x • (h x - (c₁ * x + c₀)) = 0
  rw [hsub_fn, integral_sub hgh_int hg_aff_int, haff_int]
  rw [hw_orth] at hdecomp
  linear_combination -hdecomp

private lemma exists_affine_of_integral_deriv_deriv_smul_eq_zero {a : ℝ} (ha : 0 < a)
    {h : ℝ → ℂ} (hh_cont : ContinuousOn h (Ioo (-a) a))
    (horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-a) a →
      ∫ x : ℝ, deriv (deriv η) x • h x = 0) :
    ∃ c₁ c₀ : ℂ, ∀ x ∈ Ioo (-a) a, h x = c₁ * x + c₀ := by
  obtain ⟨φ₀, φ₁, hφ₀_smooth, hφ₀_supp, hφ₀_tsupp, hφ₀_int, hφ₀_mom,
    hφ₁_smooth, hφ₁_supp, hφ₁_tsupp, hφ₁_int, hφ₁_mom⟩ := exists_dual_moment_bump_pair ha
  let c₀ : ℂ := ∫ x : ℝ, φ₀ x • h x
  let c₁ : ℂ := ∫ x : ℝ, φ₁ x • h x
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ h x - (c₁ * x + c₀)) (Ioo (-a) a) volume :=
    (hh_cont.sub (((continuous_const.mul continuous_ofReal).add
      continuous_const).continuousOn)).locallyIntegrableOn measurableSet_Ioo
  have hIntSmul : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo (-a) a →
      Integrable (fun x : ℝ ↦ g x • h x) volume := by
    intro g hg_smooth hg_supp hg_tsupp
    have hcont_gh : Continuous (fun x : ℝ ↦ g x • h x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ioo (-a) a
      · exact hg_smooth.continuous.continuousAt.smul (hh_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds
          (fun hm ↦ hx (hg_tsupp hm))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    exact hcont_gh.integrable_of_hasCompactSupport hg_supp.smul_right
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo (-a) a → h x - (c₁ * x + c₀) = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg_smooth hg_supp hg_tsupp
    exact integral_smul_sub_affine_eq_zero ha hφ₀_smooth hφ₀_supp hφ₀_tsupp hφ₀_int hφ₀_mom
      hφ₁_smooth hφ₁_supp hφ₁_tsupp hφ₁_int hφ₁_mom hg_smooth hg_supp hg_tsupp horth
      (hIntSmul g hg_smooth hg_supp hg_tsupp)
      (hIntSmul φ₀ hφ₀_smooth hφ₀_supp hφ₀_tsupp)
      (hIntSmul φ₁ hφ₁_smooth hφ₁_supp hφ₁_tsupp)
  refine ⟨c₁, c₀, fun x₀ hx₀ ↦ ?_⟩
  by_contra hne
  have hcont_k : ContinuousAt (fun x : ℝ ↦ h x - (c₁ * x + c₀)) x₀ :=
    (hh_cont.continuousAt (isOpen_Ioo.mem_nhds hx₀)).sub
      ((continuousAt_const.mul continuous_ofReal.continuousAt).add continuousAt_const)
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ Ioo (-a) a ∧ h x - (c₁ * x + c₀) ≠ 0 :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hx₀) (hcont_k.eventually_ne (sub_ne_zero.mpr hne))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hpos : 0 < volume (Metric.ball x₀ δ) := Metric.measure_ball_pos volume x₀ hδ
  have hzero : volume (Metric.ball x₀ δ) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    exact fun imp ↦ (hball hx).2 (imp (hball hx).1)
  exact hpos.ne' hzero

private lemma integral_jump_eq_deriv_deriv {a r : ℝ} (hr : 0 < r) (hra : r < a)
    {HPlus HMinus F₁ F₂ G₁ G₂ : ℂ → ℂ} {ηc : ℝ → ℂ}
    (hPlus : DifferentiableOn ℂ HPlus {z : ℂ | |z.re| < a ∧ 0 < z.im})
    (hMinus : DifferentiableOn ℂ HMinus {z : ℂ | |z.re| < a ∧ z.im < 0})
    (hF₁ : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₁ (HPlus z) z)
    (hF₂ : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₂ (F₁ z) z)
    (hG₁ : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt G₁ (HMinus z) z)
    (hG₂ : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt G₂ (G₁ z) z)
    (hηc_smooth : ContDiff ℝ ∞ ηc) (hηc_supp : HasCompactSupport ηc)
    (hηc_tsupp : tsupport ηc ⊆ Ioo (-a) a) (hsub : tsupport ηc ⊆ Ioo (-r) r) :
    ∀ᶠ (y : ℝ) in 𝓝[>] (0 : ℝ),
      (∫ x : ℝ, ηc x * (HPlus (x + y * I) - HMinus (x - y * I))) =
        ∫ x : ℝ in (-r)..r, deriv (deriv ηc) x * (F₂ (x + y * I) - G₂ (x - y * I)) := by
  refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
  change 0 < y at hy
  have hP_cont : ContinuousOn (fun x : ℝ ↦ HPlus (x + y * I)) (Ioo (-a) a) :=
    hPlus.continuousOn.comp (by fun_prop) fun x hx ↦ by simp [abs_lt.mpr hx, hy]
  have hM_cont : ContinuousOn (fun x : ℝ ↦ HMinus (x + (-y) * I)) (Ioo (-a) a) :=
    hMinus.continuousOn.comp (by fun_prop) fun x hx ↦ by simp [abs_lt.mpr hx, neg_lt_zero.mpr hy]
  have hIntP : Integrable (fun x : ℝ ↦ ηc x * HPlus (x + y * I)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hηc_supp.mul_right
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ioo (-a) a
    · exact hηc_smooth.continuous.continuousAt.mul (hP_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds
        (fun hm ↦ hx (hηc_tsupp hm))] with t ht
      simp [image_eq_zero_of_notMem_tsupport ht]
  have hIntM : Integrable (fun x : ℝ ↦ ηc x * HMinus (x - y * I)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hηc_supp.mul_right
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ioo (-a) a
    · have hcont' : ContinuousAt (fun t : ℝ ↦ HMinus (t - y * I)) x := by
        simpa [sub_eq_add_neg, neg_mul] using hM_cont.continuousAt (isOpen_Ioo.mem_nhds hx)
      exact hηc_smooth.continuous.continuousAt.mul hcont'
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds
        (fun hm ↦ hx (hηc_tsupp hm))] with t ht
      simp [image_eq_zero_of_notMem_tsupport ht]
  have hsplit : (∫ x : ℝ, ηc x * (HPlus (x + y * I) - HMinus (x - y * I))) =
      (∫ x : ℝ, ηc x * HPlus (x + y * I)) - (∫ x : ℝ, ηc x * HMinus (x - y * I)) := by
    simp_rw [mul_sub]; exact integral_sub hIntP hIntM
  have hibpP := integral_mul_eq_integral_deriv_deriv_mul hr hra hηc_smooth hsub hP_cont
    (fun x hx ↦ hF₁ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra) (by simpa using hy))
    (fun x hx ↦ hF₂ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra) (by simpa using hy))
  have hibpM := integral_mul_eq_integral_deriv_deriv_mul (s := -y) hr hra hηc_smooth hsub
    (by simpa [ofReal_neg] using hM_cont)
    (fun x hx ↦ hG₁ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra)
      (by simpa using neg_lt_zero.mpr hy : ((x : ℂ) + (-y : ℝ) * I).im < 0))
    (fun x hx ↦ hG₂ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra)
      (by simpa using neg_lt_zero.mpr hy : ((x : ℂ) + (-y : ℝ) * I).im < 0))
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at hibpM
  have hdd_cont : Continuous (deriv (deriv ηc)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hηc_smooth).2).2.continuous
  have hF₂_int : IntervalIntegrable (fun x : ℝ ↦ deriv (deriv ηc) x * F₂ (x + y * I))
      volume (-r) r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact hdd_cont.continuousOn.mul fun x hx ↦
      (hasDerivAt_comp_add_mul_I_re
        (hF₂ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra)
          (by simpa using hy))).continuousAt.continuousWithinAt
  have hG₂_int : IntervalIntegrable (fun x : ℝ ↦ deriv (deriv ηc) x * G₂ (x - y * I))
      volume (-r) r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact hdd_cont.continuousOn.mul fun x hx ↦ by
      have hd := hasDerivAt_comp_add_mul_I_re
        (hG₂ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra)
          (by simpa using neg_lt_zero.mpr hy : (x + (-y : ℝ) * I).im < 0))
      simpa [sub_eq_add_neg, neg_mul] using hd.continuousAt.continuousWithinAt
  rw [hsplit, hibpP, hibpM, ← intervalIntegral.integral_sub hF₂_int hG₂_int]
  congr 1; ext x; ring

private lemma integral_deriv_deriv_smul_boundary_diff_eq_zero {a C : ℝ} (ha : 0 < a)
    {HPlus HMinus F₁ F₂ G₁ G₂ : ℂ → ℂ} {f₂ g₂ : ℝ → ℂ}
    (hPlus : DifferentiableOn ℂ HPlus {z : ℂ | |z.re| < a ∧ 0 < z.im})
    (hMinus : DifferentiableOn ℂ HMinus {z : ℂ | |z.re| < a ∧ z.im < 0})
    (hF₁ : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₁ (HPlus z) z)
    (hF₂ : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt F₂ (F₁ z) z)
    (hG₁ : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt G₁ (HMinus z) z)
    (hG₂ : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt G₂ (G₁ z) z)
    (hf₂_cont : ContinuousOn f₂ (Ioo (-a) a)) (hg₂_cont : ContinuousOn g₂ (Ioo (-a) a))
    (hf₂_unif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖F₂ (x + y * I) - f₂ x‖ ≤ (A + C) * y - C * (y * Real.log y))
    (hg₂_unif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖G₂ (x - y * I) - g₂ x‖ ≤ (A + C) * y - C * (y * Real.log y))
    (hJump : ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-a) a →
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, η x * (HPlus (x + y * I) - HMinus (x - y * I)))
        (𝓝[>] 0) (𝓝 0))
    {η : ℝ → ℝ} (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_tsupp : tsupport η ⊆ Ioo (-a) a) :
    ∫ x : ℝ, deriv (deriv η) x • (f₂ x - g₂ x) = 0 := by
  let ηc : ℝ → ℂ := fun x ↦ (η x : ℂ)
  have hηc_smooth : ContDiff ℝ ∞ ηc := Complex.ofRealCLM.contDiff.comp hη_smooth
  have hηc_tsupp : tsupport ηc ⊆ Ioo (-a) a := by
    have : Function.support ηc = Function.support η := by ext x; simp [ηc]
    simpa [tsupport, this] using hη_tsupp
  have hηc_supp : HasCompactSupport ηc := by
    have : Function.support ηc = Function.support η := by ext x; simp [ηc]
    simpa [HasCompactSupport, tsupport, this] using hη_supp
  obtain ⟨r, hr, hra, hsub⟩ := exists_subinterval_of_tsupport_subset_Ioo ha hηc_supp hηc_tsupp
  obtain ⟨A₁, _, hA₁⟩ := hf₂_unif r hr hra
  obtain ⟨A₂, _, hA₂⟩ := hg₂_unif r hr hra
  have hddη_eq : ∀ x : ℝ, deriv (deriv ηc) x = ((deriv (deriv η) x : ℝ) : ℂ) := by
    have hd1 : deriv ηc = fun x : ℝ ↦ ((deriv η x : ℝ) : ℂ) := funext fun x ↦
      (hη_smooth.differentiable (by simp) x).hasDerivAt.ofReal_comp.deriv
    intro x; rw [hd1]
    exact ((contDiff_infty_iff_deriv.mp hη_smooth).2.differentiable
      (by simp) x).hasDerivAt.ofReal_comp.deriv
  have hev := integral_jump_eq_deriv_deriv hr hra hPlus hMinus hF₁ hF₂ hG₁ hG₂
    hηc_smooth hηc_supp hηc_tsupp hsub
  have htarget : (∫ x : ℝ, deriv (deriv η) x • (f₂ x - g₂ x)) =
      ∫ x : ℝ in (-r)..r, deriv (deriv ηc) x * (f₂ x - g₂ x) := by
    have hfn : (fun x : ℝ ↦ deriv (deriv η) x • (f₂ x - g₂ x)) =
        fun x ↦ deriv (deriv ηc) x * (f₂ x - g₂ x) := by ext x; rw [hddη_eq, real_smul]
    rw [hfn, intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hnot : x ∉ tsupport (deriv (deriv ηc)) := fun hm ↦
      hx ⟨(hsub (tsupport_deriv_subset' ηc (tsupport_deriv_subset' (deriv ηc) hm))).1,
        (hsub (tsupport_deriv_subset' ηc (tsupport_deriv_subset' (deriv ηc) hm))).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hI_tendsto : Tendsto
      (fun y : ℝ ↦ ∫ x : ℝ, ηc x * (HPlus (x + y * I) - HMinus (x - y * I)))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, deriv (deriv η) x • (f₂ x - g₂ x))) := by
    rw [htarget]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hdd_cont : Continuous (deriv (deriv ηc)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hηc_smooth).2).2.continuous
    obtain ⟨M, hM⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-r) r) hdd_cont.continuousOn
    set M' := max M 0
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hphi_lim : Tendsto (fun y : ℝ ↦
        M' * (((A₁ + C) * y - C * (y * Real.log y)) + ((A₂ + C) * y - C * (y * Real.log y))) *
          (2 * r)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ ↦
          M' * (((A₁ + C) * y - C * (y * Real.log y)) + ((A₂ + C) * y - C * (y * Real.log y))) *
            (2 * r)) := by
        have hl := Real.continuous_mul_log; fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, (Metric.tendsto_nhds.mp hphi_lim) ε hε] with
      y hy hsmall
    rw [dist_eq_norm]
    have h1 : IntervalIntegrable
        (fun x : ℝ ↦ deriv (deriv ηc) x * (F₂ (x + y * I) - G₂ (x - y * I))) volume (-r) r := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]
      refine hdd_cont.continuousOn.mul (ContinuousOn.sub ?_ ?_)
      · exact fun x hx ↦ (hasDerivAt_comp_add_mul_I_re
          (hF₂ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra)
            (by simpa using hy.1))).continuousAt.continuousWithinAt
      · exact fun x hx ↦ by
          have hd := hasDerivAt_comp_add_mul_I_re
            (hG₂ _ (by simpa using lt_of_le_of_lt (abs_le.mpr hx) hra)
              (by simpa using hy.1 : (x + (-y : ℝ) * I).im < 0))
          simpa [sub_eq_add_neg, neg_mul] using hd.continuousAt.continuousWithinAt
    have h2 :
        IntervalIntegrable (fun x : ℝ ↦ deriv (deriv ηc) x * (f₂ x - g₂ x)) volume (-r) r := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]
      exact hdd_cont.continuousOn.mul ((hf₂_cont.sub hg₂_cont).mono fun x hx ↦
        ⟨lt_of_lt_of_le (neg_lt_neg hra) hx.1, lt_of_le_of_lt hx.2 hra⟩)
    rw [← intervalIntegral.integral_sub h1 h2]
    have hfn_eq : (fun x : ℝ ↦
        deriv (deriv ηc) x * (F₂ (x + y * I) - G₂ (x - y * I)) -
          deriv (deriv ηc) x * (f₂ x - g₂ x)) =
        fun x ↦ deriv (deriv ηc) x * ((F₂ (x + y * I) - f₂ x) - (G₂ (x - y * I) - g₂ x)) := by
      ext x; ring
    rw [hfn_eq]
    have hle_bd : ‖∫ x : ℝ in (-r)..r,
          deriv (deriv ηc) x * ((F₂ (x + y * I) - f₂ x) - (G₂ (x - y * I) - g₂ x))‖ ≤
        M' * (((A₁ + C) * y - C * (y * Real.log y)) + ((A₂ + C) * y - C * (y * Real.log y))) *
          |r - (-r)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le (by linarith)] at hx; have hx_cc : x ∈ Icc (-r) r := ⟨hx.1.le, hx.2⟩
      rw [norm_mul]
      refine mul_le_mul (le_trans (hM x hx_cc) (le_max_left _ _))
        ((norm_sub_le _ _).trans (add_le_add (hA₁ x hx_cc y hy) (hA₂ x hx_cc y hy)))
        (norm_nonneg _) (le_max_right _ _)
    have habs : |r - (-r)| = 2 * r := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    have hsmall' : M' * (((A₁ + C) * y - C * (y * Real.log y)) +
        ((A₂ + C) * y - C * (y * Real.log y))) * (2 * r) < ε := by
      have : |M' * (((A₁ + C) * y - C * (y * Real.log y)) +
          ((A₂ + C) * y - C * (y * Real.log y))) * (2 * r)| < ε := by
        simpa [Real.dist_eq] using hsmall
      linarith [le_abs_self (M' * (((A₁ + C) * y - C * (y * Real.log y)) +
        ((A₂ + C) * y - C * (y * Real.log y))) * (2 * r))]
    linarith [habs ▸ hle_bd]
  exact tendsto_nhds_unique hI_tendsto (hJump ηc hηc_smooth hηc_supp hηc_tsupp)

private lemma continuousOn_glued_strip_of_unif_log_bound {a C : ℝ} {F₁ F₂ G₁ G₂ : ℂ → ℂ}
    {f₂ g₂ : ℝ → ℂ} {c₁ c₀ : ℂ}
    (hH₂_pos : ∀ z : ℂ, |z.re| < a → 0 < z.im →
      HasDerivAt (fun w : ℂ ↦ if 0 < w.im then F₂ w else
        if w.im < 0 then G₂ w + (c₁ * w + c₀) else f₂ w.re) (F₁ z) z)
    (hH₂_neg : ∀ z : ℂ, |z.re| < a → z.im < 0 →
      HasDerivAt (fun w : ℂ ↦ if 0 < w.im then F₂ w else
        if w.im < 0 then G₂ w + (c₁ * w + c₀) else f₂ w.re) (G₁ z + c₁) z)
    (hf₂_cont : ContinuousOn f₂ (Ioo (-a) a)) (hg₂_cont : ContinuousOn g₂ (Ioo (-a) a))
    (hf₂_unif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖F₂ (x + y * I) - f₂ x‖ ≤ (A + C) * y - C * (y * Real.log y))
    (hg₂_unif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖G₂ (x - y * I) - g₂ x‖ ≤ (A + C) * y - C * (y * Real.log y))
    (haff : ∀ x ∈ Ioo (-a) a, f₂ x - g₂ x = c₁ * x + c₀) :
    ContinuousOn (fun z : ℂ ↦ if 0 < z.im then F₂ z else
      if z.im < 0 then G₂ z + (c₁ * z + c₀) else f₂ z.re) {z : ℂ | |z.re| < a} := by
  let H₂ : ℂ → ℂ := fun z ↦
    if 0 < z.im then F₂ z else if z.im < 0 then G₂ z + (c₁ * z + c₀) else f₂ z.re
  have hΩ_open : IsOpen {z : ℂ | |z.re| < a} :=
    isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  rw [hΩ_open.continuousOn_iff]
  intro z₀ hz₀
  rcases lt_trichotomy z₀.im 0 with hlt | heq | hgt
  · exact (hH₂_neg z₀ hz₀ hlt).continuousAt
  · have hre₀ : z₀.re ∈ Ioo (-a) a := abs_lt.mp hz₀
    let r := (|z₀.re| + a) / 2
    have hr : 0 < r := by
      have ha_pos : 0 < a := lt_of_le_of_lt (abs_nonneg z₀.re) (abs_lt.mpr hre₀)
      change 0 < (|z₀.re| + a) / 2
      positivity
    have hra : r < a := by have := abs_lt.mpr hre₀; change (|z₀.re| + a) / 2 < a; linarith
    obtain ⟨A₁, _, hA₁⟩ := hf₂_unif r hr hra
    obtain ⟨A₂, _, hA₂⟩ := hg₂_unif r hr hra
    have hH₂_z₀ : H₂ z₀ = f₂ z₀.re := by simp [H₂, heq]
    have hfg₀ : f₂ z₀.re = g₂ z₀.re + (c₁ * z₀.re + c₀) := by
      have hsub := haff z₀.re hre₀
      linear_combination hsub
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp
      (hf₂_cont.continuousAt (isOpen_Ioo.mem_nhds hre₀)) (ε / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp
      (hg₂_cont.continuousAt (isOpen_Ioo.mem_nhds hre₀)) (ε / 3) (by positivity)
    have hphi₁ : Continuous (fun y : ℝ ↦ (A₁ + C) * y - C * (y * Real.log y)) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    have hphi₂ : Continuous (fun y : ℝ ↦ (A₂ + C) * y - C * (y * Real.log y)) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ :=
      Metric.continuousAt_iff.mp (hphi₁.continuousAt (x := 0)) (ε / 3) (by positivity)
    obtain ⟨δ₄, hδ₄, hδ₄_spec⟩ :=
      Metric.continuousAt_iff.mp (hphi₂.continuousAt (x := 0)) (ε / 3) (by positivity)
    obtain ⟨δ₅, hδ₅, hδ₅_spec⟩ := Metric.continuousAt_iff.mp
      (by fun_prop : ContinuousAt (fun z : ℂ ↦ c₁ * z + c₀) z₀) (ε / 3) (by positivity)
    let δ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min (min δ₅ 1) (r - |z₀.re|))
    have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
      (lt_min (lt_min hδ₅ zero_lt_one)
        (by have := abs_lt.mpr hre₀; change 0 < (|z₀.re| + a) / 2 - |z₀.re|; linarith))
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hz_norm : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using hz
    have hre_dist : dist z.re z₀.re < δ :=
      lt_of_le_of_lt (by simpa [Real.dist_eq] using abs_re_le_norm (z - z₀)) hz_norm
    have him_abs : |z.im| < δ := by
      simpa [heq] using lt_of_le_of_lt (abs_im_le_norm (z - z₀)) hz_norm
    have hz_re_cc : z.re ∈ Icc (-r) r := by
      have h1 : |z.re - z₀.re| < r - |z₀.re| := by
        have hdr : |z.re - z₀.re| < δ := by simpa [Real.dist_eq] using hre_dist
        exact lt_of_lt_of_le hdr (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : |z.re| ≤ |z.re - z₀.re| + |z₀.re| := by
        simpa using abs_add_le (z.re - z₀.re) z₀.re
      exact abs_le.mp (by linarith)
    rw [dist_eq_norm]
    change ‖H₂ z - H₂ z₀‖ < ε
    rw [hH₂_z₀]
    rcases lt_trichotomy z.im 0 with hzim | hzim | hzim
    · have hH₂z : H₂ z = G₂ z + (c₁ * z + c₀) := by simp [H₂, hzim, not_lt.mpr hzim.le]
      have hy_mem : -z.im ∈ Ioc (0 : ℝ) 1 := ⟨neg_pos.mpr hzim, by
        have : |z.im| < 1 := lt_of_lt_of_le him_abs
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
        linarith [neg_le_abs z.im]⟩
      have hG_bd : ‖G₂ z - g₂ z.re‖ ≤ (A₂ + C) * (-z.im) - C * ((-z.im) * Real.log (-z.im)) := by
        have hz_eq : (z.re : ℂ) - (-z.im : ℝ) * I = z := by
          push_cast; simp [sub_neg_eq_add, re_add_im]
        simpa [hz_eq] using hA₂ z.re hz_re_cc (-z.im) hy_mem
      have hphi₂_lt : (A₂ + C) * (-z.im) - C * ((-z.im) * Real.log (-z.im)) < ε / 3 := by
        have := hδ₄_spec (by
          rw [Real.dist_eq, sub_zero, abs_neg]
          exact lt_of_lt_of_le him_abs
            (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
        simp only [Real.dist_eq, mul_zero, zero_mul, sub_zero] at this
        linarith [le_abs_self ((A₂ + C) * (-z.im) - C * ((-z.im) * Real.log (-z.im)))]
      have hg₂_lt : ‖g₂ z.re - g₂ z₀.re‖ < ε / 3 := by
        simpa [dist_eq_norm] using hδ₂_spec (lt_of_lt_of_le hre_dist
          (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
      have haff_lt : ‖(c₁ * z + c₀) - (c₁ * z₀.re + c₀)‖ < ε / 3 := by
        have hz₀_eq : (z₀.re : ℂ) = z₀ := Complex.ext rfl (by simp [heq])
        rw [hz₀_eq]
        simpa [dist_eq_norm] using hδ₅_spec (lt_of_lt_of_le hz
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
      rw [hH₂z, hfg₀]
      calc ‖G₂ z + (c₁ * z + c₀) - (g₂ z₀.re + (c₁ * z₀.re + c₀))‖
          = ‖(G₂ z - g₂ z.re) + (g₂ z.re - g₂ z₀.re) + ((c₁ * z + c₀) - (c₁ * z₀.re + c₀))‖ := by
              ring_nf
        _ ≤ ‖G₂ z - g₂ z.re‖ + ‖g₂ z.re - g₂ z₀.re‖ + ‖(c₁ * z + c₀) - (c₁ * z₀.re + c₀)‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        _ < ε := by linarith
    · have hH₂z : H₂ z = f₂ z.re := by simp [H₂, hzim]
      have hf₂_lt : ‖f₂ z.re - f₂ z₀.re‖ < ε / 3 := by
        simpa [dist_eq_norm] using hδ₁_spec (lt_of_lt_of_le hre_dist
          (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
      rw [hH₂z]; linarith
    · have hH₂z : H₂ z = F₂ z := by simp [H₂, hzim]
      have hy_mem : z.im ∈ Ioc (0 : ℝ) 1 := ⟨hzim, by
        have : |z.im| < 1 := lt_of_lt_of_le him_abs
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
        linarith [le_abs_self z.im]⟩
      have hF_bd : ‖F₂ z - f₂ z.re‖ ≤ (A₁ + C) * z.im - C * (z.im * Real.log z.im) := by
        simpa [re_add_im z] using hA₁ z.re hz_re_cc z.im hy_mem
      have hphi₁_lt : (A₁ + C) * z.im - C * (z.im * Real.log z.im) < ε / 3 := by
        have := hδ₃_spec (by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le him_abs
            (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
        simp only [Real.dist_eq, mul_zero, zero_mul, sub_zero] at this
        linarith [le_abs_self ((A₁ + C) * z.im - C * (z.im * Real.log z.im))]
      have hf₂_lt : ‖f₂ z.re - f₂ z₀.re‖ < ε / 3 := by
        simpa [dist_eq_norm] using hδ₁_spec (lt_of_lt_of_le hre_dist
          (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
      rw [hH₂z]
      calc ‖F₂ z - f₂ z₀.re‖ = ‖(F₂ z - f₂ z.re) + (f₂ z.re - f₂ z₀.re)‖ := by ring_nf
        _ ≤ ‖F₂ z - f₂ z.re‖ + ‖f₂ z.re - f₂ z₀.re‖ := norm_add_le _ _
        _ < ε := by linarith
  · exact (hH₂_pos z₀ hz₀ hgt).continuousAt

/-- **Holomorphic strip gluing across the real axis**: if `HPlus` and `HMinus` are holomorphic on
the upper and lower half-strips `{z : ℂ | |z.re| < a ∧ 0 < z.im}` and
`{z : ℂ | |z.re| < a ∧ z.im < 0}` (`0 < a`), satisfy a uniform `O(1 + |Im z|⁻¹)` growth bound for
`0 < |Im z| ≤ 1`, and have zero distributional jump across `(-a, a)` against every smooth test
function compactly supported in `(-a, a)`, then they glue into a single holomorphic function on the
full vertical strip `{z : ℂ | |z.re| < a}`. -/
theorem exists_differentiableOn_strip_of_tendsto_jump_zero {a : ℝ} (ha : 0 < a)
    {HPlus HMinus : ℂ → ℂ}
    (hPlus : DifferentiableOn ℂ HPlus {z : ℂ | |z.re| < a ∧ 0 < z.im})
    (hMinus : DifferentiableOn ℂ HMinus {z : ℂ | |z.re| < a ∧ z.im < 0})
    (hBound : ∃ C : ℝ,
      (∀ z : ℂ, |z.re| < a → 0 < z.im → z.im ≤ 1 → ‖HPlus z‖ ≤ C * (1 + z.im⁻¹)) ∧
      (∀ z : ℂ, |z.re| < a → -1 ≤ z.im → z.im < 0 → ‖HMinus z‖ ≤ C * (1 + (-z.im)⁻¹)))
    (hJump : ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-a) a →
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, η x * (HPlus (x + y * I) - HMinus (x - y * I)))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H {z : ℂ | |z.re| < a} ∧
      (∀ z : ℂ, |z.re| < a → 0 < z.im → H z = HPlus z) ∧
      (∀ z : ℂ, |z.re| < a → z.im < 0 → H z = HMinus z) := by
  obtain ⟨C₀, hBPlus₀, hBMinus₀⟩ := hBound
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBPlus : ∀ z : ℂ, |z.re| < a → 0 < z.im → z.im ≤ 1 → ‖HPlus z‖ ≤ C * (1 + z.im⁻¹) :=
    fun z hre him hle ↦ (hBPlus₀ z hre him hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hBMinus : ∀ z : ℂ, |z.re| < a → -1 ≤ z.im → z.im < 0 → ‖HMinus z‖ ≤ C * (1 + (-z.im)⁻¹) :=
    fun z hre hge him ↦ (hBMinus₀ z hre hge him).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one
        (inv_nonneg.mpr (neg_pos.mpr him).le)))
  obtain ⟨F₁, F₂, f₂, hF₁, hF₂, hf₂_cont, hf₂_unif⟩ :=
    exists_two_primitives_upper_strip ha hC hPlus hBPlus
  have hMinusRefl : DifferentiableOn ℂ (fun z ↦ HMinus (-z)) {z : ℂ | |z.re| < a ∧ 0 < z.im} :=
    hMinus.comp differentiable_neg.differentiableOn fun z hz ↦ by
      simpa [abs_neg, neg_lt_zero] using hz
  have hBMinusRefl : ∀ z : ℂ, |z.re| < a → 0 < z.im → z.im ≤ 1 →
      ‖HMinus (-z)‖ ≤ C * (1 + z.im⁻¹) := fun z hre him hle ↦ by
    simpa [abs_neg, neg_im] using hBMinus (-z) (by simpa using hre) (by simpa using hle)
      (by simpa using him)
  obtain ⟨G₁', G₂', g₂', hG₁', hG₂', hg₂'_cont, hg₂'_unif⟩ :=
    exists_two_primitives_upper_strip ha hC hMinusRefl hBMinusRefl
  let G₂ : ℂ → ℂ := fun z ↦ G₂' (-z)
  let G₁ : ℂ → ℂ := fun z ↦ -G₁' (-z)
  let g₂ : ℝ → ℂ := fun x ↦ g₂' (-x)
  have hG₂ : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt G₂ (G₁ z) z := fun z hre him ↦ by
    have h := (hG₂' (-z) (by simpa using hre) (by simpa using him)).comp z (hasDerivAt_neg z)
    have h' : HasDerivAt (fun w : ℂ ↦ G₂' (-w)) (G₁' (-z) * -1) z := h
    simpa [G₂, G₁] using h'
  have hG₁ : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt G₁ (HMinus z) z := fun z hre him ↦ by
    have h := ((hG₁' (-z) (by simpa using hre) (by simpa using him)).comp z (hasDerivAt_neg z)).neg
    have h' : HasDerivAt (fun w : ℂ ↦ -G₁' (-w)) (-(HMinus (- -z) * -1)) z := h
    simpa [G₁] using h'
  have hg₂_cont : ContinuousOn g₂ (Ioo (-a) a) :=
    hg₂'_cont.comp continuous_neg.continuousOn fun x hx ↦ by
      simpa [neg_lt, lt_neg] using And.symm hx
  have hg₂_unif : ∀ r : ℝ, 0 < r → r < a → ∃ A : ℝ, 0 ≤ A ∧
      ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖G₂ (x - y * I) - g₂ x‖ ≤ (A + C) * y - C * (y * Real.log y) := by
    intro r hr hra
    obtain ⟨A, hA0, hA⟩ := hg₂'_unif r hr hra
    refine ⟨A, hA0, fun x hx y hy ↦ ?_⟩
    have hnx : -x ∈ Icc (-r) r := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have heq : -(x - y * I) = ((-x : ℝ) : ℂ) + y * I := by push_cast; ring
    simpa [G₂, g₂, heq] using hA (-x) hnx y hy
  have horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-a) a →
      ∫ x : ℝ, deriv (deriv η) x • (f₂ x - g₂ x) = 0 :=
    fun η hη_s hη_supp hη_ts ↦ integral_deriv_deriv_smul_boundary_diff_eq_zero ha hPlus hMinus
      hF₁ hF₂ hG₁ hG₂ hf₂_cont hg₂_cont hf₂_unif hg₂_unif hJump hη_s hη_supp hη_ts
  obtain ⟨c₁, c₀, haff⟩ :=
    exists_affine_of_integral_deriv_deriv_smul_eq_zero ha (hf₂_cont.sub hg₂_cont) horth
  let H₂ : ℂ → ℂ := fun z ↦
    if 0 < z.im then F₂ z else if z.im < 0 then G₂ z + (c₁ * z + c₀) else f₂ z.re
  have hΩ_open : IsOpen {z : ℂ | |z.re| < a} :=
    isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  have hH₂_pos : ∀ z : ℂ, |z.re| < a → 0 < z.im → HasDerivAt H₂ (F₁ z) z := fun z hre him ↦ by
    refine (hF₂ z hre him).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds him] with w hw
    simp [H₂, hw]
  have hH₂_neg : ∀ z : ℂ, |z.re| < a → z.im < 0 → HasDerivAt H₂ (G₁ z + c₁) z := fun z hre him ↦ by
    have haff_d : HasDerivAt (fun w : ℂ ↦ c₁ * w + c₀) c₁ z := by
      simpa using ((hasDerivAt_id z).const_mul c₁).add_const c₀
    refine ((hG₂ z hre him).add haff_d).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds him] with w (hw : w.im < 0)
    simp [H₂, hw, not_lt.mpr hw.le]
  have hH₂_diff_off : DifferentiableOn ℂ H₂ {z ∈ {w : ℂ | |w.re| < a} | z.im ≠ 0} := by
    intro z ⟨hre, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hH₂_neg z hre hlt).differentiableAt.differentiableWithinAt
    · exact (hH₂_pos z hre hgt).differentiableAt.differentiableWithinAt
  have hH₂_cont : ContinuousOn H₂ {z : ℂ | |z.re| < a} :=
    continuousOn_glued_strip_of_unif_log_bound hH₂_pos hH₂_neg hf₂_cont hg₂_cont hf₂_unif hg₂_unif
      haff
  have hH₂_holo : DifferentiableOn ℂ H₂ {z : ℂ | |z.re| < a} :=
    differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hΩ_open hH₂_cont hH₂_diff_off
  refine ⟨deriv (deriv H₂), (hH₂_holo.deriv hΩ_open).deriv hΩ_open, ?_, ?_⟩
  · intro z hre him
    have h1 : deriv H₂ =ᶠ[𝓝 z] F₁ := by
      filter_upwards [(hΩ_open.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
        ⟨hre, him⟩] with w hw
      exact (hH₂_pos w hw.1 hw.2).deriv
    exact ((hF₁ z hre him).congr_of_eventuallyEq h1).deriv
  · intro z hre him
    have h1 : deriv H₂ =ᶠ[𝓝 z] fun w ↦ G₁ w + c₁ := by
      filter_upwards [(hΩ_open.inter (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨hre, him⟩] with w hw
      exact (hH₂_neg w hw.1 hw.2).deriv
    exact (((hG₁ z hre him).add_const c₁).congr_of_eventuallyEq h1).deriv

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Positive witness for `exists_differentiableOn_strip_of_tendsto_jump_zero`: the non-entire
rational function `z ↦ (z - 2)⁻¹` satisfies all hypotheses on `{z : ℂ | |z.re| < 1}` and glues to
a holomorphic function agreeing with `(z - 2)⁻¹` on both half-strips. -/
theorem stripGlue_witness_inv_sub_two :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - 2)⁻¹) {z : ℂ | |z.re| < 1 ∧ 0 < z.im} ∧
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - 2)⁻¹) {z : ℂ | |z.re| < 1 ∧ z.im < 0} ∧
    (∃ C : ℝ,
      (∀ z : ℂ, |z.re| < 1 → 0 < z.im → z.im ≤ 1 → ‖(z - 2)⁻¹‖ ≤ C * (1 + z.im⁻¹)) ∧
      (∀ z : ℂ, |z.re| < 1 → -1 ≤ z.im → z.im < 0 → ‖(z - 2)⁻¹‖ ≤ C * (1 + (-z.im)⁻¹))) ∧
    (∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-1) 1 →
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, η x * (((x + y * I) - 2)⁻¹ - ((x - y * I) - 2)⁻¹))
        (𝓝[>] 0) (𝓝 0)) := by
  have hne : ∀ z : ℂ, |z.re| < 1 → z - 2 ≠ 0 := fun z hz h0 ↦ by
    have : z.re = 2 := by
      have := congr_arg Complex.re h0; simp at this; linarith
    have := abs_lt.mp hz; linarith
  have hbd : ∀ z : ℂ, |z.re| < 1 → ‖(z - 2)⁻¹‖ ≤ 1 := by
    intro z hz
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    calc (1 : ℝ) ≤ |z.re - 2| := by
          have := abs_lt.mp hz
          rw [abs_of_neg (by linarith)]; linarith
      _ = |(z - 2).re| := by simp
      _ ≤ ‖z - 2‖ := abs_re_le_norm _
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 2)⁻¹) {z : ℂ | |z.re| < 1} :=
    fun z hz ↦ ((differentiableAt_id.sub_const (2 : ℂ)).inv (hne z hz)).differentiableWithinAt
  refine ⟨hdiff.mono (fun _ h ↦ h.1), hdiff.mono (fun _ h ↦ h.1),
    ⟨1, fun z hre him _ ↦ (hbd z hre).trans (by rw [one_mul]; linarith [inv_pos.mpr him]),
      fun z hre _ him ↦ (hbd z hre).trans
        (by rw [one_mul]; linarith [inv_pos.mpr (neg_pos.mpr him)])⟩, ?_⟩
  intro η hη_smooth hη_supp hη_tsupp
  obtain ⟨r, hr, hra, hsub⟩ :=
    exists_subinterval_of_tsupport_subset_Ioo zero_lt_one hη_supp hη_tsupp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-r) r) hη_smooth.continuous.continuousOn
  set M' := max M 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlin : Tendsto (fun y : ℝ ↦ M' * (2 * y) * (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ M' * (2 * y) * (2 * r)) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ hy,
    (Metric.tendsto_nhds.mp hlin) ε hε] with y (hy : 0 < y) hsmall
  rw [dist_eq_norm, sub_zero]
  have hrew : (∫ x : ℝ, η x * (((x + y * I) - 2)⁻¹ - ((x - y * I) - 2)⁻¹)) =
      ∫ x : ℝ in (-r)..r, η x * (((x + y * I) - 2)⁻¹ - ((x - y * I) - 2)⁻¹) := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have : x ∉ tsupport η := fun hm ↦ hx ⟨(hsub hm).1, (hsub hm).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [hrew]
  have hle : ‖∫ x : ℝ in (-r)..r, η x * (((x + y * I) - 2)⁻¹ - ((x - y * I) - 2)⁻¹)‖ ≤
      M' * (2 * y) * |r - (-r)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le (by linarith)] at hx
    have hx_cc : x ∈ Icc (-r) r := ⟨hx.1.le, hx.2⟩
    have hx_lt : |x| < 1 := lt_of_le_of_lt (abs_le.mpr hx_cc) hra
    have h1 : (x : ℂ) + y * I - 2 ≠ 0 := hne _ (by simpa using hx_lt)
    have h2 : (x : ℂ) - y * I - 2 ≠ 0 := hne _ (by simpa using hx_lt)
    have hdiff_eq : ((x + y * I) - 2)⁻¹ - ((x - y * I) - 2)⁻¹ =
        (-(2 * (y : ℂ) * I)) * ((x + y * I) - 2)⁻¹ * ((x - y * I) - 2)⁻¹ := by
      field_simp [h1, h2]; ring
    rw [norm_mul, hdiff_eq, norm_mul, norm_mul, norm_neg, norm_mul, norm_mul,
      norm_ofNat, norm_real, Real.norm_of_nonneg hy.le, norm_I, mul_one]
    have hb1 : ‖((x : ℂ) + y * I - 2)⁻¹‖ ≤ 1 := hbd _ (by simpa using hx_lt)
    have hb2 : ‖((x : ℂ) - y * I - 2)⁻¹‖ ≤ 1 := hbd _ (by simpa using hx_lt)
    have hprod : 2 * y * ‖((x : ℂ) + y * I - 2)⁻¹‖ * ‖((x : ℂ) - y * I - 2)⁻¹‖ ≤ 2 * y := by
      calc 2 * y * ‖((x : ℂ) + y * I - 2)⁻¹‖ * ‖((x : ℂ) - y * I - 2)⁻¹‖
          ≤ 2 * y * 1 * 1 := by
            gcongr
        _ = 2 * y := by ring
    exact mul_le_mul (le_trans (hM x hx_cc) (le_max_left _ _)) hprod (by positivity)
      (le_max_right _ _)
  have habs : |r - (-r)| = 2 * r := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [habs] at hle
  have hsmall' : M' * (2 * y) * (2 * r) < ε := by
    have : |M' * (2 * y) * (2 * r)| < ε := by simpa [Real.dist_eq] using hsmall
    linarith [le_abs_self (M' * (2 * y) * (2 * r))]
  linarith

/-- Sharpness counterexample (`±1` jump): `HPlus = 1` and `HMinus = -1` are holomorphic on the
upper and lower half-strips and satisfy the `O(1 + |Im z|⁻¹)` growth bound, yet fail the
zero-jump hypothesis and admit no holomorphic gluing on `{z : ℂ | |z.re| < 1}`. -/
theorem not_tendsto_jump_zero_const_one_neg_one :
    (¬ ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo (-1) 1 →
      Tendsto (fun _ : ℝ ↦ ∫ x : ℝ, η x * ((1 : ℂ) - (-1 : ℂ))) (𝓝[>] 0) (𝓝 0)) ∧
    (¬ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z : ℂ | |z.re| < 1} ∧
      (∀ z : ℂ, |z.re| < 1 → 0 < z.im → H z = 1) ∧
      (∀ z : ℂ, |z.re| < 1 → z.im < 0 → H z = -1)) := by
  constructor
  · intro hall
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let η : ℝ → ℂ := fun x ↦ (b.normed volume x : ℂ)
    have hη_smooth : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
    have hη_supp : HasCompactSupport η := by
      have : Function.support η = Function.support (b.normed volume) := by ext x; simp [η]
      simpa [HasCompactSupport, tsupport, this] using b.hasCompactSupport_normed
    have hη_tsupp : tsupport η ⊆ Ioo (-1) 1 := by
      have : Function.support η = Function.support (b.normed volume) := by ext x; simp [η]
      rw [tsupport, this, ← tsupport, b.tsupport_normed_eq]
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
      exact abs_lt.mp (lt_of_le_of_lt hx (by change (1 : ℝ) / 2 < 1; norm_num))
    have hlim := hall η hη_smooth hη_supp hη_tsupp
    have hval : (∫ x : ℝ, η x * ((1 : ℂ) - (-1 : ℂ))) = 2 := by
      have h1 : (∫ x : ℝ, η x * ((1 : ℂ) - (-1 : ℂ))) =
          ((∫ x : ℝ, b.normed volume x : ℝ) : ℂ) * 2 := by
        have hfn : (fun x : ℝ ↦ η x * ((1 : ℂ) - (-1 : ℂ))) =
            fun x ↦ ((b.normed volume x : ℂ) * 2) := by
          ext x
          have htwo : (1 : ℂ) - (-1 : ℂ) = 2 := by norm_num
          rw [htwo]
        rw [hfn, integral_mul_const]
        have hof : (∫ x : ℝ, (b.normed volume x : ℂ)) = ((∫ x : ℝ, b.normed volume x : ℝ) : ℂ) :=
          integral_ofReal
        rw [hof]
      rw [h1, b.integral_normed]; norm_num
    rw [hval] at hlim
    have h20 : (2 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h20
  · rintro ⟨H, hH, hP, hM⟩
    have hcont : ContinuousAt H 0 :=
      hH.continuousOn.continuousAt
        ((isOpen_lt (continuous_abs.comp continuous_re) continuous_const).mem_nhds (by simp))
    have hlim0 : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ (y : ℂ) * I) := continuous_ofReal.mul continuous_const
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim0_neg : Tendsto (fun y : ℝ ↦ (-(y : ℂ)) * I) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ (-(y : ℂ)) * I) :=
        continuous_ofReal.neg.mul continuous_const
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun y : ℝ ↦ H ((y : ℂ) * I)) (𝓝[>] 0) (𝓝 (H 0)) :=
      hcont.tendsto.comp hlim0
    have h1' : Tendsto (fun y : ℝ ↦ H ((y : ℂ) * I)) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact (hP (y * I) (by simp) (by simpa using hy)).symm)
    have h2 : Tendsto (fun y : ℝ ↦ H ((-(y : ℂ)) * I)) (𝓝[>] 0) (𝓝 (H 0)) :=
      hcont.tendsto.comp hlim0_neg
    have h2' : Tendsto (fun y : ℝ ↦ H ((-(y : ℂ)) * I)) (𝓝[>] 0) (𝓝 (-1)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact (hM (-(y : ℂ) * I) (by simp) (by simpa using hy)).symm)
    have hEq1 : H 0 = 1 := tendsto_nhds_unique h1 h1'
    have hEq2 : H 0 = -1 := tendsto_nhds_unique h2 h2'
    rw [hEq1] at hEq2
    norm_num at hEq2

/-- Sharpness counterexample (`1 / z` pole): `z ↦ z⁻¹` is holomorphic on both half-strips and
satisfies the sharp `O(1 + |Im z|⁻¹)` growth bound on `{z : ℂ | |z.re| < 1}`, yet admits no
holomorphic gluing on `{z : ℂ | |z.re| < 1}` (and hence fails the zero-jump condition). -/
theorem not_exists_strip_glue_inv :
    DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) {z : ℂ | |z.re| < 1 ∧ 0 < z.im} ∧
    DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) {z : ℂ | |z.re| < 1 ∧ z.im < 0} ∧
    (∃ C : ℝ,
      (∀ z : ℂ, |z.re| < 1 → 0 < z.im → z.im ≤ 1 → ‖z⁻¹‖ ≤ C * (1 + z.im⁻¹)) ∧
      (∀ z : ℂ, |z.re| < 1 → -1 ≤ z.im → z.im < 0 → ‖z⁻¹‖ ≤ C * (1 + (-z.im)⁻¹))) ∧
    (¬ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z : ℂ | |z.re| < 1} ∧
      (∀ z : ℂ, |z.re| < 1 → 0 < z.im → H z = z⁻¹) ∧
      (∀ z : ℂ, |z.re| < 1 → z.im < 0 → H z = z⁻¹)) := by
  refine ⟨fun z hz ↦ (differentiableAt_id.inv (fun h0 ↦ by simp [h0] at hz)).differentiableWithinAt,
    fun z hz ↦ (differentiableAt_id.inv (fun h0 ↦ by simp [h0] at hz)).differentiableWithinAt,
    ⟨1, fun z _ him _ ↦ by
        rw [one_mul, norm_inv]
        have : z.im ≤ ‖z‖ := le_trans (le_abs_self z.im) (abs_im_le_norm z)
        linarith [inv_anti₀ him this],
      fun z _ _ him ↦ by
        rw [one_mul, norm_inv]
        have : -z.im ≤ ‖z‖ := le_trans (neg_le_abs z.im) (abs_im_le_norm z)
        linarith [inv_anti₀ (neg_pos.mpr him) this]⟩,
    ?_⟩
  rintro ⟨H, hH, hP, _⟩
  have hcont : ContinuousAt H 0 :=
    hH.continuousOn.continuousAt
      ((isOpen_lt (continuous_abs.comp continuous_re) continuous_const).mem_nhds (by simp))
  have hlim0 : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ (y : ℂ) * I) := continuous_ofReal.mul continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_lim : Tendsto (fun y : ℝ ↦ ‖H ((y : ℂ) * I)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖H 0‖) :=
    (hcont.tendsto.comp hlim0).norm
  have hbdd : ∀ᶠ (y : ℝ) in 𝓝[>] (0 : ℝ), ‖H ((y : ℂ) * I)‖ < ‖H 0‖ + 1 :=
    hnorm_lim.eventually (Iio_mem_nhds (lt_add_one ‖H 0‖))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hbdd
  obtain ⟨δ, hδ, hδ_spec⟩ := hbdd
  let y := min (δ / 2) ((‖H 0‖ + 2)⁻¹)
  have hy_pos : 0 < y := lt_min (half_pos hδ) (inv_pos.mpr (by positivity))
  have hy_mem : y ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) := by
    refine ⟨?_, hy_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h1 : ‖H ((y : ℂ) * I)‖ < ‖H 0‖ + 1 := hδ_spec hy_mem
  rw [hP ((y : ℂ) * I) (by simp) (by simpa using hy_pos), norm_inv, norm_mul, norm_real,
    Real.norm_of_nonneg hy_pos.le, norm_I, mul_one] at h1
  have h2 : ‖H 0‖ + 2 ≤ y⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hy_pos]
    exact min_le_right _ _
  linarith

end Complex

end

end
