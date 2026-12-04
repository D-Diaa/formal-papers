/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonMartingale

/-!
# Smooth Cutoffs, Polynomial Weights, and Moser Semigroup Step Bounds

This file provides analytic building blocks for parabolic De Giorgi--Nash energy estimates:
1. `C^{2,1}` Taylor bounds (`taylor_order2_le_of_lip_deriv2`), compactly supported quintic ramps
   and bumps (`smoothRamp`, `smoothBump`), and rational polynomial weights (`polyWeight`) with exact
   second-difference, square-difference, and local comparability estimates.
2. Moser logarithmic pairwise inequalities (`moser_log_pair_eq`, `moser_log_abs_le`,
   `moser_log_dirichlet_eq`) and a unified `C^{1,1}` semigroup step bound
   (`abs_apply_dysonStepMat_sub_le`).
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate Topology
open scoped Matrix.Norms.L2Operator

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-! ### Section 2: `C^{2,1}` Taylor bounds, smooth cutoffs, and `polyWeight` -/

section SmoothCutoffs

/-- Second-order Taylor remainder bound for a `C^{2,1}` function: if `f` has derivatives `f'` and
`f''` everywhere and `f''` is `L₂`-Lipschitz, then
`|f y - f x - f' x * (y - x) - (1/2) * f'' x * (y - x)^2| ≤ L₂ * |y - x|^3`. -/
theorem taylor_order2_le_of_lip_deriv2 {f f' f'' : ℝ → ℝ} {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hlip : ∀ a b, |f'' a - f'' b| ≤ L₂ * |a - b|) (x y : ℝ) :
    |f y - f x - f' x * (y - x) - (1 / 2 : ℝ) * f'' x * (y - x) ^ 2| ≤ L₂ * |y - x| ^ 3 := by
  let a : ℝ := min x y
  let b : ℝ := max x y
  have hab : a ≤ b := min_le_max
  have hx_mem : x ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hy_mem : y ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hdist_le : ∀ z ∈ Set.Icc a b, |z - x| ≤ |y - x| := fun z hz ↦ by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      have ha : a = x := min_eq_left hxy
      have hb : b = y := max_eq_right hxy
      rw [ha, hb] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith only [hz.2]
    · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
      have ha : a = y := min_eq_right hyx
      have hb : b = x := max_eq_left hyx
      rw [ha, hb] at hz
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith only [hz.1]
  let g1 : ℝ → ℝ := fun z ↦ f' z - f' x - f'' x * (z - x)
  have hg1_deriv : ∀ z ∈ Set.Icc a b, HasDerivWithinAt g1 (f'' z - f'' x) (Set.Icc a b) z :=
    fun z _ ↦ by
      have h1 := (hf' z).sub_const (f' x)
      have h2 : HasDerivAt (fun r ↦ f'' x * (r - x)) (f'' x) z := by
        simpa using ((hasDerivAt_id z).sub_const x).const_mul (f'' x)
      exact (h1.sub h2).hasDerivWithinAt
  have hg1_bd : ∀ z ∈ Set.Icc a b, |g1 z| ≤ L₂ * |y - x| ^ 2 := fun z hz ↦ by
    have hbd : ∀ w ∈ Set.Icc a b, ‖f'' w - f'' x‖ ≤ L₂ * |y - x| := fun w hw ↦ by
      rw [Real.norm_eq_abs]
      exact (hlip w x).trans (mul_le_mul_of_nonneg_left (hdist_le w hw) hL₂)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg1_deriv hbd
      (convex_Icc a b) hx_mem hz
    have hg1x : g1 x = 0 := by simp [g1]
    rw [hg1x, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g1 z| ≤ L₂ * |y - x| * |z - x| := hmvt
      _ ≤ L₂ * |y - x| * |y - x| :=
          mul_le_mul_of_nonneg_left (hdist_le z hz) (mul_nonneg hL₂ (abs_nonneg _))
      _ = L₂ * |y - x| ^ 2 := by ring
  let g2 : ℝ → ℝ := fun z ↦ f z - f x - f' x * (z - x) - (1 / 2 : ℝ) * f'' x * (z - x) ^ 2
  have hg2_deriv : ∀ z ∈ Set.Icc a b, HasDerivWithinAt g2 (g1 z) (Set.Icc a b) z := fun z _ ↦ by
    have h1 := (hf z).sub_const (f x)
    have h2 : HasDerivAt (fun r ↦ f' x * (r - x)) (f' x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (f' x)
    have h3 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * f'' x * (r - x) ^ 2) (f'' x * (z - x)) z := by
      have hsq : HasDerivAt (fun r ↦ (r - x) ^ 2) (2 * (z - x)) z := by
        simpa using ((hasDerivAt_id z).sub_const x).fun_pow 2
      convert hsq.const_mul ((1 / 2 : ℝ) * f'' x) using 1; ring
    exact ((h1.sub h2).sub h3).hasDerivWithinAt
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg2_deriv
    (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hg1_bd z hz) (convex_Icc a b) hx_mem hy_mem
  have hg2x : g2 x = 0 := by simp [g2]
  rw [hg2x, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
  calc |g2 y| ≤ L₂ * |y - x| ^ 2 * |y - x| := hmvt2
    _ = L₂ * |y - x| ^ 3 := by ring

/-- `C^{2,1}` quintic ramp transitioning smoothly from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. -/
def smoothRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

/-- First derivative of `smoothRamp`. -/
def smoothRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4

/-- Second derivative of `smoothRamp`. -/
def smoothRampDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t - 180 * t ^ 2 + 120 * t ^ 3

@[simp] theorem smoothRamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothRamp t = 0 := by
  simp [smoothRamp, ht]

@[simp] theorem smoothRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothRamp t = 1 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [smoothRamp, h0, ht]

@[simp] theorem smoothRampDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothRampDeriv t = 0 := by
  simp [smoothRampDeriv, ht]

@[simp] theorem smoothRampDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothRampDeriv t = 0 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [smoothRampDeriv, h0, ht]

@[simp] theorem smoothRampDeriv2_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothRampDeriv2 t = 0 := by
  simp [smoothRampDeriv2, ht]

@[simp] theorem smoothRampDeriv2_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothRampDeriv2 t = 0 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [smoothRampDeriv2, h0, ht]

/-- `smoothRamp t ∈ [0, 1]` for all `t : ℝ`. -/
theorem smoothRamp_mem_Icc (t : ℝ) : smoothRamp t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [smoothRamp]
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    have hpoly0 : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 =
        t ^ 3 * (6 * (1 - t) ^ 2 + 3 * (1 - t) + 1) := by ring
    have hpoly1 : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) =
        (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
    refine ⟨?_, ?_⟩
    · rw [hpoly0]; positivity
    · have hnn : 0 ≤ (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith only [hpoly1, hnn]

/-- `smoothRamp` has derivative `smoothRampDeriv` everywhere. -/
theorem hasDerivAt_smoothRamp (t : ℝ) : HasDerivAt smoothRamp (smoothRampDeriv t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ 10 * r ^ 3 - 15 * r ^ 4 + 6 * r ^ 5)
      (30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4) x := fun x ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 10 * r ^ 3) (30 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (10 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun r : ℝ ↦ 15 * r ^ 4) (60 * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (15 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun r : ℝ ↦ 6 * r ^ 5) (30 * x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).const_mul (6 : ℝ) using 1; ring
    exact (h1.sub h2).add h3
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [smoothRampDeriv_of_nonpos ht0.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht0] with x hx
    exact smoothRamp_of_nonpos hx.le
  · rw [smoothRampDeriv_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖h⁻¹ • (smoothRamp (0 + h) - smoothRamp 0)‖ ≤
        31 * |h| ^ 2 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hball
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      rw [zero_add, smoothRamp_of_nonpos le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hh : h ≤ 0
      · rw [smoothRamp_of_nonpos hh, mul_zero, abs_zero]; positivity
      · push Not at hh
        have h1 : ¬ 1 ≤ h := by linarith only [(abs_lt.mp hball).2]
        have heq : smoothRamp h = 10 * h ^ 3 - 15 * h ^ 4 + 6 * h ^ 5 := by
          simp [smoothRamp, not_le.mpr hh, h1]
        rw [heq, show h⁻¹ * (10 * h ^ 3 - 15 * h ^ 4 + 6 * h ^ 5) =
            h ^ 2 * (10 - 15 * h + 6 * h ^ 2) by field_simp [hh.ne']]
        rw [abs_mul, abs_pow]
        have hinner : |10 - 15 * h + 6 * h ^ 2| ≤ 31 := by
          have h2' : h ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2]
          exact abs_le.mpr ⟨by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2],
            by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2]⟩
        exact (mul_le_mul_of_nonneg_left hinner (sq_nonneg |h|)).trans_eq (mul_comm _ _)
    refine squeeze_zero_norm' hbd ?_
    have htend : Tendsto (fun h : ℝ ↦ 31 * |h| ^ 2) (𝓝 0) (𝓝 (31 * |0| ^ 2)) :=
      ((continuous_abs.pow 2).const_mul 31).continuousAt
    simp only [abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hnot0 : ¬ t ≤ 0 := not_le.mpr ht0
      have hnot1 : ¬ 1 ≤ t := not_le.mpr ht1
      have hd : smoothRampDeriv t = 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 := by
        simp [smoothRampDeriv, hnot0, hnot1]
      rw [hd]
      refine (hpoly t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds ht1] with x hx0 hx1
      simp [smoothRamp, not_le.mpr hx0, not_le.mpr hx1]
    · rw [smoothRampDeriv_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖h⁻¹ • (smoothRamp (1 + h) - smoothRamp 1)‖ ≤
          31 * |h| ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
          with h hball
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
        rw [smoothRamp_of_one_le le_rfl, smul_eq_mul, Real.norm_eq_abs]
        by_cases hh : 0 ≤ h
        · rw [smoothRamp_of_one_le (by linarith), sub_self, mul_zero, abs_zero]; positivity
        · push Not at hh
          have hgt0 : 0 < 1 + h := by linarith only [(abs_lt.mp hball).1]
          have heq : smoothRamp (1 + h) - 1 = h ^ 3 * (10 + 15 * h + 6 * h ^ 2) := by
            simp only [smoothRamp, not_le.mpr hgt0, show ¬ 1 ≤ 1 + h by linarith, ↓reduceIte]
            ring
          rw [heq, show h⁻¹ * (h ^ 3 * (10 + 15 * h + 6 * h ^ 2)) =
              h ^ 2 * (10 + 15 * h + 6 * h ^ 2) by field_simp [hh.ne']]
          rw [abs_mul, abs_pow]
          have hinner : |10 + 15 * h + 6 * h ^ 2| ≤ 31 := by
            have h2' : h ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2]
            exact abs_le.mpr ⟨by nlinarith [(abs_lt.mp hball).1],
              by nlinarith [(abs_lt.mp hball).2]⟩
          exact (mul_le_mul_of_nonneg_left hinner (sq_nonneg |h|)).trans_eq (mul_comm _ _)
      refine squeeze_zero_norm' hbd ?_
      have htend : Tendsto (fun h : ℝ ↦ 31 * |h| ^ 2) (𝓝 0) (𝓝 (31 * |0| ^ 2)) :=
        ((continuous_abs.pow 2).const_mul 31).continuousAt
      simp only [abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    · rw [smoothRampDeriv_of_one_le ht1.le]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht1] with x hx
      exact smoothRamp_of_one_le hx.le

/-- `smoothRampDeriv` has derivative `smoothRampDeriv2` everywhere. -/
theorem hasDerivAt_smoothRampDeriv (t : ℝ) :
    HasDerivAt smoothRampDeriv (smoothRampDeriv2 t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ 30 * r ^ 2 - 60 * r ^ 3 + 30 * r ^ 4)
      (60 * x - 180 * x ^ 2 + 120 * x ^ 3) x := fun x ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 30 * r ^ 2) (60 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (30 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun r : ℝ ↦ 60 * r ^ 3) (180 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (60 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun r : ℝ ↦ 30 * r ^ 4) (120 * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (30 : ℝ) using 1; ring
    exact (h1.sub h2).add h3
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [smoothRampDeriv2_of_nonpos ht0.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht0] with x hx
    exact smoothRampDeriv_of_nonpos hx.le
  · rw [smoothRampDeriv2_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖h⁻¹ • (smoothRampDeriv (0 + h) - smoothRampDeriv 0)‖ ≤
        120 * |h| := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hball
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      rw [zero_add, smoothRampDeriv_of_nonpos le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hh : h ≤ 0
      · rw [smoothRampDeriv_of_nonpos hh, mul_zero, abs_zero]; positivity
      · push Not at hh
        have h1 : ¬ 1 ≤ h := by linarith only [(abs_lt.mp hball).2]
        have heq : smoothRampDeriv h = 30 * h ^ 2 - 60 * h ^ 3 + 30 * h ^ 4 := by
          simp [smoothRampDeriv, not_le.mpr hh, h1]
        rw [heq, show h⁻¹ * (30 * h ^ 2 - 60 * h ^ 3 + 30 * h ^ 4) =
            h * (30 - 60 * h + 30 * h ^ 2) by field_simp [hh.ne']]
        rw [abs_mul]
        have hinner : |30 - 60 * h + 30 * h ^ 2| ≤ 120 := by
          have h2' : h ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2]
          exact abs_le.mpr ⟨by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2],
            by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2]⟩
        exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg h)).trans_eq (mul_comm _ _)
    refine squeeze_zero_norm' hbd ?_
    have htend : Tendsto (fun h : ℝ ↦ 120 * |h|) (𝓝 0) (𝓝 (120 * |0|)) :=
      (continuous_abs.const_mul 120).continuousAt
    simp only [abs_zero, mul_zero] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hnot0 : ¬ t ≤ 0 := not_le.mpr ht0
      have hnot1 : ¬ 1 ≤ t := not_le.mpr ht1
      have hd : smoothRampDeriv2 t = 60 * t - 180 * t ^ 2 + 120 * t ^ 3 := by
        simp [smoothRampDeriv2, hnot0, hnot1]
      rw [hd]
      refine (hpoly t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds ht1] with x hx0 hx1
      simp [smoothRampDeriv, not_le.mpr hx0, not_le.mpr hx1]
    · rw [smoothRampDeriv2_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
          ‖h⁻¹ • (smoothRampDeriv (1 + h) - smoothRampDeriv 1)‖ ≤ 120 * |h| := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
          with h hball
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
        rw [smoothRampDeriv_of_one_le le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs]
        by_cases hh : 0 ≤ h
        · rw [smoothRampDeriv_of_one_le (by linarith), mul_zero, abs_zero]; positivity
        · push Not at hh
          have hgt0 : 0 < 1 + h := by linarith only [(abs_lt.mp hball).1]
          have heq : smoothRampDeriv (1 + h) = h ^ 2 * (30 + 60 * h + 30 * h ^ 2) := by
            simp only [smoothRampDeriv, not_le.mpr hgt0, show ¬ 1 ≤ 1 + h by linarith, ↓reduceIte]
            ring
          rw [heq, show h⁻¹ * (h ^ 2 * (30 + 60 * h + 30 * h ^ 2)) =
              h * (30 + 60 * h + 30 * h ^ 2) by field_simp [hh.ne']]
          rw [abs_mul]
          have hinner : |30 + 60 * h + 30 * h ^ 2| ≤ 120 := by
            have h2' : h ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hball).1, (abs_lt.mp hball).2]
            exact abs_le.mpr ⟨by nlinarith [(abs_lt.mp hball).1],
              by nlinarith [(abs_lt.mp hball).2]⟩
          exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg h)).trans_eq (mul_comm _ _)
      refine squeeze_zero_norm' hbd ?_
      have htend : Tendsto (fun h : ℝ ↦ 120 * |h|) (𝓝 0) (𝓝 (120 * |0|)) :=
        (continuous_abs.const_mul 120).continuousAt
      simp only [abs_zero, mul_zero] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    · rw [smoothRampDeriv2_of_one_le ht1.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht1] with x hx
      exact smoothRampDeriv_of_one_le hx.le

/-- Derivative bounds for `smoothRamp`: `|smoothRampDeriv t| ≤ 2`, `|smoothRampDeriv2 t| ≤ 15`,
and `smoothRampDeriv2` is `60`-Lipschitz. -/
theorem smoothRamp_deriv_bounds :
    (∀ t, |smoothRampDeriv t| ≤ 2) ∧
    (∀ t, |smoothRampDeriv2 t| ≤ 15) ∧
    (∀ a b, |smoothRampDeriv2 a - smoothRampDeriv2 b| ≤ 60 * |a - b|) := by
  have hd1 : ∀ t, |smoothRampDeriv t| ≤ 2 := fun t ↦ by
    dsimp only [smoothRampDeriv]
    split_ifs with h0 h1
    · norm_num
    · norm_num
    · push Not at h0 h1
      have hfac : 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 = 30 * (t * (1 - t)) ^ 2 := by ring
      have hprod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
        ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
      rw [hfac, abs_of_nonneg (by positivity)]
      nlinarith
  have hd2 : ∀ t, |smoothRampDeriv2 t| ≤ 15 := fun t ↦ by
    dsimp only [smoothRampDeriv2]
    split_ifs with h0 h1
    · norm_num
    · norm_num
    · push Not at h0 h1
      have hfac : 60 * t - 180 * t ^ 2 + 120 * t ^ 3 = 60 * t * (1 - t) * (1 - 2 * t) := by ring
      rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60),
        abs_of_nonneg h0.le, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hmid : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [mul_nonneg h0.le (show 0 ≤ 1 - t by linarith)]
  have hlip : ∀ a b, |smoothRampDeriv2 a - smoothRampDeriv2 b| ≤ 60 * |a - b| := by
    let p : ℝ → ℝ := fun t ↦ 60 * t - 180 * t ^ 2 + 120 * t ^ 3
    have hp_lip : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        |p x - p y| ≤ 60 * |x - y| := fun x y hx hy ↦ by
      have hderiv : ∀ z ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt p (60 - 360 * z + 360 * z ^ 2) (Set.Icc 0 1) z := fun z _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ 60 * r) 60 z := by
          simpa using (hasDerivAt_id z).const_mul (60 : ℝ)
        have h2 : HasDerivAt (fun r : ℝ ↦ 180 * r ^ 2) (360 * z) z := by
          convert (hasDerivAt_pow 2 z).const_mul (180 : ℝ) using 1; ring
        have h3 : HasDerivAt (fun r : ℝ ↦ 120 * r ^ 3) (360 * z ^ 2) z := by
          convert (hasDerivAt_pow 3 z).const_mul (120 : ℝ) using 1; ring
        exact ((h1.sub h2).add h3).hasDerivWithinAt
      have hbd : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖60 - 360 * z + 360 * z ^ 2‖ ≤ 60 := fun z hz ↦ by
        rw [Real.norm_eq_abs]
        have heq : 60 - 360 * z + 360 * z ^ 2 = 360 * (z - 1 / 2) ^ 2 - 30 := by ring
        rw [heq]
        have hsq : (z - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hz.1, hz.2]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z - 1 / 2)], by nlinarith⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
        (convex_Icc 0 1) hy hx
      simpa only [Real.norm_eq_abs] using hmvt
    have hclamp : ∀ t : ℝ, smoothRampDeriv2 t = p (max 0 (min 1 t)) := fun t ↦ by
      dsimp only [smoothRampDeriv2, p]
      split_ifs with h0 h1
      · have hmin : min 1 t = t := min_eq_right (by linarith)
        rw [hmin, max_eq_left h0]; norm_num
      · have hmin : min 1 t = 1 := min_eq_left h1
        rw [hmin, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
      · push Not at h0 h1
        rw [min_eq_right h1.le, max_eq_right h0.le]
    intro a b
    rw [hclamp a, hclamp b]
    have ha : max (0 : ℝ) (min 1 a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hb : max (0 : ℝ) (min 1 b) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcontr : |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := by
      have h1 : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := fun u v ↦ by
        rw [max_comm 0 u, max_comm 0 v]; exact abs_max_sub_max_le_abs u v 0
      have h2 : ∀ u v : ℝ, |min (1 : ℝ) u - min 1 v| ≤ |u - v| := fun u v ↦ by
        rw [abs_le]
        rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
        · rw [min_eq_left hu, min_eq_left hv, sub_self]
          exact ⟨by linarith [abs_nonneg (u - v)], abs_nonneg _⟩
        · rw [min_eq_left hu, min_eq_right hv]
          exact ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
            by linarith [le_abs_self (u - v)]⟩
        · rw [min_eq_right hu, min_eq_left hv]
          exact ⟨by linarith [neg_le_abs (u - v)],
            by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
        · rw [min_eq_right hu, min_eq_right hv]; exact abs_le.mp le_rfl
      exact (h1 _ _).trans (h2 a b)
    exact (hp_lip _ _ ha hb).trans (mul_le_mul_of_nonneg_left hcontr (by norm_num))
  exact ⟨hd1, hd2, hlip⟩

/-- `C^{2,1}` symmetric bump centered at `z₀`, equal to `1` on `[z₀ - r₁, z₀ + r₁]` and `0` outside
`[z₀ - r₂, z₀ + r₂]`, for `0 < r₁ < r₂`. -/
def smoothBump (z₀ r₁ r₂ z : ℝ) : ℝ :=
  smoothRamp ((r₂ - |z - z₀|) / (r₂ - r₁))

/-- First derivative of `smoothBump z₀ r₁ r₂`. -/
def smoothBumpDeriv (z₀ r₁ r₂ z : ℝ) : ℝ :=
  (if z ≤ z₀ then (1 : ℝ) else -1) / (r₂ - r₁) *
    smoothRampDeriv ((r₂ - |z - z₀|) / (r₂ - r₁))

/-- Second derivative of `smoothBump z₀ r₁ r₂`. -/
def smoothBumpDeriv2 (z₀ r₁ r₂ z : ℝ) : ℝ :=
  (1 / (r₂ - r₁) ^ 2) * smoothRampDeriv2 ((r₂ - |z - z₀|) / (r₂ - r₁))

@[simp] theorem smoothBump_of_abs_le {z₀ r₁ r₂ z : ℝ} (hr : r₁ < r₂) (hz : |z - z₀| ≤ r₁) :
    smoothBump z₀ r₁ r₂ z = 1 := by
  dsimp only [smoothBump]
  refine smoothRamp_of_one_le ?_
  rw [one_le_div (by linarith)]; linarith

@[simp] theorem smoothBump_of_le_abs {z₀ r₁ r₂ z : ℝ} (hr : r₁ < r₂) (hz : r₂ ≤ |z - z₀|) :
    smoothBump z₀ r₁ r₂ z = 0 := by
  dsimp only [smoothBump]
  refine smoothRamp_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- `smoothBump` equals `1` at its center `z₀`. -/
theorem smoothBump_self {z₀ r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr : r₁ < r₂) :
    smoothBump z₀ r₁ r₂ z₀ = 1 :=
  smoothBump_of_abs_le hr (by simpa using hr1)

/-- `smoothBump` takes values in `[0, 1]`. -/
theorem smoothBump_mem_Icc (z₀ r₁ r₂ z : ℝ) : smoothBump z₀ r₁ r₂ z ∈ Set.Icc (0 : ℝ) 1 :=
  smoothRamp_mem_Icc _

/-- Derivatives and `C^{2,1}` regularity bounds for `smoothBump z₀ r₁ r₂` (`0 < r₁ < r₂`). -/
theorem smoothBump_c21 {z₀ r₁ r₂ : ℝ} (hr1 : 0 < r₁) (hr : r₁ < r₂) :
    (∀ z, HasDerivAt (smoothBump z₀ r₁ r₂) (smoothBumpDeriv z₀ r₁ r₂ z) z) ∧
    (∀ z, HasDerivAt (smoothBumpDeriv z₀ r₁ r₂) (smoothBumpDeriv2 z₀ r₁ r₂ z) z) ∧
    (∀ z, |smoothBumpDeriv z₀ r₁ r₂ z| ≤ 2 / (r₂ - r₁)) ∧
    (∀ z, |smoothBumpDeriv2 z₀ r₁ r₂ z| ≤ 15 / (r₂ - r₁) ^ 2) ∧
    (∀ a b, |smoothBumpDeriv2 z₀ r₁ r₂ a - smoothBumpDeriv2 z₀ r₁ r₂ b| ≤
      60 / (r₂ - r₁) ^ 3 * |a - b|) := by
  have hw_pos : 0 < r₂ - r₁ := by linarith
  have hrmp := smoothRamp_deriv_bounds
  have harg_gt1 : ∀ z, |z - z₀| < r₁ → 1 < (r₂ - |z - z₀|) / (r₂ - r₁) := fun z hz ↦ by
    rw [one_lt_div hw_pos]; linarith
  have hd1 : ∀ z, HasDerivAt (smoothBump z₀ r₁ r₂) (smoothBumpDeriv z₀ r₁ r₂ z) z := fun z ↦ by
    rcases lt_trichotomy z z₀ with hlt | hEq | hgt
    · have harg : HasDerivAt (fun x ↦ (r₂ + (x - z₀)) / (r₂ - r₁)) (1 / (r₂ - r₁)) z :=
        (((hasDerivAt_id z).sub_const z₀).const_add r₂).div_const (r₂ - r₁)
      have hcomp := (hasDerivAt_smoothRamp ((r₂ + (z - z₀)) / (r₂ - r₁))).comp z harg
      have habs : |z - z₀| = -(z - z₀) := abs_of_neg (by linarith)
      have heq_deriv : smoothRampDeriv ((r₂ + (z - z₀)) / (r₂ - r₁)) * (1 / (r₂ - r₁)) =
          smoothBumpDeriv z₀ r₁ r₂ z := by
        simp only [smoothBumpDeriv, hlt.le, ↓reduceIte, habs, sub_neg_eq_add]; ring
      rw [heq_deriv] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hlt] with x hx
      simp only [smoothBump, Function.comp_apply, abs_of_neg (sub_neg.mpr hx), sub_neg_eq_add]
    · subst z
      have hd0 : smoothBumpDeriv z₀ r₁ r₂ z₀ = 0 := by
        dsimp only [smoothBumpDeriv]
        rw [smoothRampDeriv_of_one_le (harg_gt1 z₀ (by simpa using hr1)).le, mul_zero]
      rw [hd0]
      refine (hasDerivAt_const z₀ (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds z₀ hr1] with x hx
      simp only [Metric.mem_ball, Real.dist_eq] at hx
      exact smoothBump_of_abs_le hr hx.le
    · have harg : HasDerivAt (fun x ↦ (r₂ - (x - z₀)) / (r₂ - r₁)) (-1 / (r₂ - r₁)) z :=
        ((((hasDerivAt_id z).sub_const z₀).const_sub r₂).div_const (r₂ - r₁)).congr_deriv (by ring)
      have hcomp := (hasDerivAt_smoothRamp ((r₂ - (z - z₀)) / (r₂ - r₁))).comp z harg
      have habs : |z - z₀| = z - z₀ := abs_of_pos (by linarith)
      have heq_deriv : smoothRampDeriv ((r₂ - (z - z₀)) / (r₂ - r₁)) * (-1 / (r₂ - r₁)) =
          smoothBumpDeriv z₀ r₁ r₂ z := by
        simp only [smoothBumpDeriv, not_le.mpr hgt, ↓reduceIte, habs]; ring
      rw [heq_deriv] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt] with x hx
      simp only [smoothBump, Function.comp_apply, abs_of_pos (sub_pos.mpr hx)]
  have hd2 : ∀ z, HasDerivAt (smoothBumpDeriv z₀ r₁ r₂) (smoothBumpDeriv2 z₀ r₁ r₂ z) z :=
    fun z ↦ by
    rcases lt_trichotomy z z₀ with hlt | hEq | hgt
    · have harg : HasDerivAt (fun x ↦ (r₂ + (x - z₀)) / (r₂ - r₁)) (1 / (r₂ - r₁)) z :=
        (((hasDerivAt_id z).sub_const z₀).const_add r₂).div_const (r₂ - r₁)
      have hcomp :=
        ((hasDerivAt_smoothRampDeriv ((r₂ + (z - z₀)) / (r₂ - r₁))).comp z harg).const_mul
          (1 / (r₂ - r₁))
      have habs : |z - z₀| = -(z - z₀) := abs_of_neg (by linarith)
      have heq_deriv : 1 / (r₂ - r₁) * (smoothRampDeriv2 ((r₂ + (z - z₀)) / (r₂ - r₁)) *
          (1 / (r₂ - r₁))) = smoothBumpDeriv2 z₀ r₁ r₂ z := by
        simp only [smoothBumpDeriv2, habs, sub_neg_eq_add]; field_simp [hw_pos.ne']
      rw [heq_deriv] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hlt] with x hx
      simp only [smoothBumpDeriv, Function.comp_apply, hx.le, ↓reduceIte,
        abs_of_neg (sub_neg.mpr hx), sub_neg_eq_add]
    · subst z
      have hd0 : smoothBumpDeriv2 z₀ r₁ r₂ z₀ = 0 := by
        dsimp only [smoothBumpDeriv2]
        rw [smoothRampDeriv2_of_one_le (harg_gt1 z₀ (by simpa using hr1)).le, mul_zero]
      rw [hd0]
      refine (hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds z₀ hr1] with x hx
      simp only [Metric.mem_ball, Real.dist_eq] at hx
      dsimp only [smoothBumpDeriv]
      rw [smoothRampDeriv_of_one_le (harg_gt1 x hx).le, mul_zero]
    · have harg : HasDerivAt (fun x ↦ (r₂ - (x - z₀)) / (r₂ - r₁)) (-1 / (r₂ - r₁)) z :=
        ((((hasDerivAt_id z).sub_const z₀).const_sub r₂).div_const (r₂ - r₁)).congr_deriv (by ring)
      have hcomp :=
        ((hasDerivAt_smoothRampDeriv ((r₂ - (z - z₀)) / (r₂ - r₁))).comp z harg).const_mul
          (-1 / (r₂ - r₁))
      have habs : |z - z₀| = z - z₀ := abs_of_pos (by linarith)
      have heq_deriv : -1 / (r₂ - r₁) * (smoothRampDeriv2 ((r₂ - (z - z₀)) / (r₂ - r₁)) *
          (-1 / (r₂ - r₁))) = smoothBumpDeriv2 z₀ r₁ r₂ z := by
        simp only [smoothBumpDeriv2, habs]; field_simp [hw_pos.ne']
      rw [heq_deriv] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt] with x hx
      simp only [smoothBumpDeriv, Function.comp_apply, not_le.mpr hx, ↓reduceIte,
        abs_of_pos (sub_pos.mpr hx)]
  refine ⟨hd1, hd2, ?_, ?_, ?_⟩
  · intro z
    dsimp only [smoothBumpDeriv]
    rw [abs_mul, abs_div, abs_of_pos hw_pos]
    have hsgn : |(if z ≤ z₀ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hsgn]
    calc 1 / (r₂ - r₁) * |smoothRampDeriv _| ≤ 1 / (r₂ - r₁) * 2 :=
          mul_le_mul_of_nonneg_left (hrmp.1 _) (by positivity)
      _ = 2 / (r₂ - r₁) := by ring
  · intro z
    dsimp only [smoothBumpDeriv2]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (r₂ - r₁) ^ 2)]
    calc 1 / (r₂ - r₁) ^ 2 * |smoothRampDeriv2 _| ≤ 1 / (r₂ - r₁) ^ 2 * 15 :=
          mul_le_mul_of_nonneg_left (hrmp.2.1 _) (by positivity)
      _ = 15 / (r₂ - r₁) ^ 2 := by ring
  · intro a b
    dsimp only [smoothBumpDeriv2]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (r₂ - r₁) ^ 2)]
    have hlip := hrmp.2.2 ((r₂ - |a - z₀|) / (r₂ - r₁)) ((r₂ - |b - z₀|) / (r₂ - r₁))
    have harg_sub : |(r₂ - |a - z₀|) / (r₂ - r₁) - (r₂ - |b - z₀|) / (r₂ - r₁)| ≤
        |a - b| / (r₂ - r₁) := by
      rw [← sub_div, abs_div, abs_of_pos hw_pos, show r₂ - |a - z₀| - (r₂ - |b - z₀|) =
        |b - z₀| - |a - z₀| by ring]
      refine div_le_div_of_nonneg_right ?_ hw_pos.le
      calc |(|b - z₀| - |a - z₀|)| ≤ |(b - z₀) - (a - z₀)| := abs_abs_sub_abs_le _ _
        _ = |a - b| := by rw [show (b - z₀) - (a - z₀) = -(a - b) by ring, abs_neg]
    calc 1 / (r₂ - r₁) ^ 2 * |smoothRampDeriv2 _ - smoothRampDeriv2 _|
        ≤ 1 / (r₂ - r₁) ^ 2 * (60 * (|a - b| / (r₂ - r₁))) :=
          mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left harg_sub (by norm_num)))
            (by positivity)
      _ = 60 / (r₂ - r₁) ^ 3 * |a - b| := by field_simp [hw_pos.ne']

/-- Rational polynomial weight `w(z) = (1 + ((z - z₀) / d)^2)⁻¹`. -/
def polyWeight (z₀ d z : ℝ) : ℝ := (1 + ((z - z₀) / d) ^ 2)⁻¹

/-- First derivative of `polyWeight z₀ d`. -/
def polyWeightDeriv (z₀ d z : ℝ) : ℝ :=
  -(2 / d) * ((z - z₀) / d) * (polyWeight z₀ d z) ^ 2

/-- Second derivative of `polyWeight z₀ d`. -/
def polyWeightDeriv2 (z₀ d z : ℝ) : ℝ :=
  (2 / d ^ 2) * (3 * ((z - z₀) / d) ^ 2 - 1) * (polyWeight z₀ d z) ^ 3

@[simp] theorem polyWeight_self (z₀ d : ℝ) : polyWeight z₀ d z₀ = 1 := by
  simp [polyWeight]

theorem polyWeight_pos (z₀ d z : ℝ) : 0 < polyWeight z₀ d z := by
  dsimp only [polyWeight]; positivity

theorem polyWeight_le_one (z₀ d z : ℝ) : polyWeight z₀ d z ≤ 1 := by
  dsimp only [polyWeight]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((z - z₀) / d)])

/-- Derivatives and `C^{2,1}` regularity bounds for `polyWeight z₀ d` (`0 < d`). -/
theorem polyWeight_c21 {z₀ d : ℝ} (hd : 0 < d) :
    (∀ z, HasDerivAt (polyWeight z₀ d) (polyWeightDeriv z₀ d z) z) ∧
    (∀ z, HasDerivAt (polyWeightDeriv z₀ d) (polyWeightDeriv2 z₀ d z) z) ∧
    (∀ z, |polyWeightDeriv z₀ d z| ≤ polyWeight z₀ d z / d) ∧
    (∀ z, |polyWeightDeriv2 z₀ d z| ≤ 6 * polyWeight z₀ d z / d ^ 2) ∧
    (∀ a b, |polyWeightDeriv2 z₀ d a - polyWeightDeriv2 z₀ d b| ≤ 24 / d ^ 3 * |a - b|) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hden_pos : ∀ z, 0 < 1 + ((z - z₀) / d) ^ 2 := fun z ↦ by positivity
  have hd1 : ∀ z, HasDerivAt (polyWeight z₀ d) (polyWeightDeriv z₀ d z) z := fun z ↦ by
    have hlin : HasDerivAt (fun x ↦ (x - z₀) / d) (1 / d) z :=
      ((hasDerivAt_id z).sub_const z₀).div_const d
    have hsq : HasDerivAt (fun x ↦ 1 + ((x - z₀) / d) ^ 2) (2 * ((z - z₀) / d) * (1 / d)) z := by
      simpa using (hlin.fun_pow 2).const_add 1
    exact (hsq.inv (hden_pos z).ne').congr_deriv (by
      dsimp only [polyWeightDeriv, polyWeight]; field_simp [hd_ne, (hden_pos z).ne'])
  have hd2 : ∀ z, HasDerivAt (polyWeightDeriv z₀ d) (polyWeightDeriv2 z₀ d z) z := fun z ↦ by
    have hlin : HasDerivAt (fun x ↦ (x - z₀) / d) (1 / d) z :=
      ((hasDerivAt_id z).sub_const z₀).div_const d
    have hw2 : HasDerivAt (fun x ↦ (polyWeight z₀ d x) ^ 2)
        (2 * polyWeight z₀ d z * polyWeightDeriv z₀ d z) z := by
      simpa using (hd1 z).fun_pow 2
    exact ((hlin.const_mul (-(2 / d))).fun_mul hw2).congr_deriv (by
      dsimp only [polyWeightDeriv2, polyWeightDeriv, polyWeight]
      have hden_ne := (hden_pos z).ne'
      field_simp [hd_ne, hden_ne]; ring)
  have hb1 : ∀ z, |polyWeightDeriv z₀ d z| ≤ polyWeight z₀ d z / d := fun z ↦ by
    set u_val := (z - z₀) / d
    have hw_pos := polyWeight_pos z₀ d z
    dsimp only [polyWeightDeriv]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hd),
      abs_of_pos (sq_pos_of_pos hw_pos)]
    have h2u : 2 * |u_val| * polyWeight z₀ d z ≤ 1 := by
      dsimp only [polyWeight]
      rw [mul_inv_le_iff₀ (hden_pos z), one_mul]
      have hsq : u_val ^ 2 = |u_val| ^ 2 := (sq_abs u_val).symm
      nlinarith [sq_nonneg (|u_val| - 1)]
    calc 2 / d * |u_val| * (polyWeight z₀ d z) ^ 2
        = (2 * |u_val| * polyWeight z₀ d z) * (polyWeight z₀ d z / d) := by ring
      _ ≤ 1 * (polyWeight z₀ d z / d) :=
          mul_le_mul_of_nonneg_right h2u (div_nonneg hw_pos.le hd.le)
      _ = polyWeight z₀ d z / d := one_mul _
  have hb2 : ∀ z, |polyWeightDeriv2 z₀ d z| ≤ 6 * polyWeight z₀ d z / d ^ 2 := fun z ↦ by
    set u_val := (z - z₀) / d
    have hw_pos := polyWeight_pos z₀ d z
    have hw_le1 := polyWeight_le_one z₀ d z
    dsimp only [polyWeightDeriv2]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / d ^ 2),
      abs_of_pos (pow_pos hw_pos 3)]
    have h3u : |3 * u_val ^ 2 - 1| * polyWeight z₀ d z ≤ 3 := by
      dsimp only [polyWeight]
      rw [mul_inv_le_iff₀ (hden_pos z)]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg u_val], by nlinarith [sq_nonneg u_val]⟩
    calc 2 / d ^ 2 * |3 * u_val ^ 2 - 1| * (polyWeight z₀ d z) ^ 3
        = 2 * (|3 * u_val ^ 2 - 1| * polyWeight z₀ d z) * polyWeight z₀ d z *
            (polyWeight z₀ d z / d ^ 2) := by ring
      _ ≤ 2 * 3 * 1 * (polyWeight z₀ d z / d ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3u (by norm_num)) hw_le1 hw_pos.le
            (by norm_num)
      _ = 6 * polyWeight z₀ d z / d ^ 2 := by ring
  have hlip : ∀ a b,
      |polyWeightDeriv2 z₀ d a - polyWeightDeriv2 z₀ d b| ≤ 24 / d ^ 3 * |a - b| := by
    let f3 : ℝ → ℝ := fun z ↦
      (24 / d ^ 3) * ((z - z₀) / d) * (1 - ((z - z₀) / d) ^ 2) * (polyWeight z₀ d z) ^ 4
    have hd3 : ∀ z, HasDerivAt (polyWeightDeriv2 z₀ d) (f3 z) z := fun z ↦ by
      have hlin : HasDerivAt (fun x ↦ (x - z₀) / d) (1 / d) z :=
        ((hasDerivAt_id z).sub_const z₀).div_const d
      have hq : HasDerivAt (fun x ↦ 3 * ((x - z₀) / d) ^ 2 - 1)
          (6 * ((z - z₀) / d) * (1 / d)) z :=
        (((hlin.fun_pow 2).const_mul (3 : ℝ)).sub_const 1).congr_deriv (by ring)
      have hw3 : HasDerivAt (fun x ↦ (polyWeight z₀ d x) ^ 3)
          (3 * (polyWeight z₀ d z) ^ 2 * polyWeightDeriv z₀ d z) z := by
        simpa using (hd1 z).fun_pow 3
      exact ((hq.const_mul (2 / d ^ 2)).fun_mul hw3).congr_deriv (by
        dsimp only [f3, polyWeightDeriv, polyWeight]
        have hden_ne := (hden_pos z).ne'
        field_simp [hd_ne, hden_ne]; ring)
    have hf3_bd : ∀ z, ‖f3 z‖ ≤ 24 / d ^ 3 := fun z ↦ by
      rw [Real.norm_eq_abs]
      set u_val := (z - z₀) / d
      have hw_pos := polyWeight_pos z₀ d z
      have hw_le1 := polyWeight_le_one z₀ d z
      dsimp only [f3]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 24 / d ^ 3),
        abs_of_pos (pow_pos hw_pos 4)]
      have h1 : |u_val| * polyWeight z₀ d z ≤ 1 := by
        dsimp only [polyWeight]; rw [mul_inv_le_iff₀ (hden_pos z), one_mul]
        have hsq : u_val ^ 2 = |u_val| ^ 2 := (sq_abs u_val).symm
        nlinarith [sq_nonneg (|u_val| - 1)]
      have h2 : |1 - u_val ^ 2| * polyWeight z₀ d z ≤ 1 := by
        dsimp only [polyWeight]; rw [mul_inv_le_iff₀ (hden_pos z), one_mul]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg u_val], by nlinarith [sq_nonneg u_val]⟩
      have h3 : (polyWeight z₀ d z) ^ 2 ≤ 1 := by nlinarith
      calc 24 / d ^ 3 * |u_val| * |1 - u_val ^ 2| * (polyWeight z₀ d z) ^ 4
          = 24 / d ^ 3 * ((|u_val| * polyWeight z₀ d z) * (|1 - u_val ^ 2| * polyWeight z₀ d z) *
              (polyWeight z₀ d z) ^ 2) := by ring
        _ ≤ 24 / d ^ 3 * (1 * 1 * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one) h3 (by positivity)
              (by norm_num)
        _ = 24 / d ^ 3 := by ring
    intro a b
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hd3 z).hasDerivWithinAt) (fun z _ ↦ hf3_bd z) convex_univ
      (Set.mem_univ b) (Set.mem_univ a)
    simpa only [Real.norm_eq_abs] using hmvt
  exact ⟨hd1, hd2, hb1, hb2, hlip⟩

/-- Exact second-difference identity for `polyWeight z₀ d`. -/
theorem polyWeight_second_diff_eq {z₀ d z_x z_y : ℝ} (hd : d ≠ 0) (hz : z_y ≠ z_x) :
    (polyWeight z₀ d z_y - polyWeight z₀ d z_x - polyWeightDeriv z₀ d z_x * (z_y - z_x)) /
        (z_y - z_x) ^ 2 =
      (1 / d ^ 2) * (2 * ((z_x - z₀) / d) * ((z_y - z₀) / d) + ((z_x - z₀) / d) ^ 2 - 1) *
        (polyWeight z₀ d z_x) ^ 2 * polyWeight z₀ d z_y := by
  have hne : z_y - z_x ≠ 0 := sub_ne_zero.mpr hz
  have hdx : 1 + ((z_x - z₀) / d) ^ 2 ≠ 0 := by positivity
  have hdy : 1 + ((z_y - z₀) / d) ^ 2 ≠ 0 := by positivity
  dsimp only [polyWeight, polyWeightDeriv]
  field_simp [hd, hne, hdx, hdy]; ring

/-- Exact square-difference bound for `polyWeight z₀ d`:
`(w(z_x) - w(z_y))^2 / (z_x - z_y)^2 ≤ (4 / d^2) * w(z_x) * w(z_y)`. -/
theorem polyWeight_sub_sq_div_le {z₀ d z_x z_y : ℝ} (hd : 0 < d) :
    (polyWeight z₀ d z_x - polyWeight z₀ d z_y) ^ 2 / (z_x - z_y) ^ 2 ≤
      (4 / d ^ 2) * polyWeight z₀ d z_x * polyWeight z₀ d z_y := by
  by_cases hxy : z_x = z_y
  · subst hxy
    have hx := polyWeight_pos z₀ d z_x
    have hy := polyWeight_pos z₀ d z_x
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), div_zero]
    positivity
  have hne : z_x - z_y ≠ 0 := sub_ne_zero.mpr hxy
  set ux := (z_x - z₀) / d
  set uy := (z_y - z₀) / d
  have hdx : 0 < 1 + ux ^ 2 := by positivity
  have hdy : 0 < 1 + uy ^ 2 := by positivity
  have hfac : (polyWeight z₀ d z_x - polyWeight z₀ d z_y) ^ 2 / (z_x - z_y) ^ 2 =
      (1 / d ^ 2) * (ux + uy) ^ 2 * (polyWeight z₀ d z_x) ^ 2 * (polyWeight z₀ d z_y) ^ 2 := by
    dsimp only [polyWeight, ux, uy]
    field_simp [hd.ne', hne, hdx.ne', hdy.ne']; ring
  rw [hfac]
  have hbound : (ux + uy) ^ 2 * polyWeight z₀ d z_x * polyWeight z₀ d z_y ≤ 4 := by
    have h1 : (ux + uy) ^ 2 ≤ 2 * ux ^ 2 + 2 * uy ^ 2 := by nlinarith [sq_nonneg (ux - uy)]
    have h2 : 2 * ux ^ 2 * polyWeight z₀ d z_x ≤ 2 := by
      dsimp only [polyWeight]; rw [mul_inv_le_iff₀ hdx]; nlinarith
    have h3 : 2 * uy ^ 2 * polyWeight z₀ d z_y ≤ 2 := by
      dsimp only [polyWeight]; rw [mul_inv_le_iff₀ hdy]; nlinarith
    have hwx := polyWeight_le_one z₀ d z_x
    have hwy := polyWeight_le_one z₀ d z_y
    have hwxp := polyWeight_pos z₀ d z_x
    have hwyp := polyWeight_pos z₀ d z_y
    calc (ux + uy) ^ 2 * polyWeight z₀ d z_x * polyWeight z₀ d z_y
        ≤ (2 * ux ^ 2 + 2 * uy ^ 2) * polyWeight z₀ d z_x * polyWeight z₀ d z_y := by
          have : 0 ≤ polyWeight z₀ d z_x * polyWeight z₀ d z_y := by positivity
          nlinarith
      _ = (2 * ux ^ 2 * polyWeight z₀ d z_x) * polyWeight z₀ d z_y +
          (2 * uy ^ 2 * polyWeight z₀ d z_y) * polyWeight z₀ d z_x := by ring
      _ ≤ 2 * 1 + 2 * 1 := add_le_add (by nlinarith) (by nlinarith)
      _ = 4 := by norm_num
  have hwxp := polyWeight_pos z₀ d z_x
  have hwyp := polyWeight_pos z₀ d z_y
  calc (1 / d ^ 2) * (ux + uy) ^ 2 * (polyWeight z₀ d z_x) ^ 2 * (polyWeight z₀ d z_y) ^ 2
      = ((ux + uy) ^ 2 * polyWeight z₀ d z_x * polyWeight z₀ d z_y) *
          ((1 / d ^ 2) * polyWeight z₀ d z_x * polyWeight z₀ d z_y) := by ring
    _ ≤ 4 * ((1 / d ^ 2) * polyWeight z₀ d z_x * polyWeight z₀ d z_y) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (4 / d ^ 2) * polyWeight z₀ d z_x * polyWeight z₀ d z_y := by ring

/-- Unconditional local comparability of `polyWeight`: if `|z_x - z_y| ≤ d` then
`polyWeight z₀ d z_y ≤ 3 * polyWeight z₀ d z_x`. -/
theorem polyWeight_le_three_mul {z₀ d z_x z_y : ℝ} (hd : 0 < d) (hdist : |z_x - z_y| ≤ d) :
    polyWeight z₀ d z_y ≤ 3 * polyWeight z₀ d z_x := by
  set ux := (z_x - z₀) / d
  set uy := (z_y - z₀) / d
  have hdiff : |ux - uy| ≤ 1 := by
    dsimp only [ux, uy]
    rw [← sub_div, show z_x - z₀ - (z_y - z₀) = z_x - z_y by ring, abs_div, abs_of_pos hd]
    exact (div_le_one hd).mpr hdist
  have hsq_diff : (ux - uy) ^ 2 ≤ 1 := by
    rw [← sq_abs (ux - uy)]; nlinarith [abs_nonneg (ux - uy)]
  have hden : 1 + ux ^ 2 ≤ 3 * (1 + uy ^ 2) := by
    have hux : ux ^ 2 ≤ 2 * uy ^ 2 + 2 * (ux - uy) ^ 2 := by
      have : ux = uy + (ux - uy) := by ring
      nlinarith [sq_nonneg (uy - (ux - uy))]
    nlinarith [sq_nonneg uy]
  dsimp only [polyWeight]
  rw [show 3 * (1 + ux ^ 2)⁻¹ = 3 / (1 + ux ^ 2) by ring, inv_eq_one_div,
    div_le_div_iff₀ (by positivity : 0 < 1 + uy ^ 2) (by positivity : 0 < 1 + ux ^ 2)]
  nlinarith

/-- Product rule for bounded `C^{2,1}` functions: if `f, g` are `C^{2,1}` with explicit uniform
bounds on `0, 1, 2`-th derivatives and Lipschitz constants of `f'', g''`, then `f * g` is `C^{2,1}`
with explicit derivative formulas and Lipschitz constant for `(f * g)''`. -/
theorem hasDerivAt_mul_c21 {f f' f'' g g' g'' : ℝ → ℝ}
    {M₀ M₁ M₂ L₂ N₀ N₁ N₂ K₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hf0 : ∀ z, |f z| ≤ M₀) (hf1 : ∀ z, |f' z| ≤ M₁) (hf2 : ∀ z, |f'' z| ≤ M₂)
    (hflip : ∀ a b, |f'' a - f'' b| ≤ L₂ * |a - b|)
    (hg0 : ∀ z, |g z| ≤ N₀) (hg1 : ∀ z, |g' z| ≤ N₁) (hg2 : ∀ z, |g'' z| ≤ N₂)
    (hglip : ∀ a b, |g'' a - g'' b| ≤ K₂ * |a - b|) :
    let h1 : ℝ → ℝ := fun z ↦ f' z * g z + f z * g' z
    let h2 : ℝ → ℝ := fun z ↦ f'' z * g z + 2 * f' z * g' z + f z * g'' z
    (∀ z, HasDerivAt (fun x ↦ f x * g x) (h1 z) z) ∧
    (∀ z, HasDerivAt h1 (h2 z) z) ∧
    (∀ a b, |h2 a - h2 b| ≤ (L₂ * N₀ + 3 * M₂ * N₁ + 3 * M₁ * N₂ + M₀ * K₂) * |a - b|) := by
  intro h1 h2
  have hfd : ∀ z, HasDerivAt (fun x ↦ f x * g x) (h1 z) z := fun z ↦ (hf z).mul (hg z)
  have hsd : ∀ z, HasDerivAt h1 (h2 z) z := fun z ↦ by
    convert ((hf' z).mul (hg z)).add ((hf z).mul (hg' z)) using 1
    dsimp only [h2]; ring
  have hlip0 : ∀ (p p' : ℝ → ℝ) (B : ℝ), (∀ z, HasDerivAt p (p' z) z) →
      (∀ z, |p' z| ≤ B) → ∀ a b, |p a - p b| ≤ B * |a - b| := fun p p' B hp hB a b ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hp z).hasDerivWithinAt) (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hB z)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa only [Real.norm_eq_abs] using hmvt
  have hfl0 := hlip0 f f' M₁ hf hf1
  have hfl1 := hlip0 f' f'' M₂ hf' hf2
  have hgl0 := hlip0 g g' N₁ hg hg1
  have hgl1 := hlip0 g' g'' N₂ hg' hg2
  refine ⟨hfd, hsd, fun a b ↦ ?_⟩
  have hsplit : h2 a - h2 b =
      (f'' a - f'' b) * g a + f'' b * (g a - g b) +
      2 * ((f' a - f' b) * g' a + f' b * (g' a - g' b)) +
      (f a - f b) * g'' a + f b * (g'' a - g'' b) := by dsimp only [h2]; ring
  rw [hsplit]
  have habs : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      |x1 + x2 + 2 * (x3 + x4) + x5 + x6| ≤
        |x1| + |x2| + 2 * |x3| + 2 * |x4| + |x5| + |x6| := fun x1 x2 x3 x4 x5 x6 ↦ by
    have htwo : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    calc |x1 + x2 + 2 * (x3 + x4) + x5 + x6|
        ≤ |x1 + x2 + 2 * (x3 + x4) + x5| + |x6| := abs_add_le _ _
      _ ≤ |x1 + x2 + 2 * (x3 + x4)| + |x5| + |x6| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |x1 + x2| + |2 * (x3 + x4)| + |x5| + |x6| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ |x1| + |x2| + 2 * (|x3| + |x4|) + |x5| + |x6| := by
          rw [abs_mul (2 : ℝ), htwo]
          linarith only [abs_add_le x1 x2, abs_add_le x3 x4]
      _ = |x1| + |x2| + 2 * |x3| + 2 * |x4| + |x5| + |x6| := by ring
  refine (habs _ _ _ _ _ _).trans ?_
  have t1 : |(f'' a - f'' b) * g a| ≤ L₂ * N₀ * |a - b| := by
    rw [abs_mul]; nlinarith [hflip a b, hg0 a, abs_nonneg (a - b), abs_nonneg (f'' a - f'' b)]
  have t2 : |f'' b * (g a - g b)| ≤ M₂ * N₁ * |a - b| := by
    rw [abs_mul]; nlinarith [hf2 b, hgl0 a b, abs_nonneg (a - b), abs_nonneg (g a - g b)]
  have t3 : |(f' a - f' b) * g' a| ≤ M₂ * N₁ * |a - b| := by
    rw [abs_mul]; nlinarith [hfl1 a b, hg1 a, abs_nonneg (a - b), abs_nonneg (f' a - f' b)]
  have t4 : |f' b * (g' a - g' b)| ≤ M₁ * N₂ * |a - b| := by
    rw [abs_mul]; nlinarith [hf1 b, hgl1 a b, abs_nonneg (a - b), abs_nonneg (g' a - g' b)]
  have t5 : |(f a - f b) * g'' a| ≤ M₁ * N₂ * |a - b| := by
    rw [abs_mul]; nlinarith [hfl0 a b, hg2 a, abs_nonneg (a - b), abs_nonneg (f a - f b)]
  have t6 : |f b * (g'' a - g'' b)| ≤ M₀ * K₂ * |a - b| := by
    rw [abs_mul]; nlinarith [hf0 b, hglip a b, abs_nonneg (a - b), abs_nonneg (g'' a - g'' b)]
  linarith only [t1, t2, t3, t4, t5, t6]

end SmoothCutoffs

/-! ### Section 3: Moser logarithmic inequalities and `C^{1,1}` semigroup step -/

section MoserAndSemigroupStep

/-- Exact Moser logarithmic pairwise identity:
`(φ_x^2 / a - φ_y^2 / b) * (a - b) = -(φ_x * √(b/a) - φ_y * √(a/b))^2 + (φ_x - φ_y)^2`. -/
theorem moser_log_pair_eq {φ_x φ_y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (φ_x ^ 2 / a - φ_y ^ 2 / b) * (a - b) =
      -(φ_x * Real.sqrt (b / a) - φ_y * Real.sqrt (a / b)) ^ 2 + (φ_x - φ_y) ^ 2 := by
  have h1 : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
  have h2 : (Real.sqrt (a / b)) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  have h3 : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hb.le ha.le),
      show b / a * (a / b) = 1 by field_simp [ha.ne', hb.ne'], Real.sqrt_one]
  symm
  calc -(φ_x * Real.sqrt (b / a) - φ_y * Real.sqrt (a / b)) ^ 2 + (φ_x - φ_y) ^ 2
      = -(φ_x ^ 2 * (Real.sqrt (b / a)) ^ 2 -
          2 * φ_x * φ_y * (Real.sqrt (b / a) * Real.sqrt (a / b)) +
          φ_y ^ 2 * (Real.sqrt (a / b)) ^ 2) + (φ_x ^ 2 - 2 * φ_x * φ_y + φ_y ^ 2) := by ring
    _ = -(φ_x ^ 2 * (b / a) - 2 * φ_x * φ_y * 1 + φ_y ^ 2 * (a / b)) +
          (φ_x ^ 2 - 2 * φ_x * φ_y + φ_y ^ 2) := by rw [h1, h2, h3]
    _ = (φ_x ^ 2 / a - φ_y ^ 2 / b) * (a - b) := by field_simp [ha.ne', hb.ne']; ring

/-- Elementary logarithmic gradient comparison for Moser's inequality (proved solely from
`Real.log_le_sub_one_of_pos`):
`min φ_x φ_y * |log (b / a)| ≤ 2 * |φ_x * √(b / a) - φ_y * √(a / b)| + 2 * |φ_x - φ_y|`. -/
theorem moser_log_abs_le {φ_x φ_y a b : ℝ} (hφx : 0 ≤ φ_x) (hφy : 0 ≤ φ_y)
    (ha : 0 < a) (hb : 0 < b) :
    min φ_x φ_y * |Real.log (b / a)| ≤
      2 * |φ_x * Real.sqrt (b / a) - φ_y * Real.sqrt (a / b)| + 2 * |φ_x - φ_y| := by
  have hcore : ∀ {p q u v : ℝ}, 0 ≤ p → p ≤ q → 0 < u → 0 < v →
      p * |Real.log (v / u)| ≤
        2 * |p * Real.sqrt (v / u) - q * Real.sqrt (u / v)| + 2 * |p - q| := by
    intro p q u v hp0 hpq hu hv
    by_cases hp : p = 0
    · subst hp; rw [zero_mul]; positivity
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    set r : ℝ := Real.sqrt (v / u)
    set s : ℝ := q / p
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hv hu)
    have hs_ge1 : 1 ≤ s := (one_le_div hp_pos).mpr hpq
    have hrinv : Real.sqrt (u / v) = r⁻¹ := by
      dsimp only [r]; rw [← Real.sqrt_inv, inv_div]
    have hlog_eq : Real.log (v / u) = 2 * Real.log r := by
      have hsq : v / u = r ^ 2 := (Real.sq_sqrt (div_nonneg hv.le hu.le)).symm
      rw [hsq, Real.log_pow]; norm_num
    have hdiv_iff : p * |Real.log (v / u)| ≤
        2 * |p * Real.sqrt (v / u) - q * Real.sqrt (u / v)| + 2 * |p - q| ↔
        |Real.log r| ≤ |r - s / r| + (s - 1) := by
      rw [hlog_eq, hrinv, abs_mul, abs_of_pos two_pos]
      have h1 : |p * r - q * r⁻¹| = p * |r - s / r| := by
        rw [show p * r - q * r⁻¹ = p * (r - s / r) by
          dsimp only [s]; field_simp [hp_pos.ne', hr_pos.ne'], abs_mul, abs_of_pos hp_pos]
      have h2 : |p - q| = p * (s - 1) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ q - p),
          show q - p = p * (s - 1) by dsimp only [s]; field_simp [hp_pos.ne']]
      rw [h1, h2]
      constructor <;> intro h <;> nlinarith
    rw [hdiv_iff]
    by_cases hr1 : r ≤ 1
    · have hlog_np : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr1
      rw [abs_of_nonpos hlog_np, ← Real.log_inv]
      have h1 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
      have h2 : r⁻¹ - 1 ≤ s / r - r := by
        have hsr : r⁻¹ ≤ s / r := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hs_ge1 hr_pos.le
        linarith only [hr1, hsr]
      have h3 : s / r - r ≤ |r - s / r| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith only [h1, h2, h3, hs_ge1]
    · push Not at hr1
      rw [abs_of_nonneg (Real.log_nonneg hr1.le)]
      by_cases hrs : r ≤ s
      · have h1 : Real.log r ≤ Real.log s := Real.log_le_log hr_pos hrs
        have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith only [h1, h2, abs_nonneg (r - s / r)]
      · push Not at hrs
        have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
        have h2 : 0 ≤ s * (1 - r⁻¹) := by
          have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
          nlinarith
        have h3 : r - 1 + s * (1 - r⁻¹) = (r - s / r) + (s - 1) := by
          field_simp [hr_pos.ne']; ring
        have h4 : r - s / r ≤ |r - s / r| := le_abs_self _
        linarith only [h1, h2, h3, h4]
  rcases le_total φ_x φ_y with hxy | hyx
  · rw [min_eq_left hxy]; exact hcore hφx hxy ha hb
  · rw [min_eq_right hyx]
    have h := hcore hφy hyx hb ha
    rw [show Real.log (a / b) = -Real.log (b / a) by rw [← Real.log_inv, inv_div],
      abs_neg, abs_sub_comm (φ_y * Real.sqrt (a / b)), abs_sub_comm φ_y] at h
    exact h

/-- Algebraic split of the pairwise Moser logarithmic drift `(a_x g_x - a_y g_y) / (z_x - z_y)`. -/
theorem moser_log_drift_pair_eq {a_x a_y g_x g_y z_x z_y : ℝ} (hz : z_x ≠ z_y) :
    (a_x * g_x - a_y * g_y) / (z_x - z_y) =
      ((a_x + a_y) / 2) * ((g_x - g_y) / (z_x - z_y)) +
      ((a_x - a_y) / (z_x - z_y)) * ((g_x + g_y) / 2) := by
  have hne : z_x - z_y ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hne]; ring

/-- Summed Moser logarithmic Dirichlet form identity for `dysonGenerator rates`. -/
theorem moser_log_dirichlet_eq {N : ℕ} {rates : Fin N → Fin N → ℝ}
    (hB_symm : ∀ x y, rates x y = rates y x)
    (φ v : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) (hv : ∀ x, 0 ≤ v x) :
    ∑ x : Fin N, φ x ^ 2 * (-(v x + ε)⁻¹) * (dysonGenerator rates *ᵥ v) x =
      -(1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N,
          rates x y * (φ x * Real.sqrt ((v y + ε) / (v x + ε)) -
            φ y * Real.sqrt ((v x + ε) / (v y + ε))) ^ 2 +
        (1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N, rates x y * (φ x - φ y) ^ 2 := by
  have hneg := neg_sum_mul_dysonGenerator_mulVec hB_symm (fun x ↦ φ x ^ 2 / (v x + ε)) v
  have hrewrite : ∑ x : Fin N, φ x ^ 2 * (-(v x + ε)⁻¹) * (dysonGenerator rates *ᵥ v) x =
      -(∑ x : Fin N, (φ x ^ 2 / (v x + ε)) * (dysonGenerator rates *ᵥ v) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hrewrite, hneg]
  have hpair : ∀ x y : Fin N,
      rates x y * (φ x ^ 2 / (v x + ε) - φ y ^ 2 / (v y + ε)) * (v x - v y) =
      -(rates x y * (φ x * Real.sqrt ((v y + ε) / (v x + ε)) -
          φ y * Real.sqrt ((v x + ε) / (v y + ε))) ^ 2) +
        rates x y * (φ x - φ y) ^ 2 := fun x y ↦ by
    have h := moser_log_pair_eq (φ_x := φ x) (φ_y := φ y)
      (a := v x + ε) (b := v y + ε) (by linarith [hv x]) (by linarith [hv y])
    have hsub : v x + ε - (v y + ε) = v x - v y := by ring
    rw [hsub] at h
    rw [mul_assoc, h]; ring
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring

/-- Unified `C^{1,1}` semigroup step expansion for `dysonStepMat h B *ᵥ v`: applies uniformly to
`u`, `u^2`, `(max (u - λ) 0)^2`, and `-log (u + ε) + log (1 + ε)`. -/
theorem abs_apply_dysonStepMat_sub_le {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB_nn : ∀ u v, 0 ≤ B u v) {h M F lo hi D₁ D₂ : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hF : 0 ≤ F) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hB_sum : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, B u v ≤ M)
    {Φ Φ' : ℝ → ℝ}
    (hΦ_deriv : ∀ u ∈ Set.Icc lo hi, HasDerivWithinAt Φ (Φ' u) (Set.Icc lo hi) u)
    (hΦ'_bd : ∀ u ∈ Set.Icc lo hi, |Φ' u| ≤ D₁)
    (hΦ'_lip : ∀ u₁ ∈ Set.Icc lo hi, ∀ u₂ ∈ Set.Icc lo hi, |Φ' u₁ - Φ' u₂| ≤ D₂ * |u₁ - u₂|)
    {v : Fin N → ℝ} (hv_range : ∀ x, v x ∈ Set.Icc lo hi) (hv_bd : ∀ x, |v x| ≤ F) (x : Fin N) :
    |Φ ((dysonStepMat h B *ᵥ v) x) - Φ (v x) - h * Φ' (v x) * (dysonGenerator B *ᵥ v) x| ≤
      4 * (D₁ * F + D₂ * F ^ 2) * (h * M) ^ 2 := by
  have hstep_range : ∀ t : ℝ, 0 ≤ t → ∀ u : Fin N, (dysonStepMat t B *ᵥ v) u ∈ Set.Icc lo hi :=
    fun t ht u ↦ by
      have hrow : ∑ y : Fin N, dysonStepMat t B u y = 1 := dysonStepMat_row_sum t B u
      have hnn : ∀ y, 0 ≤ dysonStepMat t B u y := fun y ↦ dysonStepMat_nonneg ht hB_nn u y
      refine ⟨?_, ?_⟩
      · calc lo = ∑ y : Fin N, dysonStepMat t B u y * lo := by rw [← Finset.sum_mul, hrow, one_mul]
          _ ≤ ∑ y : Fin N, dysonStepMat t B u y * v y :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hv_range y).1 (hnn y)
      · calc ∑ y : Fin N, dysonStepMat t B u y * v y
            ≤ ∑ y : Fin N, dysonStepMat t B u y * hi :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hv_range y).2 (hnn y)
          _ = hi := by rw [← Finset.sum_mul, hrow, one_mul]
  have hstep_abs : ∀ t : ℝ, 0 ≤ t → ∀ u : Fin N, |(dysonStepMat t B *ᵥ v) u| ≤ F :=
    fun t ht u ↦ by
      have hrow : ∑ y : Fin N, dysonStepMat t B u y = 1 := dysonStepMat_row_sum t B u
      have hnn : ∀ y, 0 ≤ dysonStepMat t B u y := fun y ↦ dysonStepMat_nonneg ht hB_nn u y
      calc |∑ y : Fin N, dysonStepMat t B u y * v y|
          ≤ ∑ y : Fin N, |dysonStepMat t B u y * v y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Fin N, dysonStepMat t B u y * F := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hnn y)]
            exact mul_le_mul_of_nonneg_left (hv_bd y) (hnn y)
        _ = F := by rw [← Finset.sum_mul, hrow, one_mul]
  set vx := v x
  set vx' := (dysonStepMat h B *ᵥ v) x
  have hvx_mem : vx ∈ Set.Icc lo hi := hv_range x
  have hvx'_mem : vx' ∈ Set.Icc lo hi := hstep_range h hh x
  have hdiff1 : |vx' - vx| ≤ 2 * (h * M) * F := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ (dysonStepMat t B *ᵥ v) x)
      (f' := fun t ↦ (dysonGenerator B *ᵥ (dysonStepMat t B *ᵥ v)) x)
      (fun t _ ↦ (hasDerivAt_dysonStepMat_mulVec B v t x).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dysonGenerator_mulVec_le hB_nn hF hB_sum (hstep_abs t ht.1) x)
      (convex_Icc 0 h) (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh)
    simp only [dysonStepMat_zero, Matrix.one_mulVec, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg hh] at hmvt
    linarith only [hmvt]
  have hdiff2 : |vx' - vx - h * (dysonGenerator B *ᵥ v) x| ≤ 4 * (h * M) ^ 2 * F :=
    dysonStepMat_sub_one_sub_smul_le hB_nn hh hM hF hB_sum hv_bd x
  have hΦ_rem : |Φ vx' - Φ vx - Φ' vx * (vx' - vx)| ≤ D₂ * (vx' - vx) ^ 2 := by
    let ψ : ℝ → ℝ := fun r ↦ Φ r - Φ vx - Φ' vx * (r - vx)
    have hψ_deriv : ∀ r ∈ Set.Icc lo hi, HasDerivWithinAt ψ (Φ' r - Φ' vx) (Set.Icc lo hi) r :=
      fun r hr ↦ by
        have h1 := (hΦ_deriv r hr).sub_const (Φ vx)
        have h2 : HasDerivWithinAt (fun z ↦ Φ' vx * (z - vx)) (Φ' vx) (Set.Icc lo hi) r := by
          simpa using (((hasDerivAt_id r).sub_const vx).const_mul (Φ' vx)).hasDerivWithinAt
        exact h1.sub h2
    let a := min vx vx'
    let b := max vx vx'
    have hsub_Icc : Set.Icc a b ⊆ Set.Icc lo hi := fun r hr ↦
      ⟨le_trans (le_min hvx_mem.1 hvx'_mem.1) hr.1, le_trans hr.2 (max_le hvx_mem.2 hvx'_mem.2)⟩
    have hdist_le : ∀ r ∈ Set.Icc a b, |r - vx| ≤ |vx' - vx| := fun r hr ↦ by
      rcases le_total vx vx' with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have ha' : a = vx := min_eq_left hle
        have hb' : b = vx' := max_eq_right hle
        rw [ha', hb'] at hr; rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith only [hr.2]
      · rw [abs_sub_comm vx' vx, abs_of_nonneg (sub_nonneg.mpr hge)]
        have ha' : a = vx' := min_eq_right hge
        have hb' : b = vx := max_eq_left hge
        rw [ha', hb'] at hr; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]
        linarith only [hr.1]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hψ_deriv r (hsub_Icc hr)).mono hsub_Icc)
      (fun r hr ↦ by
        rw [Real.norm_eq_abs]
        exact (hΦ'_lip r (hsub_Icc hr) vx hvx_mem).trans
          (mul_le_mul_of_nonneg_left (hdist_le r hr) hD₂))
      (convex_Icc a b) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hψ0 : ψ vx = 0 := by simp [ψ]
    rw [hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |ψ vx'| ≤ D₂ * |vx' - vx| * |vx' - vx| := hmvt
      _ = D₂ * (vx' - vx) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hsplit : Φ vx' - Φ vx - h * Φ' vx * (dysonGenerator B *ᵥ v) x =
      (Φ vx' - Φ vx - Φ' vx * (vx' - vx)) +
      Φ' vx * (vx' - vx - h * (dysonGenerator B *ᵥ v) x) := by ring
  rw [hsplit]
  have hterm1 : |Φ vx' - Φ vx - Φ' vx * (vx' - vx)| ≤ 4 * D₂ * F ^ 2 * (h * M) ^ 2 := by
    have hsq : (vx' - vx) ^ 2 ≤ (2 * (h * M) * F) ^ 2 := by
      rw [← sq_abs (vx' - vx)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff1 2
    calc |Φ vx' - Φ vx - Φ' vx * (vx' - vx)| ≤ D₂ * (vx' - vx) ^ 2 := hΦ_rem
      _ ≤ D₂ * (2 * (h * M) * F) ^ 2 := mul_le_mul_of_nonneg_left hsq hD₂
      _ = 4 * D₂ * F ^ 2 * (h * M) ^ 2 := by ring
  have hterm2 : |Φ' vx * (vx' - vx - h * (dysonGenerator B *ᵥ v) x)| ≤
      4 * D₁ * F * (h * M) ^ 2 := by
    rw [abs_mul]
    calc |Φ' vx| * |vx' - vx - h * (dysonGenerator B *ᵥ v) x|
        ≤ D₁ * (4 * (h * M) ^ 2 * F) :=
          mul_le_mul (hΦ'_bd vx hvx_mem) hdiff2 (abs_nonneg _) hD₁
      _ = 4 * D₁ * F * (h * M) ^ 2 := by ring
  exact (abs_add_le _ _).trans (by linarith only [hterm1, hterm2])

/-- Derivative and Lipschitz regularity of the truncated square `u ↦ (max (u - lam) 0)^2` used in
De Giorgi iterations. -/
theorem hasDerivAt_max_sub_sq (lam : ℝ) :
    (∀ x : ℝ, HasDerivAt (fun r ↦ (max (r - lam) 0) ^ 2) (2 * max (x - lam) 0) x) ∧
    (∀ a b : ℝ, |2 * max (a - lam) 0 - 2 * max (b - lam) 0| ≤ 2 * |a - b|) := by
  refine ⟨fun x ↦ ?_, fun a b ↦ ?_⟩
  · rcases lt_trichotomy x lam with hlt | rfl | hgt
    · rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hlt] with r hr
      rw [max_eq_right (sub_nonpos.mpr hr.le), zero_pow (by norm_num : 2 ≠ 0)]
    · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
          ‖h⁻¹ • ((max (x + h - x) 0) ^ 2 - (max (x - x) 0) ^ 2)‖ ≤ |h| := by
        refine Filter.Eventually.of_forall fun h ↦ ?_
        rw [add_sub_cancel_left, sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
          smul_eq_mul, Real.norm_eq_abs]
        by_cases hh : 0 ≤ h
        · rw [max_eq_left hh, show h⁻¹ * h ^ 2 = h by
            by_cases h0 : h = 0; · simp [h0]
            · field_simp [h0]]
        · rw [max_eq_right (not_le.mp hh).le, zero_pow (by norm_num : 2 ≠ 0), mul_zero, abs_zero]
          exact abs_nonneg h
      refine squeeze_zero_norm' hbd ?_
      have htend : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 |0|) := continuous_abs.continuousAt
      simpa using htend.mono_left nhdsWithin_le_nhds
    · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
      have hd : HasDerivAt (fun r ↦ (r - lam) ^ 2) (2 * (x - lam)) x := by
        simpa using ((hasDerivAt_id x).sub_const lam).fun_pow 2
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt] with r hr
      rw [max_eq_left (sub_nonneg.mpr hr.le)]
  · rw [← mul_sub, abs_mul, abs_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h1 := abs_max_sub_max_le_abs (a - lam) (b - lam) (0 : ℝ)
    simpa only [show a - lam - (b - lam) = a - b by ring] using h1

end MoserAndSemigroupStep

end ProbabilityTheory

end
