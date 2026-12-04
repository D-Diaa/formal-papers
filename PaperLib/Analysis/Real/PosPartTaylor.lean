/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Positive-Part Power Nonlinearities and Critical Lebesgue Remainder Bounds

This module develops pointwise and $L^p / L^q$ first-order Taylor remainder calculus for the
positive-part power nonlinearity `x ↦ (max x 0) ^ m` (`m > 1`), as used in Brezis–Lieb,
Bianchi–Egnell, and Figalli–Glaudo quantitative stability analyses of critical semilinear and
subelliptic equations.

For `a ≥ 0` and `b ∈ ℝ`, we define `Real.posPartRpow m x = (max x 0) ^ m` and its first-order
Taylor remainder
`Real.posPartRpowRemainder m a b = (max (a + b) 0) ^ m - a ^ m - m * a ^ (m - 1) * b`.
Using scaling and the Mean Value Theorem, we prove explicit-constant pointwise bounds in both the
subquadratic (`1 < m ≤ 2`) and superquadratic (`2 < m`) regimes, establish uniqueness of the linear
coefficient `c = m` together with exact attainment at `m = 2` and failure of pure `O(|b| ^ 3)` at
`m = 3`, and lift both bounds to `MeasureTheory.eLpNorm` and `MeasureTheory.MemLp` on arbitrary
measure spaces for `p = (Q + 2 * γ) / (Q - 2 * γ)` and `q' = (p + 1) / p`.

## Main declarations

* `Real.posPartRpow`, `Real.posPartRpow_def`, `Real.posPartRpow_of_nonneg`,
  `Real.posPartRpow_of_neg`, `Real.posPartRpow_nonneg`, `Real.posPartRpow_mul_of_nonneg`,
  `Real.continuous_posPartRpow`, `Real.hasDerivAt_posPartRpow`.
* `Real.posPartRpowRemainder`, `Real.posPartRpowRemainder_def`, `Real.posPartRpowRemainder_mul`.
* `Real.posPartSubquadConst`, `Real.posPartSubquadConst_pos`,
  `Real.abs_posPartRpowRemainder_le_of_le_two`, `Real.exists_posPartRpowRemainder_le_of_le_two`.
* `Real.posPartSuperquadConst`, `Real.posPartSuperquadConst_pos`,
  `Real.abs_posPartRpowRemainder_le_of_two_lt`, `Real.exists_posPartRpowRemainder_le_of_two_lt`.
* `Real.not_exists_posPartRpow_sub_linear_bound_of_ne`, `Real.posPartRpowRemainder_two_one`,
  `Real.not_exists_posPartRpowRemainder_cube_bound`.
* `Real.criticalSobolevExp_gt_one`, `Real.criticalSobolevExp_le_two_iff`,
  `Real.two_lt_criticalSobolevExp_iff`, `Real.criticalSobolevExp_add_one`,
  `Real.criticalSobolevDual_eq`, `Real.criticalSobolevDual_mul`.
* `MeasureTheory.aestronglyMeasurable_posPartRpowRemainder`,
  `MeasureTheory.eLpNorm_posPartRpowRemainder_le_of_le_two`,
  `MeasureTheory.memLp_posPartRpowRemainder_of_le_two`,
  `MeasureTheory.eLpNorm_posPartRpowRemainder_le_of_two_lt`,
  `MeasureTheory.memLp_posPartRpowRemainder_of_two_lt`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Real

/-! ### Positive-Part Power Function and First-Order Taylor Remainder -/

section PosPartRpow

/-- The positive-part real power function `x ↦ (max x 0) ^ m` on `ℝ`. -/
noncomputable def posPartRpow (m x : ℝ) : ℝ := (max x 0) ^ m

/-- Definitional unfolding of `Real.posPartRpow`. -/
theorem posPartRpow_def (m x : ℝ) : posPartRpow m x = (max x 0) ^ m := rfl

@[simp, grind =]
theorem posPartRpow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℝ) : posPartRpow m x = x ^ m := by
  rw [posPartRpow_def, max_eq_left hx]

@[simp, grind =]
theorem posPartRpow_of_neg {x : ℝ} (hx : x < 0) {m : ℝ} (hm : 0 < m) : posPartRpow m x = 0 := by
  rw [posPartRpow_def, max_eq_right hx.le, Real.zero_rpow hm.ne']

@[grind =]
theorem posPartRpow_zero {m : ℝ} (hm : 0 < m) : posPartRpow m 0 = 0 := by
  rw [posPartRpow_of_nonneg le_rfl, Real.zero_rpow hm.ne']

/-- `posPartRpow m x` is always nonnegative. -/
theorem posPartRpow_nonneg (m x : ℝ) : 0 ≤ posPartRpow m x :=
  Real.rpow_nonneg (le_max_right x 0) m

/-- Upper bound `|posPartRpow m x| ≤ |x| ^ m` for `0 < m`. -/
theorem abs_posPartRpow_le {m : ℝ} (hm : 0 < m) (x : ℝ) : |posPartRpow m x| ≤ |x| ^ m := by
  rw [abs_of_nonneg (posPartRpow_nonneg m x)]
  by_cases hx : 0 ≤ x
  · rw [posPartRpow_of_nonneg hx, abs_of_nonneg hx]
  · push Not at hx
    rw [posPartRpow_of_neg hx hm]
    exact Real.rpow_nonneg (abs_nonneg x) m

/-- Positive homogeneity of `posPartRpow m`: for `0 ≤ t` and `0 < m`,
`posPartRpow m (t * x) = t ^ m * posPartRpow m x`. -/
theorem posPartRpow_mul_of_nonneg {m t : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (x : ℝ) :
    posPartRpow m (t * x) = t ^ m * posPartRpow m x := by
  by_cases hx : 0 ≤ x
  · rw [posPartRpow_of_nonneg (mul_nonneg ht hx), posPartRpow_of_nonneg hx, Real.mul_rpow ht hx]
  · push Not at hx
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [zero_mul, posPartRpow_zero hm, Real.zero_rpow hm.ne', zero_mul]
    · rw [posPartRpow_of_neg (mul_neg_of_pos_of_neg ht_pos hx) hm,
        posPartRpow_of_neg hx hm, mul_zero]

/-- Continuity of `x ↦ posPartRpow m x` for `0 ≤ m`. -/
theorem continuous_posPartRpow {m : ℝ} (hm : 0 ≤ m) : Continuous (posPartRpow m) := by
  have h : posPartRpow m = fun x ↦ (max x 0) ^ m := funext fun x ↦ posPartRpow_def m x
  rw [h]
  exact (Real.continuous_rpow_const hm).comp (continuous_id.max continuous_const)

/-- Global differentiability of `x ↦ posPartRpow m x` for `1 < m`, with derivative
`m * posPartRpow (m - 1) x` at every `x : ℝ`. -/
theorem hasDerivAt_posPartRpow {m : ℝ} (hm : 1 < m) (x : ℝ) :
    HasDerivAt (posPartRpow m) (m * posPartRpow (m - 1) x) x := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [posPartRpow_of_neg hx hm1, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact posPartRpow_of_neg hy hm0
  · rw [posPartRpow_zero hm1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) :=
      ((by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0))).rpow_const_nhds_zero hm1
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [posPartRpow_zero hm0, zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_nonneg (posPartRpow_nonneg m t)]
    by_cases htp : 0 ≤ t
    · rw [posPartRpow_of_nonneg htp, abs_of_nonneg htp, inv_mul_eq_div,
        ← Real.rpow_sub_one (lt_of_le_of_ne htp (Ne.symm ht)).ne']
    · push Not at htp
      rw [posPartRpow_of_neg htp hm0, mul_zero]; exact Real.rpow_nonneg (abs_nonneg t) (m - 1)
  · rw [posPartRpow_of_nonneg hx.le]
    have hev : posPartRpow m =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ m := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact posPartRpow_of_nonneg hy.le m
    exact (by simpa using Real.hasDerivAt_rpow_const (p := m) (x := x) (Or.inl hx.ne') :
      HasDerivAt (fun y : ℝ ↦ y ^ m) (m * x ^ (m - 1)) x).congr_of_eventuallyEq hev

/-- First-order Taylor remainder of `x ↦ (max x 0) ^ m` around `a` with increment `b`:
`posPartRpowRemainder m a b = (max (a + b) 0) ^ m - a ^ m - m * a ^ (m - 1) * b`. -/
noncomputable def posPartRpowRemainder (m a b : ℝ) : ℝ :=
  posPartRpow m (a + b) - a ^ m - m * a ^ (m - 1) * b

/-- Definitional unfolding of `Real.posPartRpowRemainder`. -/
theorem posPartRpowRemainder_def (m a b : ℝ) :
    posPartRpowRemainder m a b = posPartRpow m (a + b) - a ^ m - m * a ^ (m - 1) * b := rfl

@[simp, grind =]
theorem posPartRpowRemainder_zero_right (m : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    posPartRpowRemainder m a 0 = 0 := by
  rw [posPartRpowRemainder_def, add_zero, posPartRpow_of_nonneg ha, sub_self, mul_zero, sub_zero]

@[simp, grind =]
theorem posPartRpowRemainder_zero_left {m : ℝ} (hm : 1 < m) (b : ℝ) :
    posPartRpowRemainder m 0 b = posPartRpow m b := by
  rw [posPartRpowRemainder_def, zero_add, Real.zero_rpow (zero_lt_one.trans hm).ne',
    Real.zero_rpow (sub_pos.mpr hm).ne']
  ring

/-- Scaling identity for `posPartRpowRemainder`: for `0 < a` and `1 < m`,
`posPartRpowRemainder m a b = a ^ m * posPartRpowRemainder m 1 (b / a)`. -/
theorem posPartRpowRemainder_mul {m a : ℝ} (hm : 1 < m) (ha : 0 < a) (b : ℝ) :
    posPartRpowRemainder m a b = a ^ m * posPartRpowRemainder m 1 (b / a) := by
  rw [posPartRpowRemainder_def, posPartRpowRemainder_def, Real.one_rpow, Real.one_rpow]
  have hab : a + b = a * (1 + b / a) := by field_simp [ha.ne']
  have hpow : a ^ (m - 1) * a = a ^ m := by rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have hlin : a ^ m * (m * 1 * (b / a)) = m * a ^ (m - 1) * b := by
    rw [← hpow]; field_simp [ha.ne']
  rw [hab, posPartRpow_mul_of_nonneg ha.le (zero_lt_one.trans hm)]; linarith

end PosPartRpow

/-! ### Explicit Pointwise Remainder Bounds -/

section PointwiseBounds

/-- Explicit closed-form constant for the subquadratic (`1 < m ≤ 2`) positive-part power Taylor
remainder inequality `|posPartRpowRemainder m a b| ≤ posPartSubquadConst m * |b| ^ m`. -/
noncomputable def posPartSubquadConst (m : ℝ) : ℝ :=
  (3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1) + m * (m - 1) * (1 / 2 : ℝ) ^ (m - 2)

/-- Definitional unfolding of `Real.posPartSubquadConst`. -/
theorem posPartSubquadConst_def (m : ℝ) :
    posPartSubquadConst m =
      (3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1) + m * (m - 1) * (1 / 2 : ℝ) ^ (m - 2) := rfl

/-- `posPartSubquadConst m` is strictly positive for `1 < m`. -/
theorem posPartSubquadConst_pos {m : ℝ} (hm : 1 < m) : 0 < posPartSubquadConst m := by
  rw [posPartSubquadConst_def]
  have : 0 ≤ m - 1 := by linarith
  positivity

/-- Explicit closed-form constant for the superquadratic (`2 < m`) positive-part power Taylor
remainder inequality
`|posPartRpowRemainder m a b| ≤ posPartSuperquadConst m * (a ^ (m - 2) * b ^ 2 + |b| ^ m)`. -/
noncomputable def posPartSuperquadConst (m : ℝ) : ℝ :=
  (3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1) + m * (m - 1) * (3 / 2 : ℝ) ^ (m - 2)

/-- Definitional unfolding of `Real.posPartSuperquadConst`. -/
theorem posPartSuperquadConst_def (m : ℝ) :
    posPartSuperquadConst m =
      (3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1) + m * (m - 1) * (3 / 2 : ℝ) ^ (m - 2) := rfl

/-- `posPartSuperquadConst m` is strictly positive for `1 < m`. -/
theorem posPartSuperquadConst_pos {m : ℝ} (hm : 1 < m) : 0 < posPartSuperquadConst m := by
  rw [posPartSuperquadConst_def]
  have : 0 ≤ m - 1 := by linarith
  positivity

/-- Large-increment bound (`|t| ≥ 1/2`):
`|posPartRpowRemainder m 1 t| ≤ (3 ^ m + 2 ^ m * (m + 1)) * |t| ^ m` for all `1 < m`. -/
private lemma abs_posPartRpowRemainder_one_of_half_le {m t : ℝ} (hm : 1 < m)
    (ht : 1 / 2 ≤ |t|) :
    |posPartRpowRemainder m 1 t| ≤ ((3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1)) * |t| ^ m := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have h2t : 1 ≤ 2 * |t| := by linarith
  have h2t_pow : 1 ≤ (2 : ℝ) ^ m * |t| ^ m := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg t)]
    exact Real.one_le_rpow h2t hm0.le
  have hlin : |t| ≤ (2 : ℝ) ^ m * |t| ^ m := by
    have h1 : |t| ≤ (2 : ℝ) ^ (m - 1) * |t| ^ m := by
      have hpow : 1 ≤ (2 * |t|) ^ (m - 1) := Real.one_le_rpow h2t (sub_nonneg.mpr hm.le)
      calc |t| = |t| * 1 := (mul_one _).symm
        _ ≤ |t| * (2 * |t|) ^ (m - 1) := mul_le_mul_of_nonneg_left hpow (abs_nonneg t)
        _ = (2 : ℝ) ^ (m - 1) * (|t| ^ (m - 1) * |t|) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg t)]; ring
        _ = (2 : ℝ) ^ (m - 1) * |t| ^ m := by
            rw [← Real.rpow_add_one (by linarith : (0 : ℝ) < |t|).ne', sub_add_cancel]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_nonneg (abs_nonneg t) m))
  have hrem_tri : |posPartRpowRemainder m 1 t| ≤ posPartRpow m (1 + t) + 1 + m * |t| := by
    rw [posPartRpowRemainder_def, Real.one_rpow, Real.one_rpow, mul_one]
    calc |posPartRpow m (1 + t) - 1 - m * t|
        ≤ |posPartRpow m (1 + t) - 1| + |m * t| := abs_sub _ _
      _ ≤ (|posPartRpow m (1 + t)| + |1|) + |m * t| := by gcongr; exact abs_sub _ _
      _ = posPartRpow m (1 + t) + 1 + m * |t| := by
          rw [abs_of_nonneg (posPartRpow_nonneg m _), abs_one, abs_mul, abs_of_pos hm0]
  have hpos_le : posPartRpow m (1 + t) ≤ (3 : ℝ) ^ m * |t| ^ m := by
    by_cases h1t : 1 + t ≤ 0
    · rcases h1t.eq_or_lt with h0 | hneg
      · rw [h0, posPartRpow_zero hm0]; positivity
      · rw [posPartRpow_of_neg hneg hm0]; positivity
    · push Not at h1t
      rw [posPartRpow_of_nonneg h1t.le, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg t)]
      exact Real.rpow_le_rpow h1t.le (by linarith [le_abs_self t]) hm0.le
  calc |posPartRpowRemainder m 1 t|
      ≤ posPartRpow m (1 + t) + 1 + m * |t| := hrem_tri
    _ ≤ (3 : ℝ) ^ m * |t| ^ m + (2 : ℝ) ^ m * |t| ^ m + m * ((2 : ℝ) ^ m * |t| ^ m) := by gcongr
    _ = ((3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1)) * |t| ^ m := by ring

/-- Small-increment bound via two applications of the Mean Value Theorem:
if `1 < m`, `|t| < 1 / 2`, and `M` bounds `ξ ^ (m - 2) ≤ M` for all `ξ ∈ [1 / 2, 3 / 2]`,
then `|posPartRpowRemainder m 1 t| ≤ m * (m - 1) * M * t ^ 2`. -/
private lemma abs_posPartRpowRemainder_one_of_lt_half {m t M : ℝ} (hm : 1 < m)
    (ht : |t| < 1 / 2) (hM : ∀ ξ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ξ ^ (m - 2) ≤ M) :
    |posPartRpowRemainder m 1 t| ≤ m * (m - 1) * M * t ^ 2 := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hM0 : 0 ≤ M := (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1) (m - 2)).trans
    (hM 1 ⟨by norm_num, by norm_num⟩)
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ m - 1 - m * s
  have hg_eq : posPartRpowRemainder m 1 t = g t := by
    rw [posPartRpowRemainder_def, posPartRpow_of_nonneg (by linarith [(abs_lt.mp ht).1]),
      Real.one_rpow, Real.one_rpow, mul_one]
  have hg_deriv : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (m * ((1 + s) ^ (m - 1) - 1)) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ m) (m * (1 + s) ^ (m - 1)) s := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_rpow_const (p := m) (x := 1 + s) (Or.inl h1s.ne')).comp s
          ((hasDerivAt_id s).const_add 1)
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 + m * u) m s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul m).const_add 1
    have hfun : g = fun u : ℝ ↦ (1 + u) ^ m - (1 + m * u) := by ext u; simp only [g]; ring
    rw [hfun]; convert h1.sub h2 using 1; ring
  have hgrad_bound : ∀ s ∈ Set.Icc (-|t|) |t|,
      ‖m * ((1 + s) ^ (m - 1) - 1)‖ ≤ m * (m - 1) * M * |t| := by
    intro s hs
    have hs_abs : |s| ≤ |t| := abs_le.mpr hs
    have hpow_diff : |(1 + s) ^ (m - 1) - 1| ≤ (m - 1) * M * |s| := by
      have hderiv_u : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
          HasDerivWithinAt (fun x : ℝ ↦ x ^ (m - 1)) ((m - 1) * u ^ (m - 2))
            (Set.Icc (1 / 2 : ℝ) (3 / 2)) u := by
        intro u hu
        have hu_pos : 0 < u := by linarith [hu.1]
        have hd := Real.hasDerivAt_rpow_const (p := m - 1) (x := u) (Or.inl hu_pos.ne')
        rw [show m - 1 - 1 = m - 2 by ring] at hd; exact hd.hasDerivWithinAt
      have hbound_u : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
          ‖(m - 1) * u ^ (m - 2)‖ ≤ (m - 1) * M := by
        intro u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm1,
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
        exact mul_le_mul_of_nonneg_left (hM u hu) hm1.le
      have h1_mem : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩
      have h1s_mem : 1 + s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
        ⟨by linarith [hs.1, ht], by linarith [hs.2, ht]⟩
      simpa [Real.norm_eq_abs, Real.one_rpow] using
        (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          hderiv_u hbound_u h1_mem h1s_mem
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm0]
    have hcoeff_nn : 0 ≤ (m - 1) * M := mul_nonneg hm1.le hM0
    calc m * |(1 + s) ^ (m - 1) - 1|
        ≤ m * ((m - 1) * M * |s|) := mul_le_mul_of_nonneg_left hpow_diff hm0.le
      _ ≤ m * ((m - 1) * M * |t|) := by gcongr
      _ = m * (m - 1) * M * |t| := by ring
  have hmv := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_deriv s ⟨by linarith [hs.1, ht], by linarith [hs.2, ht]⟩).hasDerivWithinAt)
    hgrad_bound ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    ← hg_eq] at hmv
  calc |posPartRpowRemainder m 1 t| ≤ m * (m - 1) * M * |t| * |t| := hmv
    _ = m * (m - 1) * M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Subquadratic pointwise Taylor remainder bound (`1 < m ≤ 2`)**: for all `a ≥ 0` and `b ∈ ℝ`,
`|posPartRpowRemainder m a b| ≤ posPartSubquadConst m * |b| ^ m`. -/
theorem abs_posPartRpowRemainder_le_of_le_two {m : ℝ} (hm1 : 1 < m) (hm2 : m ≤ 2)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |posPartRpowRemainder m a b| ≤ posPartSubquadConst m * |b| ^ m := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hC1 : (1 : ℝ) ≤ posPartSubquadConst m := by
    rw [posPartSubquadConst_def]
    have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := Real.one_le_rpow (by norm_num) hm0.le
    have : 0 ≤ (2 : ℝ) ^ m * (m + 1) + m * (m - 1) * (1 / 2 : ℝ) ^ (m - 2) := by positivity
    linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [posPartRpowRemainder_zero_left hm1]
    exact (abs_posPartRpow_le hm0 b).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg b) m) hC1)
  · rw [posPartRpowRemainder_mul hm1 ha_pos b, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ha_pos.le m)]
    have hunit : |posPartRpowRemainder m 1 (b / a)| ≤ posPartSubquadConst m * |b / a| ^ m := by
      set t := b / a
      have hterm2 : 0 ≤ m * (m - 1) * (1 / 2 : ℝ) ^ (m - 2) := by positivity
      by_cases ht : 1 / 2 ≤ |t|
      · refine (abs_posPartRpowRemainder_one_of_half_le hm1 ht).trans ?_
        rw [posPartSubquadConst_def]; nlinarith [Real.rpow_nonneg (abs_nonneg t) m]
      · push Not at ht
        have hsq := abs_posPartRpowRemainder_one_of_lt_half hm1 ht (fun ξ hξ ↦
          Real.rpow_le_rpow_of_nonpos (by norm_num) hξ.1 (sub_nonpos.mpr hm2))
        have hsq_le : t ^ 2 ≤ |t| ^ m := by
          rw [← sq_abs, ← Real.rpow_natCast |t| 2]
          exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) (by linarith) hm0.le
            (by norm_num; exact hm2)
        have hterm1 : 0 ≤ (3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1) := by positivity
        calc |posPartRpowRemainder m 1 t|
            ≤ m * (m - 1) * (1 / 2 : ℝ) ^ (m - 2) * t ^ 2 := hsq
          _ ≤ m * (m - 1) * (1 / 2 : ℝ) ^ (m - 2) * |t| ^ m :=
              mul_le_mul_of_nonneg_left hsq_le hterm2
          _ ≤ posPartSubquadConst m * |t| ^ m := by
              rw [posPartSubquadConst_def]; nlinarith [Real.rpow_nonneg (abs_nonneg t) m]
    calc a ^ m * |posPartRpowRemainder m 1 (b / a)|
        ≤ a ^ m * (posPartSubquadConst m * |b / a| ^ m) :=
          mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg ha_pos.le m)
      _ = posPartSubquadConst m * (a ^ m * (|b| / a) ^ m) := by
          rw [abs_div, abs_of_pos ha_pos]; ring
      _ = posPartSubquadConst m * |b| ^ m := by
          rw [Real.div_rpow (abs_nonneg b) ha_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha_pos m).ne']

/-- Existential form of the subquadratic pointwise Taylor remainder bound (`1 < m ≤ 2`). -/
theorem exists_posPartRpowRemainder_le_of_le_two {m : ℝ} (hm1 : 1 < m) (hm2 : m ≤ 2) :
    ∃ C > 0, ∀ a ≥ 0, ∀ b : ℝ, |posPartRpowRemainder m a b| ≤ C * |b| ^ m :=
  ⟨posPartSubquadConst m, posPartSubquadConst_pos hm1, fun _ ha b ↦
    abs_posPartRpowRemainder_le_of_le_two hm1 hm2 ha b⟩

/-- **Superquadratic pointwise Taylor remainder bound (`2 < m`)**: for all `a ≥ 0` and `b ∈ ℝ`,
`|posPartRpowRemainder m a b| ≤ posPartSuperquadConst m * (a ^ (m - 2) * b ^ 2 + |b| ^ m)`. -/
theorem abs_posPartRpowRemainder_le_of_two_lt {m : ℝ} (hm2 : 2 < m)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |posPartRpowRemainder m a b| ≤
      posPartSuperquadConst m * (a ^ (m - 2) * b ^ 2 + |b| ^ m) := by
  have hm1 : 1 < m := by linarith
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hm1_nn : 0 ≤ m - 1 := by linarith
  have hC1 : (1 : ℝ) ≤ posPartSuperquadConst m := by
    rw [posPartSuperquadConst_def]
    have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := Real.one_le_rpow (by norm_num) hm0.le
    have : 0 ≤ (2 : ℝ) ^ m * (m + 1) + m * (m - 1) * (3 / 2 : ℝ) ^ (m - 2) := by positivity
    linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [posPartRpowRemainder_zero_left hm1, Real.zero_rpow (sub_pos.mpr hm2).ne', zero_mul,
      zero_add]
    exact (abs_posPartRpow_le hm0 b).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg b) m) hC1)
  · rw [posPartRpowRemainder_mul hm1 ha_pos b, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ha_pos.le m)]
    have hunit :
        |posPartRpowRemainder m 1 (b / a)| ≤
          posPartSuperquadConst m * ((b / a) ^ 2 + |b / a| ^ m) := by
      set t := b / a
      have h1 : 0 ≤ (3 : ℝ) ^ m + (2 : ℝ) ^ m * (m + 1) := by positivity
      have h2 : 0 ≤ m * (m - 1) * (3 / 2 : ℝ) ^ (m - 2) := by positivity
      by_cases ht : 1 / 2 ≤ |t|
      · refine (abs_posPartRpowRemainder_one_of_half_le hm1 ht).trans ?_
        rw [posPartSuperquadConst_def]; nlinarith [sq_nonneg t, Real.rpow_nonneg (abs_nonneg t) m]
      · push Not at ht
        have hsq := abs_posPartRpowRemainder_one_of_lt_half hm1 ht (fun ξ hξ ↦
          Real.rpow_le_rpow (by linarith [hξ.1]) hξ.2 (sub_nonneg.mpr hm2.le))
        rw [posPartSuperquadConst_def]; nlinarith [sq_nonneg t, Real.rpow_nonneg (abs_nonneg t) m]
    have hscale : a ^ m * ((b / a) ^ 2 + |b / a| ^ m) = a ^ (m - 2) * b ^ 2 + |b| ^ m := by
      have hpow2 : a ^ m / a ^ 2 = a ^ (m - 2) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha_pos]; norm_num
      have h1 : a ^ m * (b / a) ^ 2 = a ^ (m - 2) * b ^ 2 := by
        rw [div_pow, mul_div_left_comm, hpow2, mul_comm]
      have h2 : a ^ m * |b / a| ^ m = |b| ^ m := by
        rw [abs_div, abs_of_pos ha_pos, Real.div_rpow (abs_nonneg b) ha_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha_pos m).ne']
      rw [mul_add, h1, h2]
    calc a ^ m * |posPartRpowRemainder m 1 (b / a)|
        ≤ a ^ m * (posPartSuperquadConst m * ((b / a) ^ 2 + |b / a| ^ m)) :=
          mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg ha_pos.le m)
      _ = posPartSuperquadConst m * (a ^ (m - 2) * b ^ 2 + |b| ^ m) := by
          rw [mul_left_comm, hscale]

/-- Existential form of the superquadratic pointwise Taylor remainder bound (`2 < m`). -/
theorem exists_posPartRpowRemainder_le_of_two_lt {m : ℝ} (hm2 : 2 < m) :
    ∃ C > 0, ∀ a ≥ 0, ∀ b : ℝ,
      |posPartRpowRemainder m a b| ≤ C * (a ^ (m - 2) * b ^ 2 + |b| ^ m) :=
  ⟨posPartSuperquadConst m, posPartSuperquadConst_pos (by linarith), fun _ ha b ↦
    abs_posPartRpowRemainder_le_of_two_lt hm2 ha b⟩

end PointwiseBounds

/-! ### Sharpness, Uniqueness of Linear Coefficient, and Witnesses -/

section Sharpness

/-- **Uniqueness of the linear Taylor coefficient**: for `1 < m`, `0 < a`, and any `c ≠ m`, no
constant `C` satisfies `|posPartRpow m (a + b) - a ^ m - c * a ^ (m - 1) * b| ≤ C * |b| ^ m`
for all `b : ℝ`. -/
theorem not_exists_posPartRpow_sub_linear_bound_of_ne {m a c : ℝ} (hm : 1 < m) (ha : 0 < a)
    (hc : c ≠ m) :
    ¬ ∃ C : ℝ, ∀ b : ℝ,
      |posPartRpow m (a + b) - a ^ m - c * a ^ (m - 1) * b| ≤ C * |b| ^ m := by
  rintro ⟨C, hC⟩
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hderiv : HasDerivAt (fun b : ℝ ↦ posPartRpow m (a + b)) (m * a ^ (m - 1)) 0 := by
    have hpos : HasDerivAt (posPartRpow m) (m * posPartRpow (m - 1) (a + 0)) (a + 0) := by
      simpa only [add_zero] using hasDerivAt_posPartRpow hm a
    simpa only [Function.comp_def, add_zero, mul_one, posPartRpow_of_nonneg ha.le] using
      hpos.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add a)
  have hslope : Tendsto
      (fun b : ℝ ↦ (posPartRpow m (a + b) - a ^ m) / b) (𝓝[≠] 0) (𝓝 (m * a ^ (m - 1))) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b _
    rw [zero_add, add_zero, posPartRpow_of_nonneg ha.le, smul_eq_mul, inv_mul_eq_div]
  have hdiff : Tendsto
      (fun b : ℝ ↦ (posPartRpow m (a + b) - a ^ m - c * a ^ (m - 1) * b) / b)
      (𝓝[≠] 0) (𝓝 ((m - c) * a ^ (m - 1))) := by
    have h1 := hslope.sub_const (c * a ^ (m - 1))
    rw [show m * a ^ (m - 1) - c * a ^ (m - 1) = (m - c) * a ^ (m - 1) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb; have hb_ne : b ≠ 0 := hb; field_simp [hb_ne]
  have hrhs_lim : Tendsto (fun b : ℝ ↦ |C| * |b| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun b : ℝ ↦ |b|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using (h0.rpow_const_nhds_zero hm1).const_mul |C|
  have hle : ∀ᶠ b in 𝓝[≠] (0 : ℝ),
      |(posPartRpow m (a + b) - a ^ m - c * a ^ (m - 1) * b) / b| ≤ |C| * |b| ^ (m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb_pos : 0 < |b| := abs_pos.mpr hb; rw [abs_div]
    calc |posPartRpow m (a + b) - a ^ m - c * a ^ (m - 1) * b| / |b|
        ≤ (C * |b| ^ m) / |b| := div_le_div_of_nonneg_right (hC b) hb_pos.le
      _ ≤ (|C| * |b| ^ m) / |b| := by gcongr; exact le_abs_self C
      _ = |C| * |b| ^ (m - 1) := by rw [mul_div_assoc, ← Real.rpow_sub_one hb_pos.ne']
  have hle_lim : |(m - c) * a ^ (m - 1)| ≤ 0 := le_of_tendsto_of_tendsto hdiff.abs hrhs_lim hle
  have hpos : 0 < |(m - c) * a ^ (m - 1)| :=
    abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr hc.symm) (Real.rpow_pos_of_pos ha _).ne')
  linarith

/-- Exact quadratic witness at `m = 2`, `a = 1`: for every `b ≥ -1`,
`posPartRpowRemainder 2 1 b = b ^ 2`. -/
theorem posPartRpowRemainder_two_one {b : ℝ} (hb : -1 ≤ b) :
    posPartRpowRemainder 2 1 b = b ^ 2 := by
  rw [posPartRpowRemainder_def, posPartRpow_of_nonneg (by linarith), Real.one_rpow, Real.one_rpow]
  norm_num; ring

/-- Sharpness witness for the superquadratic regime (`m = 3`, `a = 1`): no constant `C` satisfies
`|posPartRpowRemainder 3 1 b| ≤ C * |b| ^ 3` for all `b : ℝ`, confirming that the quadratic term
`a ^ (m - 2) * b ^ 2` cannot be omitted when `m > 2`. -/
theorem not_exists_posPartRpowRemainder_cube_bound :
    ¬ ∃ C : ℝ, ∀ b : ℝ, |posPartRpowRemainder 3 1 b| ≤ C * |b| ^ (3 : ℝ) := by
  rintro ⟨C, hC⟩
  let b : ℝ := 1 / (|C| + 1)
  have hb_pos : 0 < b := by positivity
  have hrem : posPartRpowRemainder 3 1 b = 3 * b ^ 2 + b ^ 3 := by
    have h3 : (1 + b) ^ (3 : ℝ) = (1 + b) ^ (3 : ℕ) := Real.rpow_natCast (1 + b) 3
    rw [posPartRpowRemainder_def, posPartRpow_of_nonneg (by linarith), Real.one_rpow,
      Real.one_rpow, h3]; ring
  have hbound := hC b
  have hb3 : b ^ (3 : ℝ) = b ^ (3 : ℕ) := Real.rpow_natCast b 3
  rw [hrem, abs_of_pos (by positivity), abs_of_pos hb_pos, hb3] at hbound
  have h1 : 3 * b ^ 2 < 3 * b ^ 2 + b ^ 3 := lt_add_of_pos_right _ (pow_pos hb_pos 3)
  have h2 : C * b ^ 3 ≤ |C| * b ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hb_pos.le 3)
  have h3 : |C| * b ^ 3 < b ^ 2 := by
    have hb_lt : |C| * b < 1 := by
      dsimp only [b]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    nlinarith [sq_pos_of_pos hb_pos]
  nlinarith [sq_pos_of_pos hb_pos]

end Sharpness

/-! ### Critical Sobolev / Folland–Stein Exponent Identities -/

section CriticalSobolevExponents

/-- For `γ > 0` and `Q > 2 * γ`, the critical nonlinearity exponent
`p = (Q + 2 * γ) / (Q - 2 * γ)` satisfies `1 < p`. -/
theorem criticalSobolevExp_gt_one {Q γ : ℝ} (hγ : 0 < γ) (hQ : 2 * γ < Q) :
    1 < (Q + 2 * γ) / (Q - 2 * γ) := by rw [one_lt_div (sub_pos.mpr hQ)]; linarith

/-- For `Q > 2 * γ`, the critical exponent `p = (Q + 2 * γ) / (Q - 2 * γ)` satisfies
`p ≤ 2` if and only if `6 * γ ≤ Q`. -/
theorem criticalSobolevExp_le_two_iff {Q γ : ℝ} (hQ : 2 * γ < Q) :
    (Q + 2 * γ) / (Q - 2 * γ) ≤ 2 ↔ 6 * γ ≤ Q := by
  rw [div_le_iff₀ (sub_pos.mpr hQ)]; constructor <;> intro h <;> linarith

/-- For `Q > 2 * γ`, the critical exponent `p = (Q + 2 * γ) / (Q - 2 * γ)` satisfies
`2 < p` if and only if `Q < 6 * γ`. -/
theorem two_lt_criticalSobolevExp_iff {Q γ : ℝ} (hQ : 2 * γ < Q) :
    2 < (Q + 2 * γ) / (Q - 2 * γ) ↔ Q < 6 * γ := by
  rw [lt_div_iff₀ (sub_pos.mpr hQ)]; constructor <;> intro h <;> linarith

/-- For `Q > 2 * γ`, the Sobolev critical exponent `Q* = 2 * Q / (Q - 2 * γ)` equals `p + 1`
where `p = (Q + 2 * γ) / (Q - 2 * γ)`. -/
theorem criticalSobolevExp_add_one {Q γ : ℝ} (hQ : 2 * γ < Q) :
    (Q + 2 * γ) / (Q - 2 * γ) + 1 = 2 * Q / (Q - 2 * γ) := by
  have hne : Q - 2 * γ ≠ 0 := (sub_pos.mpr hQ).ne'; field_simp [hne]; ring

/-- For `Q > 2 * γ` and `γ > 0`, the dual exponent `q' = 2 * Q / (Q + 2 * γ)` equals `(p + 1) / p`
where `p = (Q + 2 * γ) / (Q - 2 * γ)`. -/
theorem criticalSobolevDual_eq {Q γ : ℝ} (hγ : 0 < γ) (hQ : 2 * γ < Q) :
    ((Q + 2 * γ) / (Q - 2 * γ) + 1) / ((Q + 2 * γ) / (Q - 2 * γ)) = 2 * Q / (Q + 2 * γ) := by
  have h1 : Q - 2 * γ ≠ 0 := (sub_pos.mpr hQ).ne'
  have h2 : Q + 2 * γ ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- Product identity `p * ((p + 1) / p) = p + 1` for `0 < p`. -/
theorem criticalSobolevDual_mul {p : ℝ} (hp : 0 < p) : p * ((p + 1) / p) = p + 1 :=
  mul_div_cancel₀ (p + 1) hp.ne'

end CriticalSobolevExponents

end Real

/-! ### Critical `L^{q'}` Remainder Bounds on General Measure Spaces -/

namespace MeasureTheory

section PosPartTaylorLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Measurability of `x ↦ Real.posPartRpowRemainder p (ω x) (b x)` for `1 < p` when `ω` and `b`
are `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_posPartRpowRemainder {p : ℝ} (hp : 1 < p)
    {ω b : α → ℝ} (hω : AEStronglyMeasurable ω μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x)) μ := by
  have h1 := (Real.continuous_posPartRpow (by linarith : 0 ≤ p)).comp_aestronglyMeasurable
    (hω.add hb)
  have h2 := (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hω
  have h3 := (((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable
    hω).const_mul p).mul hb
  have hsub : AEStronglyMeasurable
      (fun x ↦ Real.posPartRpow p (ω x + b x) - (ω x) ^ p - p * (ω x) ^ (p - 1) * b x) μ :=
    (h1.sub h2).sub h3
  simpa only [Real.posPartRpowRemainder_def] using hsub

/-- For `1 < p`, `eLpNorm` of `x ↦ |b x| ^ p` in `L^{(p+1)/p}` equals `(eLpNorm b (p+1) μ) ^ p`. -/
private lemma eLpNorm_abs_rpow_dual {p : ℝ} (hp : 1 < p)
    {b : α → ℝ} (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x ↦ |b x| ^ p) (ENNReal.ofReal ((p + 1) / p)) μ =
      (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p + 1 := by linarith
  have hq : 0 < (p + 1) / p := div_pos hp1 hp0
  have hbm : AEStronglyMeasurable (fun x ↦ |b x| ^ p) μ :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hb.norm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hbm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp1).ne' ENNReal.ofReal_ne_top
      hb, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp1.le]
  have hint : (∫⁻ x, ‖|b x| ^ p‖ₑ ^ ((p + 1) / p) ∂μ) = ∫⁻ x, ‖b x‖ₑ ^ (p + 1) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p), Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ hp0.ne']
  rw [hint, ← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne', hp1.ne']

/-- **Subquadratic `L^{q'}` remainder estimate (`1 < p ≤ 2`)**: for `ω ≥ 0` a.e. and
`q' = (p + 1) / p`,
`eLpNorm (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x)) q' μ ≤ C * (eLpNorm b (p + 1) μ) ^ p`
with `C = ENNReal.ofReal (Real.posPartSubquadConst p)`. -/
theorem eLpNorm_posPartRpowRemainder_le_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {ω b : α → ℝ} (hω_meas : AEStronglyMeasurable ω μ) (hb_meas : AEStronglyMeasurable b μ)
    (hω_nonneg : ∀ᵐ x ∂μ, 0 ≤ ω x) :
    eLpNorm (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x))
        (ENNReal.ofReal ((p + 1) / p)) μ ≤
      ENNReal.ofReal (Real.posPartSubquadConst p) *
        (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ p := by
  have hC0 : 0 ≤ Real.posPartSubquadConst p := (Real.posPartSubquadConst_pos hp1).le
  have hpt : ∀ᵐ x ∂μ,
      ‖Real.posPartRpowRemainder p (ω x) (b x)‖ ≤ ‖Real.posPartSubquadConst p * |b x| ^ p‖ := by
    filter_upwards [hω_nonneg] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (abs_nonneg _) p))]
    exact Real.abs_posPartRpowRemainder_le_of_le_two hp1 hp2 hx (b x)
  calc eLpNorm (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x)) (ENNReal.ofReal ((p + 1) / p)) μ
      ≤ eLpNorm (Real.posPartSubquadConst p • fun x ↦ |b x| ^ p)
          (ENNReal.ofReal ((p + 1) / p)) μ :=
        eLpNorm_mono_ae (aestronglyMeasurable_posPartRpowRemainder hp1 hω_meas hb_meas) hpt
    _ = ENNReal.ofReal (Real.posPartSubquadConst p) *
          eLpNorm (fun x ↦ |b x| ^ p) (ENNReal.ofReal ((p + 1) / p)) μ := by
        simpa [Real.eNorm_eq_ofReal hC0] using eLpNorm_const_smul (Real.posPartSubquadConst p)
          (fun x ↦ |b x| ^ p) (ENNReal.ofReal ((p + 1) / p)) μ
    _ = ENNReal.ofReal (Real.posPartSubquadConst p) *
          (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ p := by rw [eLpNorm_abs_rpow_dual hp1 hb_meas]

/-- `MemLp` closure for the subquadratic (`1 < p ≤ 2`) positive-part power Taylor remainder:
if `b ∈ L^{p+1}(μ)` and `ω ≥ 0` a.e. is measurable, then the remainder lies in `L^{(p+1)/p}(μ)`. -/
theorem memLp_posPartRpowRemainder_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {ω b : α → ℝ} (hω_meas : AEStronglyMeasurable ω μ) (hω_nonneg : ∀ᵐ x ∂μ, 0 ≤ ω x)
    (hb : MemLp b (ENNReal.ofReal (p + 1)) μ) :
    MemLp (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x))
      (ENNReal.ofReal ((p + 1) / p)) μ :=
  (eLpNorm_posPartRpowRemainder_le_of_le_two hp1 hp2 hω_meas hb.aestronglyMeasurable
    hω_nonneg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hb.ne))

/-- Hölder bound for the mixed term `|ω x| ^ (p - 2) * (b x) ^ 2` in `L^{(p+1)/p}` when `2 < p`. -/
private lemma eLpNorm_rpow_mul_sq_dual {p : ℝ} (hp2 : 2 < p)
    {ω b : α → ℝ} (hω : AEStronglyMeasurable ω μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x ↦ |ω x| ^ (p - 2) * (b x) ^ 2) (ENNReal.ofReal ((p + 1) / p)) μ ≤
      (eLpNorm ω (ENNReal.ofReal (p + 1)) μ) ^ (p - 2) *
        (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hp2' : 0 < p - 2 := sub_pos.mpr hp2
  have hq : 0 < (p + 1) / p := div_pos hp1 hp0
  have hprod_meas : AEStronglyMeasurable (fun x ↦ |ω x| ^ (p - 2) * (b x) ^ 2) μ :=
    ((Real.continuous_rpow_const hp2'.le).comp_aestronglyMeasurable hω.norm).mul (hb.pow 2)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hprod_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp1).ne' ENNReal.ofReal_ne_top
      hω,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp1).ne' ENNReal.ofReal_ne_top
      hb, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp1.le]
  let r : ℝ := p / (p - 2)
  let s : ℝ := p / 2
  have hrs : Real.HolderConjugate r s := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hp2').mpr (by linarith), ?_⟩
    dsimp only [r, s]; field_simp [hp0.ne', hp2'.ne']; ring
  have hint_eq :
      (∫⁻ x, ‖|ω x| ^ (p - 2) * (b x) ^ 2‖ₑ ^ ((p + 1) / p) ∂μ) =
        ∫⁻ x, ‖ω x‖ₑ ^ ((p - 2) * ((p + 1) / p)) * ‖b x‖ₑ ^ ((2 : ℝ) * ((p + 1) / p)) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hnn := mul_nonneg (Real.rpow_nonneg (abs_nonneg (ω x)) (p - 2)) (sq_nonneg (b x))
    have hb2 : (b x) ^ 2 = |b x| ^ (2 : ℝ) := by
      rw [← sq_abs (b x), ← Real.rpow_natCast |b x| 2]; norm_num
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp2'.le, hb2,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ← Real.eNorm_eq_ofReal_abs (ω x), ← Real.eNorm_eq_ofReal_abs (b x),
      ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs
    (hω.eNorm.pow_const ((p - 2) * ((p + 1) / p))) (hb.eNorm.pow_const ((2 : ℝ) * ((p + 1) / p)))
  have hleft_exp : ∀ x, (‖ω x‖ₑ ^ ((p - 2) * ((p + 1) / p))) ^ r = ‖ω x‖ₑ ^ (p + 1) := fun x ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r]; field_simp [hp0.ne', hp2'.ne']
  have hright_exp : ∀ x, (‖b x‖ₑ ^ ((2 : ℝ) * ((p + 1) / p))) ^ s = ‖b x‖ₑ ^ (p + 1) := fun x ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; dsimp only [s]; field_simp [hp0.ne']
  simp_rw [hleft_exp, hright_exp] at hholder
  rw [hint_eq]
  calc (∫⁻ x, ‖ω x‖ₑ ^ ((p - 2) * ((p + 1) / p)) * ‖b x‖ₑ ^ ((2 : ℝ) * ((p + 1) / p)) ∂μ) ^
          (1 / ((p + 1) / p))
      ≤ ((∫⁻ x, ‖ω x‖ₑ ^ (p + 1) ∂μ) ^ (1 / r) *
          (∫⁻ x, ‖b x‖ₑ ^ (p + 1) ∂μ) ^ (1 / s)) ^ (1 / ((p + 1) / p)) :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = ((∫⁻ x, ‖ω x‖ₑ ^ (p + 1) ∂μ) ^ (1 / r)) ^ (1 / ((p + 1) / p)) *
          ((∫⁻ x, ‖b x‖ₑ ^ (p + 1) ∂μ) ^ (1 / s)) ^ (1 / ((p + 1) / p)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ((∫⁻ x, ‖ω x‖ₑ ^ (p + 1) ∂μ) ^ (1 / (p + 1))) ^ (p - 2) *
          ((∫⁻ x, ‖b x‖ₑ ^ (p + 1) ∂μ) ^ (1 / (p + 1))) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · dsimp only [r]; field_simp [hp0.ne', hp1.ne', hp2'.ne']
        · dsimp only [s]; field_simp [hp0.ne', hp1.ne']

/-- **Superquadratic `L^{q'}` remainder estimate (`2 < p`)**: for `ω ≥ 0` a.e. and
`q' = (p + 1) / p`, `eLpNorm (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x)) q' μ` is bounded by
`C * ((eLpNorm ω (p + 1) μ) ^ (p - 2) * (eLpNorm b (p + 1) μ) ^ 2 + (eLpNorm b (p + 1) μ) ^ p)`
with `C = ENNReal.ofReal (Real.posPartSuperquadConst p)`. -/
theorem eLpNorm_posPartRpowRemainder_le_of_two_lt {p : ℝ} (hp2 : 2 < p)
    {ω b : α → ℝ} (hω_meas : AEStronglyMeasurable ω μ) (hb_meas : AEStronglyMeasurable b μ)
    (hω_nonneg : ∀ᵐ x ∂μ, 0 ≤ ω x) :
    eLpNorm (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x))
        (ENNReal.ofReal ((p + 1) / p)) μ ≤
      ENNReal.ofReal (Real.posPartSuperquadConst p) *
        ((eLpNorm ω (ENNReal.ofReal (p + 1)) μ) ^ (p - 2) *
            (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ (2 : ℝ) +
          (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hC0 : 0 ≤ Real.posPartSuperquadConst p := (Real.posPartSuperquadConst_pos hp1).le
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((p + 1) / p) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hp0).mpr (by linarith))
  let g₁ : α → ℝ := fun x ↦ |ω x| ^ (p - 2) * (b x) ^ 2
  let g₂ : α → ℝ := fun x ↦ |b x| ^ p
  have hpt : ∀ᵐ x ∂μ,
      ‖Real.posPartRpowRemainder p (ω x) (b x)‖ ≤
        ‖(Real.posPartSuperquadConst p • (g₁ + g₂)) x‖ := by
    filter_upwards [hω_nonneg] with x hx
    have hnn := add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg (ω x)) (p - 2))
      (sq_nonneg (b x))) (Real.rpow_nonneg (abs_nonneg (b x)) p)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, g₁, g₂]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC0 hnn), abs_of_nonneg hx]
    exact Real.abs_posPartRpowRemainder_le_of_two_lt hp2 hx (b x)
  calc eLpNorm (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x)) (ENNReal.ofReal ((p + 1) / p)) μ
      ≤ eLpNorm (Real.posPartSuperquadConst p • (g₁ + g₂)) (ENNReal.ofReal ((p + 1) / p)) μ :=
        eLpNorm_mono_ae (aestronglyMeasurable_posPartRpowRemainder hp1 hω_meas hb_meas) hpt
    _ = ENNReal.ofReal (Real.posPartSuperquadConst p) *
          eLpNorm (g₁ + g₂) (ENNReal.ofReal ((p + 1) / p)) μ := by
        simpa [Real.eNorm_eq_ofReal hC0] using eLpNorm_const_smul (Real.posPartSuperquadConst p)
          (g₁ + g₂) (ENNReal.ofReal ((p + 1) / p)) μ
    _ ≤ ENNReal.ofReal (Real.posPartSuperquadConst p) *
          (eLpNorm g₁ (ENNReal.ofReal ((p + 1) / p)) μ +
            eLpNorm g₂ (ENNReal.ofReal ((p + 1) / p)) μ) := by gcongr; exact eLpNorm_add_le hq1
    _ ≤ ENNReal.ofReal (Real.posPartSuperquadConst p) *
          ((eLpNorm ω (ENNReal.ofReal (p + 1)) μ) ^ (p - 2) *
              (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ (2 : ℝ) +
            (eLpNorm b (ENNReal.ofReal (p + 1)) μ) ^ p) := by
        dsimp only [g₁, g₂]; rw [eLpNorm_abs_rpow_dual hp1 hb_meas]; gcongr
        exact eLpNorm_rpow_mul_sq_dual hp2 hω_meas hb_meas

/-- `MemLp` closure for the superquadratic (`2 < p`) positive-part power Taylor remainder:
if `ω, b ∈ L^{p+1}(μ)` and `ω ≥ 0` a.e., then the remainder lies in `L^{(p+1)/p}(μ)`. -/
theorem memLp_posPartRpowRemainder_of_two_lt {p : ℝ} (hp2 : 2 < p)
    {ω b : α → ℝ} (hω_nonneg : ∀ᵐ x ∂μ, 0 ≤ ω x)
    (hω : MemLp ω (ENNReal.ofReal (p + 1)) μ) (hb : MemLp b (ENNReal.ofReal (p + 1)) μ) :
    MemLp (fun x ↦ Real.posPartRpowRemainder p (ω x) (b x))
      (ENNReal.ofReal ((p + 1) / p)) μ := by
  refine (eLpNorm_posPartRpowRemainder_le_of_two_lt hp2 hω.aestronglyMeasurable
    hb.aestronglyMeasurable hω_nonneg).trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp2.le) hω.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.ne)
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hb.ne

end PosPartTaylorLp

end MeasureTheory
