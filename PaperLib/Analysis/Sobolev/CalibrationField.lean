/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.NestedBallDrift

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quartic-Profile Radial Calibration Vector Field

This module constructs the globally `C¹_c(ℝⁿ, ℝⁿ)` quartic-profile radial calibration vector field
`Φ_{x_*, ρ_*}(x) = φ₀(‖x - x_*‖² / ρ_*²) (x - x_*) / ρ_*` (`φ₀(u) = ((5 - u) / 4)²` on `(-∞, 5]`
and `0` on `(5, ∞)`) and establishes:

1. **Pointwise bounds and regularity (`norm_calField_le_one`, `abs_calDiv_le`,
   `integrable_calDiv`)**:
   `‖Φ_{x_*, ρ_*}(x)‖ ≤ 1` everywhere, `|div Φ_{x_*, ρ_*}(x)| ≤ (3 n + 5) / ρ_*`, compact support
   in `closedBall x_* (3 ρ_*)`, and coordinatewise Fréchet derivatives summing to `calDiv`.
2. **Second-order full-ball flux stability (`abs_setIntegral_calDiv_ball_sub_le`)**:
   `|∫_{B(x_* + ρ_* w, ρ)} div Φ_{x_*, ρ_*} - n ω_n ρ^(n - 1)| ≤
     C_n ((ρ / ρ_* - 1)² + ‖w‖²) (n ω_n ρ^(n - 1))`.
3. **First-order half-ball flux stability (`abs_setIntegral_calDiv_ball_halfSpace_sub_le`)**:
   `|∫_{B(x_* + ρ_* w, ρ) ∩ H_+} div Φ_{x_*, ρ_*} - (1 / 2) n ω_n ρ^(n - 1)| ≤
     C_n' (|ρ / ρ_* - 1| + ‖w‖) (n ω_n ρ^(n - 1))`.

## Main definitions

* `PaperLib.Analysis.Sobolev.calProfile`, `PaperLib.Analysis.Sobolev.calProfileDeriv`: the quartic
  radial profile `φ₀` and its derivative `φ₀'`.
* `PaperLib.Analysis.Sobolev.calField`, `PaperLib.Analysis.Sobolev.calDiv`: the radial calibration
  vector field `Φ_{x_*, ρ_*}` and its explicit divergence `div Φ_{x_*, ρ_*}`.
* `PaperLib.Analysis.Sobolev.calDivBound`, `PaperLib.Analysis.Sobolev.calShiftConst`,
  `PaperLib.Analysis.Sobolev.calHalfConst`: dimensional constants for divergence and ball-flux
  bounds.

## Main results

* `PaperLib.Analysis.Sobolev.norm_calField_le_one`, `PaperLib.Analysis.Sobolev.abs_calDiv_le`,
  `PaperLib.Analysis.Sobolev.integrable_calDiv`.
* `PaperLib.Analysis.Sobolev.abs_setIntegral_calDiv_ball_sub_le`,
  `PaperLib.Analysis.Sobolev.abs_setIntegral_calDiv_ball_halfSpace_sub_le`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise symmDiff

/-- Quartic radial calibration profile `φ₀(u) = ((5 - u) / 4)²` for `u ≤ 5`, `0` for `u > 5`. -/
def calProfile (u : ℝ) : ℝ :=
  (max (5 - u) 0 / 4) ^ 2

/-- Derivative `φ₀'(u) = -(5 - u) / 8` for `u ≤ 5`, `0` for `u > 5`, of `calProfile`. -/
def calProfileDeriv (u : ℝ) : ℝ :=
  -(max (5 - u) 0) / 8

/-- At the cutoff `u = 5`, `calProfile 5 = 0`. -/
@[simp]
theorem calProfile_five : calProfile 5 = 0 := by
  simp [calProfile]

theorem calProfile_of_le {u : ℝ} (hu : u ≤ 5) : calProfile u = ((5 - u) / 4) ^ 2 := by
  rw [calProfile, max_eq_left (sub_nonneg.2 hu)]

theorem calProfile_of_gt {u : ℝ} (hu : 5 < u) : calProfile u = 0 := by
  rw [calProfile, max_eq_right (sub_nonpos.2 hu.le), zero_div, sq, zero_mul]

theorem calProfileDeriv_of_le {u : ℝ} (hu : u ≤ 5) : calProfileDeriv u = -(5 - u) / 8 := by
  rw [calProfileDeriv, max_eq_left (sub_nonneg.2 hu)]

theorem calProfileDeriv_of_gt {u : ℝ} (hu : 5 < u) : calProfileDeriv u = 0 := by
  rw [calProfileDeriv, max_eq_right (sub_nonpos.2 hu.le), neg_zero, zero_div]

theorem abs_calProfile_le_two {u : ℝ} (hu0 : 0 ≤ u) :
    |calProfile u| ≤ 2 := by
  rcases lt_or_ge 5 u with hu5 | hu5
  · rw [calProfile_of_gt hu5, abs_zero]; norm_num
  · rw [calProfile_of_le hu5, abs_of_nonneg (sq_nonneg _)]
    nlinarith

theorem abs_calProfileDeriv_le_one {u : ℝ} (hu0 : 0 ≤ u) :
    |calProfileDeriv u| ≤ 1 := by
  rcases lt_or_ge 5 u with hu5 | hu5
  · rw [calProfileDeriv_of_gt hu5, abs_zero]; norm_num
  · rw [calProfileDeriv_of_le hu5, abs_le]
    constructor <;> linarith

private lemma hasDerivAt_calProfile (u : ℝ) : HasDerivAt calProfile (calProfileDeriv u) u := by
  rcases lt_trichotomy u 5 with hlt | rfl | hgt
  · rw [calProfileDeriv_of_le hlt.le]
    have hloc : calProfile =ᶠ[𝓝 u] fun t ↦ ((5 - t) / 4) ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t (ht : t < 5) ↦ calProfile_of_le ht.le
    refine ((((hasDerivAt_const u 5).fun_sub (hasDerivAt_id u)).div_const 4).pow 2)
      |>.congr_of_eventuallyEq hloc |>.congr_deriv ?_
    simp only [id_eq]; ring
  · rw [calProfileDeriv_of_le le_rfl, sub_self, neg_zero, zero_div, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ ‖t - 5‖ / 16) (fun t ↦ ?_) ?_
    · rw [slope_def_field, calProfile_of_le le_rfl]
      simp only [sub_self, zero_div, sq, zero_mul]
      rcases le_or_gt t 5 with ht | ht
      · rw [calProfile_of_le ht]
        by_cases ht5 : t = 5
        · subst ht5; simp
        · have hne : t - 5 ≠ 0 := sub_ne_zero.2 ht5
          have hval : (((5 - t) / 4) ^ 2 - 0) / (t - 5) = (t - 5) / 16 := by
            field_simp [hne]; ring
          rw [hval, norm_div, Real.norm_ofNat]
      · rw [calProfile_of_gt ht, sub_zero, zero_div, norm_zero]
        positivity
    · have hc : Continuous fun t : ℝ ↦ ‖t - 5‖ / 16 := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ ‖t - 5‖ / 16) (𝓝 5) (𝓝 0) := by
        simpa using hc.tendsto 5
      exact h0.mono_left nhdsWithin_le_nhds
  · rw [calProfileDeriv_of_gt hgt]
    have hloc : calProfile =ᶠ[𝓝 u] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t (ht : 5 < t) ↦ calProfile_of_gt ht
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq hloc

/-- The quartic-profile radial calibration vector field centered at `x_*` with scale `ρ_*`. -/
def calField {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (ρStar : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) • (ρStar⁻¹ • (x - xStar))

/-- Explicit divergence `div Φ_{x_*, ρ_*}(x)` of `calField xStar ρStar`. -/
def calDiv {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (ρStar : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let u := ‖x - xStar‖ ^ 2 / ρStar ^ 2
  ρStar⁻¹ * ((n : ℝ) * calProfile u + 2 * u * calProfileDeriv u)

/-- Dimensional uniform bound `3 n + 5` on `ρ_* * |calDiv x_* ρ_* x|`. -/
def calDivBound (n : ℕ) : ℝ :=
  3 * (n : ℝ) + 5

/-- `calDivBound n` is strictly positive. -/
theorem calDivBound_pos (n : ℕ) : 0 < calDivBound n := by
  unfold calDivBound; positivity

/-- **Pointwise unit-norm bound on `calField`** (`\label{lem:cf-calibration-field}`): for every
`x_* ∈ ℝⁿ`, `ρ_* > 0`, and `x ∈ ℝⁿ`, `‖calField x_* ρ_* x‖ ≤ 1`. -/
theorem norm_calField_le_one {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ}
    (hρ : 0 < ρStar) (x : EuclideanSpace ℝ (Fin n)) :
    ‖calField xStar ρStar x‖ ≤ 1 := by
  unfold calField
  set u := ‖x - xStar‖ ^ 2 / ρStar ^ 2
  have hu_nn : 0 ≤ u := by positivity
  rcases lt_or_ge 5 u with hu5 | hu5
  · rw [calProfile_of_gt hu5, zero_smul, norm_zero]; exact zero_le_one
  · rw [calProfile_of_le hu5, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.2 hρ)]
    suffices hsq : (((5 - u) / 4) ^ 2 * (ρStar⁻¹ * ‖x - xStar‖)) ^ 2 ≤ 1 by
      nlinarith [sq_nonneg (((5 - u) / 4) ^ 2 * (ρStar⁻¹ * ‖x - xStar‖)),
        mul_nonneg (sq_nonneg ((5 - u) / 4))
          (mul_nonneg (inv_pos.2 hρ).le (norm_nonneg (x - xStar)))]
    have hu_eq : (ρStar⁻¹ * ‖x - xStar‖) ^ 2 = u := by
      dsimp only [u]; field_simp [hρ.ne']
    have hpoly : (((5 - u) / 4) ^ 2 * (ρStar⁻¹ * ‖x - xStar‖)) ^ 2 = u * (5 - u) ^ 4 / 256 := by
      calc (((5 - u) / 4) ^ 2 * (ρStar⁻¹ * ‖x - xStar‖)) ^ 2
          = ((5 - u) / 4) ^ 4 * (ρStar⁻¹ * ‖x - xStar‖) ^ 2 := by ring
        _ = u * (5 - u) ^ 4 / 256 := by rw [hu_eq]; ring
    rw [hpoly, div_le_one (by norm_num)]
    have hid : 256 - u * (5 - u) ^ 4 =
        (u - 1) ^ 2 * ((5 - u) * ((u - 13 / 2) ^ 2 + 31 / 4) + 2 * u + 6) := by ring
    have hpos : 0 ≤ (u - 1) ^ 2 * ((5 - u) * ((u - 13 / 2) ^ 2 + 31 / 4) + 2 * u + 6) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (u - 13 / 2)])
    linarith

theorem calField_eq_zero_of_dist_ge {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ}
    (hρ : 0 < ρStar) {x : EuclideanSpace ℝ (Fin n)} (hx : 3 * ρStar ≤ ‖x - xStar‖) :
    calField xStar ρStar x = 0 := by
  unfold calField
  have hu5 : 5 < ‖x - xStar‖ ^ 2 / ρStar ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hρ)]; nlinarith
  rw [calProfile_of_gt hu5, zero_smul]

/-- Directional component bound `|⟪calField x_* ρ_* x, e⟫| ≤ 2 |⟪x - x_*, e⟫| / ρ_*`. -/
theorem abs_inner_calField_le {n : ℕ} (xStar e : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ}
    (hρ : 0 < ρStar) (x : EuclideanSpace ℝ (Fin n)) :
    |⟪calField xStar ρStar x, e⟫_ℝ| ≤ 2 * |⟪x - xStar, e⟫_ℝ| / ρStar := by
  unfold calField
  rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hρ)]
  have hcp : |calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2)| ≤ 2 :=
    abs_calProfile_le_two (by positivity)
  calc |calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2)| * (ρStar⁻¹ * |⟪x - xStar, e⟫_ℝ|)
      ≤ 2 * (ρStar⁻¹ * |⟪x - xStar, e⟫_ℝ|) :=
        mul_le_mul_of_nonneg_right hcp (by positivity)
    _ = 2 * |⟪x - xStar, e⟫_ℝ| / ρStar := by ring

theorem calDiv_eq_zero_of_dist_ge {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ}
    (hρ : 0 < ρStar) {x : EuclideanSpace ℝ (Fin n)} (hx : 3 * ρStar ≤ ‖x - xStar‖) :
    calDiv xStar ρStar x = 0 := by
  unfold calDiv
  dsimp only
  have hu5 : 5 < ‖x - xStar‖ ^ 2 / ρStar ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hρ)]; nlinarith
  rw [calProfile_of_gt hu5, calProfileDeriv_of_gt hu5]
  ring

/-- **Pointwise divergence bound on `calDiv`**: `|calDiv x_* ρ_* x| ≤ calDivBound n / ρ_*`. -/
theorem abs_calDiv_le {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ}
    (hρ : 0 < ρStar) (x : EuclideanSpace ℝ (Fin n)) :
    |calDiv xStar ρStar x| ≤ calDivBound n / ρStar := by
  unfold calDiv calDivBound
  dsimp only
  set u := ‖x - xStar‖ ^ 2 / ρStar ^ 2
  have hu_nn : 0 ≤ u := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.2 hρ), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hρ.le
  rcases lt_or_ge 5 u with hu5 | hu5
  · rw [calProfile_of_gt hu5, calProfileDeriv_of_gt hu5]
    simp only [mul_zero, add_zero, abs_zero]
    positivity
  · rw [calProfile_of_le hu5, calProfileDeriv_of_le hu5, abs_le]
    have h1 : 0 ≤ (5 - u) / 4 := by linarith
    have h2 : ((5 - u) / 4) ^ 2 ≤ (5 / 4) ^ 2 := by nlinarith
    have h3 : 0 ≤ 2 * u * ((5 - u) / 8) := by nlinarith
    have h4 : 2 * u * ((5 - u) / 8) ≤ 5 := by nlinarith [sq_nonneg (u - 5 / 2)]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor <;> nlinarith

/-- `calField xStar ρStar` is globally continuous on `ℝⁿ`. -/
@[fun_prop]
theorem continuous_calField {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (ρStar : ℝ) :
    Continuous (calField xStar ρStar) := by
  unfold calField calProfile
  fun_prop

/-- `calDiv xStar ρStar` is globally continuous on `ℝⁿ`. -/
@[fun_prop]
theorem continuous_calDiv {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (ρStar : ℝ) :
    Continuous (calDiv xStar ρStar) := by
  unfold calDiv calProfile calProfileDeriv
  fun_prop

/-- `calDiv xStar ρStar` is globally integrable on `ℝⁿ` for `ρStar > 0`. -/
theorem integrable_calDiv {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ}
    (hρ : 0 < ρStar) : Integrable (calDiv xStar ρStar) volume := by
  refine (continuous_calDiv xStar ρStar).integrable_of_hasCompactSupport ?_
  refine .of_support_subset_isCompact (isCompact_closedBall xStar (3 * ρStar)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [mem_closedBall, dist_eq_norm]
  by_contra hgt
  exact hx (calDiv_eq_zero_of_dist_ge xStar hρ (le_of_not_ge hgt))

private lemma hasFDerivAt_norm_sub_sq {n : ℕ} (xStar x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - xStar)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hid : (fun h : EuclideanSpace ℝ (Fin n) ↦
        ‖(x + h) - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 - ((2 : ℝ) • innerSL ℝ (x - xStar)) h) =
      fun h ↦ ‖h‖ ^ 2 := by
    ext h
    have h1 : (x + h) - xStar = (x - xStar) + h := by abel
    rw [h1, norm_add_sq_real]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hid]
  exact Asymptotics.isLittleO_iff.2 fun c hc ↦ by
    filter_upwards [Metric.ball_mem_nhds 0 hc] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Coordinatewise Fréchet derivative of `(calField xStar ρStar ·).ofLp j`. -/
theorem hasFDerivAt_calField_coord {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    (ρStar : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    let ej := EuclideanSpace.single j (1 : ℝ)
    let u := ‖x - xStar‖ ^ 2 / ρStar ^ 2
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (calField xStar ρStar y).ofLp j)
      ((calProfileDeriv u * (2 / ρStar ^ 2)) •
          ((ρStar⁻¹ * (x - xStar).ofLp j) • innerSL ℝ (x - xStar)) +
        (calProfile u * ρStar⁻¹) • innerSL ℝ ej) x := by
  intro ej u
  have hu_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2 / ρStar ^ 2)
      ((2 / ρStar ^ 2 : ℝ) • innerSL ℝ (x - xStar)) x := by
    simpa [div_eq_mul_inv, smul_smul, mul_comm] using
      (hasFDerivAt_norm_sub_sq xStar x).mul_const (ρStar ^ 2)⁻¹
  have hprof_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ calProfile (‖y - xStar‖ ^ 2 / ρStar ^ 2))
      ((calProfileDeriv u * (2 / ρStar ^ 2)) • innerSL ℝ (x - xStar)) x := by
    have hc := (hasDerivAt_calProfile u).comp_hasFDerivAt x hu_fd
    simpa only [Function.comp_def, smul_smul] using hc
  have hlin_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ρStar⁻¹ * (y - xStar).ofLp j) =
      fun y ↦ ρStar⁻¹ * ⟪ej, y - xStar⟫_ℝ := by
    ext y
    simp [ej, EuclideanSpace.inner_single_left]
  have hlin_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ρStar⁻¹ * (y - xStar).ofLp j)
      (ρStar⁻¹ • innerSL ℝ ej) x := by
    rw [hlin_eq]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪ej, y - xStar⟫_ℝ)
        (innerSL ℝ ej) x := by
      have hsub : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪ej, y - xStar⟫_ℝ) =
          fun y ↦ innerSL ℝ ej y - ⟪ej, xStar⟫_ℝ := by
        ext y; simp [inner_sub_right]
      rw [hsub]
      exact (innerSL ℝ ej).hasFDerivAt.sub_const _
    simpa using hd.const_mul ρStar⁻¹
  have hcoord_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (calField xStar ρStar y).ofLp j) =
      fun y ↦ calProfile (‖y - xStar‖ ^ 2 / ρStar ^ 2) * (ρStar⁻¹ * (y - xStar).ofLp j) := by
    ext y; simp [calField, smul_eq_mul]
  rw [hcoord_eq]
  refine (hprof_fd.mul hlin_fd).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Trace identity summing coordinate directional derivatives of `calField` to `calDiv`. -/
theorem sum_fderiv_calField_coord_eq_calDiv {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    {ρStar : ℝ} (hρ : 0 < ρStar) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n,
      (((calProfileDeriv (‖x - xStar‖ ^ 2 / ρStar ^ 2) * (2 / ρStar ^ 2)) •
          ((ρStar⁻¹ * (x - xStar).ofLp j) • innerSL ℝ (x - xStar)) +
        (calProfile (‖x - xStar‖ ^ 2 / ρStar ^ 2) * ρStar⁻¹) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))) =
      calDiv xStar ρStar x := by
  set u := ‖x - xStar‖ ^ 2 / ρStar ^ 2
  have hterm : ∀ j : Fin n,
      (((calProfileDeriv u * (2 / ρStar ^ 2)) •
          ((ρStar⁻¹ * (x - xStar).ofLp j) • innerSL ℝ (x - xStar)) +
        (calProfile u * ρStar⁻¹) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ)) =
      calProfileDeriv u * (2 / ρStar ^ 2) * ρStar⁻¹ * ((x - xStar).ofLp j) ^ 2 +
        calProfile u * ρStar⁻¹ := fun j ↦ by
    simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      PiLp.ofLp_single, Pi.single_eq_same, RCLike.conj_to_real, one_mul, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have hsum_sq : ∑ j : Fin n, ((x - xStar).ofLp j) ^ 2 = ‖x - xStar‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_sq]
  unfold calDiv
  dsimp only [u]
  field_simp [hρ.ne']
  ring

/-- Spherical-polar evaluation of a radially symmetric continuous function on `B(0, R) ⊆ ℝⁿ`. -/
private lemma setIntegral_radial_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R, f ‖y‖ =
      (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫ r in (0 : ℝ)..R, r ^ (n - 1) * f r := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → ℝ := (ball (0 : E) R).indicator fun y ↦ f ‖y‖
  have hF_int : Integrable F volume := by
    have hc : Continuous fun y : E ↦ f ‖y‖ := hf.comp continuous_norm
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) R) |>.mono_set ball_subset_closedBall).integrable_indicator
      measurableSet_ball
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let g_pol : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun q ↦ F (q.2.1 • q.1.1)
  have hcomp : g_pol ∘ homeomorphUnitSphereProd E = fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1 := by
    funext x
    simp only [g_pol, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x.2), one_smul]
  have hF_comap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1)
      ((volume : Measure E).comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) ((volume : Measure E).comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF_int.integrableOn
  have hg_int : Integrable g_pol
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    exact hF_comap
  have hsp_univ : (volume : Measure E).toSphere.real univ =
      (n : ℝ) * volume.real (ball (0 : E) 1) := by
    rw [Measure.real_def, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def]
  have hpol : ∫ y : E, F y =
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
        ∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂(volume : Measure E).toSphere := by
    calc ∫ y : E, F y
        = ∫ x : ({(0 : E)}ᶜ : Set E), F x.1 ∂((volume : Measure E).comap Subtype.val) := by
            rw [integral_subtype_comap (measurableSet_singleton _).compl F,
              restrict_compl_singleton]
      _ = ∫ q, g_pol q ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
            have h := hmp.integral_comp (Homeomorph.measurableEmbedding _) g_pol
            simpa only [Function.comp_def, ← congrFun hcomp] using h
      _ = ∫ r : Ioi (0 : ℝ),
            (∫ θ : sphere (0 : E) 1, g_pol (θ, r) ∂(volume : Measure E).toSphere)
            ∂(Measure.volumeIoiPow (n - 1)) := integral_prod_symm g_pol hg_int
      _ = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
            ∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂(volume : Measure E).toSphere := by
            simp only [g_pol, Measure.volumeIoiPow, ENNReal.ofReal]
            rw [integral_withDensity_eq_integral_smul
                ((measurable_subtype_coe.pow_const _).real_toNNReal),
              integral_subtype_comap measurableSet_Ioi fun r ↦ Real.toNNReal (r ^ (n - 1)) •
                ∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂(volume : Measure E).toSphere]
            refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
            rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
  have hsphere : ∀ r : ℝ, 0 < r →
      (∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂(volume : Measure E).toSphere) =
        (Ioo 0 R).indicator (fun s ↦ (n : ℝ) * volume.real (ball (0 : E) 1) * f s) r := by
    intro r hr
    have hconst : ∀ θ : sphere (0 : E) 1, F (r • θ.1) = (Ioo 0 R).indicator f r := fun θ ↦ by
      have hnorm : ‖r • θ.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere θ, mul_one]
      by_cases hrR : r < R
      · have hmem : r • θ.1 ∈ ball (0 : E) R := by rw [mem_ball_zero_iff, hnorm]; exact hrR
        have hrI : r ∈ Ioo 0 R := ⟨hr, hrR⟩
        rw [indicator_of_mem hrI]
        simp [F, indicator_of_mem hmem, hnorm]
      · have hnmem : r • θ.1 ∉ ball (0 : E) R := by rw [mem_ball_zero_iff, hnorm]; exact hrR
        have hnrI : r ∉ Ioo 0 R := fun h ↦ hrR h.2
        rw [indicator_of_notMem hnrI]
        simp [F, indicator_of_notMem hnmem]
    simp_rw [hconst, integral_const, smul_eq_mul, hsp_univ]
    by_cases hrR : r < R
    · have hrI : r ∈ Ioo 0 R := ⟨hr, hrR⟩
      rw [indicator_of_mem hrI, indicator_of_mem hrI]
    · have hnrI : r ∉ Ioo 0 R := fun h ↦ hrR h.2
      rw [indicator_of_notMem hnrI, indicator_of_notMem hnrI, mul_zero]
  rw [← integral_indicator measurableSet_ball, hpol]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
        (∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂(volume : Measure E).toSphere) =
      ∫ r in Ioo 0 R, (n : ℝ) * volume.real (ball (0 : E) 1) * (r ^ (n - 1) * f r) := by
    have h1 : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
          (∫ θ : sphere (0 : E) 1, F (r • θ.1) ∂(volume : Measure E).toSphere) =
        ∫ r in Ioi (0 : ℝ),
          (Ioo 0 R).indicator (fun s ↦ (n : ℝ) * volume.real (ball (0 : E) 1) *
            (s ^ (n - 1) * f s)) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [hsphere r hr]
      by_cases hrR : r < R
      · have hrI : r ∈ Ioo 0 R := ⟨hr, hrR⟩
        rw [indicator_of_mem hrI, indicator_of_mem hrI]; ring
      · have hnrI : r ∉ Ioo 0 R := fun h ↦ hrR h.2
        rw [indicator_of_notMem hnrI, indicator_of_notMem hnrI, mul_zero]
    rw [h1, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
  rw [hcongr, integral_const_mul, intervalIntegral.integral_of_le hR.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma setIntegral_calDiv_zero_one_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR0 : 0 < R) (hR : R ≤ 5 / 4) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R, calDiv 0 1 y =
      (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (R ^ n * (5 - R ^ 2) ^ 2 / 16) := by
  let f : ℝ → ℝ := fun r ↦ ((n : ℝ) * (5 - r ^ 2) ^ 2 - 4 * r ^ 2 * (5 - r ^ 2)) / 16
  have hcongr : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R, calDiv 0 1 y =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R, f ‖y‖ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hy_lt : ‖y‖ < 5 / 4 := (mem_ball_zero_iff.1 hy).trans_le hR
    have hu5 : ‖y - 0‖ ^ 2 / 1 ^ 2 ≤ 5 := by
      rw [sub_zero, one_pow, div_one]; nlinarith [norm_nonneg y]
    unfold calDiv
    dsimp only
    rw [calProfile_of_le hu5, calProfileDeriv_of_le hu5]
    simp only [sub_zero, one_pow, div_one, inv_one, one_mul, f]
    ring
  rw [hcongr, setIntegral_radial_ball hn hR0 (by fun_prop)]
  congr 1
  let P : ℝ → ℝ := fun r ↦ r ^ n * (5 - r ^ 2) ^ 2 / 16
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt P (r ^ (n - 1) * f r) r := fun r _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * r ^ (n - 1)) r := hasDerivAt_pow n r
    have hd2 : HasDerivAt (fun s : ℝ ↦ (5 - s ^ 2) ^ 2)
        (2 * (5 - r ^ 2) ^ 1 * (0 - 2 * r ^ 1)) r :=
      (((hasDerivAt_const r 5).fun_sub (hasDerivAt_pow 2 r)).pow 2)
    refine ((hd1.fun_mul hd2).div_const 16).congr_deriv ?_
    have hpow : r ^ n * r = r ^ (n - 1) * r ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      ring
    dsimp only [f]
    linear_combination (-(5 - r ^ 2) / 4) * hpow
  have hint : IntervalIntegrable (fun r ↦ r ^ (n - 1) * f r) volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [P, zero_pow (by omega : n ≠ 0)]

/-- Dimensional constant `4 (n + 4)` in `abs_setIntegral_calDiv_ball_sub_le`. -/
def calShiftConst (n : ℕ) : ℝ :=
  4 * ((n : ℝ) + 4)

/-- `calShiftConst n` is strictly positive. -/
theorem calShiftConst_pos (n : ℕ) : 0 < calShiftConst n := by
  unfold calShiftConst; positivity

/-- Dimensional constant `4 (n + 4) (calDivBound n + 1)` in
`abs_setIntegral_calDiv_ball_halfSpace_sub_le`. -/
def calHalfConst (n : ℕ) : ℝ :=
  4 * ((n : ℝ) + 4) * (calDivBound n + 1)

/-- `calHalfConst n` is strictly positive. -/
theorem calHalfConst_pos (n : ℕ) : 0 < calHalfConst n := by
  unfold calHalfConst
  have := calDivBound_pos n
  positivity

private lemma setIntegral_calDiv_rescale {n : ℕ} (hn : 1 ≤ n)
    (xStar : EuclideanSpace ℝ (Fin n)) {ρStar : ℝ} (hρStar : 0 < ρStar)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S) :
    ∫ x in (fun y ↦ xStar + ρStar • y) '' S, calDiv xStar ρStar x =
      ρStar ^ (n - 1) * ∫ y in S, calDiv 0 1 y := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ : E → E := fun y ↦ xStar + ρStar • y
  have hmeas_emb : MeasurableEmbedding φ :=
    ((Homeomorph.smulOfNeZero ρStar hρStar.ne').trans
      (Homeomorph.addLeft xStar)).measurableEmbedding
  let k : E → ℝ := S.indicator (calDiv 0 1)
  have hpt : ∀ x : E, (φ '' S).indicator (calDiv xStar ρStar) x =
      ρStar⁻¹ * k (ρStar⁻¹ • (x - xStar)) := fun x ↦ by
    have hmem_iff : x ∈ φ '' S ↔ ρStar⁻¹ • (x - xStar) ∈ S := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [φ, smul_smul, inv_mul_cancel₀ hρStar.ne'] using hy
      · intro hz
        exact ⟨ρStar⁻¹ • (x - xStar), hz, by simp [φ, smul_smul, mul_inv_cancel₀ hρStar.ne']⟩
    by_cases hx : x ∈ φ '' S
    · have hz : ρStar⁻¹ • (x - xStar) ∈ S := hmem_iff.1 hx
      rw [indicator_of_mem hx]
      simp only [k, indicator_of_mem hz, calDiv]
      have hu : ‖ρStar⁻¹ • (x - xStar) - 0‖ ^ 2 / 1 ^ 2 = ‖x - xStar‖ ^ 2 / ρStar ^ 2 := by
        rw [sub_zero, one_pow, div_one, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρStar),
          mul_pow, inv_pow, div_eq_inv_mul]
      rw [hu, inv_one, one_mul]
    · have hnz : ρStar⁻¹ • (x - xStar) ∉ S := fun hz ↦ hx (hmem_iff.2 hz)
      rw [indicator_of_notMem hx]
      simp [k, indicator_of_notMem hnz]
  rw [← integral_indicator (hmeas_emb.measurableSet_image.2 hSm),
    integral_congr_ae (.of_forall hpt), integral_const_mul,
    integral_sub_right_eq_self (fun y ↦ k (ρStar⁻¹ • y)) xStar,
    Measure.integral_comp_inv_smul_of_nonneg volume k hρStar.le,
    finrank_euclideanSpace_fin, smul_eq_mul, integral_indicator hSm, ← mul_assoc]
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  field_simp [hρStar.ne']

/-- **Second-order ball flux stability of `calDiv`** (`\label{lem:cf-calibration-field}`): for
`n ≥ 2`, `ρ_* > 0`, `|ρ / ρ_* - 1| ≤ 1 / 4`, and `‖w‖ ≤ 1 / 4`,
`|∫_{B(x_* + ρ_* w, ρ)} calDiv x_* ρ_* - n ω_n ρ^(n - 1)| ≤
  calShiftConst n * ((ρ / ρ_* - 1)² + ‖w‖²) * (n ω_n ρ^(n - 1))`. -/
theorem abs_setIntegral_calDiv_ball_sub_le {n : ℕ} (hn : 2 ≤ n)
    (xStar w : EuclideanSpace ℝ (Fin n)) {ρStar ρ : ℝ}
    (hρStar : 0 < ρStar) (hρ : 0 < ρ)
    (hR : |ρ / ρStar - 1| ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 4) :
    |(∫ x in ball (xStar + ρStar • w) ρ, calDiv xStar ρStar x) -
        (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ρ ^ (n - 1)| ≤
      calShiftConst n * ((ρ / ρStar - 1) ^ 2 + ‖w‖ ^ 2) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ρ ^ (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  let E := EuclideanSpace ℝ (Fin n)
  set R := ρ / ρStar
  have hR_pos : 0 < R := div_pos hρ hρStar
  have hR_bounds : 3 / 4 ≤ R ∧ R ≤ 5 / 4 := by
    rw [abs_le] at hR; exact ⟨by linarith, by linarith⟩
  have hρ_eq : ρ = ρStar * R := by dsimp only [R]; field_simp [hρStar.ne']
  have himg : (fun y : E ↦ xStar + ρStar • y) '' ball w R = ball (xStar + ρStar • w) ρ := by
    ext x
    simp only [mem_image, mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsub : xStar + ρStar • y - (xStar + ρStar • w) = ρStar • (y - w) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg hρStar.le, hρ_eq]
      exact mul_lt_mul_of_pos_left hy hρStar
    · intro hx
      refine ⟨ρStar⁻¹ • (x - xStar), ?_, by simp [smul_smul, mul_inv_cancel₀ hρStar.ne']⟩
      have hsub : ρStar⁻¹ • (x - xStar) - w = ρStar⁻¹ • (x - (xStar + ρStar • w)) := by
        have hw_inv : w = ρStar⁻¹ • (ρStar • w) := by
          rw [smul_smul, inv_mul_cancel₀ hρStar.ne', one_smul]
        nth_rw 1 [hw_inv]
        rw [← smul_sub, sub_sub]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hρStar).le]
      rw [hρ_eq] at hx
      exact (inv_mul_lt_iff₀ hρStar).2 hx
  rw [← himg, setIntegral_calDiv_rescale hn1 xStar hρStar measurableSet_ball]
  have hshift : ∫ y in ball w R, calDiv 0 1 y = ∫ ξ in ball (0 : E) R, calDiv 0 1 (w + ξ) := by
    have hmp := measurePreserving_add_left volume w
    have hpre : (w + ·) ⁻¹' ball w R = ball (0 : E) R := by
      ext ξ; simp [mem_ball, dist_eq_norm]
    rw [← integral_indicator measurableSet_ball,
      ← hmp.integral_comp (Homeomorph.addLeft w).measurableEmbedding]
    have hcon : (fun x : E ↦ (ball w R).indicator (calDiv 0 1) (w + x)) =
        (ball (0 : E) R).indicator (fun ξ ↦ calDiv 0 1 (w + ξ)) := by
      ext ξ
      by_cases hξ : ξ ∈ ball (0 : E) R
      · have hwξ : w + ξ ∈ ball w R := by rwa [← mem_preimage, hpre]
        rw [indicator_of_mem hwξ, indicator_of_mem hξ]
      · have hnwξ : w + ξ ∉ ball w R := by rwa [← mem_preimage, hpre]
        rw [indicator_of_notMem hnwξ, indicator_of_notMem hξ]
    rw [hcon, integral_indicator measurableSet_ball]
  rw [hshift]
  set ωₙ := volume.real (ball (0 : E) 1)
  have hω_nn : 0 ≤ ωₙ := measureReal_nonneg
  have hint_0 : IntegrableOn (calDiv 0 1) (ball (0 : E) R) volume :=
    (integrable_calDiv 0 one_pos).integrableOn
  have hint_w : IntegrableOn (fun ξ : E ↦ calDiv 0 1 (w + ξ)) (ball (0 : E) R) volume :=
    ((continuous_calDiv 0 1).comp (continuous_const.add continuous_id)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 R) |>.mono_set ball_subset_closedBall
  have hsplit : (∫ ξ in ball (0 : E) R, calDiv 0 1 (w + ξ)) =
      (∫ ξ in ball (0 : E) R, calDiv 0 1 ξ) +
        ∫ ξ in ball (0 : E) R, (calDiv 0 1 (w + ξ) - calDiv 0 1 ξ) := by
    have hint_diff : IntegrableOn (fun ξ : E ↦ calDiv 0 1 (w + ξ) - calDiv 0 1 ξ)
        (ball (0 : E) R) volume := hint_w.sub hint_0
    rw [← integral_add hint_0 hint_diff]
    exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ (add_sub_cancel _ _).symm
  rw [hsplit, setIntegral_calDiv_zero_one_ball hn1 hR_pos hR_bounds.2]
  set s := R - 1
  have hs_abs : |s| ≤ 1 / 4 := hR
  have hR_s : R = 1 + s := by dsimp only [s]; ring
  have hrad_id : R ^ n * (5 - R ^ 2) ^ 2 / 16 - R ^ (n - 1) =
      R ^ (n - 1) * (-s ^ 2 * (20 - 5 * s ^ 2 - s ^ 3) / 16) := by
    have hp : R ^ n = R ^ (n - 1) * R := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    rw [hp, hR_s]
    ring
  have hrad_err :
      |(n : ℝ) * ωₙ * (R ^ n * (5 - R ^ 2) ^ 2 / 16) - (n : ℝ) * ωₙ * R ^ (n - 1)| ≤
        2 * s ^ 2 * ((n : ℝ) * ωₙ * R ^ (n - 1)) := by
    rw [← mul_sub, hrad_id,
      show (n : ℝ) * ωₙ * (R ^ (n - 1) * (-s ^ 2 * (20 - 5 * s ^ 2 - s ^ 3) / 16)) =
        ((n : ℝ) * ωₙ * R ^ (n - 1)) * (-s ^ 2 * (20 - 5 * s ^ 2 - s ^ 3) / 16) by ring,
      abs_mul, abs_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_le] at hs_abs
    rw [abs_div, show |(16 : ℝ)| = 16 by norm_num]
    have hpoly_le : |-s ^ 2 * (20 - 5 * s ^ 2 - s ^ 3)| ≤ 32 * s ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg s), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
      rw [abs_le]
      have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
      have hs3 : -1 ≤ s ^ 3 ∧ s ^ 3 ≤ 1 := by
        have hpow : s ^ 3 = s * s ^ 2 := by ring
        rw [hpow]
        constructor <;> nlinarith [hs_abs.1, hs_abs.2, hs2, sq_nonneg s]
      constructor <;> linarith [sq_nonneg s, hs2, hs3.1, hs3.2]
    linarith
  let lin : E → ℝ := fun ξ ↦
    (((2 * ((n : ℝ) + 4) * ‖ξ‖ ^ 2 - (10 * (n : ℝ) + 20)) / 16) * (2 * ⟪w, ξ⟫_ℝ))
  let rem : E → ℝ := fun ξ ↦
    (((n : ℝ) + 4) * ((2 * ⟪w, ξ⟫_ℝ) ^ 2 + 2 * ‖ξ‖ ^ 2 * ‖w‖ ^ 2 +
        2 * (2 * ⟪w, ξ⟫_ℝ) * ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2) -
      (10 * (n : ℝ) + 20) * ‖w‖ ^ 2) / 16
  have hlin_int : IntegrableOn lin (ball (0 : E) R) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall 0 R)
      |>.mono_set ball_subset_closedBall
  have hrem_int : IntegrableOn rem (ball (0 : E) R) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall 0 R)
      |>.mono_set ball_subset_closedBall
  have hdiff_pt : ∀ ξ ∈ ball (0 : E) R, calDiv 0 1 (w + ξ) - calDiv 0 1 ξ = lin ξ + rem ξ := by
    intro ξ hξ
    have hξ_lt : ‖ξ‖ < 5 / 4 := (mem_ball_zero_iff.1 hξ).trans_le hR_bounds.2
    have hwξ_lt : ‖w + ξ‖ < 3 / 2 := by
      calc ‖w + ξ‖ ≤ ‖w‖ + ‖ξ‖ := norm_add_le w ξ
        _ < 1 / 4 + 5 / 4 := by linarith
        _ = 3 / 2 := by norm_num
    have hu1 : ‖w + ξ - 0‖ ^ 2 / 1 ^ 2 ≤ 5 := by
      rw [sub_zero, one_pow, div_one]; nlinarith [norm_nonneg (w + ξ)]
    have hu0 : ‖ξ - 0‖ ^ 2 / 1 ^ 2 ≤ 5 := by
      rw [sub_zero, one_pow, div_one]; nlinarith [norm_nonneg ξ]
    unfold calDiv
    dsimp only
    rw [calProfile_of_le hu1, calProfileDeriv_of_le hu1,
      calProfile_of_le hu0, calProfileDeriv_of_le hu0]
    simp only [sub_zero, one_pow, div_one, inv_one, one_mul, lin, rem]
    have hnorm_add : ‖w + ξ‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪w, ξ⟫_ℝ + ‖w‖ ^ 2 := by
      rw [norm_add_sq_real]; ring
    rw [hnorm_add]
    ring
  have hlin_zero : ∫ ξ in ball (0 : E) R, lin ξ = 0 := by
    have hmp_neg := Measure.measurePreserving_neg (volume : Measure E)
    have hball_neg : Neg.neg ⁻¹' ball (0 : E) R = ball (0 : E) R := by
      ext ξ; simp
    have hodd : ∀ ξ : E, lin (-ξ) = -lin ξ := fun ξ ↦ by
      simp only [lin, norm_neg, inner_neg_right, mul_neg]
    have heq_neg : ∫ ξ in ball (0 : E) R, lin ξ = -(∫ ξ in ball (0 : E) R, lin ξ) := by
      nth_rw 1 [← integral_indicator measurableSet_ball]
      rw [← hmp_neg.integral_comp (Homeomorph.neg E).measurableEmbedding]
      have hcon : (fun x : E ↦ (ball (0 : E) R).indicator lin (-x)) =
          fun ξ ↦ -((ball (0 : E) R).indicator lin ξ) := by
        ext ξ
        by_cases hξ : ξ ∈ ball (0 : E) R
        · have hnξ : -ξ ∈ ball (0 : E) R := by rwa [← mem_preimage, hball_neg]
          rw [indicator_of_mem hnξ, indicator_of_mem hξ, hodd]
        · have hnnξ : -ξ ∉ ball (0 : E) R := by rwa [← mem_preimage, hball_neg]
          rw [indicator_of_notMem hnnξ, indicator_of_notMem hξ, neg_zero]
      rw [hcon, integral_neg, integral_indicator measurableSet_ball]
    linarith
  have hrem_pt : ∀ ξ ∈ ball (0 : E) R, |rem ξ| ≤ 2 * ((n : ℝ) + 4) * ‖w‖ ^ 2 := fun ξ hξ ↦ by
    have hξ_lt : ‖ξ‖ ≤ 5 / 4 := (mem_ball_zero_iff.1 hξ).le.trans hR_bounds.2
    have hcs : |2 * ⟪w, ξ⟫_ℝ| ≤ (5 / 2 : ℝ) * ‖w‖ := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc 2 * |⟪w, ξ⟫_ℝ| ≤ 2 * (‖w‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w ξ) zero_le_two
        _ ≤ 2 * (‖w‖ * (5 / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_lt (norm_nonneg w)) zero_le_two
        _ = (5 / 2 : ℝ) * ‖w‖ := by ring
    have hL2 : (2 * ⟪w, ξ⟫_ℝ) ^ 2 ≤ (25 / 4 : ℝ) * ‖w‖ ^ 2 := by
      have hsq : |2 * ⟪w, ξ⟫_ℝ| ^ 2 ≤ ((5 / 2 : ℝ) * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs] at hsq
      linarith
    have hA : 2 * ‖ξ‖ ^ 2 * ‖w‖ ^ 2 ≤ (25 / 8 : ℝ) * ‖w‖ ^ 2 := by
      have hξ2 : ‖ξ‖ ^ 2 ≤ 25 / 16 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hξ_lt 2
        linarith
      have hm := mul_le_mul_of_nonneg_right hξ2 (sq_nonneg ‖w‖)
      linarith
    have hLQ : -2 * ‖w‖ ^ 2 ≤ 2 * (2 * ⟪w, ξ⟫_ℝ) * ‖w‖ ^ 2 ∧
        2 * (2 * ⟪w, ξ⟫_ℝ) * ‖w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
      have hcs1 : |2 * ⟪w, ξ⟫_ℝ| ≤ 1 := by linarith
      rw [abs_le] at hcs1
      exact ⟨by linarith [mul_le_mul_of_nonneg_right hcs1.1 (sq_nonneg ‖w‖)],
        by linarith [mul_le_mul_of_nonneg_right hcs1.2 (sq_nonneg ‖w‖)]⟩
    have hQ2 : (‖w‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 := by
      have hw2 : ‖w‖ ^ 2 ≤ 1 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg w) (hw.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) 2
        linarith
      simpa only [sq] using mul_le_of_le_one_left (sq_nonneg ‖w‖) hw2
    set Q := (2 * ⟪w, ξ⟫_ℝ) ^ 2 + 2 * ‖ξ‖ ^ 2 * ‖w‖ ^ 2 +
      2 * (2 * ⟪w, ξ⟫_ℝ) * ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2
    have hQ_lo : -2 * ‖w‖ ^ 2 ≤ Q := by
      dsimp only [Q]
      linarith [sq_nonneg (2 * ⟪w, ξ⟫_ℝ), mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖w‖),
        sq_nonneg (‖w‖ ^ 2), hLQ.1]
    have hQ_hi : Q ≤ 13 * ‖w‖ ^ 2 := by
      dsimp only [Q]
      linarith [hL2, hA, hLQ.2, hQ2, sq_nonneg ‖w‖]
    have hn4 : 0 ≤ (n : ℝ) + 4 := by positivity
    have hmul_lo := mul_le_mul_of_nonneg_left hQ_lo hn4
    have hmul_hi := mul_le_mul_of_nonneg_left hQ_hi hn4
    have h10 : 0 ≤ (10 * (n : ℝ) + 20) * ‖w‖ ^ 2 ∧
        (10 * (n : ℝ) + 20) * ‖w‖ ^ 2 ≤ 10 * ((n : ℝ) + 4) * ‖w‖ ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖w‖)⟩
    change |(((n : ℝ) + 4) * Q - (10 * (n : ℝ) + 20) * ‖w‖ ^ 2) / 16| ≤ _
    rw [abs_div, show |(16 : ℝ)| = 16 by norm_num, div_le_iff₀ (by norm_num), abs_le]
    have hnn_nw : 0 ≤ ((n : ℝ) + 4) * ‖w‖ ^ 2 := mul_nonneg hn4 (sq_nonneg ‖w‖)
    constructor <;> linarith
  have hshift_err :
      |∫ ξ in ball (0 : E) R, (calDiv 0 1 (w + ξ) - calDiv 0 1 ξ)| ≤
        2 * ((n : ℝ) + 4) * ‖w‖ ^ 2 * ((n : ℝ) * ωₙ * R ^ (n - 1)) := by
    rw [setIntegral_congr_fun measurableSet_ball hdiff_pt, integral_add hlin_int hrem_int,
      hlin_zero, zero_add]
    calc |∫ ξ in ball (0 : E) R, rem ξ|
        ≤ ∫ ξ in ball (0 : E) R, |rem ξ| := abs_integral_le_integral_abs
      _ ≤ ∫ _ξ in ball (0 : E) R, 2 * ((n : ℝ) + 4) * ‖w‖ ^ 2 :=
          setIntegral_mono_on hrem_int.abs (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball hrem_pt
      _ = 2 * ((n : ℝ) + 4) * ‖w‖ ^ 2 * volume.real (ball (0 : E) R) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((n : ℝ) + 4) * ‖w‖ ^ 2 * ((n : ℝ) * ωₙ * R ^ (n - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [measureReal_ball_eq_pow_mul hn1 0 hR_pos.le]
          have hp : R ^ n = R ^ (n - 1) * R := by
            conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
          have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
          have hRn : R ≤ (n : ℝ) := hR_bounds.2.trans (by linarith)
          calc R ^ n * ωₙ = R * (ωₙ * R ^ (n - 1)) := by rw [hp]; ring
            _ ≤ (n : ℝ) * (ωₙ * R ^ (n - 1)) := mul_le_mul_of_nonneg_right hRn (by positivity)
            _ = (n : ℝ) * ωₙ * R ^ (n - 1) := by ring
  have hρ_pow : ρStar ^ (n - 1) * R ^ (n - 1) = ρ ^ (n - 1) := by
    rw [← mul_pow, ← hρ_eq]
  have htarget_eq : (n : ℝ) * ωₙ * ρ ^ (n - 1) =
      ρStar ^ (n - 1) * ((n : ℝ) * ωₙ * R ^ (n - 1)) := by
    rw [← hρ_pow]; ring
  rw [htarget_eq, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hρStar.le _)]
  set I0 := (n : ℝ) * ωₙ * (R ^ n * (5 - R ^ 2) ^ 2 / 16)
  set I1 := ∫ ξ in ball (0 : E) R, (calDiv 0 1 (w + ξ) - calDiv 0 1 ξ)
  set B0 := (n : ℝ) * ωₙ * R ^ (n - 1)
  have hB0_nn : 0 ≤ B0 := by positivity
  have htri : |(I0 + I1) - B0| ≤ |I0 - B0| + |I1| := by
    rw [show (I0 + I1) - B0 = (I0 - B0) + I1 by ring]
    exact abs_add_le _ _
  have hsum_le : |(I0 + I1) - B0| ≤ calShiftConst n * (s ^ 2 + ‖w‖ ^ 2) * B0 := by
    unfold calShiftConst
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 2 * s ^ 2 * B0 ≤ 4 * ((n : ℝ) + 4) * s ^ 2 * B0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)) hB0_nn
    have h2 : 2 * ((n : ℝ) + 4) * ‖w‖ ^ 2 * B0 ≤ 4 * ((n : ℝ) + 4) * ‖w‖ ^ 2 * B0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖w‖)) hB0_nn
    linarith [htri, hrad_err, hshift_err]
  calc ρStar ^ (n - 1) * |(I0 + I1) - B0|
      ≤ ρStar ^ (n - 1) * (calShiftConst n * (s ^ 2 + ‖w‖ ^ 2) * B0) :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hρStar.le _)
    _ = calShiftConst n * (s ^ 2 + ‖w‖ ^ 2) * (ρStar ^ (n - 1) * B0) := by ring

/-- An orthogonal hyperplane `{y ∈ ℝⁿ | ⟪y, e⟫ = 0}` (`‖e‖ = 1`) has Lebesgue measure zero. -/
theorem volume_hyperplane_ortho_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) :
    volume {y : EuclideanSpace ℝ (Fin n) | ⟪y, e⟫_ℝ = 0} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ e).toLinearMap
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have heK : e ∈ K := htop ▸ Submodule.mem_top
    change ⟪e, e⟫_ℝ = 0 at heK
    rw [real_inner_self_eq_norm_sq, he] at heK
    norm_num at heK
  have hset : {y : EuclideanSpace ℝ (Fin n) | ⟪y, e⟫_ℝ = 0} = (K : Set _) := by
    ext y; simp [K, real_inner_comm]
  rw [hset]
  exact Measure.addHaar_submodule volume K hK_ne_top

/-- **First-order half-ball flux stability of `calDiv`** (`\label{lem:cf-calibration-field}`): for
`n ≥ 2`, `ρ_* > 0`, `|ρ / ρ_* - 1| ≤ 1 / 4`, `‖w‖ ≤ 1 / 4`, and unit `e ∈ ℝⁿ`,
`|∫_{B(x_* + ρ_* w, ρ) ∩ H_+} calDiv x_* ρ_* - (1 / 2) n ω_n ρ^(n - 1)| ≤
  calHalfConst n * (|ρ / ρ_* - 1| + ‖w‖) * (n ω_n ρ^(n - 1))`. -/
theorem abs_setIntegral_calDiv_ball_halfSpace_sub_le {n : ℕ} (hn : 2 ≤ n)
    (xStar w e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) {ρStar ρ : ℝ}
    (hρStar : 0 < ρStar) (hρ : 0 < ρ)
    (hR : |ρ / ρStar - 1| ≤ 1 / 4) (_hw : ‖w‖ ≤ 1 / 4) :
    |(∫ x in ball (xStar + ρStar • w) ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}, calDiv xStar ρStar x) -
        (1 / 2 : ℝ) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ρ ^ (n - 1))| ≤
      calHalfConst n * (|ρ / ρStar - 1| + ‖w‖) *
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ρ ^ (n - 1)) := by
  have hn1 : 1 ≤ n := by omega
  let E := EuclideanSpace ℝ (Fin n)
  set R := ρ / ρStar
  have hR_pos : 0 < R := div_pos hρ hρStar
  have hρ_eq : ρ = ρStar * R := by dsimp only [R]; field_simp [hρStar.ne']
  set H0 : Set E := {y : E | 0 < ⟪y, e⟫_ℝ}
  have hm_H0 : MeasurableSet H0 :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have himg : (fun y : E ↦ xStar + ρStar • y) '' (ball w R ∩ H0) =
      ball (xStar + ρStar • w) ρ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ} := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_ball, dist_eq_norm, H0, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hyB, hyH⟩, rfl⟩
      have hsub : xStar + ρStar • y - (xStar + ρStar • w) = ρStar • (y - w) := by module
      have hsub2 : xStar + ρStar • y - xStar = ρStar • y := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hρStar.le, hρ_eq, hsub2, real_inner_smul_left]
      exact ⟨mul_lt_mul_of_pos_left hyB hρStar, mul_pos hρStar hyH⟩
    · rintro ⟨hxB, hxH⟩
      refine ⟨ρStar⁻¹ • (x - xStar), ⟨?_, ?_⟩, by simp [smul_smul, mul_inv_cancel₀ hρStar.ne']⟩
      · have hsub : ρStar⁻¹ • (x - xStar) - w = ρStar⁻¹ • (x - (xStar + ρStar • w)) := by
          have hw_inv : w = ρStar⁻¹ • (ρStar • w) := by
            rw [smul_smul, inv_mul_cancel₀ hρStar.ne', one_smul]
          nth_rw 1 [hw_inv]
          rw [← smul_sub, sub_sub]
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hρStar).le]
        rw [hρ_eq] at hxB
        exact (inv_mul_lt_iff₀ hρStar).2 hxB
      · rw [real_inner_smul_left]
        exact mul_pos (inv_pos.2 hρStar) hxH
  rw [← himg, setIntegral_calDiv_rescale hn1 xStar hρStar (measurableSet_ball.inter hm_H0)]
  have hhalf_zero : ∫ y in ball (0 : E) R ∩ H0, calDiv 0 1 y =
      (1 / 2 : ℝ) * ∫ y in ball (0 : E) R, calDiv 0 1 y := by
    set Hneg : Set E := {y : E | ⟪y, e⟫_ℝ < 0}
    set Hzero : Set E := {y : E | ⟪y, e⟫_ℝ = 0}
    have hm_Hneg : MeasurableSet Hneg :=
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hmp_neg := Measure.measurePreserving_neg (volume : Measure E)
    have hpre_neg : Neg.neg ⁻¹' (ball (0 : E) R ∩ Hneg) = ball (0 : E) R ∩ H0 := by
      ext y; simp [H0, Hneg]
    have heven : ∀ y : E, calDiv 0 1 (-y) = calDiv 0 1 y := fun y ↦ by
      unfold calDiv; simp
    have heq_neg : ∫ y in ball (0 : E) R ∩ H0, calDiv 0 1 y =
        ∫ y in ball (0 : E) R ∩ Hneg, calDiv 0 1 y := by
      rw [← integral_indicator (measurableSet_ball.inter hm_Hneg),
        ← hmp_neg.integral_comp (Homeomorph.neg E).measurableEmbedding]
      have hcon : (fun x : E ↦ (ball (0 : E) R ∩ Hneg).indicator (calDiv 0 1) (-x)) =
          (ball (0 : E) R ∩ H0).indicator (calDiv 0 1) := by
        ext y
        by_cases hy : y ∈ ball (0 : E) R ∩ H0
        · have hny : -y ∈ ball (0 : E) R ∩ Hneg := by rwa [← mem_preimage, hpre_neg]
          rw [indicator_of_mem hny, indicator_of_mem hy, heven]
        · have hnny : -y ∉ ball (0 : E) R ∩ Hneg := by rwa [← mem_preimage, hpre_neg]
          rw [indicator_of_notMem hnny, indicator_of_notMem hy]
      rw [hcon, integral_indicator (measurableSet_ball.inter hm_H0)]
    have hae_union : (ball (0 : E) R ∩ H0) ∪ (ball (0 : E) R ∩ Hneg) =ᵐ[volume] ball (0 : E) R := by
      refine ae_eq_set.2 ⟨measure_mono_null (fun y ⟨hy, hnot⟩ ↦
          False.elim (hnot (hy.elim And.left And.left))) measure_empty, ?_⟩
      have hsub : ball (0 : E) R \ ((ball (0 : E) R ∩ H0) ∪ (ball (0 : E) R ∩ Hneg)) ⊆ Hzero := by
        intro y ⟨hyB, hnot⟩
        rw [mem_ofPred_eq]
        rcases lt_trichotomy ⟪y, e⟫_ℝ 0 with hlt | heq0 | hgt
        · exact False.elim (hnot (Or.inr ⟨hyB, hlt⟩))
        · exact heq0
        · exact False.elim (hnot (Or.inl ⟨hyB, hgt⟩))
      exact measure_mono_null hsub (volume_hyperplane_ortho_eq_zero he)
    have hdisj : Disjoint (ball (0 : E) R ∩ H0) (ball (0 : E) R ∩ Hneg) :=
      Set.disjoint_left.2 fun y hypos hyneg ↦ by
        have h1 : 0 < ⟪y, e⟫_ℝ := hypos.2
        have h2 : ⟪y, e⟫_ℝ < 0 := hyneg.2
        linarith
    have hint_B : Integrable (calDiv (0 : E) 1) volume := integrable_calDiv (0 : E) one_pos
    have hsum : ∫ y in ball (0 : E) R, calDiv 0 1 y =
        (∫ y in ball (0 : E) R ∩ H0, calDiv 0 1 y) +
          ∫ y in ball (0 : E) R ∩ Hneg, calDiv 0 1 y := by
      rw [← setIntegral_congr_set hae_union,
        setIntegral_union hdisj (measurableSet_ball.inter hm_Hneg) hint_B.integrableOn
          hint_B.integrableOn]
    linarith
  set ωₙ := volume.real (ball (0 : E) 1)
  have hsd_diff :
      |(∫ y in ball w R ∩ H0, calDiv 0 1 y) - ∫ y in ball (0 : E) R ∩ H0, calDiv 0 1 y| ≤
        calDivBound n * (2 * (n : ℝ) * ωₙ * R ^ (n - 1) * ‖w‖) := by
    set A := ball w R ∩ H0
    set B := ball (0 : E) R ∩ H0
    have hmA : MeasurableSet A := measurableSet_ball.inter hm_H0
    have hmB : MeasurableSet B := measurableSet_ball.inter hm_H0
    have hint_f : Integrable (calDiv (0 : E) 1) volume := integrable_calDiv (0 : E) one_pos
    rw [← integral_indicator hmA, ← integral_indicator hmB,
      ← integral_sub (hint_f.indicator hmA) (hint_f.indicator hmB)]
    have hpt_le : ∀ y : E,
        |A.indicator (calDiv 0 1) y - B.indicator (calDiv 0 1) y| ≤
          (A ∆ B).indicator (fun _ ↦ calDivBound n) y := fun y ↦ by
      have hb := abs_calDiv_le (0 : E) one_pos y
      rw [div_one] at hb
      by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
      · have hn : y ∉ A ∆ B := by simp [Set.mem_symmDiff, hyA, hyB]
        simp [indicator_of_mem hyA, indicator_of_mem hyB, indicator_of_notMem hn]
      · have hm : y ∈ A ∆ B := Or.inl ⟨hyA, hyB⟩
        simpa [indicator_of_mem hyA, indicator_of_notMem hyB, indicator_of_mem hm] using hb
      · have hm : y ∈ A ∆ B := Or.inr ⟨hyB, hyA⟩
        simpa [indicator_of_notMem hyA, indicator_of_mem hyB, indicator_of_mem hm] using hb
      · have hn : y ∉ A ∆ B := by simp [Set.mem_symmDiff, hyA, hyB]
        simp [indicator_of_notMem hyA, indicator_of_notMem hyB, indicator_of_notMem hn]
    have hsd_sub : A ∆ B ⊆ ball w R ∆ ball (0 : E) R := fun y hy ↦ by
      rcases hy with ⟨⟨h1, hH⟩, h2⟩ | ⟨⟨h1, hH⟩, h2⟩
      · exact Or.inl ⟨h1, fun h0 ↦ h2 ⟨h0, hH⟩⟩
      · exact Or.inr ⟨h1, fun hw' ↦ h2 ⟨hw', hH⟩⟩
    have hBB_fin : volume (ball w R ∆ ball (0 : E) R) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩)
        ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
    have hAB_fin : volume (A ∆ B) ≠ ∞ := measure_ne_top_of_subset hsd_sub hBB_fin
    have hmAB : MeasurableSet (A ∆ B) := hmA.symmDiff hmB
    have hint_rhs : Integrable ((A ∆ B).indicator fun _ : E ↦ calDivBound n) volume :=
      (integrableOn_const hAB_fin).integrable_indicator hmAB
    calc |∫ y : E, (A.indicator (calDiv 0 1) y - B.indicator (calDiv 0 1) y)|
        ≤ ∫ y : E, |A.indicator (calDiv 0 1) y - B.indicator (calDiv 0 1) y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : E, (A ∆ B).indicator (fun _ ↦ calDivBound n) y :=
          integral_mono ((hint_f.indicator hmA).sub (hint_f.indicator hmB)).abs hint_rhs hpt_le
      _ = calDivBound n * volume.real (A ∆ B) := by
          rw [integral_indicator hmAB, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ calDivBound n * volume.real (ball w R ∆ ball (0 : E) R) :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsd_sub hBB_fin) (calDivBound_pos n).le
      _ ≤ calDivBound n * (2 * (n : ℝ) * ωₙ * R ^ (n - 1) * ‖w‖) := by
          have hb := measureReal_symmDiff_ball_le hn1 w 0 hR_pos.le
          rw [sub_zero] at hb
          exact mul_le_mul_of_nonneg_left hb (calDivBound_pos n).le
  have h0_sub' :
      |(∫ x in ball (0 : E) R, calDiv 0 1 x) - (n : ℝ) * ωₙ * R ^ (n - 1)| ≤
        calShiftConst n * |R - 1| * ((n : ℝ) * ωₙ * R ^ (n - 1)) := by
    have h0 := abs_setIntegral_calDiv_ball_sub_le hn (0 : E) (0 : E) one_pos hR_pos
      (by rw [div_one]; exact hR) (by simp)
    simp only [one_smul, add_zero, div_one, norm_zero] at h0
    have hsq_le : (R - 1) ^ 2 + (0 : ℝ) ^ 2 ≤ |R - 1| := by
      rw [← sq_abs (R - 1)]
      nlinarith [hR, abs_nonneg (R - 1)]
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq_le (calShiftConst_pos n).le) (by positivity)
  have hρ_pow : ρStar ^ (n - 1) * R ^ (n - 1) = ρ ^ (n - 1) := by
    rw [← mul_pow, ← hρ_eq]
  have htarget_eq :
      (1 / 2 : ℝ) * ((n : ℝ) * ωₙ * ρ ^ (n - 1)) =
        ρStar ^ (n - 1) * ((1 / 2 : ℝ) * ((n : ℝ) * ωₙ * R ^ (n - 1))) := by
    rw [← hρ_pow]; ring
  rw [htarget_eq, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hρStar.le _)]
  set Iw := ∫ y in ball w R ∩ H0, calDiv 0 1 y
  set I0h := ∫ y in ball (0 : E) R ∩ H0, calDiv 0 1 y
  set I0f := ∫ y in ball (0 : E) R, calDiv 0 1 y
  set B0 := (n : ℝ) * ωₙ * R ^ (n - 1)
  have hB0_nn : 0 ≤ B0 := by positivity
  have htri : |Iw - (1 / 2 : ℝ) * B0| ≤ |Iw - I0h| + (1 / 2 : ℝ) * |I0f - B0| := by
    have hid : Iw - (1 / 2 : ℝ) * B0 = (Iw - I0h) + (1 / 2 : ℝ) * (I0f - B0) := by
      rw [hhalf_zero]; ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hcomb : |Iw - (1 / 2 : ℝ) * B0| ≤ calHalfConst n * (|R - 1| + ‖w‖) * B0 := by
    unfold calHalfConst
    unfold calShiftConst at h0_sub'
    have hdb_pos := calDivBound_pos n
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : calDivBound n * (2 * (n : ℝ) * ωₙ * R ^ (n - 1) * ‖w‖) ≤
        4 * ((n : ℝ) + 4) * (calDivBound n + 1) * ‖w‖ * B0 := by
      dsimp only [B0]
      have hcoef : 2 * calDivBound n ≤ 4 * ((n : ℝ) + 4) * (calDivBound n + 1) := by
        nlinarith [hdb_pos, hn_nn]
      calc calDivBound n * (2 * (n : ℝ) * ωₙ * R ^ (n - 1) * ‖w‖)
          = (2 * calDivBound n) * (‖w‖ * ((n : ℝ) * ωₙ * R ^ (n - 1))) := by ring
        _ ≤ (4 * ((n : ℝ) + 4) * (calDivBound n + 1)) *
              (‖w‖ * ((n : ℝ) * ωₙ * R ^ (n - 1))) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg (norm_nonneg w) hB0_nn)
        _ = 4 * ((n : ℝ) + 4) * (calDivBound n + 1) * ‖w‖ * ((n : ℝ) * ωₙ * R ^ (n - 1)) := by
            ring
    have h2 : (1 / 2 : ℝ) * (4 * ((n : ℝ) + 4) * |R - 1| * B0) ≤
        4 * ((n : ℝ) + 4) * (calDivBound n + 1) * |R - 1| * B0 := by
      have hcoef : (1 / 2 : ℝ) * (4 * ((n : ℝ) + 4)) ≤
          4 * ((n : ℝ) + 4) * (calDivBound n + 1) := by nlinarith [hdb_pos, hn_nn]
      calc (1 / 2 : ℝ) * (4 * ((n : ℝ) + 4) * |R - 1| * B0)
          = ((1 / 2 : ℝ) * (4 * ((n : ℝ) + 4))) * (|R - 1| * B0) := by ring
        _ ≤ (4 * ((n : ℝ) + 4) * (calDivBound n + 1)) * (|R - 1| * B0) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg (abs_nonneg _) hB0_nn)
        _ = 4 * ((n : ℝ) + 4) * (calDivBound n + 1) * |R - 1| * B0 := by ring
    linarith [htri, hsd_diff, h0_sub', h1, h2]
  calc ρStar ^ (n - 1) * |Iw - (1 / 2 : ℝ) * B0|
      ≤ ρStar ^ (n - 1) * (calHalfConst n * (|R - 1| + ‖w‖) * B0) :=
        mul_le_mul_of_nonneg_left hcomb (pow_nonneg hρStar.le _)
    _ = calHalfConst n * (|R - 1| + ‖w‖) * ((n : ℝ) * ωₙ * ρ ^ (n - 1)) := by
          dsimp only [B0]; rw [← hρ_pow]; ring

end PaperLib.Analysis.Sobolev

end
