/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PlanarEuler.DiskBiotSavart

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Kiselev–Šverák key lemma and polar-sector integral bounds on the tangent disk

Unconditional, pure-proof under standard Lean axioms of the Kiselev–Šverák key lemma decomposing
the Biot–Savart velocity
on `D = B₁(i)` for odd bounded vorticity into the leading hyperbolic saddle integral over
`Q(x) = D⁺ ∩ ([x₁, ∞) × [x₂, ∞))` plus a uniformly bounded remainder on each sector `D₁^γ` and
`D₂^γ`, together with polar-sector integrals, logarithmic upper bounds, and measure-defect bounds.

## Main declarations

* `PlanarEuler.sectorX1`, `PlanarEuler.sectorX2`, `PlanarEuler.upperRightQuad`,
  `PlanarEuler.polarSector`, `PlanarEuler.ksIntegrand`, `PlanarEuler.ksMainIntegral`,
  `PlanarEuler.halfPlaneKernel`, `PlanarEuler.halfPlaneFoldedKernel`, `PlanarEuler.ksErrorConst`.
* `PlanarEuler.diskBiotSavartKernel_sub_halfPlaneKernel`,
  `PlanarEuler.diskBiotSavartFoldedKernel_sub_halfPlaneFoldedKernel`,
  `PlanarEuler.halfPlaneFoldedKernel_re`, `PlanarEuler.halfPlaneFoldedKernel_im`.
* `PlanarEuler.kiselev_sverak_u1`, `PlanarEuler.kiselev_sverak_u1_exists`,
  `PlanarEuler.kiselev_sverak_u2`, `PlanarEuler.kiselev_sverak_u2_exists`.
* `PlanarEuler.integral_ksIntegrand_upperRightQuad_le`,
  `PlanarEuler.abs_diskBiotSavart_re_le_log`.
* `PlanarEuler.ksIntegrand_polar_sector_integral`,
  `PlanarEuler.integral_ksIntegrand_sector_pi_div_six_pi_div_three`,
  `PlanarEuler.integral_ksIntegrand_sector_pi_div_six_pi_div_four`,
  `PlanarEuler.integral_ksIntegrand_wedge_ge`,
  `PlanarEuler.integral_ksIntegrand_rect_le`,
  `PlanarEuler.ksMainIntegral_ge_of_measure_defect`.
-/

public section

noncomputable section

namespace PlanarEuler

open Complex MeasureTheory Metric Set
open scoped Real ENNReal

/-! ### 1. Sectors, quadrants, integrand, half-plane kernels, and basic API -/

/-- The sector `D₁^γ = {x ∈ D⁺ | γ * x.im < x.re}` bounded away from the vertical axis. -/
def sectorX1 (γ : ℝ) : Set ℂ := {x ∈ diskUnitRight | γ * x.im < x.re}

/-- The sector `D₂^γ = {x ∈ D⁺ | γ * x.re < x.im}` bounded away from the horizontal axis. -/
def sectorX2 (γ : ℝ) : Set ℂ := {x ∈ diskUnitRight | γ * x.re < x.im}

/-- The upper-right quadrant intersection `Q(x) = D⁺ ∩ ([x.re, ∞) × [x.im, ∞))`. -/
def upperRightQuad (x : ℂ) : Set ℂ := {y ∈ diskUnitRight | x.re ≤ y.re ∧ x.im ≤ y.im}

/-- Closed polar sector `{y ∈ ℂ | r₁ ≤ ‖y‖ ≤ r₂ ∧ θ₁ ≤ y.arg ≤ θ₂}`. -/
def polarSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  {y : ℂ | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂ ∧ θ₁ ≤ y.arg ∧ y.arg ≤ θ₂}

/-- The Kiselev–Šverák kernel density `y₁ y₂ / |y|⁴`. -/
def ksIntegrand (y : ℂ) : ℝ := y.re * y.im / ‖y‖ ^ 4

/-- The leading Kiselev–Šverák integral `(4 / π) ∫_{Q(x)} (y₁ y₂ / |y|⁴) ω(y) dy`. -/
def ksMainIntegral (ω : ℂ → ℝ) (x : ℂ) : ℝ :=
  (4 / Real.pi) * ∫ y in upperRightQuad x, ksIntegrand y * ω y

/-- The flat upper-half-plane Dirichlet Biot–Savart kernel on `{y.im > 0}`. -/
def halfPlaneKernel (x y : ℂ) : ℂ :=
  -((Complex.I / (2 * Real.pi : ℂ)) * ((starRingEnd ℂ (x - y))⁻¹ - (starRingEnd ℂ x - y)⁻¹))

/-- The vertically folded flat upper-half-plane Biot–Savart kernel on the first quadrant. -/
def halfPlaneFoldedKernel (x y : ℂ) : ℂ :=
  halfPlaneKernel x y - halfPlaneKernel x (reflectVert y)

/-- Explicit error constant `C_γ = 56 (1 + γ⁻¹) + 1350` in the Kiselev–Šverák key lemma. -/
def ksErrorConst (γ : ℝ) : ℝ := 56 * (1 + γ⁻¹) + 1350

lemma sectorX1_def (γ : ℝ) : sectorX1 γ = {x ∈ diskUnitRight | γ * x.im < x.re} := by rfl

lemma sectorX2_def (γ : ℝ) : sectorX2 γ = {x ∈ diskUnitRight | γ * x.re < x.im} := by rfl

lemma upperRightQuad_def (x : ℂ) :
    upperRightQuad x = {y ∈ diskUnitRight | x.re ≤ y.re ∧ x.im ≤ y.im} := by rfl

lemma polarSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarSector r₁ r₂ θ₁ θ₂ = {y : ℂ | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂ ∧ θ₁ ≤ y.arg ∧ y.arg ≤ θ₂} := by rfl

lemma ksIntegrand_def (y : ℂ) : ksIntegrand y = y.re * y.im / ‖y‖ ^ 4 := by rfl

lemma ksMainIntegral_def (ω : ℂ → ℝ) (x : ℂ) :
    ksMainIntegral ω x = (4 / Real.pi) * ∫ y in upperRightQuad x, ksIntegrand y * ω y := by rfl

lemma halfPlaneKernel_def (x y : ℂ) :
    halfPlaneKernel x y = -((Complex.I / (2 * Real.pi : ℂ)) *
      ((starRingEnd ℂ (x - y))⁻¹ - (starRingEnd ℂ x - y)⁻¹)) := by rfl

lemma halfPlaneFoldedKernel_def (x y : ℂ) :
    halfPlaneFoldedKernel x y = halfPlaneKernel x y - halfPlaneKernel x (reflectVert y) := by rfl

lemma ksErrorConst_def (γ : ℝ) : ksErrorConst γ = 56 * (1 + γ⁻¹) + 1350 := by rfl

@[simp, grind =] lemma mem_sectorX1_iff {γ : ℝ} {x : ℂ} :
    x ∈ sectorX1 γ ↔ x ∈ diskUnitRight ∧ γ * x.im < x.re := by rfl

@[simp, grind =] lemma mem_sectorX2_iff {γ : ℝ} {x : ℂ} :
    x ∈ sectorX2 γ ↔ x ∈ diskUnitRight ∧ γ * x.re < x.im := by rfl

@[simp, grind =] lemma mem_upperRightQuad_iff {x y : ℂ} :
    y ∈ upperRightQuad x ↔ y ∈ diskUnitRight ∧ x.re ≤ y.re ∧ x.im ≤ y.im := by rfl

@[simp, grind =] lemma mem_polarSector_iff {r₁ r₂ θ₁ θ₂ : ℝ} {y : ℂ} :
    y ∈ polarSector r₁ r₂ θ₁ θ₂ ↔ r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂ ∧ θ₁ ≤ y.arg ∧ y.arg ≤ θ₂ := by rfl

lemma ksErrorConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < ksErrorConst γ := by
  rw [ksErrorConst_def]; positivity

lemma measurableSet_sectorX1 (γ : ℝ) : MeasurableSet (sectorX1 γ) :=
  measurableSet_diskUnitRight.inter
    (isOpen_lt (continuous_const.mul Complex.continuous_im) Complex.continuous_re).measurableSet

lemma measurableSet_sectorX2 (γ : ℝ) : MeasurableSet (sectorX2 γ) :=
  measurableSet_diskUnitRight.inter
    (isOpen_lt (continuous_const.mul Complex.continuous_re) Complex.continuous_im).measurableSet

lemma measurableSet_upperRightQuad (x : ℂ) : MeasurableSet (upperRightQuad x) :=
  measurableSet_diskUnitRight.inter
    ((isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet)

lemma measurableSet_polarSector (r₁ r₂ θ₁ θ₂ : ℝ) : MeasurableSet (polarSector r₁ r₂ θ₁ θ₂) := by
  rw [show polarSector r₁ r₂ θ₁ θ₂ =
      {y : ℂ | r₁ ≤ ‖y‖} ∩ {y : ℂ | ‖y‖ ≤ r₂} ∩ {y : ℂ | θ₁ ≤ y.arg} ∩ {y : ℂ | y.arg ≤ θ₂}
    by ext y; simp [and_assoc]]
  exact (((isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet).inter
    (Complex.measurable_arg measurableSet_Ici)).inter (Complex.measurable_arg measurableSet_Iic)

lemma measurable_ksIntegrand : Measurable ksIntegrand :=
  (Complex.continuous_re.measurable.mul Complex.continuous_im.measurable).div
    (continuous_norm.measurable.pow_const 4)

lemma ksIntegrand_nonneg {y : ℂ} (h1 : 0 ≤ y.re) (h2 : 0 ≤ y.im) : 0 ≤ ksIntegrand y := by
  rw [ksIntegrand_def]; positivity

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma ksIntegrand_le_inv_two_norm_sq (y : ℂ) : ksIntegrand y ≤ (2 * ‖y‖ ^ 2)⁻¹ := by
  rw [ksIntegrand_def]; by_cases hy : y = 0; · simp [hy]
  have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy; have hnsq := norm_sq_eq_re_sq_add_im_sq y
  rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hnp 4) (by positivity)]
  nlinarith [sq_nonneg (y.re - y.im), sq_pos_of_pos hnp]

private lemma mem_diskUnit_of_right {x : ℂ} (hx : x ∈ diskUnitRight) : x ∈ diskUnit :=
  (mem_diskUnitRight_iff.mp hx).1

private lemma re_pos_of_right {x : ℂ} (hx : x ∈ diskUnitRight) : 0 < x.re :=
  (mem_diskUnitRight_iff.mp hx).2

private lemma volume_diskUnit_lt_top : volume diskUnit < ⊤ := by
  rw [diskUnit_def]; exact measure_ball_lt_top

private lemma mem_diskUnit_of_norm_sq_lt {y : ℂ} (h : ‖y‖ ^ 2 < 2 * y.im) : y ∈ diskUnit := by
  rw [mem_diskUnit_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_sq_eq_re_sq_add_im_sq]
  have := norm_sq_eq_re_sq_add_im_sq y
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]; linarith

private lemma norm_lt_two_of_mem_diskUnit {y : ℂ} (hy : y ∈ diskUnit) : ‖y‖ < 2 := by
  have htri := norm_add_le (y - Complex.I) Complex.I
  rw [sub_add_cancel, Complex.norm_I] at htri; linarith [mem_diskUnit_iff.mp hy]

private lemma im_pos_of_mem_diskUnit {y : ℂ} (hy : y ∈ diskUnit) : 0 < y.im := by
  have h1 : ‖y - Complex.I‖ ^ 2 < 1 := by
    nlinarith [mem_diskUnit_iff.mp hy, norm_nonneg (y - Complex.I)]
  rw [norm_sq_eq_re_sq_add_im_sq] at h1
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at h1
  nlinarith [sq_nonneg y.re, sq_nonneg y.im]

private lemma im_pos_of_right {x : ℂ} (hx : x ∈ diskUnitRight) : 0 < x.im :=
  im_pos_of_mem_diskUnit (mem_diskUnit_of_right hx)

private lemma norm_pos_of_right {x : ℂ} (hx : x ∈ diskUnitRight) : 0 < ‖x‖ :=
  norm_pos_iff.mpr fun h ↦ by simpa [h] using re_pos_of_right hx

private lemma norm_le_of_mem_upperRightQuad {x y : ℂ} (hx : x ∈ diskUnitRight)
    (hy : y ∈ upperRightQuad x) : ‖x‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_sq_add_im_sq,
    norm_sq_eq_re_sq_add_im_sq]
  nlinarith [re_pos_of_right hx, im_pos_of_right hx, hy.2.1, hy.2.2]

private lemma norm_le_add_re_im {x : ℂ} (h1 : 0 ≤ x.re) (h2 : 0 ≤ x.im) : ‖x‖ ≤ x.re + x.im := by
  have := norm_sq_eq_re_sq_add_im_sq x; nlinarith [norm_nonneg x]

/-! ### 2. Exact complex decomposition and half-plane coordinate identities -/

private def diskRemainder (x y : ℂ) : ℂ :=
  (Complex.I * starRingEnd ℂ x * (Complex.I * y + (y - Complex.I) * (starRingEnd ℂ x - y))) /
    (((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) * (starRingEnd ℂ x - y))

private lemma reflected_diff_add_I {x y : ℂ}
    (h1 : (y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1 ≠ 0)
    (h2 : starRingEnd ℂ x - y ≠ 0) :
    (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) -
      (starRingEnd ℂ x - y)⁻¹ + Complex.I = diskRemainder x y := by
  rw [diskRemainder, inv_eq_one_div]; field_simp [h1, h2]
  simp only [map_sub, Complex.conj_I, sub_neg_eq_add]; ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

/-- Exact complex difference between `diskBiotSavartKernel` and `halfPlaneKernel`. -/
theorem diskBiotSavartKernel_sub_halfPlaneKernel (x y : ℂ) :
    diskBiotSavartKernel x y - halfPlaneKernel x y =
      (Complex.I / (2 * Real.pi : ℂ)) *
        ((y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) -
          (starRingEnd ℂ x - y)⁻¹) := by
  rw [diskBiotSavartKernel_def, halfPlaneKernel_def]; ring

/-- Exact cancellation of the constant `-I` term in the folded disk-minus-half-plane kernel. -/
theorem diskBiotSavartFoldedKernel_sub_halfPlaneFoldedKernel {x y : ℂ}
    (h1 : (y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1 ≠ 0)
    (h2 : starRingEnd ℂ x - y ≠ 0)
    (h3 : (reflectVert y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1 ≠ 0)
    (h4 : starRingEnd ℂ x - reflectVert y ≠ 0) :
    diskBiotSavartFoldedKernel x y - halfPlaneFoldedKernel x y =
      (Complex.I / (2 * Real.pi : ℂ)) *
        ((Complex.I * starRingEnd ℂ x *
            (Complex.I * y + (y - Complex.I) * (starRingEnd ℂ x - y))) /
          (((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) * (starRingEnd ℂ x - y)) -
         (Complex.I * starRingEnd ℂ x *
            (Complex.I * reflectVert y +
              (reflectVert y - Complex.I) * (starRingEnd ℂ x - reflectVert y))) /
          (((reflectVert y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) *
            (starRingEnd ℂ x - reflectVert y))) := by
  rw [diskBiotSavartFoldedKernel_def, halfPlaneFoldedKernel_def, sub_sub_sub_comm,
    diskBiotSavartKernel_sub_halfPlaneKernel, diskBiotSavartKernel_sub_halfPlaneKernel, ← mul_sub]
  congr 1; have ha := reflected_diff_add_I h1 h2; have hb := reflected_diff_add_I h3 h4
  simp only [diskRemainder] at ha hb; linear_combination ha - hb

private lemma norm_sub_ge_half {a b : ℂ} (h : 2 * ‖a‖ < ‖b‖) : ‖b‖ / 2 ≤ ‖a - b‖ := by
  have := norm_add_le (b - a) a; rw [sub_add_cancel, norm_sub_rev] at this; linarith

private lemma norm_diskRemainder_le {x y : ℂ}
    (hx : x ∈ diskUnitClosed) (hy : y ∈ diskUnitClosed) (hfar : 2 * ‖x‖ < ‖y‖) :
    ‖diskRemainder x y‖ ≤ 10 * ‖x‖ / ‖y‖ := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hfar
  have hd1 := (norm_sub_ge_half hfar).trans (norm_sub_le_norm_kelvinDenom hx hy)
  have hd2 : ‖y‖ / 2 ≤ ‖starRingEnd ℂ x - y‖ := norm_sub_ge_half (by rwa [Complex.norm_conj])
  have hsum : ‖starRingEnd ℂ x - y‖ ≤ 3 / 2 * ‖y‖ := by
    have := norm_sub_le (starRingEnd ℂ x) y; rw [Complex.norm_conj] at this; linarith
  have hnum : ‖Complex.I * y + (y - Complex.I) * (starRingEnd ℂ x - y)‖ ≤ 5 / 2 * ‖y‖ :=
    (norm_add_le _ _).trans <| by
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
      nlinarith [mem_diskUnitClosed_iff.mp hy, norm_nonneg (y - Complex.I),
        norm_nonneg (starRingEnd ℂ x - y)]
  rw [diskRemainder, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj,
    norm_mul]
  calc _ ≤ ‖x‖ * (5 / 2 * ‖y‖) / ((‖y‖ / 2) * (‖y‖ / 2)) := by gcongr
    _ = 10 * ‖x‖ / ‖y‖ := by field_simp [hy_pos.ne']; ring

private lemma norm_diskBiotSavartFoldedKernel_sub_halfPlane_le {x y : ℂ}
    (hx : x ∈ diskUnitClosed) (hy : y ∈ diskUnitClosed) (hfar : 2 * ‖x‖ < ‖y‖) :
    ‖diskBiotSavartFoldedKernel x y - halfPlaneFoldedKernel x y‖ ≤
      10 * ‖x‖ / (Real.pi * ‖y‖) := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hfar
  have hyr : reflectVert y ∈ diskUnitClosed := mem_diskUnitClosed_reflectVert.mpr hy
  have hfarr : 2 * ‖x‖ < ‖reflectVert y‖ := by rwa [norm_reflectVert]
  have hne : ∀ {z : ℂ}, z ∈ diskUnitClosed → 2 * ‖x‖ < ‖z‖ →
      (z - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1 ≠ 0 ∧ starRingEnd ℂ x - z ≠ 0 :=
    fun hz hfz ↦ ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith [norm_nonneg x])
        ((norm_sub_ge_half hfz).trans (norm_sub_le_norm_kelvinDenom hx hz))),
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith [norm_nonneg x])
        (norm_sub_ge_half (by rwa [Complex.norm_conj])))⟩
  obtain ⟨h1, h2⟩ := hne hy hfar; obtain ⟨h3, h4⟩ := hne hyr hfarr
  rw [diskBiotSavartFoldedKernel_sub_halfPlaneFoldedKernel h1 h2 h3 h4, norm_mul, norm_div,
    Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hr2 := norm_diskRemainder_le hx hyr hfarr; rw [norm_reflectVert] at hr2
  have htri : ‖diskRemainder x y - diskRemainder x (reflectVert y)‖ ≤ 20 * ‖x‖ / ‖y‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_diskRemainder_le hx hy hfar) hr2).trans_eq (by ring))
  calc 1 / (2 * Real.pi) * ‖diskRemainder x y - diskRemainder x (reflectVert y)‖
      ≤ 1 / (2 * Real.pi) * (20 * ‖x‖ / ‖y‖) := by gcongr
    _ = 10 * ‖x‖ / (Real.pi * ‖y‖) := by field_simp [Real.pi_ne_zero, hy_pos.ne']; ring

private lemma halfPlaneKernel_eq (x y : ℂ) :
    halfPlaneKernel x y = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ((-Complex.I) * ((x - y) * (((‖x - y‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) -
        (x - starRingEnd ℂ y) * (((‖starRingEnd ℂ x - y‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))) := by
  have hinv : ∀ z : ℂ, (starRingEnd ℂ z)⁻¹ = z / ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    by_cases hz : z = 0; · simp [hz]
    · rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, div_mul_cancel_left₀ hz]
  have hinv2 := hinv (x - starRingEnd ℂ y); simp only [map_sub, Complex.conj_conj] at hinv2
  rw [← Complex.norm_conj (x - starRingEnd ℂ y)] at hinv2
  simp only [map_sub, Complex.conj_conj] at hinv2
  rw [halfPlaneKernel_def, hinv (x - y), hinv2]; push_cast; ring

private lemma halfPlaneKernel_re (x y : ℂ) :
    (halfPlaneKernel x y).re = (2 * Real.pi)⁻¹ *
      ((x.im - y.im) / ‖x - y‖ ^ 2 - (x.im + y.im) / ‖starRingEnd ℂ x - y‖ ^ 2) := by
  rw [halfPlaneKernel_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, zero_sub, neg_mul, one_mul,
    Complex.sub_im, Complex.mul_im, Complex.conj_im, sub_neg_eq_add, div_eq_mul_inv]; ring

private lemma halfPlaneKernel_im (x y : ℂ) :
    (halfPlaneKernel x y).im = (2 * Real.pi)⁻¹ *
      (-(x.re - y.re) / ‖x - y‖ ^ 2 + (x.re - y.re) / ‖starRingEnd ℂ x - y‖ ^ 2) := by
  rw [halfPlaneKernel_eq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_mul, one_mul,
    Complex.sub_re, Complex.mul_re, Complex.conj_re, div_eq_mul_inv]; ring

/-- Exact coordinate formula for the horizontal component of `halfPlaneFoldedKernel`. -/
theorem halfPlaneFoldedKernel_re {x y : ℂ}
    (h1 : x - y ≠ 0) (h2 : starRingEnd ℂ x - y ≠ 0)
    (h3 : x - reflectVert y ≠ 0) (h4 : starRingEnd ℂ x - reflectVert y ≠ 0) :
    (halfPlaneFoldedKernel x y).re = (2 * x.re * y.re / Real.pi) *
      ((x.im - y.im) / (‖x - y‖ ^ 2 * ‖x - reflectVert y‖ ^ 2) -
        (x.im + y.im) / (‖starRingEnd ℂ x - y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2)) := by
  have hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ^ 2 ≠ 0 := fun _ hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h13 : ‖x - reflectVert y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * x.re * y.re := by
    simp only [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im, reflectVert_re,
      reflectVert_im]; ring
  have h24 : ‖starRingEnd ℂ x - reflectVert y‖ ^ 2 - ‖starRingEnd ℂ x - y‖ ^ 2 =
      4 * x.re * y.re := by
    simp only [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, reflectVert_re, reflectVert_im]; ring
  rw [halfPlaneFoldedKernel_def, Complex.sub_re, halfPlaneKernel_re, halfPlaneKernel_re,
    reflectVert_im]; field_simp [Real.pi_ne_zero, hd _ h1, hd _ h2, hd _ h3, hd _ h4]
  linear_combination
    (x.im - y.im) * ‖starRingEnd ℂ x - y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2 * h13 -
    (x.im + y.im) * ‖x - y‖ ^ 2 * ‖x - reflectVert y‖ ^ 2 * h24

/-- Exact coordinate formula for the vertical component of `halfPlaneFoldedKernel`. -/
theorem halfPlaneFoldedKernel_im {x y : ℂ}
    (h1 : x - y ≠ 0) (h2 : starRingEnd ℂ x - y ≠ 0)
    (h3 : x - reflectVert y ≠ 0) (h4 : starRingEnd ℂ x - reflectVert y ≠ 0) :
    (halfPlaneFoldedKernel x y).im = (2 * x.im * y.im / Real.pi) *
      ((y.re - x.re) / (‖x - y‖ ^ 2 * ‖starRingEnd ℂ x - y‖ ^ 2) +
        (y.re + x.re) / (‖x - reflectVert y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2)) := by
  have hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ^ 2 ≠ 0 := fun _ hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h12 : ‖starRingEnd ℂ x - y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * x.im * y.im := by
    simp only [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]; ring
  have h34 : ‖starRingEnd ℂ x - reflectVert y‖ ^ 2 - ‖x - reflectVert y‖ ^ 2 =
      4 * x.im * y.im := by
    simp only [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, reflectVert_re, reflectVert_im]; ring
  rw [halfPlaneFoldedKernel_def, Complex.sub_im, halfPlaneKernel_im, halfPlaneKernel_im,
    reflectVert_re]; field_simp [Real.pi_ne_zero, hd _ h1, hd _ h2, hd _ h3, hd _ h4]
  linear_combination
    (y.re - x.re) * ‖x - reflectVert y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2 * h12 +
    (y.re + x.re) * ‖x - y‖ ^ 2 * ‖starRingEnd ℂ x - y‖ ^ 2 * h34

private lemma abs_add_div_mul_sub_div_pow_four_le {u v a b s r : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hu : |u| ≤ s) (hv : |v| ≤ r)
    (ha_lo : r ^ 2 / 4 ≤ a) (hb_lo : r ^ 2 / 4 ≤ b) (ha_hi : a ≤ 3 * r ^ 2)
    (ha_diff : |a - r ^ 2| ≤ 5 * s * r) (hb_diff : |b - r ^ 2| ≤ 5 * s * r) :
    |(v + u) / (a * b) - v / r ^ 4| ≤ 336 * s / r ^ 4 := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) ha_lo
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  have h1 : |u / (a * b)| ≤ 16 * s / r ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos ha hb)]
    exact (div_le_div₀ hs hu (by positivity)
      (mul_le_mul ha_lo hb_lo (by positivity) ha.le)).trans_eq (by field_simp [hr.ne']; ring)
  have hnum : |(r ^ 2 - a) * r ^ 2 + a * (r ^ 2 - b)| ≤ 20 * s * r ^ 3 :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_sub_comm (r ^ 2) a, abs_sub_comm (r ^ 2) b,
        abs_of_pos (sq_pos_of_pos hr), abs_of_pos ha]
      calc _ ≤ (5 * s * r) * r ^ 2 + (3 * r ^ 2) * (5 * s * r) := by gcongr
        _ = 20 * s * r ^ 3 := by ring
  have h2 : |v * ((r ^ 2 - a) * r ^ 2 + a * (r ^ 2 - b)) / (a * b * r ^ 4)| ≤ 320 * s / r ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos ha hb) (pow_pos hr 4))]
    calc _ ≤ r * (20 * s * r ^ 3) / ((r ^ 2 / 4) * (r ^ 2 / 4) * r ^ 4) := by gcongr
      _ = 320 * s / r ^ 4 := by field_simp [hr.ne']; ring
  rw [show (v + u) / (a * b) - v / r ^ 4 =
      u / (a * b) + v * ((r ^ 2 - a) * r ^ 2 + a * (r ^ 2 - b)) / (a * b * r ^ 4) by
    field_simp [ha.ne', hb.ne', hr.ne']; ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma dist_sq_bound_of_far {a b x y : ℂ} (ha : ‖a‖ = ‖x‖) (hb : ‖b‖ = ‖y‖)
    (hfar : 2 * ‖x‖ < ‖y‖) :
    ‖y‖ ^ 2 / 4 ≤ ‖a - b‖ ^ 2 ∧ ‖a - b‖ ^ 2 ≤ 3 * ‖y‖ ^ 2 ∧
      |‖a - b‖ ^ 2 - ‖y‖ ^ 2| ≤ 5 * ‖x‖ * ‖y‖ ∧ a - b ≠ 0 := by
  have hlo : ‖y‖ / 2 ≤ ‖a - b‖ := by
    have := norm_sub_ge_half (a := a) (b := b) (by rwa [ha, hb]); rwa [hb] at this
  have hhi : ‖a - b‖ ≤ 3 / 2 * ‖y‖ := by linarith [norm_sub_le a b]
  have hdiff : |‖a - b‖ - ‖b‖| ≤ ‖a‖ := abs_sub_le_iff.mpr
    ⟨by linarith [norm_sub_le a b],
     by have := norm_add_le (b - a) a; rw [sub_add_cancel, norm_sub_rev] at this; linarith⟩
  refine ⟨by nlinarith, by nlinarith [norm_nonneg (a - b)], ?_,
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith [norm_nonneg x]) hlo)⟩
  rw [show ‖a - b‖ ^ 2 - ‖y‖ ^ 2 = (‖a - b‖ - ‖b‖) * (‖a - b‖ + ‖b‖) by rw [hb]; ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc _ ≤ ‖a‖ * (3 / 2 * ‖y‖ + ‖y‖) := by gcongr; rw [hb]
    _ ≤ 5 * ‖x‖ * ‖y‖ := by rw [ha]; nlinarith [norm_nonneg x, norm_nonneg y]

private lemma halfPlane_two_term_err_le {x y : ℂ} {xj yj u₁ u₂ v₁ v₂ : ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ}
    (hxj : 0 ≤ xj) (hyj_n : yj ≤ ‖y‖) (hfar : 2 * ‖x‖ < ‖y‖)
    (hu₁ : |u₁| ≤ ‖x‖) (hu₂ : |u₂| ≤ ‖x‖) (hv₁ : |v₁| ≤ ‖y‖) (hv₂ : |v₂| ≤ ‖y‖)
    (hn₁ : ‖a₁‖ = ‖x‖ ∧ ‖b₁‖ = ‖y‖) (hn₂ : ‖a₂‖ = ‖x‖ ∧ ‖b₂‖ = ‖y‖)
    (hn₃ : ‖a₃‖ = ‖x‖ ∧ ‖b₃‖ = ‖y‖) (hn₄ : ‖a₄‖ = ‖x‖ ∧ ‖b₄‖ = ‖y‖) :
    (2 * xj * yj / Real.pi) *
      |((v₁ + u₁) / (‖a₁ - b₁‖ ^ 2 * ‖a₂ - b₂‖ ^ 2) - v₁ / ‖y‖ ^ 4) +
        ((v₂ + u₂) / (‖a₃ - b₃‖ ^ 2 * ‖a₄ - b₄‖ ^ 2) - v₂ / ‖y‖ ^ 4)| ≤
      (1344 / Real.pi) * xj * (‖x‖ / ‖y‖ ^ 3) := by
  have hy_pos : 0 < ‖y‖ := by linarith [norm_nonneg x]
  obtain ⟨h1lo, h1hi, h1d, _⟩ := dist_sq_bound_of_far hn₁.1 hn₁.2 hfar
  obtain ⟨h2lo, _, h2d, _⟩ := dist_sq_bound_of_far hn₂.1 hn₂.2 hfar
  obtain ⟨h3lo, h3hi, h3d, _⟩ := dist_sq_bound_of_far hn₃.1 hn₃.2 hfar
  obtain ⟨h4lo, _, h4d, _⟩ := dist_sq_bound_of_far hn₄.1 hn₄.2 hfar
  have hsum := (abs_add_le _ _).trans (add_le_add
    (abs_add_div_mul_sub_div_pow_four_le hy_pos (norm_nonneg x) hu₁ hv₁ h1lo h2lo h1hi h1d h2d)
    (abs_add_div_mul_sub_div_pow_four_le hy_pos (norm_nonneg x) hu₂ hv₂ h3lo h4lo h3hi h3d h4d))
  calc _ ≤ (2 * xj * ‖y‖ / Real.pi) * (336 * ‖x‖ / ‖y‖ ^ 4 + 336 * ‖x‖ / ‖y‖ ^ 4) := by gcongr
    _ = (1344 / Real.pi) * xj * (‖x‖ / ‖y‖ ^ 3) := by
        field_simp [Real.pi_ne_zero, hy_pos.ne']; ring

private lemma abs_halfPlaneFoldedKernel_re_add_le {x y : ℂ}
    (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) (hfar : 2 * ‖x‖ < ‖y‖) :
    |(halfPlaneFoldedKernel x y).re + (4 / Real.pi) * x.re * ksIntegrand y| ≤
      (1344 / Real.pi) * x.re * (‖x‖ / ‖y‖ ^ 3) := by
  rw [halfPlaneFoldedKernel_re (dist_sq_bound_of_far rfl rfl hfar).2.2.2
      (dist_sq_bound_of_far (Complex.norm_conj x) rfl hfar).2.2.2
      (dist_sq_bound_of_far rfl (norm_reflectVert y) hfar).2.2.2
      (dist_sq_bound_of_far (Complex.norm_conj x) (norm_reflectVert y) hfar).2.2.2,
    ksIntegrand_def,
    show (2 * x.re * y.re / Real.pi) *
        ((x.im - y.im) / (‖x - y‖ ^ 2 * ‖x - reflectVert y‖ ^ 2) - (x.im + y.im) /
          (‖starRingEnd ℂ x - y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2)) +
        (4 / Real.pi) * x.re * (y.re * y.im / ‖y‖ ^ 4) =
      (2 * x.re * y.re / Real.pi) *
        (((-y.im + x.im) / (‖x - y‖ ^ 2 * ‖x - reflectVert y‖ ^ 2) - -y.im / ‖y‖ ^ 4) +
          ((-y.im + -x.im) /
            (‖starRingEnd ℂ x - y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2) -
            -y.im / ‖y‖ ^ 4)) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact halfPlane_two_term_err_le hx ((le_abs_self _).trans (Complex.abs_re_le_norm y)) hfar
    (Complex.abs_im_le_norm x) (by rw [abs_neg]; exact Complex.abs_im_le_norm x)
    (by rw [abs_neg]; exact Complex.abs_im_le_norm y)
    (by rw [abs_neg]; exact Complex.abs_im_le_norm y)
    ⟨rfl, rfl⟩ ⟨rfl, norm_reflectVert y⟩ ⟨Complex.norm_conj x, rfl⟩
    ⟨Complex.norm_conj x, norm_reflectVert y⟩

private lemma abs_halfPlaneFoldedKernel_im_sub_le {x y : ℂ}
    (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) (hfar : 2 * ‖x‖ < ‖y‖) :
    |(halfPlaneFoldedKernel x y).im - (4 / Real.pi) * x.im * ksIntegrand y| ≤
      (1344 / Real.pi) * x.im * (‖x‖ / ‖y‖ ^ 3) := by
  rw [halfPlaneFoldedKernel_im (dist_sq_bound_of_far rfl rfl hfar).2.2.2
      (dist_sq_bound_of_far (Complex.norm_conj x) rfl hfar).2.2.2
      (dist_sq_bound_of_far rfl (norm_reflectVert y) hfar).2.2.2
      (dist_sq_bound_of_far (Complex.norm_conj x) (norm_reflectVert y) hfar).2.2.2,
    ksIntegrand_def,
    show (2 * x.im * y.im / Real.pi) *
        ((y.re - x.re) / (‖x - y‖ ^ 2 * ‖starRingEnd ℂ x - y‖ ^ 2) + (y.re + x.re) /
          (‖x - reflectVert y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2)) -
        (4 / Real.pi) * x.im * (y.re * y.im / ‖y‖ ^ 4) =
      (2 * x.im * y.im / Real.pi) *
        (((y.re + -x.re) / (‖x - y‖ ^ 2 * ‖starRingEnd ℂ x - y‖ ^ 2) - y.re / ‖y‖ ^ 4) +
          ((y.re + x.re) /
            (‖x - reflectVert y‖ ^ 2 * ‖starRingEnd ℂ x - reflectVert y‖ ^ 2) -
            y.re / ‖y‖ ^ 4)) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact halfPlane_two_term_err_le hx ((le_abs_self _).trans (Complex.abs_im_le_norm y)) hfar
    (by rw [abs_neg]; exact Complex.abs_re_le_norm x) (Complex.abs_re_le_norm x)
    (Complex.abs_re_le_norm y) (Complex.abs_re_le_norm y)
    ⟨rfl, rfl⟩ ⟨Complex.norm_conj x, rfl⟩ ⟨rfl, norm_reflectVert y⟩
    ⟨Complex.norm_conj x, norm_reflectVert y⟩

/-! ### 3. Radial, Fubini, and folded-operator integral helpers -/

private lemma lintegral_radial_set_zero {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in {z : ℂ | ‖z‖ ∈ s}, g ‖z‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in s, ENNReal.ofReal r * g r := by
  have hs' : MeasurableSet {z : ℂ | ‖z‖ ∈ s} := continuous_norm.measurable hs
  rw [← lintegral_indicator hs', ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      {z : ℂ | ‖z‖ ∈ s}.indicator (fun z ↦ g ‖z‖) (Complex.polarCoord.symm p) =
      ∫⁻ p in polarCoord.target,
        (s ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun p ↦ ENNReal.ofReal p.1 * g p.1) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases hm : p.1 ∈ s
    · rw [Set.indicator_of_mem (show Complex.polarCoord.symm p ∈ _ by change ‖_‖ ∈ s; rwa [hn]),
        Set.indicator_of_mem (⟨hm, hp.2⟩ : p ∈ s ×ˢ _), hn, smul_eq_mul]
    · rw [Set.indicator_of_notMem (show Complex.polarCoord.symm p ∉ _ by change ‖_‖ ∉ s; rwa [hn]),
        Set.indicator_of_notMem (fun h : p ∈ s ×ˢ _ ↦ hm h.1), smul_zero]
  have hsub : s ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := Set.prod_mono hpos Subset.rfl
  rw [hcongr, lintegral_indicator (hs.prod measurableSet_Ioo),
    Measure.restrict_restrict (hs.prod measurableSet_Ioo), Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g p.1)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul]
  rw [lintegral_mul_const (f := fun r ↦ ENNReal.ofReal r * g r) _
    (ENNReal.measurable_ofReal.mul hg), mul_comm]

private lemma volume_sphere_zero_eq_zero (R : ℝ) : volume ({y : ℂ | ‖y‖ = R}) = 0 := by
  simpa [Metric.sphere, dist_eq_norm] using Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) R

private lemma integrableOn_and_integral_of_lintegral {s : Set ℂ} {f : ℂ → ℝ} {c : ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ z, 0 ≤ f z) (hc : 0 ≤ c)
    (hlint : ∫⁻ z in s, ENNReal.ofReal (f z) = ENNReal.ofReal c) :
    IntegrableOn f s volume ∧ ∫ z in s, f z = c :=
  ⟨⟨hf_m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn), hlint]; exact ENNReal.ofReal_lt_top⟩,
   by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_m.aestronglyMeasurable,
        hlint, ENNReal.toReal_ofReal hc]⟩

private lemma inv_norm_sub_ball_spec (x : ℂ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖⁻¹) (Metric.ball x R) volume ∧
      ∫ y in Metric.ball x R, ‖x - y‖⁻¹ = 2 * Real.pi * R := by
  have hae : Metric.ball (0 : ℂ) R =ᵐ[volume] {z : ℂ | ‖z‖ ∈ Set.Ioo (0 : ℝ) R} := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (t := {0}) (fun z ⟨h1, h2⟩ ↦ by
        by_contra hz; exact h2 ⟨norm_pos_iff.mpr hz, by simpa [Metric.mem_ball] using h1⟩)
      (by simp), measure_mono_null (t := ∅)
      (fun _ ⟨h1, h2⟩ ↦ h2 (by simpa [Metric.mem_ball] using h1.2)) (by simp)⟩
  have h0 := integrableOn_and_integral_of_lintegral (f := fun z : ℂ ↦ ‖z‖⁻¹)
    (s := Metric.ball (0 : ℂ) R) (c := 2 * Real.pi * R)
    (measurable_inv.comp continuous_norm.measurable) (fun z ↦ inv_nonneg.mpr (norm_nonneg z))
    (by positivity) (by
      rw [setLIntegral_congr hae, lintegral_radial_set_zero (g := fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
          measurableSet_Ioo Set.Ioo_subset_Ioi_self (ENNReal.measurable_ofReal.comp measurable_inv),
        setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞)) fun r hr ↦ by
          rw [← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one],
        setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)])
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
  have hpre : (fun y : ℂ ↦ x - y) ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball x R := by
    ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h1 := (hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft x)
    (f := fun z : ℂ ↦ ‖z‖⁻¹) (s := Metric.ball (0 : ℂ) R)).mpr h0.1
  have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft x)
    (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball (0 : ℂ) R)
  rw [hpre] at h1 h2; exact ⟨h1, h2.trans h0.2⟩

private lemma inv_norm_pow_annulus_spec (k : ℕ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun y : ℂ ↦ (‖y‖ ^ k)⁻¹) {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} volume ∧
      ∫ y in {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}, (‖y‖ ^ k)⁻¹ =
        2 * Real.pi * ∫ t in r..R, t * (t ^ k)⁻¹ := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * (t ^ k)⁻¹) volume r R :=
    ContinuousOn.intervalIntegrable (continuousOn_id.mul ((continuousOn_pow k).inv₀ fun t ht ↦ by
      rw [Set.uIcc_of_le hrR] at ht; exact pow_ne_zero k (lt_of_lt_of_le hr ht.1).ne'))
  refine integrableOn_and_integral_of_lintegral (s := {y : ℂ | ‖y‖ ∈ Set.Icc r R})
    ((measurable_id.pow_const k).inv.comp continuous_norm.measurable)
    (fun y ↦ inv_nonneg.mpr (pow_nonneg (norm_nonneg y) k))
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hrR fun _ ht ↦ by
      have := (lt_of_lt_of_le hr ht.1).le; positivity)) ?_
  rw [lintegral_radial_set_zero (g := fun t : ℝ ↦ ENNReal.ofReal (t ^ k)⁻¹) measurableSet_Icc
      (fun _ ht ↦ lt_of_lt_of_le hr ht.1)
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const k).inv),
    setLIntegral_congr_fun measurableSet_Icc (g := fun t : ℝ ↦ ENNReal.ofReal (t * (t ^ k)⁻¹))
      fun t ht ↦ by rw [← ENNReal.ofReal_mul (lt_of_lt_of_le hr ht.1).le],
    setLIntegral_congr Ioc_ae_eq_Icc.symm, ← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ by
        have := (lt_of_lt_of_le hr ht.1.le).le; positivity),
    ← intervalIntegral.integral_of_le hrR, ← ENNReal.ofReal_mul (by positivity)]

private lemma intervalIntegral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -s⁻¹)
    (f' := fun t : ℝ ↦ (t ^ 2)⁻¹) (fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      exact ((hasDerivAt_inv (lt_of_lt_of_le ha ht.1).ne').neg).congr_deriv (neg_neg _))
    (((continuousOn_pow 2).inv₀ fun _ ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne').intervalIntegrable)]; ring

private lemma inv_norm_cube_annulus_le {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun y : ℂ ↦ (‖y‖ ^ 3)⁻¹) {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} volume ∧
      ∫ y in {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}, (‖y‖ ^ 3)⁻¹ ≤ 2 * Real.pi / r := by
  obtain ⟨hi, heq⟩ := inv_norm_pow_annulus_spec 3 hr hrR
  have hR_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hr hrR).le
  refine ⟨hi, ?_⟩
  rw [heq, intervalIntegral.integral_congr (g := fun t : ℝ ↦ (t ^ 2)⁻¹) fun t ht ↦ by
      rw [Set.uIcc_of_le hrR] at ht; field_simp [(lt_of_lt_of_le hr ht.1).ne'],
    intervalIntegral_inv_sq hr hrR, div_eq_mul_inv]; nlinarith [Real.pi_pos]

private lemma inv_norm_sq_annulus_spec {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun y : ℂ ↦ (‖y‖ ^ 2)⁻¹) {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} volume ∧
      ∫ y in {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}, (‖y‖ ^ 2)⁻¹ = 2 * Real.pi * Real.log (R / r) := by
  obtain ⟨hi, heq⟩ := inv_norm_pow_annulus_spec 2 hr hrR
  exact ⟨hi, by
    rw [heq, intervalIntegral.integral_congr (g := fun t : ℝ ↦ t⁻¹) fun t ht ↦ by
        rw [Set.uIcc_of_le hrR] at ht; field_simp [(lt_of_lt_of_le hr ht.1).ne'],
      integral_inv_of_pos hr (lt_of_lt_of_le hr hrR)]⟩

private lemma integral_rect_mul_spec {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc a b) volume)
    (hg : IntegrableOn g (Set.Icc c d) volume) :
    IntegrableOn (fun y : ℂ ↦ f y.re * g y.im)
        {y : ℂ | y.re ∈ Set.Icc a b ∧ y.im ∈ Set.Icc c d} volume ∧
      ∫ y in {y : ℂ | y.re ∈ Set.Icc a b ∧ y.im ∈ Set.Icc c d}, f y.re * g y.im =
        (∫ t in a..b, f t) * (∫ t in c..d, g t) := by
  set R : Set ℂ := {y : ℂ | y.re ∈ Set.Icc a b ∧ y.im ∈ Set.Icc c d}
  let e := Complex.measurableEquivRealProd.symm
  have hpre : e ⁻¹' R = Set.Icc a b ×ˢ Set.Icc c d := by
    ext p; simp only [R, e, mem_preimage, mem_ofPred_eq,
      Complex.measurableEquivRealProd_symm_apply, mem_prod]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hchg := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y : ℂ ↦ f y.re * g y.im) R
  rw [hpre] at hchg
  refine ⟨(hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun y : ℂ ↦ f y.re * g y.im) (s := R)).mp (by
        rw [hpre, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        simpa [Function.comp_def, e, Complex.measurableEquivRealProd_symm_apply] using
          hf.mul_prod hg), ?_⟩
  rw [← hchg, setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (g := fun p ↦ f p.1 * g p.2) fun _ _ ↦ by simp [Complex.measurableEquivRealProd_symm_apply],
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := f) (g := g) (s := Set.Icc a b) (t := Set.Icc c d),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd]

private lemma intervalIntegral_inv_cube_le {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    ∫ t in b..c, (t ^ 3)⁻¹ ≤ (2 * b ^ 2)⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -(2 * s ^ 2)⁻¹)
    (f' := fun t : ℝ ↦ (t ^ 3)⁻¹) (fun t ht ↦ by
      rw [Set.uIcc_of_le hbc] at ht; have htp : 0 < t := lt_of_lt_of_le hb ht.1
      convert (((hasDerivAt_pow 2 t).const_mul 2).inv (by positivity)).neg using 1
      field_simp [htp.ne']; ring)
    (((continuousOn_pow 3).inv₀ fun _ ht ↦ by
      rw [Set.uIcc_of_le hbc] at ht
      exact pow_ne_zero 3 (lt_of_lt_of_le hb ht.1).ne').intervalIntegrable)]
  linarith [show 0 ≤ (2 * c ^ 2)⁻¹ by positivity]

private lemma diskBiotSavart_eq_folded_of_right {ω : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ diskUnitClosed) :
    diskBiotSavart ω x = ∫ y in diskUnitRight, (ω y : ℂ) * diskBiotSavartFoldedKernel x y := by
  let ω' : ℂ → ℝ := fun y ↦ if y.re = 0 then 0 else ω y
  have haxis : volume ({y : ℂ | y.re = 0}) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker Complex.reCLM.toLinearMap) fun htop ↦ by
      have h : (1 : ℂ) ∈ (⊤ : Submodule ℝ ℂ) := trivial; rw [← htop] at h; simp at h
  have hω'm : Measurable ω' :=
    Measurable.ite (measurableSet_eq_fun Complex.continuous_re.measurable measurable_const)
      measurable_const hωm
  have hω'b : ∀ y ∈ diskUnit, |ω' y| ≤ M := fun y hy ↦ by
    dsimp [ω']; split_ifs; · simpa using hM
    · exact hωb y hy
  have hω'odd : ∀ y ∈ diskUnit, ω' (reflectVert y) = -ω' y := fun y hy ↦ by
    dsimp [ω']; rw [reflectVert_re]
    rcases lt_trichotomy y.re 0 with hlt | heq | hgt
    · rw [ite_eq_right (neg_ne_zero.mpr hlt.ne), ite_eq_right hlt.ne]
      have h := hωodd (reflectVert y) (mem_diskUnitRight_iff.mpr
        ⟨mem_diskUnit_reflectVert.mpr hy, by rw [reflectVert_re]; linarith⟩)
      rw [reflectVert_reflectVert] at h; linarith
    · simp [heq]
    · rw [ite_eq_right (neg_ne_zero.mpr hgt.ne'), ite_eq_right hgt.ne']
      exact hωodd y (mem_diskUnitRight_iff.mpr ⟨hy, hgt⟩)
  have hae : ω' =ᵐ[volume] ω := ae_iff.mpr <| measure_mono_null (t := {y : ℂ | y.re = 0})
    (fun _ hy ↦ by by_contra hne; exact hy (ite_eq_right hne)) haxis
  rw [diskBiotSavart_def, setIntegral_congr_ae measurableSet_diskUnit
      (by filter_upwards [hae] with y hy _; rw [← hy]),
    ← diskBiotSavart_def, diskBiotSavart_eq_folded hω'm hω'b hω'odd hx]
  exact setIntegral_congr_fun measurableSet_diskUnitRight fun y hy ↦ by
    rw [show ω' y = ω y from ite_eq_right (re_pos_of_right hy).ne']

/-! ### 4. Kiselev–Šverák key lemma -/

private lemma norm_diskBiotSavartFoldedKernel_le {x y : ℂ}
    (hx : x ∈ diskUnitRight) (hy : y ∈ diskUnitRight) (hxy : x ≠ y) :
    ‖diskBiotSavartFoldedKernel x y‖ ≤ 2 * Real.pi⁻¹ * ‖x - y‖⁻¹ := by
  have hxcl := diskUnit_subset_diskUnitClosed (mem_diskUnit_of_right hx)
  have hycl := diskUnit_subset_diskUnitClosed (mem_diskUnit_of_right hy)
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdist : ‖x - y‖ ≤ ‖x - reflectVert y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_sq_add_im_sq,
      norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.sub_re, Complex.sub_im, reflectVert_re, reflectVert_im]
    nlinarith [re_pos_of_right hx, re_pos_of_right hy]
  have hner : x ≠ reflectVert y := fun h ↦ by
    have := congr_arg Complex.re h; rw [reflectVert_re] at this
    linarith [re_pos_of_right hx, re_pos_of_right hy]
  have hk1 := norm_diskBiotSavartKernel_le hxcl hycl hxy
  have hk2 : ‖diskBiotSavartKernel x (reflectVert y)‖ ≤ 1 / (Real.pi * ‖x - y‖) :=
    (norm_diskBiotSavartKernel_le hxcl (mem_diskUnitClosed_reflectVert.mpr hycl) hner).trans
      (by gcongr)
  rw [diskBiotSavartFoldedKernel_def]
  exact ((norm_sub_le _ _).trans (add_le_add hk1 hk2)).trans_eq
    (by field_simp [Real.pi_ne_zero, hxy_pos.ne']; ring)

private lemma integrableOn_vorticity_mul_folded {ω : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x : ℂ} (hx : x ∈ diskUnitRight) :
    IntegrableOn (fun y ↦ (ω y : ℂ) * diskBiotSavartFoldedKernel x y) diskUnitRight volume := by
  have hkm : Measurable (fun y ↦ diskBiotSavartFoldedKernel x y) := by
    simp only [diskBiotSavartFoldedKernel_def, diskBiotSavartKernel_def, reflectVert_def]
    have h1 : Measurable (fun y : ℂ ↦ -((Complex.I / (2 * Real.pi : ℂ)) *
        ((starRingEnd ℂ (x - y))⁻¹ -
          (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1)))) := by
      fun_prop
    exact h1.sub (h1.comp Complex.continuous_conj.measurable.neg)
  have hdom := ((integrableOn_inv_norm_sub_diskUnit x).mono_set
    (fun _ h ↦ mem_diskUnit_of_right h)).const_mul (2 * M * Real.pi⁻¹)
  have hae_ne : ∀ᵐ y ∂volume.restrict diskUnitRight, y ≠ x := by
    rw [ae_iff]; exact measure_mono_null (t := {x}) (fun _ hy ↦ by simpa using hy) (by simp)
  refine hdom.mono'
    ((Complex.continuous_ofReal.measurable.comp hωm).mul hkm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_diskUnitRight, hae_ne] with y hy hne
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (hωb y (mem_diskUnit_of_right hy))
    (norm_diskBiotSavartFoldedKernel_le hx hy hne.symm) (norm_nonneg _) hM).trans_eq (by ring)

private lemma integrableOn_ksIntegrand_mul_of_lower {ω : ℂ → ℝ} {M : ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x : ℂ} (hx : x ∈ diskUnitRight) {S : Set ℂ} (hSm : MeasurableSet S)
    (hSD : S ⊆ diskUnit) (hS_norm : ∀ y ∈ S, ‖x‖ ≤ ‖y‖) :
    IntegrableOn (fun y ↦ ksIntegrand y * ω y) S volume := by
  have hx_pos := norm_pos_of_right hx
  have hfin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hSD) volume_diskUnit_lt_top
  refine (integrableOn_const (C := (2 * ‖x‖ ^ 2)⁻¹ * M) hfin.ne).mono'
    (measurable_ksIntegrand.mul hωm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hSm] with y hy
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hx_pos (hS_norm y hy)
  rw [Real.norm_eq_abs, abs_mul]
  have hks_abs : |ksIntegrand y| ≤ (2 * ‖x‖ ^ 2)⁻¹ := by
    rw [ksIntegrand_def, abs_div, abs_of_pos (pow_pos hy_pos 4), abs_mul]
    have hnsq := norm_sq_eq_re_sq_add_im_sq y
    have hle : |y.re| * |y.im| / ‖y‖ ^ 4 ≤ (2 * ‖y‖ ^ 2)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hy_pos 4) (by positivity)]
      nlinarith [sq_nonneg (|y.re| - |y.im|), sq_abs y.re, sq_abs y.im, sq_pos_of_pos hy_pos]
    exact hle.trans (by gcongr; exact hS_norm y hy)
  exact mul_le_mul hks_abs (hωb y (hSD hy)) (abs_nonneg _) (by positivity)

private lemma integrableOn_ksIntegrand_of_lower {x : ℂ} (hx : x ∈ diskUnitRight)
    {S : Set ℂ} (hSm : MeasurableSet S) (hSD : S ⊆ diskUnit) (hS_norm : ∀ y ∈ S, ‖x‖ ≤ ‖y‖) :
    IntegrableOn ksIntegrand S volume := by
  simpa using integrableOn_ksIntegrand_mul_of_lower measurable_const
    (fun _ _ ↦ by norm_num : ∀ y ∈ diskUnit, |(1 : ℝ)| ≤ 1) hx hSm hSD hS_norm

private lemma abs_integral_ksIntegrand_mul_le {S : Set ℂ} {ω : ℂ → ℝ} {M : ℝ}
    (hSm : MeasurableSet S) (hSR : S ⊆ diskUnitRight) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hS_ks : IntegrableOn ksIntegrand S volume)
    (hS_kω : IntegrableOn (fun y ↦ ksIntegrand y * ω y) S volume) :
    |∫ y in S, ksIntegrand y * ω y| ≤ M * ∫ y in S, ksIntegrand y := by
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans <| integral_mono_ae hS_kω.abs (hS_ks.const_mul M)
    (ae_restrict_of_forall_mem hSm fun y hy ↦ by
      have hnn := ksIntegrand_nonneg (re_pos_of_right (hSR hy)).le (im_pos_of_right (hSR hy)).le
      dsimp only; rw [abs_mul, abs_of_nonneg hnn, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hωb y (mem_diskUnit_of_right (hSR hy))) hnn)

private lemma far_mismatch_box_bound (S B : Set ℂ) (hSm : MeasurableSet S) (hBm : MeasurableSet B)
    (hint : IntegrableOn ksIntegrand S volume) (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc a₁ a₂) volume)
    (hg : IntegrableOn g (Set.Icc b₁ b₂) volume)
    (hB_eq : B = {y : ℂ | y.re ∈ Set.Icc a₁ a₂ ∧ y.im ∈ Set.Icc b₁ b₂})
    (hfg_nn : ∀ y ∈ B, 0 ≤ f y.re * g y.im) (hpt : ∀ y ∈ S ∩ B, ksIntegrand y ≤ f y.re * g y.im) :
    ∫ y in S ∩ B, ksIntegrand y ≤ (∫ t in a₁..a₂, f t) * (∫ t in b₁..b₂, g t) := by
  have hbox := integral_rect_mul_spec ha hb hf hg; rw [← hB_eq] at hbox
  exact ((integral_mono_ae (hint.mono_set Set.inter_subset_left)
    (hbox.1.mono_set Set.inter_subset_right) (ae_restrict_of_forall_mem (hSm.inter hBm) hpt)).trans
    (setIntegral_mono_set hbox.1 (ae_restrict_of_forall_mem hBm hfg_nn)
      Set.inter_subset_right.eventuallySubset)).trans_eq hbox.2

private lemma ksIntegrand_le_mul_inv_cube {c o : ℝ} (hc : 0 < c) (ho : 0 ≤ o) :
    o * c / (o ^ 2 + c ^ 2) ^ 2 ≤ o * (c ^ 3)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos hc 3)]
  have h4 : c ^ 4 ≤ (o ^ 2 + c ^ 2) ^ 2 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]; gcongr; linarith [sq_nonneg o]
  nlinarith

private lemma far_sdiff_quad_le {x : ℂ} (hx : x ∈ diskUnitRight) :
    ∫ y in {y ∈ diskUnitRight | 2 * ‖x‖ < ‖y‖} \ upperRightQuad x, ksIntegrand y ≤ 1 / 2 := by
  set F : Set ℂ := {y ∈ diskUnitRight | 2 * ‖x‖ < ‖y‖}
  set S : Set ℂ := F \ upperRightQuad x
  have hSm : MeasurableSet S := (measurableSet_diskUnitRight.inter
    (isOpen_lt continuous_const continuous_norm).measurableSet).diff
    (measurableSet_upperRightQuad x)
  have hx_pos := norm_pos_of_right hx
  have hx2 : ‖x‖ ≤ 2 := (norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hx)).le
  have hcube_int : IntegrableOn (fun t : ℝ ↦ (t ^ 3)⁻¹) (Set.Icc ‖x‖ 2) volume :=
    ((continuousOn_pow 3).inv₀ fun (t : ℝ) (ht : t ∈ Set.Icc ‖x‖ 2) ↦
      pow_ne_zero 3 (lt_of_lt_of_le hx_pos ht.1).ne').integrableOn_Icc
  set B₁ : Set ℂ := {y : ℂ | y.re ∈ Set.Icc 0 x.re ∧ y.im ∈ Set.Icc ‖x‖ 2}
  set B₂ : Set ℂ := {y : ℂ | y.re ∈ Set.Icc ‖x‖ 2 ∧ y.im ∈ Set.Icc 0 x.im}
  have hBm : ∀ a b c d : ℝ, MeasurableSet {y : ℂ | y.re ∈ Set.Icc a b ∧ y.im ∈ Set.Icc c d} :=
    fun _ _ _ _ ↦ (isClosed_Icc.preimage Complex.continuous_re).measurableSet.inter
      (isClosed_Icc.preimage Complex.continuous_im).measurableSet
  have hnsq_x := norm_sq_eq_re_sq_add_im_sq x
  have hsub : S ⊆ B₁ ∪ B₂ := fun y ⟨hyF, hyQ⟩ ↦ by
    have hnsq_y := (by nlinarith [hyF.2, norm_nonneg x] : 4 * ‖x‖ ^ 2 < ‖y‖ ^ 2).trans_eq
      (norm_sq_eq_re_sq_add_im_sq y)
    have hy_bd := norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hyF.1)
    by_cases hlt : y.re < x.re
    · have him : ‖x‖ ≤ y.im := by
        nlinarith [re_pos_of_right hyF.1, im_pos_of_right hyF.1, sq_nonneg x.im, norm_nonneg x]
      exact Or.inl ⟨⟨(re_pos_of_right hyF.1).le, hlt.le⟩,
        ⟨him, ((le_abs_self _).trans (Complex.abs_im_le_norm y)).trans hy_bd.le⟩⟩
    · have hlt2 : y.im < x.im := by
        by_contra hge; exact hyQ ⟨hyF.1, le_of_not_gt hlt, le_of_not_gt hge⟩
      have hre : ‖x‖ ≤ y.re := by
        nlinarith [re_pos_of_right hyF.1, im_pos_of_right hyF.1, sq_nonneg x.re, norm_nonneg x]
      exact Or.inr ⟨⟨hre, ((le_abs_self _).trans (Complex.abs_re_le_norm y)).trans hy_bd.le⟩,
        ⟨(im_pos_of_right hyF.1).le, hlt2.le⟩⟩
  have hint_ks := integrableOn_ksIntegrand_of_lower hx hSm
    (fun _ h ↦ mem_diskUnit_of_right h.1.1) (fun _ h ↦ by linarith [h.1.2])
  have hB1_le : ∫ y in S ∩ B₁, ksIntegrand y ≤ x.re ^ 2 / (4 * ‖x‖ ^ 2) :=
    ((far_mismatch_box_bound S B₁ hSm (hBm _ _ _ _) hint_ks 0 x.re ‖x‖ 2 (re_pos_of_right hx).le
      hx2 (f := fun t : ℝ ↦ t) continuousOn_id.integrableOn_Icc hcube_int rfl
      (fun _ hy ↦ mul_nonneg hy.1.1 (by have := (lt_of_lt_of_le hx_pos hy.2.1).le; positivity))
      fun y hy ↦ by
        rw [ksIntegrand_def, show ‖y‖ ^ 4 = (y.re ^ 2 + y.im ^ 2) ^ 2 by
          rw [← norm_sq_eq_re_sq_add_im_sq]; ring]
        exact ksIntegrand_le_mul_inv_cube (lt_of_lt_of_le hx_pos hy.2.2.1) hy.2.1.1).trans
      (show (∫ t in (0 : ℝ)..x.re, t) * (∫ t in ‖x‖..2, (t ^ 3)⁻¹) ≤
          (x.re ^ 2 / 2) * (2 * ‖x‖ ^ 2)⁻¹ by
        rw [integral_id, zero_pow two_ne_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left (intervalIntegral_inv_cube_le hx_pos hx2)
          (by positivity))).trans_eq (by field_simp [hx_pos.ne']; ring)
  have hB2_le : ∫ y in S ∩ B₂, ksIntegrand y ≤ x.im ^ 2 / (4 * ‖x‖ ^ 2) :=
    ((far_mismatch_box_bound S B₂ hSm (hBm _ _ _ _) hint_ks ‖x‖ 2 0 x.im hx2
      (im_pos_of_right hx).le (g := fun t : ℝ ↦ t) hcube_int continuousOn_id.integrableOn_Icc rfl
      (fun _ hy ↦ mul_nonneg (by have := (lt_of_lt_of_le hx_pos hy.1.1).le; positivity) hy.2.1)
      fun y hy ↦ by
        rw [ksIntegrand_def, mul_comm (y.re ^ 3)⁻¹, mul_comm y.re y.im,
          show ‖y‖ ^ 4 = (y.im ^ 2 + y.re ^ 2) ^ 2 by
            rw [add_comm, ← norm_sq_eq_re_sq_add_im_sq]; ring]
        exact ksIntegrand_le_mul_inv_cube (lt_of_lt_of_le hx_pos hy.2.1.1) hy.2.2.1).trans
      (show (∫ t in ‖x‖..2, (t ^ 3)⁻¹) * (∫ t in (0 : ℝ)..x.im, t) ≤
          (2 * ‖x‖ ^ 2)⁻¹ * (x.im ^ 2 / 2) by
        rw [integral_id, zero_pow two_ne_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (intervalIntegral_inv_cube_le hx_pos hx2)
          (by positivity))).trans_eq (by field_simp [hx_pos.ne']; ring)
  have hsplit : ∫ y in S, ksIntegrand y ≤
      (∫ y in S ∩ B₁, ksIntegrand y) + ∫ y in S ∩ B₂, ksIntegrand y := by
    have hunion : S = (S ∩ B₁) ∪ ((S ∩ B₂) \ (S ∩ B₁)) := by
      ext y; simp only [mem_union, mem_inter_iff, mem_sdiff]
      exact ⟨fun hy ↦ (hsub hy).elim (fun h1 ↦ Or.inl ⟨hy, h1⟩) fun h2 ↦
          if h1 : y ∈ B₁ then Or.inl ⟨hy, h1⟩ else Or.inr ⟨⟨hy, h2⟩, fun c ↦ h1 c.2⟩,
        fun h ↦ h.elim And.left fun h2 ↦ h2.1.1⟩
    conv_lhs => rw [hunion]
    rw [setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S ∩ B₁)
        (h2 : _ ∈ (S ∩ B₂) \ (S ∩ B₁)) ↦ h2.2 h1)
      ((hSm.inter (hBm _ _ _ _)).diff (hSm.inter (hBm _ _ _ _)))
      (hint_ks.mono_set Set.inter_subset_left)
      (hint_ks.mono_set (Set.sdiff_subset.trans Set.inter_subset_left))]
    exact add_le_add_right (setIntegral_mono_set (hint_ks.mono_set Set.inter_subset_left)
      (ae_restrict_of_forall_mem (hSm.inter (hBm _ _ _ _)) fun _ hy ↦
        ksIntegrand_nonneg (re_pos_of_right hy.1.1.1).le (im_pos_of_right hy.1.1.1).le)
      Set.sdiff_subset.eventuallySubset) _
  have hsum_q : x.re ^ 2 / (4 * ‖x‖ ^ 2) + x.im ^ 2 / (4 * ‖x‖ ^ 2) = 1 / 4 := by
    rw [← add_div, ← hnsq_x]; field_simp [(sq_pos_of_pos hx_pos).ne']
  linarith

private lemma region_mismatch_bound {M : ℝ} (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M) {x : ℂ} (hx : x ∈ diskUnitRight) :
    |(∫ y in {y ∈ diskUnitRight | 2 * ‖x‖ < ‖y‖}, ksIntegrand y * ω y) -
      (∫ y in upperRightQuad x, ksIntegrand y * ω y)| ≤ (Real.pi + 1 / 2) * M := by
  set F : Set ℂ := {y ∈ diskUnitRight | 2 * ‖x‖ < ‖y‖}
  have hFm : MeasurableSet F :=
    measurableSet_diskUnitRight.inter (isOpen_lt continuous_const continuous_norm).measurableSet
  have hx_pos := norm_pos_of_right hx
  have hQ_int := integrableOn_ksIntegrand_mul_of_lower hωm hωb hx (measurableSet_upperRightQuad x)
    (fun _ h ↦ mem_diskUnit_of_right h.1) (fun _ h ↦ norm_le_of_mem_upperRightQuad hx h)
  have hF_int := integrableOn_ksIntegrand_mul_of_lower hωm hωb hx hFm
    (fun _ h ↦ mem_diskUnit_of_right h.1) (fun _ h ↦ by linarith [h.2])
  have hQF := (integral_inter_add_sdiff (f := fun y ↦ ksIntegrand y * ω y)
    (s := upperRightQuad x) (t := F) hFm hQ_int).symm
  have hFQ := (integral_inter_add_sdiff (f := fun y ↦ ksIntegrand y * ω y)
    (s := F) (t := upperRightQuad x) (measurableSet_upperRightQuad x) hF_int).symm
  rw [Set.inter_comm F (upperRightQuad x)] at hFQ; rw [hFQ, hQF, add_sub_add_left_eq_sub]
  have hA : |∫ y in upperRightQuad x \ F, ksIntegrand y * ω y| ≤ Real.pi * M := by
    have hann := inv_norm_sq_annulus_spec hx_pos (by linarith : ‖x‖ ≤ 2 * ‖x‖)
    have hsub : upperRightQuad x \ F ⊆ {y : ℂ | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖} := fun _ hy ↦
      ⟨norm_le_of_mem_upperRightQuad hx hy.1,
        by by_contra hgt; push Not at hgt; exact hy.2 ⟨hy.1.1, hgt⟩⟩
    calc _ ≤ ∫ y in upperRightQuad x \ F, (M / 2) * (‖y‖ ^ 2)⁻¹ :=
          abs_integral_le_integral_abs.trans <| integral_mono_ae
            (hQ_int.mono_set Set.sdiff_subset).abs ((hann.1.mono_set hsub).const_mul (M / 2))
            (ae_restrict_of_forall_mem ((measurableSet_upperRightQuad x).diff hFm) fun y hy ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg
                (ksIntegrand_nonneg (re_pos_of_right hy.1.1).le (im_pos_of_right hy.1.1).le)]
              exact (mul_le_mul (ksIntegrand_le_inv_two_norm_sq y)
                (hωb y (mem_diskUnit_of_right hy.1.1)) (abs_nonneg _) (by positivity)).trans_eq
                (by ring))
      _ = (M / 2) * ∫ y in upperRightQuad x \ F, (‖y‖ ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ (M / 2) * (2 * Real.pi * Real.log (2 * ‖x‖ / ‖x‖)) := by
          gcongr; exact (setIntegral_mono_set hann.1
            (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
            hsub.eventuallySubset).trans_eq hann.2
      _ = M * Real.pi * Real.log 2 := by rw [mul_div_cancel_right₀ 2 hx_pos.ne']; ring
      _ ≤ Real.pi * M := by
          have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
          nlinarith [mul_nonneg hM Real.pi_pos.le]
  have hB : |∫ y in F \ upperRightQuad x, ksIntegrand y * ω y| ≤ (1 / 2) * M := by
    have := abs_integral_ksIntegrand_mul_le (hFm.diff (measurableSet_upperRightQuad x))
      (fun _ h ↦ h.1.1) hωb
      (integrableOn_ksIntegrand_of_lower hx (hFm.diff (measurableSet_upperRightQuad x))
        (fun _ h ↦ mem_diskUnit_of_right h.1.1) (fun _ h ↦ by linarith [h.1.2]))
      (hF_int.mono_set Set.sdiff_subset)
    nlinarith [far_sdiff_quad_le hx]
  exact (abs_sub _ _).trans (by linarith)

private lemma kiselev_sverak_component_bound {γ M : ℝ} (hM : 0 ≤ M)
    {ω : ℂ → ℝ} (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ diskUnitRight) (L : ℂ →L[ℝ] ℝ) (hL_norm : ∀ z : ℂ, |L z| ≤ ‖z‖)
    {sgn xj : ℝ} (hsgn : |sgn| = 1) (hxj_pos : 0 < xj) (hsec : ‖x‖ ≤ (1 + γ⁻¹) * xj)
    (hfar_hp : ∀ y ∈ diskUnitRight, 2 * ‖x‖ < ‖y‖ →
      |L (halfPlaneFoldedKernel x y) - sgn * (4 / Real.pi) * xj * ksIntegrand y| ≤
        (1344 / Real.pi) * xj * (‖x‖ / ‖y‖ ^ 3)) :
    |L (diskBiotSavart ω x) / xj - sgn * ksMainIntegral ω x| ≤ ksErrorConst γ * M := by
  have hx_pos := norm_pos_of_right hx
  have hxcl := diskUnit_subset_diskUnitClosed (mem_diskUnit_of_right hx)
  have hfold_int := integrableOn_vorticity_mul_folded hM hωm hωb hx
  have hLmul : ∀ y, L ((ω y : ℂ) * diskBiotSavartFoldedKernel x y) =
      ω y * L (diskBiotSavartFoldedKernel x y) := fun y ↦ by
    change L ((ω y : ℝ) • diskBiotSavartFoldedKernel x y) = _; rw [L.map_smul, smul_eq_mul]
  have hLu : L (diskBiotSavart ω x) =
      ∫ y in diskUnitRight, ω y * L (diskBiotSavartFoldedKernel x y) := by
    rw [diskBiotSavart_eq_folded_of_right hM hωm hωb hωodd hxcl, ← L.integral_comp_comm hfold_int]
    exact setIntegral_congr_fun measurableSet_diskUnitRight fun y _ ↦ hLmul y
  have hLint : IntegrableOn (fun y ↦ ω y * L (diskBiotSavartFoldedKernel x y))
      diskUnitRight volume := (L.integrable_comp hfold_int).congr (ae_of_all _ hLmul)
  set N : Set ℂ := {y ∈ diskUnitRight | ‖y‖ ≤ 2 * ‖x‖}
  set F : Set ℂ := {y ∈ diskUnitRight | 2 * ‖x‖ < ‖y‖}
  have hNm : MeasurableSet N :=
    measurableSet_diskUnitRight.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have hFm : MeasurableSet F :=
    measurableSet_diskUnitRight.inter (isOpen_lt continuous_const continuous_norm).measurableSet
  set I_N := ∫ y in N, ω y * L (diskBiotSavartFoldedKernel x y)
  set I_F := ∫ y in F, ω y * L (diskBiotSavartFoldedKernel x y)
  set I_Fk := ∫ y in F, ksIntegrand y * ω y
  set I_Q := ∫ y in upperRightQuad x, ksIntegrand y * ω y
  have hsplit_u : L (diskBiotSavart ω x) = I_N + I_F := by
    have hunion : N ∪ F = diskUnitRight := by
      ext y; simp only [N, F, mem_union, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hy ↦ (le_or_gt ‖y‖ (2 * ‖x‖)).imp (⟨hy, ·⟩) (⟨hy, ·⟩)⟩
    rw [hLu, ← hunion, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ N) (h2 : _ ∈ F) ↦ not_lt.mpr h1.2 h2.2) hFm
      (hLint.mono_set (fun _ h ↦ h.1 : N ⊆ _)) (hLint.mono_set (fun _ h ↦ h.1 : F ⊆ _))]
  have hnear : |I_N| ≤ 16 * M * ‖x‖ := by
    have hball := inv_norm_sub_ball_spec x (by positivity : 0 < 4 * ‖x‖)
    have hN_sub : N ⊆ Metric.ball x (4 * ‖x‖) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_sub_le y x, hy.2]
    have hae_ne : ∀ᵐ y ∂volume.restrict N, y ≠ x := by
      rw [ae_iff]; exact measure_mono_null (t := {x}) (fun _ hy ↦ by simpa using hy) (by simp)
    calc _ ≤ ∫ y in N, |ω y * L (diskBiotSavartFoldedKernel x y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y in N, (2 * M * Real.pi⁻¹) * ‖x - y‖⁻¹ := by
          refine integral_mono_ae (hLint.mono_set (fun _ h ↦ h.1 : N ⊆ _)).abs
            ((hball.1.mono_set hN_sub).const_mul (2 * M * Real.pi⁻¹)) ?_
          filter_upwards [ae_restrict_mem hNm, hae_ne] with y hy hne
          rw [abs_mul, mul_assoc (2 * M) Real.pi⁻¹]
          exact (mul_le_mul (hωb y (mem_diskUnit_of_right hy.1))
            ((hL_norm _).trans (norm_diskBiotSavartFoldedKernel_le hx hy.1 hne.symm))
            (abs_nonneg _) hM).trans_eq (by ring)
      _ = (2 * M * Real.pi⁻¹) * ∫ y in N, ‖x - y‖⁻¹ := integral_const_mul _ _
      _ ≤ (2 * M * Real.pi⁻¹) * (2 * Real.pi * (4 * ‖x‖)) := by
          rw [← hball.2]; exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hball.1
            (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) hN_sub.eventuallySubset)
            (by positivity)
      _ = 16 * M * ‖x‖ := by field_simp [Real.pi_ne_zero]; ring
  have hfar : |I_F - sgn * (4 / Real.pi) * xj * I_Fk| ≤ (40 * ‖x‖ + 1344 * xj) * M := by
    have hF_ks_int := (integrableOn_ksIntegrand_mul_of_lower hωm hωb hx hFm
      (fun _ h ↦ mem_diskUnit_of_right h.1) (fun _ h ↦ by linarith [h.2])).const_mul
      (sgn * (4 / Real.pi) * xj)
    rw [show I_F - sgn * (4 / Real.pi) * xj * I_Fk = ∫ y in F,
        (ω y * L (diskBiotSavartFoldedKernel x y) -
          sgn * (4 / Real.pi) * xj * (ksIntegrand y * ω y)) by
      rw [integral_sub (hLint.mono_set (fun _ h ↦ h.1 : F ⊆ _)) hF_ks_int, integral_const_mul]]
    by_cases h2x : 2 * ‖x‖ < 2
    · have hinv0 := integrableOn_inv_norm_sub_diskUnit (0 : ℂ)
      have hcube := inv_norm_cube_annulus_le (by positivity : 0 < 2 * ‖x‖) h2x.le
      have hF_ann : F ⊆ {y : ℂ | 2 * ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 2} :=
        fun _ hy ↦ ⟨hy.2.le, (norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hy.1)).le⟩
      have hF_D : F ⊆ diskUnit := fun _ h ↦ mem_diskUnit_of_right h.1
      have hdom1 := (hinv0.mono_set hF_D).const_mul (10 * M * ‖x‖ / Real.pi)
      have hdom2 := (hcube.1.mono_set hF_ann).const_mul (1344 * M * xj * ‖x‖ / Real.pi)
      calc _ ≤ ∫ y in F, |ω y * L (diskBiotSavartFoldedKernel x y) -
                sgn * (4 / Real.pi) * xj * (ksIntegrand y * ω y)| := abs_integral_le_integral_abs
        _ ≤ ∫ y in F, ((10 * M * ‖x‖ / Real.pi) * ‖(0 : ℂ) - y‖⁻¹ +
              (1344 * M * xj * ‖x‖ / Real.pi) * (‖y‖ ^ 3)⁻¹) :=
            integral_mono_ae ((hLint.mono_set (fun _ h ↦ h.1 : F ⊆ _)).sub hF_ks_int).abs
              (hdom1.add hdom2) (ae_restrict_of_forall_mem hFm fun y hy ↦ by
                dsimp only
                rw [show ω y * L (diskBiotSavartFoldedKernel x y) -
                      sgn * (4 / Real.pi) * xj * (ksIntegrand y * ω y) =
                    ω y * (L (diskBiotSavartFoldedKernel x y - halfPlaneFoldedKernel x y) +
                      (L (halfPlaneFoldedKernel x y) - sgn * (4 / Real.pi) * xj * ksIntegrand y))
                    by rw [L.map_sub]; ring, abs_mul]
                have hdhp := (hL_norm _).trans (norm_diskBiotSavartFoldedKernel_sub_halfPlane_le
                  hxcl (diskUnit_subset_diskUnitClosed (mem_diskUnit_of_right hy.1)) hy.2)
                exact (mul_le_mul (hωb y (mem_diskUnit_of_right hy.1))
                  ((abs_add_le _ _).trans (add_le_add hdhp (hfar_hp y hy.1 hy.2)))
                  (abs_nonneg _) hM).trans_eq (by rw [zero_sub, norm_neg]; ring))
        _ = (10 * M * ‖x‖ / Real.pi) * (∫ y in F, ‖(0 : ℂ) - y‖⁻¹) +
              (1344 * M * xj * ‖x‖ / Real.pi) * (∫ y in F, (‖y‖ ^ 3)⁻¹) := by
            rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul]
        _ ≤ (10 * M * ‖x‖ / Real.pi) * (4 * Real.pi) +
              (1344 * M * xj * ‖x‖ / Real.pi) * (2 * Real.pi / (2 * ‖x‖)) := by
            gcongr
            · exact (setIntegral_mono_set hinv0
                (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) hF_D.eventuallySubset).trans
                (integral_inv_norm_sub_diskUnit_le (mem_diskUnitClosed_iff.mpr (by simp)))
            · exact (setIntegral_mono_set hcube.1
                (ae_of_all _ fun _ ↦ inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))
                hF_ann.eventuallySubset).trans hcube.2
        _ = (40 * ‖x‖ + 1344 * xj) * M := by field_simp [Real.pi_ne_zero, hx_pos.ne']; ring
    · have hF_empty : F = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ by
        linarith [norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hy.1), hy.2]
      rw [hF_empty, setIntegral_empty, abs_zero]; positivity
  have hmis := region_mismatch_bound hM hωm hωb hx
  have h3 : |(sgn * (4 / Real.pi) * xj) * (I_Fk - I_Q)| ≤ 6 * xj * M := by
    rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi),
      abs_of_pos hxj_pos]
    have h4p : (4 / Real.pi) * (Real.pi + 1 / 2) ≤ 6 := by
      rw [mul_add, div_mul_cancel₀ _ Real.pi_ne_zero]
      have : 2 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      linarith [show (4 : ℝ) / Real.pi * (1 / 2) = 2 / Real.pi by ring]
    calc _ ≤ (4 / Real.pi) * xj * ((Real.pi + 1 / 2) * M) := by gcongr
      _ = ((4 / Real.pi) * (Real.pi + 1 / 2)) * (xj * M) := by ring
      _ ≤ 6 * xj * M := by nlinarith [mul_nonneg hxj_pos.le hM]
  have htotal : |L (diskBiotSavart ω x) - sgn * ksMainIntegral ω x * xj| ≤
      (56 * ‖x‖ + 1350 * xj) * M := by
    rw [show L (diskBiotSavart ω x) - sgn * ksMainIntegral ω x * xj =
        I_N + (I_F - sgn * (4 / Real.pi) * xj * I_Fk) +
          (sgn * (4 / Real.pi) * xj) * (I_Fk - I_Q) by rw [hsplit_u, ksMainIntegral_def]; ring]
    linarith [abs_add_le (I_N + (I_F - sgn * (4 / Real.pi) * xj * I_Fk))
      ((sgn * (4 / Real.pi) * xj) * (I_Fk - I_Q)),
      abs_add_le I_N (I_F - sgn * (4 / Real.pi) * xj * I_Fk)]
  rw [show L (diskBiotSavart ω x) / xj - sgn * ksMainIntegral ω x =
        (L (diskBiotSavart ω x) - sgn * ksMainIntegral ω x * xj) / xj by field_simp [hxj_pos.ne'],
    abs_div, abs_of_pos hxj_pos, div_le_iff₀ hxj_pos, ksErrorConst_def]
  exact (htotal.trans (mul_le_mul_of_nonneg_right
    (by nlinarith : 56 * ‖x‖ + 1350 * xj ≤ (56 * (1 + γ⁻¹) + 1350) * xj) hM)).trans_eq (by ring)

/-- Kiselev–Šverák key lemma for the horizontal velocity component `u₁` on the sector `D₁^γ`. -/
theorem kiselev_sverak_u1 {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ sectorX1 γ) :
    |(diskBiotSavart ω x).re / x.re + ksMainIntegral ω x| ≤ ksErrorConst γ * M := by
  have hre := re_pos_of_right hx.1
  have hsec : ‖x‖ ≤ (1 + γ⁻¹) * x.re := by
    have hlt : x.im < γ⁻¹ * x.re := by rw [inv_mul_eq_div, lt_div_iff₀ hγ]; linarith [hx.2]
    linarith [norm_le_add_re_im hre.le (im_pos_of_right hx.1).le]
  have h := kiselev_sverak_component_bound hM hωm hωb hωodd hx.1 Complex.reCLM
    Complex.abs_re_le_norm (sgn := -1) (by norm_num) hre hsec fun y hy hfar ↦ by
      rw [Complex.reCLM_apply]
      have h0 := abs_halfPlaneFoldedKernel_re_add_le hre.le (re_pos_of_right hy).le hfar
      rwa [show -1 * (4 / Real.pi) * x.re * ksIntegrand y = -((4 / Real.pi) * x.re * ksIntegrand y)
        by ring, sub_neg_eq_add]
  simpa only [Complex.reCLM_apply, neg_one_mul, sub_neg_eq_add] using h

/-- Existential remainder form of the Kiselev–Šverák key lemma for the horizontal component `u₁`. -/
theorem kiselev_sverak_u1_exists {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ sectorX1 γ) :
    ∃ B₁ : ℝ, |B₁| ≤ ksErrorConst γ * M ∧
      (diskBiotSavart ω x).re = -(ksMainIntegral ω x + B₁) * x.re := by
  refine ⟨-((diskBiotSavart ω x).re / x.re + ksMainIntegral ω x), ?_, ?_⟩
  · rw [abs_neg]; exact kiselev_sverak_u1 hγ hM hωm hωb hωodd hx
  · field_simp [(re_pos_of_right hx.1).ne']; ring

/-- Kiselev–Šverák key lemma for the vertical velocity component `u₂` on the sector `D₂^γ`. -/
theorem kiselev_sverak_u2 {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ sectorX2 γ) :
    |(diskBiotSavart ω x).im / x.im - ksMainIntegral ω x| ≤ ksErrorConst γ * M := by
  have him := im_pos_of_right hx.1
  have hsec : ‖x‖ ≤ (1 + γ⁻¹) * x.im := by
    have hlt : x.re < γ⁻¹ * x.im := by rw [inv_mul_eq_div, lt_div_iff₀ hγ]; linarith [hx.2]
    linarith [norm_le_add_re_im (re_pos_of_right hx.1).le him.le]
  have h := kiselev_sverak_component_bound hM hωm hωb hωodd hx.1 Complex.imCLM
    Complex.abs_im_le_norm (sgn := 1) (by norm_num) him hsec fun y hy hfar ↦ by
      simpa only [Complex.imCLM_apply, one_mul] using
        abs_halfPlaneFoldedKernel_im_sub_le him.le (im_pos_of_right hy).le hfar
  simpa only [Complex.imCLM_apply, one_mul] using h

/-- Existential remainder form of the Kiselev–Šverák key lemma for the vertical component `u₂`. -/
theorem kiselev_sverak_u2_exists {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ sectorX2 γ) :
    ∃ B₂ : ℝ, |B₂| ≤ ksErrorConst γ * M ∧
      (diskBiotSavart ω x).im = (ksMainIntegral ω x + B₂) * x.im := by
  refine ⟨(diskBiotSavart ω x).im / x.im - ksMainIntegral ω x,
    kiselev_sverak_u2 hγ hM hωm hωb hωodd hx, ?_⟩
  field_simp [(im_pos_of_right hx.1).ne']; ring

/-! ### 5. Polar-sector integrals, logarithmic upper bound, and measure-defect lower bound -/

private lemma integrableOn_ksIntegrand_annulus_subset {S : Set ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hSm : MeasurableSet S)
    (hS_sub : S ⊆ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R})
    (hS_nn : ∀ y ∈ S, 0 ≤ ksIntegrand y) :
    IntegrableOn ksIntegrand S volume := by
  refine (((inv_norm_sq_annulus_spec hr hrR).1.mono_set hS_sub).const_mul (1 / 2)).mono'
    measurable_ksIntegrand.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hSm] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn y hy)]
  exact (ksIntegrand_le_inv_two_norm_sq y).trans_eq (by ring)

/-- Exact polar-sector integral of `ksIntegrand` on `polarSector r₁ r₂ θ₁ θ₂`. -/
theorem ksIntegrand_polar_sector_integral {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi / 2) :
    ∫ y in polarSector r₁ r₂ θ₁ θ₂, ksIntegrand y =
      ((Real.cos (2 * θ₁) - Real.cos (2 * θ₂)) / 4) * Real.log (r₂ / r₁) := by
  rw [← integral_indicator (measurableSet_polarSector r₁ r₂ θ₁ θ₂),
    ← Complex.integral_comp_polarCoord_symm]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (polarSector r₁ r₂ θ₁ θ₂).indicator ksIntegrand
        (Complex.polarCoord.symm p))
      ((Set.Icc r₁ r₂ ×ˢ Set.Icc θ₁ θ₂).indicator
        (fun p : ℝ × ℝ ↦ p.1⁻¹ * (Real.cos p.2 * Real.sin p.2))) polarCoord.target := fun p hp ↦ by
    dsimp only
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    have harg : (Complex.polarCoord.symm p).arg = p.2 := by
      have h2 := congr_arg Prod.snd (Complex.polarCoord.right_inv hp)
      rwa [Complex.polarCoord_apply] at h2
    by_cases hmem : p ∈ Set.Icc r₁ r₂ ×ˢ Set.Icc θ₁ θ₂
    · rw [Set.indicator_of_mem (by rw [mem_polarSector_iff, hnorm, harg]; exact
          ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2⟩), Set.indicator_of_mem hmem,
        ksIntegrand_def, hnorm, Complex.polarCoord_symm_apply, smul_eq_mul]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero,
        mul_zero, mul_one]; field_simp [hp.1.ne']; ring
    · rw [Set.indicator_of_notMem (by
          rw [mem_polarSector_iff, hnorm, harg]
          exact fun h ↦ hmem ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩),
        Set.indicator_of_notMem hmem, smul_zero]
  have hsub : Set.Icc r₁ r₂ ×ˢ Set.Icc θ₁ θ₂ ⊆ polarCoord.target := fun _ hp ↦
    ⟨lt_of_lt_of_le hr₁ hp.1.1, ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_trans hθ₁ hp.2.1),
      lt_of_le_of_lt (le_trans hp.2.2 hθ₂) (by linarith [Real.pi_pos])⟩⟩
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setIntegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    Set.inter_eq_right.mpr hsub, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := fun r : ℝ ↦ r⁻¹)
      (g := fun θ : ℝ ↦ Real.cos θ * Real.sin θ) (s := Set.Icc r₁ r₂) (t := Set.Icc θ₁ θ₂),
    mul_comm, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr, ← intervalIntegral.integral_of_le hθ,
    integral_inv_of_pos hr₁ (lt_of_lt_of_le hr₁ hr)]
  congr 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -(Real.cos (2 * t) / 4))
    (f' := fun θ : ℝ ↦ Real.cos θ * Real.sin θ) (fun θ _ ↦ ((((Real.hasDerivAt_cos (2 * θ)).comp θ
      ((hasDerivAt_id θ).const_mul 2)).div_const 4).neg).congr_deriv
        (by rw [Real.sin_two_mul]; ring))
    (Real.continuous_cos.mul Real.continuous_sin).continuousOn.intervalIntegrable]; ring

/-- Upper bound `∫_{Q(x)} ksIntegrand ≤ log 2 - log ‖x‖` for every `x ∈ D⁺`. -/
theorem integral_ksIntegrand_upperRightQuad_le {x : ℂ} (hx : x ∈ diskUnitRight) :
    ∫ y in upperRightQuad x, ksIntegrand y ≤ Real.log 2 - Real.log ‖x‖ := by
  have hx_pos := norm_pos_of_right hx
  have hx2 : ‖x‖ ≤ 2 := (norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hx)).le
  have hsub : upperRightQuad x ⊆ polarSector ‖x‖ 2 0 (Real.pi / 2) := fun y hy ↦
    ⟨norm_le_of_mem_upperRightQuad hx hy,
      (norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hy.1)).le,
      Complex.arg_nonneg_iff.mpr (im_pos_of_right hy.1).le,
      le_of_lt (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (re_pos_of_right hy.1)))⟩
  have hks_nn_P : ∀ y ∈ polarSector ‖x‖ 2 0 (Real.pi / 2), 0 ≤ ksIntegrand y := fun y hy ↦
    ksIntegrand_nonneg (by
        rw [← Complex.norm_mul_cos_arg y]
        exact mul_nonneg (norm_nonneg _)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.2.2.1, Real.pi_pos], hy.2.2.2⟩))
      (Complex.arg_nonneg_iff.mp hy.2.2.1)
  have hval := ksIntegrand_polar_sector_integral hx_pos hx2 le_rfl (by positivity) le_rfl
  rw [mul_zero, Real.cos_zero, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi] at hval
  have hmono := setIntegral_mono_set (integrableOn_ksIntegrand_annulus_subset hx_pos hx2
      (measurableSet_polarSector ‖x‖ 2 0 (Real.pi / 2)) (fun _ hy ↦ ⟨hy.1, hy.2.1⟩) hks_nn_P)
    (ae_restrict_of_forall_mem (measurableSet_polarSector ‖x‖ 2 0 (Real.pi / 2)) hks_nn_P)
    hsub.eventuallySubset
  linarith [Real.log_div two_ne_zero hx_pos.ne', Real.log_nonneg ((one_le_div hx_pos).mpr hx2)]

/-- Logarithmic upper bound on `|(diskBiotSavart ω x).re|` for `x ∈ D⁺` with `x.im ≤ x.re`. -/
theorem abs_diskBiotSavart_re_le_log {M : ℝ} (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnitRight, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ diskUnitRight) (hxim : x.im ≤ x.re) :
    |(diskBiotSavart ω x).re| ≤
      M * ((4 / Real.pi) * (Real.log 2 - Real.log ‖x‖) + ksErrorConst (1 / 2)) * x.re := by
  have hre := re_pos_of_right hx
  have hks := kiselev_sverak_u1 (by norm_num : (0 : ℝ) < 1 / 2) hM hωm hωb hωodd
    (show x ∈ sectorX1 (1 / 2) from ⟨hx, by linarith⟩)
  have hmain : |ksMainIntegral ω x| ≤ M * ((4 / Real.pi) * (Real.log 2 - Real.log ‖x‖)) := by
    rw [ksMainIntegral_def, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi)]
    have hbd := abs_integral_ksIntegrand_mul_le (measurableSet_upperRightQuad x)
      (fun _ h ↦ h.1) hωb
      (integrableOn_ksIntegrand_of_lower hx (measurableSet_upperRightQuad x)
        (fun _ h ↦ mem_diskUnit_of_right h.1) (fun _ h ↦ norm_le_of_mem_upperRightQuad hx h))
      (integrableOn_ksIntegrand_mul_of_lower hωm hωb hx (measurableSet_upperRightQuad x)
        (fun _ h ↦ mem_diskUnit_of_right h.1) (fun _ h ↦ norm_le_of_mem_upperRightQuad hx h))
    have hle := integral_ksIntegrand_upperRightQuad_le hx
    calc _ ≤ (4 / Real.pi) * (M * ∫ y in upperRightQuad x, ksIntegrand y) := by gcongr
      _ ≤ M * ((4 / Real.pi) * (Real.log 2 - Real.log ‖x‖)) := by rw [mul_left_comm]; gcongr
  have htri : |(diskBiotSavart ω x).re / x.re| ≤
      |(diskBiotSavart ω x).re / x.re + ksMainIntegral ω x| + |ksMainIntegral ω x| := by
    simpa only [add_sub_cancel_right] using
      abs_sub ((diskBiotSavart ω x).re / x.re + ksMainIntegral ω x) (ksMainIntegral ω x)
  rw [← div_le_iff₀ hre, ← abs_of_pos hre, ← abs_div]; linarith

/-- Exact integral of `ksIntegrand` on the sector `r ≤ ‖y‖ ≤ 1`, `π / 6 ≤ arg y ≤ π / 3`. -/
theorem integral_ksIntegrand_sector_pi_div_six_pi_div_three {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫ y in polarSector r 1 (Real.pi / 6) (Real.pi / 3), ksIntegrand y =
      (1 / 4) * Real.log (1 / r) := by
  rw [ksIntegrand_polar_sector_integral hr hr1 (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; ring

/-- Exact integral of `ksIntegrand` on the sector `r₁ ≤ ‖y‖ ≤ r₂`, `π / 6 ≤ arg y ≤ π / 4`. -/
theorem integral_ksIntegrand_sector_pi_div_six_pi_div_four {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    ∫ y in polarSector r₁ r₂ (Real.pi / 6) (Real.pi / 4), ksIntegrand y =
      (1 / 8) * Real.log (r₂ / r₁) := by
  rw [ksIntegrand_polar_sector_integral hr₁ hr (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_three, Real.cos_pi_div_two]; ring

private lemma polarSector_interior_subset_diskUnitRight {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hθ₁ : Real.pi / 6 ≤ θ₁) (hθ₂ : θ₂ < Real.pi / 2) :
    {y ∈ polarSector r₁ r₂ θ₁ θ₂ | ‖y‖ < 1} ⊆ diskUnitRight := fun y ⟨hy, hlt⟩ ↦ by
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr₁ hy.1
  have hcos : 0 < Real.cos y.arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.2.2.1, Real.pi_pos], lt_of_le_of_lt hy.2.2.2 hθ₂⟩
  have hsin : (1 / 2 : ℝ) ≤ Real.sin y.arg := by
    rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (le_of_lt (lt_of_le_of_lt hy.2.2.2 hθ₂)) (le_trans hθ₁ hy.2.2.1)
  have him : ‖y‖ / 2 ≤ y.im := by rw [← Complex.norm_mul_sin_arg y]; nlinarith
  exact mem_diskUnitRight_iff.mpr ⟨mem_diskUnit_of_norm_sq_lt (by nlinarith),
    by rw [← Complex.norm_mul_cos_arg y]; exact mul_pos hy_pos hcos⟩

private lemma volume_ray_eq_zero {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    volume ({y : ℂ | y.arg = θ}) = 0 := by
  refine measure_mono_null (t := (LinearMap.ker (Complex.imCLM.toLinearMap -
      (Real.tan θ) • Complex.reCLM.toLinearMap) : Set ℂ)) (fun y hy ↦ by
    change y.im - Real.tan θ * y.re = 0
    rw [← Complex.norm_mul_sin_arg y, ← Complex.norm_mul_cos_arg y, hy, Real.tan_eq_sin_div_cos]
    field_simp [hcos]; ring) (Measure.addHaar_submodule volume _ fun htop ↦ ?_)
  have hmem : Complex.I ∈ (⊤ : Submodule ℝ ℂ) := trivial
  rw [← htop] at hmem; change Complex.I.im - Real.tan θ * Complex.I.re = 0 at hmem; simp at hmem

/-- Lower bound on `∫ ksIntegrand` over the open wedge `{y ∈ D⁺ | a < y.im < y.re ≤ b}`. -/
theorem integral_ksIntegrand_wedge_ge {a b : ℝ} (ha : 0 < a) (hab : 2 * a ≤ b) (hb : b ≤ 1) :
    (1 / 8) * Real.log (b / (2 * a)) ≤
      ∫ y in {y ∈ diskUnitRight | a < y.im ∧ y.im < y.re ∧ y.re ≤ b}, ksIntegrand y := by
  set W : Set ℂ := {y ∈ diskUnitRight | a < y.im ∧ y.im < y.re ∧ y.re ≤ b}
  have hWm : MeasurableSet W := measurableSet_diskUnitRight.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
      ((isOpen_lt Complex.continuous_im Complex.continuous_re).measurableSet.inter
        (isClosed_le Complex.continuous_re continuous_const).measurableSet))
  have hW_int : IntegrableOn ksIntegrand W volume :=
    integrableOn_ksIntegrand_annulus_subset ha (by linarith : a ≤ 2) hWm
      (fun y hy ↦ ⟨(le_of_lt hy.2.1).trans ((le_abs_self _).trans (Complex.abs_im_le_norm y)),
        (norm_lt_two_of_mem_diskUnit (mem_diskUnit_of_right hy.1)).le⟩)
      (fun _ hy ↦ ksIntegrand_nonneg (re_pos_of_right hy.1).le (im_pos_of_right hy.1).le)
  have hP_ae_W : polarSector (2 * a) b (Real.pi / 6) (Real.pi / 4) ≤ᵐ[volume] W := by
    rw [ae_subset]
    refine measure_mono_null (t := {y : ℂ | ‖y‖ = 1} ∪ {y : ℂ | y.arg = Real.pi / 6} ∪
        {y : ℂ | y.arg = Real.pi / 4}) (fun y ⟨hyP, hyW⟩ ↦ ?_)
      (by simp [measure_union_null, volume_sphere_zero_eq_zero 1,
        volume_ray_eq_zero (by rw [Real.cos_pi_div_six]; positivity),
        volume_ray_eq_zero (by rw [Real.cos_pi_div_four]; positivity)])
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or] at hnot
    have hgt6 : Real.pi / 6 < y.arg := lt_of_le_of_ne hyP.2.2.1 (Ne.symm hnot.1.2)
    have hlt4 : y.arg < Real.pi / 4 := lt_of_le_of_ne hyP.2.2.2 hnot.2
    have hsin6 : (1 / 2 : ℝ) < Real.sin y.arg := by
      rw [← Real.sin_pi_div_six]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hgt6
    have him_lt_re : y.im < y.re := by
      rw [← Complex.norm_mul_sin_arg y, ← Complex.norm_mul_cos_arg y]
      have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hlt4
      have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hlt4
      rw [Real.sin_pi_div_four] at h1; rw [Real.cos_pi_div_four] at h2
      exact mul_lt_mul_of_pos_left (by linarith) (lt_of_lt_of_le (by positivity) hyP.1)
    exact hyW ⟨polarSector_interior_subset_diskUnitRight (by positivity : 0 < 2 * a) le_rfl
        (by linarith [Real.pi_pos]) ⟨hyP, lt_of_le_of_ne (hyP.2.1.trans hb) hnot.1.1⟩,
      by rw [← Complex.norm_mul_sin_arg y]; nlinarith [hyP.1], him_lt_re,
      ((le_abs_self _).trans (Complex.abs_re_le_norm y)).trans hyP.2.1⟩
  rw [← integral_ksIntegrand_sector_pi_div_six_pi_div_four (by positivity : 0 < 2 * a) hab]
  exact setIntegral_mono_set hW_int (ae_restrict_of_forall_mem hWm fun _ hy ↦
    ksIntegrand_nonneg (re_pos_of_right hy.1).le (im_pos_of_right hy.1).le) hP_ae_W

/-- Upper bound `∫_{[b, 1] × [0, b]} ksIntegrand ≤ 1` for every `0 < b ≤ 1`. -/
theorem integral_ksIntegrand_rect_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∫ y in {y : ℂ | b ≤ y.re ∧ y.re ≤ 1 ∧ 0 ≤ y.im ∧ y.im ≤ b}, ksIntegrand y ≤ 1 := by
  set R : Set ℂ := {y : ℂ | y.re ∈ Set.Icc b 1 ∧ y.im ∈ Set.Icc 0 b}
  have hRm : MeasurableSet R := (isClosed_Icc.preimage Complex.continuous_re).measurableSet.inter
    (isClosed_Icc.preimage Complex.continuous_im).measurableSet
  have hrect := integral_rect_mul_spec hb1 hb.le
    (((continuousOn_pow 2).inv₀ fun (t : ℝ) (ht : t ∈ Set.Icc b 1) ↦
      pow_ne_zero 2 (lt_of_lt_of_le hb ht.1).ne').integrableOn_Icc)
    (integrableOn_const (by simp : volume (Set.Icc (0 : ℝ) b) ≠ ⊤) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 b) volume)
  have hks_le : ∀ y ∈ R, ksIntegrand y ≤ (y.re ^ 2)⁻¹ * (1 : ℝ) := fun y hy ↦ by
    have hyr : 0 < y.re := lt_of_lt_of_le hb hy.1.1
    have hnsq : y.re ^ 2 ≤ ‖y‖ ^ 2 := by rw [norm_sq_eq_re_sq_add_im_sq]; nlinarith [sq_nonneg y.im]
    rw [mul_one]; exact (ksIntegrand_le_inv_two_norm_sq y).trans <| by
      rw [inv_le_inv₀ (by nlinarith [sq_pos_of_pos hyr]) (sq_pos_of_pos hyr)]; nlinarith
  have hint_ks : IntegrableOn ksIntegrand R volume := hrect.1.mono'
    measurable_ksIntegrand.aestronglyMeasurable (ae_restrict_of_forall_mem hRm fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ksIntegrand_nonneg (lt_of_lt_of_le hb hy.1.1).le hy.2.1)]
      exact hks_le y hy)
  rw [show {y : ℂ | b ≤ y.re ∧ y.re ≤ 1 ∧ 0 ≤ y.im ∧ y.im ≤ b} = R by
    ext y; simp only [R, mem_ofPred_eq, mem_Icc, and_assoc]]
  calc ∫ y in R, ksIntegrand y ≤ (∫ t in b..1, (t ^ 2)⁻¹) * (∫ _ in (0 : ℝ)..b, (1 : ℝ)) :=
        (integral_mono_ae hint_ks hrect.1 (ae_restrict_of_forall_mem hRm hks_le)).trans_eq hrect.2
    _ = 1 - b := by
        rw [intervalIntegral_inv_sq hb hb1, inv_one, intervalIntegral.integral_const, smul_eq_mul,
          mul_one, sub_zero]; field_simp [hb.ne']
    _ ≤ 1 := by linarith

private lemma cap_affine_arith {δ m₁ m₃ I_PE I_U : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hm₁ : 0 ≤ m₁) (hm₃ : 0 ≤ m₃) (hm : m₁ + m₃ ≤ δ ^ 2)
    (hPE1 : I_PE ≤ m₁ / (32 * δ ^ 2)) (hPE2 : I_PE ≤ (1 / 4) * (-Real.log (4 * δ)))
    (hU : 1 / 32 ≤ I_U) :
    (Real.pi / 16) * (-Real.log (4 * δ)) ≤
      ((1 / 4) * (-Real.log (4 * δ)) - I_PE) + (I_U - m₃ / 2) := by
  set L : ℝ := -Real.log (4 * δ)
  have hpi4 := Real.pi_lt_four; have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h1 : (Real.pi / 16) * L - (1 / 4) * L + I_PE ≤ (Real.pi / 128) * (m₁ / δ ^ 2) := by
    by_cases hcase : L ≤ m₁ / (8 * δ ^ 2)
    · have := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ Real.pi / 16)
      linarith [show (Real.pi / 16) * (m₁ / (8 * δ ^ 2)) = (Real.pi / 128) * (m₁ / δ ^ 2) by ring]
    · have := mul_le_mul_of_nonneg_left (le_of_not_ge hcase)
        (by linarith : 0 ≤ 1 / 4 - Real.pi / 16)
      linarith [show m₁ / (32 * δ ^ 2) - (1 / 4 - Real.pi / 16) * (m₁ / (8 * δ ^ 2)) =
        (Real.pi / 128) * (m₁ / δ ^ 2) by ring]
  have h2 : (Real.pi / 128) * (m₁ / δ ^ 2) ≤ 1 / 32 - m₃ / 2 :=
    (show (Real.pi / 128) * (m₁ / δ ^ 2) ≤ (1 / 32) * (m₁ / δ ^ 2) by
      have : 0 ≤ m₁ / δ ^ 2 := div_nonneg hm₁ hδ2_pos.le; nlinarith).trans
      (by rw [mul_div_assoc', div_le_iff₀ hδ2_pos]; nlinarith [show δ ^ 2 ≤ 1 / 16 by nlinarith])
  linarith

/-- Measure-defect rearrangement lower bound on `ksMainIntegral`: if `0 ≤ ω ≤ M` on `D⁺` and
`volume {y ∈ D⁺ | ω y < α M} ≤ δ²` with `0 < δ ≤ 1/4`, then for every `x ∈ D⁺` with `‖x‖ < 2δ`,
`ksMainIntegral ω x ≥ M * (α * (-log (4 δ)) / 4)`. -/
theorem ksMainIntegral_ge_of_measure_defect {δ α M : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hα : 0 < α) (hM : 0 ≤ M) {ω : ℂ → ℝ}
    (hωm : Measurable ω) (hωnn : ∀ y ∈ diskUnitRight, 0 ≤ ω y)
    (hωb : ∀ y ∈ diskUnitRight, ω y ≤ M)
    (hmeas : volume {y ∈ diskUnitRight | ω y < α * M} ≤ ENNReal.ofReal (δ ^ 2))
    {x : ℂ} (hx : x ∈ diskUnitRight) (hx2δ : ‖x‖ < 2 * δ) :
    M * (α * (-Real.log (4 * δ)) / 4) ≤ ksMainIntegral ω x := by
  set E : Set ℂ := {y ∈ diskUnitRight | ω y < α * M}
  set P₀ : Set ℂ := {y ∈ polarSector (4 * δ) 1 (Real.pi / 6) (Real.pi / 3) | ‖y‖ < 1}
  set U : Set ℂ := polarSector 1 (4 / 3) (Real.pi / 4) (Real.pi / 3)
  have hEm : MeasurableSet E := measurableSet_diskUnitRight.inter (hωm measurableSet_Iio)
  have hP₀m : MeasurableSet P₀ := (measurableSet_polarSector (4 * δ) 1 (Real.pi / 6)
    (Real.pi / 3)).inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hUm : MeasurableSet U := measurableSet_polarSector 1 (4 / 3) (Real.pi / 4) (Real.pi / 3)
  have hcos_ge : ∀ {y : ℂ}, 0 ≤ y.arg → y.arg ≤ Real.pi / 3 → (1 / 2 : ℝ) ≤ Real.cos y.arg :=
    fun h1 h2 ↦ by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos]) h2
  have hP₀_sub_Q : P₀ ⊆ upperRightQuad x := fun y ⟨hyP, hlt⟩ ↦ by
    have hcos := hcos_ge (by linarith [hyP.2.2.1, Real.pi_pos]) hyP.2.2.2
    have hsin : (1 / 2 : ℝ) ≤ Real.sin y.arg := by
      rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [hyP.2.2.2, Real.pi_pos]) hyP.2.2.1
    exact ⟨polarSector_interior_subset_diskUnitRight (by positivity : 0 < 4 * δ) le_rfl
        (by linarith [Real.pi_pos]) ⟨hyP, hlt⟩,
      by rw [← Complex.norm_mul_cos_arg y]
         nlinarith [hyP.1, (le_abs_self x.re).trans (Complex.abs_re_le_norm x)],
      by rw [← Complex.norm_mul_sin_arg y]
         nlinarith [hyP.1, (le_abs_self x.im).trans (Complex.abs_im_le_norm x)]⟩
  have hU_sub_Q : U ⊆ upperRightQuad x := fun y hy ↦ by
    have hcos := hcos_ge (by linarith [hy.2.2.1, Real.pi_pos]) hy.2.2.2
    have hsin : Real.sqrt 2 / 2 ≤ Real.sin y.arg := by
      rw [← Real.sin_pi_div_four]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [hy.2.2.2, Real.pi_pos]) hy.2.2.1
    have h43_sq : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two]; norm_num
    have hre : 1 / 2 ≤ y.re := by rw [← Complex.norm_mul_cos_arg y]; nlinarith [hy.1]
    have him : ‖y‖ * (Real.sqrt 2 / 2) ≤ y.im := by
      rw [← Complex.norm_mul_sin_arg y]; exact mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
    have hpos_diff : 0 < ‖y‖ * (Real.sqrt 2 - ‖y‖) :=
      mul_pos (lt_of_lt_of_le zero_lt_one hy.1) (by linarith [hy.2.1])
    exact ⟨mem_diskUnitRight_iff.mpr ⟨mem_diskUnit_of_norm_sq_lt (by nlinarith), by linarith⟩,
      by linarith [(le_abs_self x.re).trans (Complex.abs_re_le_norm x)],
      by have : 1 / 2 ≤ y.im := by nlinarith [hy.1]
         linarith [(le_abs_self x.im).trans (Complex.abs_im_le_norm x)]⟩
  have hQ_ks_int := integrableOn_ksIntegrand_of_lower hx (measurableSet_upperRightQuad x)
    (fun _ h ↦ mem_diskUnit_of_right h.1) (fun _ h ↦ norm_le_of_mem_upperRightQuad hx h)
  have hP₀_int := hQ_ks_int.mono_set hP₀_sub_Q; have hU_int := hQ_ks_int.mono_set hU_sub_Q
  have hdisj : Disjoint P₀ U := Set.disjoint_left.mpr fun _ hP hU ↦ not_le.mpr hP.2 hU.1
  have hfin_E : volume E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmeas
  have hfin1 := ne_top_of_le_ne_top hfin_E (measure_mono (Set.inter_subset_right : P₀ ∩ E ⊆ E))
  have hfin3 := ne_top_of_le_ne_top hfin_E (measure_mono (Set.inter_subset_right : U ∩ E ⊆ E))
  have hm_sum : (volume (P₀ ∩ E)).toReal + (volume (U ∩ E)).toReal ≤ δ ^ 2 := by
    rw [← ENNReal.toReal_add hfin1 hfin3,
      ← measure_union (hdisj.mono Set.inter_subset_left Set.inter_subset_left) (hUm.inter hEm)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono
      (Set.union_subset Set.inter_subset_right Set.inter_subset_right)).trans hmeas)).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg δ))
  have hP₀_val : ∫ y in P₀, ksIntegrand y = (1 / 4) * (-Real.log (4 * δ)) := by
    have hP₀_ae : P₀ =ᵐ[volume] polarSector (4 * δ) 1 (Real.pi / 6) (Real.pi / 3) :=
      ae_eq_set.mpr ⟨measure_mono_null (t := ∅) (fun _ h ↦ h.2 h.1.1) (by simp),
        measure_mono_null (t := {y : ℂ | ‖y‖ = 1}) (fun _ ⟨h1, h2⟩ ↦
          le_antisymm h1.2.1 (le_of_not_gt fun hlt ↦ h2 ⟨h1, hlt⟩))
          (volume_sphere_zero_eq_zero 1)⟩
    rw [setIntegral_congr_set hP₀_ae,
      integral_ksIntegrand_sector_pi_div_six_pi_div_three (by positivity) (by linarith),
      Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]
  have hcap : ∀ {A : Set ℂ} {r : ℝ}, 0 < r → MeasurableSet A → IntegrableOn ksIntegrand A volume →
      volume (A ∩ E) ≠ ⊤ → (∀ y ∈ A, r ≤ ‖y‖) →
      ∫ y in A ∩ E, ksIntegrand y ≤ (volume (A ∩ E)).toReal / (2 * r ^ 2) :=
    fun {A r} _ hAm hAi hfin hrA ↦ (integral_mono_ae (hAi.mono_set Set.inter_subset_left)
      (integrableOn_const (C := (2 * r ^ 2)⁻¹) hfin) (ae_restrict_of_forall_mem (hAm.inter hEm)
        fun y hy ↦ (ksIntegrand_le_inv_two_norm_sq y).trans
          (by dsimp only; gcongr; exact hrA y hy.1))).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring)
  have hU_ge : (1 / 32 : ℝ) ≤ ∫ y in U, ksIntegrand y := by
    rw [ksIntegrand_polar_sector_integral one_pos (by norm_num) (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_div_two, Real.cos_pi_sub, Real.cos_pi_div_three, div_one]
    have hlb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at hlb ⊢; linarith
  have hmain_int : (Real.pi / 16) * (-Real.log (4 * δ)) ≤
      ∫ y in (P₀ \ E) ∪ (U \ E), ksIntegrand y := by
    rw [setIntegral_union (hdisj.mono Set.sdiff_subset Set.sdiff_subset) (hUm.diff hEm)
      (hP₀_int.mono_set Set.sdiff_subset) (hU_int.mono_set Set.sdiff_subset)]
    have hPE1 : ∫ y in P₀ ∩ E, ksIntegrand y ≤ (volume (P₀ ∩ E)).toReal / (32 * δ ^ 2) :=
      (hcap (by positivity : 0 < 4 * δ) hP₀m hP₀_int hfin1 fun _ hy ↦ hy.1.1).trans_eq (by ring)
    have hUE : ∫ y in U ∩ E, ksIntegrand y ≤ (volume (U ∩ E)).toReal / 2 :=
      (hcap one_pos hUm hU_int hfin3 fun _ hy ↦ hy.1).trans_eq (by ring)
    have hPE2 : ∫ y in P₀ ∩ E, ksIntegrand y ≤ (1 / 4) * (-Real.log (4 * δ)) := hP₀_val ▸
      setIntegral_mono_set hP₀_int (ae_restrict_of_forall_mem hP₀m fun _ hy ↦
        ksIntegrand_nonneg (re_pos_of_right (hP₀_sub_Q hy).1).le
          (im_pos_of_right (hP₀_sub_Q hy).1).le) Set.inter_subset_left.eventuallySubset
    linarith [(integral_inter_add_sdiff hEm hP₀_int).symm,
      (integral_inter_add_sdiff hEm hU_int).symm,
      cap_affine_arith hδ hδ4 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm_sum hPE1 hPE2 hU_ge]
  have hQ_kω_int : IntegrableOn (fun y ↦ ksIntegrand y * ω y) (upperRightQuad x) volume :=
    (hQ_ks_int.const_mul M).mono' (measurable_ksIntegrand.mul hωm).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_upperRightQuad x) fun y hy ↦ by
        have hnn := ksIntegrand_nonneg (re_pos_of_right hy.1).le (im_pos_of_right hy.1).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (hωnn y hy.1)), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hωb y hy.1) hnn)
  have hsub_all : (P₀ \ E) ∪ (U \ E) ⊆ upperRightQuad x :=
    Set.union_subset (Set.sdiff_subset.trans hP₀_sub_Q) (Set.sdiff_subset.trans hU_sub_Q)
  have hle_Q : (α * M) * ∫ y in (P₀ \ E) ∪ (U \ E), ksIntegrand y ≤
      ∫ y in upperRightQuad x, ksIntegrand y * ω y := by
    rw [← integral_const_mul]
    exact (integral_mono_ae ((hQ_ks_int.mono_set hsub_all).const_mul (α * M))
      (hQ_kω_int.mono_set hsub_all)
      (ae_restrict_of_forall_mem ((hP₀m.diff hEm).union (hUm.diff hEm)) fun y hy ↦ by
        have hyQ := hsub_all hy
        have hωge : α * M ≤ ω y := by
          by_contra hlt; push Not at hlt; exact (hy.elim And.right And.right) ⟨hyQ.1, hlt⟩
        have hnn := ksIntegrand_nonneg (re_pos_of_right hyQ.1).le (im_pos_of_right hyQ.1).le
        dsimp only; rw [mul_comm (α * M)]; exact mul_le_mul_of_nonneg_left hωge hnn)).trans
      (setIntegral_mono_set hQ_kω_int (ae_restrict_of_forall_mem (measurableSet_upperRightQuad x)
        fun y hy ↦ mul_nonneg (ksIntegrand_nonneg (re_pos_of_right hy.1).le
          (im_pos_of_right hy.1).le) (hωnn y hy.1)) hsub_all.eventuallySubset)
  rw [ksMainIntegral_def]
  calc M * (α * (-Real.log (4 * δ)) / 4)
      = (4 / Real.pi) * ((α * M) * ((Real.pi / 16) * (-Real.log (4 * δ)))) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ (4 / Real.pi) * ((α * M) * ∫ y in (P₀ \ E) ∪ (U \ E), ksIntegrand y) := by gcongr
    _ ≤ (4 / Real.pi) * ∫ y in upperRightQuad x, ksIntegrand y * ω y := by gcongr

/-! ### 6. Non-vacuity witnesses -/

/-- Concrete witness in `sectorX1 (1 / 2)`. -/
theorem witness_mem_sectorX1 : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ sectorX1 (1 / 2) :=
  ⟨mem_diskUnitRight_iff.mpr ⟨mem_diskUnit_of_norm_sq_lt
    (by rw [norm_sq_eq_re_sq_add_im_sq]; norm_num), by norm_num⟩, by norm_num⟩

/-- Concrete witness in `sectorX2 (1 / 2)`. -/
theorem witness_mem_sectorX2 : (⟨1 / 4, 1 / 2⟩ : ℂ) ∈ sectorX2 (1 / 2) :=
  ⟨mem_diskUnitRight_iff.mpr ⟨mem_diskUnit_of_norm_sq_lt
    (by rw [norm_sq_eq_re_sq_add_im_sq]; norm_num), by norm_num⟩, by norm_num⟩

/-- Strict positivity witness for `ksErrorConst (1 / 2)`. -/
theorem ksErrorConst_half_pos : 0 < ksErrorConst (1 / 2) := ksErrorConst_pos (by norm_num)

end PlanarEuler
end
end
