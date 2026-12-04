/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ComparisonFunction
public import PaperLib.Geometry.Riemannian.HessianComparison
public import PaperLib.Geometry.Riemannian.SpaceForm
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Borbély's Convex Barrier, Iterative Volume Optimization, and Borisenko Lower Bounds

This module develops analytic, metric-measure, and Riemannian-geometric tools for convex sets in
negatively curved manifolds and normed spaces:

1. **Borbély's convex barrier Hessian positivity**: the algebraic tangent-plane positivity theorem
   `borbelyBarrier_quadratic_pos` for `Φ(x) = (1 - exp (-a d₁ x)) + (1 - exp (-a d₂ x))` with
   `0 < a ≤ k₁ / 4`, its general Riemannian lift `hessian_borbelyBarrier_pos_of_hessian_ge` for
   arbitrary smooth unit-gradient distance-like functions (covering half-space and geodesic-ray
   distances), the point-distance specialization `hessian_borbelyBarrier_pos` via Hessian comparison
   under radial sectional curvature `≤ -k₁ ^ 2`, and the radial sharpness counterexample
   `not_hessian_dist_ge_sq_sub_sq_mul_tanh`.
2. **Borbély's sublevel-set geometry, volume increment optimization, and `m`-step measure bound**:
   `borbelyBarrierSet`, `borbely_tube_radius_lt`, `borbelyBarrierSet_subset_cthickening_union`,
   `borbelyBarrierSet_sdiff_subset_three_parts`, `borbelyCutoff`, `borbelyExponent`,
   `borbely_step_optimization`, `borbely_iterated_volume_bound`,
   `measure_le_add_of_three_part_decomp`, and `borbely_iterated_hull_measure_bound`.
3. **Borisenko `λ`-convex volume lower bounds, Euclidean homothety thickening, and space-form
   ball volume-to-area sandwich**: `hyperbolicDisk_area_ge_borisenko`, `borisenkoCutoff`,
   `borisenkoVolConst`, `borisenko_volume_lower_bound_of_parallel_area` (with `1 ≤ n` guards),
   `normedSpace_convex_cthickening_le_homothety`, `spaceFormBallVolFactor_div_sphereArea_ge`, and
   `spaceFormBallVolFactor_div_sphereArea_lt` (demonstrating the uniform `(n - 1)⁻¹ k₂⁻¹` ceiling
   on hyperbolic ball volume-to-area ratios for `2 ≤ n`).
4. **Concrete hyperbolic space-form witnesses** on `WithMetric (hyperbolicModelMetric 1 hb)`.

## Main declarations
* `borbelyBarrier`, `borbelyBarrier_def`, `borbelyBarrier_comm`, `borbelyBarrier_zero`,
  `borbelyBarrier_quadratic_pos`, `hessian_borbelyBarrier_pos_of_hessian_ge`,
  `hessian_borbelyBarrier_pos`, `not_hessian_dist_ge_sq_sub_sq_mul_tanh`
* `borbely_tube_radius_lt`, `borbelyBarrierSet`, `borbelyBarrierSet_def`,
  `mem_borbelyBarrierSet_iff`, `borbelyBarrierSet_subset_cthickening_union`,
  `borbelyBarrierSet_sdiff_subset_three_parts`, `borbelyExponent`, `borbelyExponent_def`,
  `borbelyCutoff`, `borbelyCutoff_def`, `borbely_step_optimization`,
  `borbely_iterated_volume_bound`, `measure_le_add_of_three_part_decomp`,
  `borbely_iterated_hull_measure_bound`
* `hyperbolicDisk_area_ge_borisenko`, `borisenkoCutoff`, `borisenkoCutoff_def`,
  `borisenkoCutoff_pos`, `borisenkoVolConst`, `borisenkoVolConst_def`, `borisenkoVolConst_pos`,
  `borisenko_volume_lower_bound_of_parallel_area`, `normedSpace_convex_cthickening_le_homothety`,
  `spaceFormBallVolFactor_div_sphereArea_ge`, `spaceFormBallVolFactor_div_sphereArea_lt`
* `hyperbolicModel_hessian_borbelyBarrier_witness`,
  `hyperbolicModel_not_hessian_dist_ge_sq_sub_sq_mul_tanh_witness`
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Borbély's convex barrier: algebraic core and Riemannian Hessian positivity -/

section BorbelyBarrierAlgebra

/-- **Borbély's two-point barrier function** with decay parameter `a` and scalar distance-like
functions `d₁, d₂ : M → ℝ`: `Φ(x) = (1 - exp (-a * d₁ x)) + (1 - exp (-a * d₂ x))`. -/
def borbelyBarrier {M : Type*} (a : ℝ) (d₁ d₂ : M → ℝ) (x : M) : ℝ :=
  (1 - Real.exp (-a * d₁ x)) + (1 - Real.exp (-a * d₂ x))

/-- Unfolding identity for `borbelyBarrier`. -/
theorem borbelyBarrier_def {M : Type*} (a : ℝ) (d₁ d₂ : M → ℝ) (x : M) :
    borbelyBarrier a d₁ d₂ x = (1 - Real.exp (-a * d₁ x)) + (1 - Real.exp (-a * d₂ x)) := by rfl

/-- Symmetry of `borbelyBarrier` in its two distance arguments. -/
theorem borbelyBarrier_comm {M : Type*} (a : ℝ) (d₁ d₂ : M → ℝ) (x : M) :
    borbelyBarrier a d₁ d₂ x = borbelyBarrier a d₂ d₁ x := by
  simp only [borbelyBarrier_def, add_comm]

/-- At decay parameter `a = 0`, `borbelyBarrier` vanishes identically. -/
@[simp]
theorem borbelyBarrier_zero {M : Type*} (d₁ d₂ : M → ℝ) (x : M) :
    borbelyBarrier 0 d₁ d₂ x = 0 := by simp [borbelyBarrier_def]

/-- Helper: `tanh` is strictly increasing on `ℝ`. -/
private lemma tanh_strictMono : StrictMono Real.tanh := fun x y hxy ↦ by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < (Real.exp x + Real.exp (-x)) / 2 := by positivity
  have h2 : 0 < (Real.exp y + Real.exp (-y)) / 2 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  have hlt : Real.exp x * Real.exp (-y) < Real.exp y * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  nlinarith

/-- Helper: `tanh (4 * log (1 + t)) = ((1 + t) ^ 8 - 1) / ((1 + t) ^ 8 + 1)` for `0 < 1 + t`. -/
private lemma tanh_four_mul_log {t : ℝ} (ht : 0 < 1 + t) :
    Real.tanh (4 * Real.log (1 + t)) = ((1 + t) ^ 8 - 1) / ((1 + t) ^ 8 + 1) := by
  have he4 : Real.exp (4 * Real.log (1 + t)) = (1 + t) ^ 4 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log ht]; norm_cast
  have hpow : (1 + t) ^ 4 ≠ 0 := pow_ne_zero 4 ht.ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, he4]
  have hden : ((1 + t) ^ 4 + ((1 + t) ^ 4)⁻¹) / 2 ≠ 0 := by positivity
  have hden2 : (1 + t) ^ 8 + 1 ≠ 0 := by positivity
  field_simp [hpow, hden, hden2]

/-- Helper: for `0 < t ≤ 1`, `4 * a ≤ k₁`, `0 < a`, we have
`a * t * (1 + t) < k₁ * (((1 + t) ^ 8 - 1) / ((1 + t) ^ 8 + 1))`. -/
private lemma borbely_poly_step {t k₁ a : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1)
    (ha : 0 < a) (hak : a ≤ k₁ / 4) :
    a * t * (1 + t) < k₁ * (((1 + t) ^ 8 - 1) / ((1 + t) ^ 8 + 1)) := by
  have hbernoulli : 1 + 8 * t ≤ (1 + t) ^ 8 := by
    have := one_add_mul_le_pow (a := t) (by linarith : (-2 : ℝ) ≤ t) 8
    norm_num at this; linarith
  have hden : 0 < (1 + t) ^ 8 + 1 := by positivity
  rw [← mul_div_assoc k₁, lt_div_iff₀ hden]
  have hpoly : 0 < t * (30 - 10 * t - 8 * t ^ 2) := mul_pos ht_pos (by nlinarith)
  have hfac : 0 ≤ 4 - t - t ^ 2 := by nlinarith
  have h4step : t * (1 + t) * ((1 + t) ^ 8 + 1) < 4 * ((1 + t) ^ 8 - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hbernoulli hfac
    linarith [hpoly, hmul]
  have hk4 : 4 * a * ((1 + t) ^ 8 - 1) ≤ k₁ * ((1 + t) ^ 8 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4a := mul_lt_mul_of_pos_left h4step ha
  linarith

/-- Helper: the symmetric reduced case `exp (-a * τ) ≤ 1 / 2` and `‖X‖ = 1` of
`borbelyBarrier_quadratic_pos`. -/
private lemma borbelyBarrier_quadratic_pos_unit_le_half {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {N₁ N₂ X : V} (hN₁ : ‖N₁‖ = 1) (hN₂ : ‖N₂‖ = 1)
    (hN₁₂ : 0 ≤ ⟪N₁, N₂⟫_ℝ) (hX : ‖X‖ = 1) {τ r k₁ a : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hk₁ : 0 < k₁) (ha : 0 < a) (hak : a ≤ k₁ / 4)
    (hlevel : Real.exp (-a * τ) + Real.exp (-a * r) = 1)
    (hs_le : Real.exp (-a * τ) ≤ 1 / 2)
    (htang : Real.exp (-a * τ) * ⟪N₁, X⟫_ℝ + Real.exp (-a * r) * ⟪N₂, X⟫_ℝ = 0) :
    0 < a * Real.exp (-a * τ) *
          (k₁ * Real.tanh (k₁ * τ) * (‖X‖ ^ 2 - ⟪N₁, X⟫_ℝ ^ 2) - a * ⟪N₁, X⟫_ℝ ^ 2) +
        a * Real.exp (-a * r) *
          (k₁ * Real.tanh (k₁ * r) * (‖X‖ ^ 2 - ⟪N₂, X⟫_ℝ ^ 2) - a * ⟪N₂, X⟫_ℝ ^ 2) := by
  set s : ℝ := Real.exp (-a * τ)
  have hs_pos : 0 < s := Real.exp_pos _
  have h1s_eq : Real.exp (-a * r) = 1 - s := by linarith
  have h1s_pos : 0 < 1 - s := by linarith [Real.exp_pos (-a * r)]
  set u₁ : ℝ := ⟪N₁, X⟫_ℝ
  set u₂ : ℝ := ⟪N₂, X⟫_ℝ
  have htang' : s * u₁ + (1 - s) * u₂ = 0 := by rwa [← h1s_eq]
  set t : ℝ := s / (1 - s)
  have ht_pos : 0 < t := div_pos hs_pos h1s_pos
  have ht_le_one : t ≤ 1 := (div_le_one h1s_pos).mpr (by linarith)
  have h1t_pos : 0 < 1 + t := by linarith
  have hs_t : s = t / (1 + t) := by dsimp only [t]; field_simp [h1s_pos.ne', h1t_pos.ne']; ring
  have h1s_t : 1 - s = 1 / (1 + t) := by
    dsimp only [t]; field_simp [h1s_pos.ne', h1t_pos.ne']; ring
  have hu2_t : u₂ = -t * u₁ := by dsimp only [t]; field_simp [h1s_pos.ne']; linarith
  have hu12_nonpos : u₁ * u₂ ≤ 0 := by rw [hu2_t]; nlinarith [sq_nonneg u₁]
  have hu_sq_le : u₁ ^ 2 + u₂ ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ‖X - (u₁ • N₁ + u₂ • N₂)‖ ^ 2 := sq_nonneg _
    have hexp : ‖X - (u₁ • N₁ + u₂ • N₂)‖ ^ 2 =
        1 - u₁ ^ 2 - u₂ ^ 2 + 2 * u₁ * u₂ * ⟪N₁, N₂⟫_ℝ := by
      rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, hN₁, hN₂, hX, mul_one, mul_one, one_pow, sq_abs, sq_abs,
        inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm N₁ X, real_inner_comm N₂ X]
      change 1 - 2 * (u₁ * u₁ + u₂ * u₂) + (u₁ ^ 2 + 2 * (u₁ * (u₂ * ⟪N₁, N₂⟫_ℝ)) + u₂ ^ 2) = _
      ring
    rw [hexp] at h0
    linarith [mul_nonpos_of_nonpos_of_nonneg hu12_nonpos hN₁₂]
  have hu1_sq_le : u₁ ^ 2 ≤ 1 / (1 + t ^ 2) := by
    rw [hu2_t] at hu_sq_le; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog_eq : a * r = Real.log (1 + t) := by
    have hinv : Real.exp (a * r) = 1 + t := by
      rw [← inv_inv (Real.exp (a * r)), ← Real.exp_neg, show -(a * r) = -a * r by ring,
        h1s_eq, h1s_t, one_div, inv_inv]
    rw [← hinv, Real.log_exp]
  have htanh_r_ge : ((1 + t) ^ 8 - 1) / ((1 + t) ^ 8 + 1) ≤ Real.tanh (k₁ * r) := by
    rw [← tanh_four_mul_log h1t_pos]
    exact tanh_strictMono.monotone (by nlinarith [Real.log_nonneg (by linarith : 1 ≤ 1 + t)])
  have htanh_tau_pos : 0 < Real.tanh (k₁ * τ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk₁ hτ)) (Real.cosh_pos _)
  have htanh_r_pos : 0 < Real.tanh (k₁ * r) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk₁ hr)) (Real.cosh_pos _)
  have h1_sub_u1_nn : 0 ≤ 1 - u₁ ^ 2 := by nlinarith [sq_nonneg u₂]
  have hkey_tanh : a * t * (1 + t) < k₁ * Real.tanh (k₁ * r) :=
    (borbely_poly_step ht_pos ht_le_one ha hak).trans_le
      (mul_le_mul_of_nonneg_left htanh_r_ge hk₁.le)
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  have hcore : 0 < (1 - s) * (k₁ * Real.tanh (k₁ * r) * (1 - u₂ ^ 2) - a * u₂ ^ 2) -
      s * a * u₁ ^ 2 := by
    rw [h1s_t, hs_t, hu2_t]
    rw [show (1 / (1 + t)) * (k₁ * Real.tanh (k₁ * r) * (1 - (-t * u₁) ^ 2) - a * (-t * u₁) ^ 2) -
        (t / (1 + t)) * a * u₁ ^ 2 =
        (k₁ * Real.tanh (k₁ * r) -
          (k₁ * Real.tanh (k₁ * r) * t ^ 2 + a * t ^ 2 + a * t) * u₁ ^ 2) / (1 + t) by
      field_simp [h1t_pos.ne']; ring]
    refine div_pos ?_ h1t_pos
    have hmono := mul_le_mul_of_nonneg_left hu1_sq_le
      (by positivity : 0 ≤ k₁ * Real.tanh (k₁ * r) * t ^ 2 + a * t ^ 2 + a * t)
    have hpos_num : 0 < k₁ * Real.tanh (k₁ * r) -
        (k₁ * Real.tanh (k₁ * r) * t ^ 2 + a * t ^ 2 + a * t) * (1 / (1 + t ^ 2)) := by
      rw [show k₁ * Real.tanh (k₁ * r) -
          (k₁ * Real.tanh (k₁ * r) * t ^ 2 + a * t ^ 2 + a * t) * (1 / (1 + t ^ 2)) =
          (k₁ * Real.tanh (k₁ * r) - a * t * (1 + t)) / (1 + t ^ 2) by
        field_simp [h1t2_pos.ne']; ring]
      exact div_pos (by linarith) h1t2_pos
    linarith
  have htau_term_nn : 0 ≤ s * (k₁ * Real.tanh (k₁ * τ) * (1 - u₁ ^ 2)) := by positivity
  rw [hX, one_pow, h1s_eq]
  rw [show a * s * (k₁ * Real.tanh (k₁ * τ) * (1 - u₁ ^ 2) - a * u₁ ^ 2) +
      a * (1 - s) * (k₁ * Real.tanh (k₁ * r) * (1 - u₂ ^ 2) - a * u₂ ^ 2) =
      a * (s * (k₁ * Real.tanh (k₁ * τ) * (1 - u₁ ^ 2)) +
        ((1 - s) * (k₁ * Real.tanh (k₁ * r) * (1 - u₂ ^ 2) - a * u₂ ^ 2) - s * a * u₁ ^ 2)) by
    ring]
  exact mul_pos ha (by linarith)

/-- **Borbély's tangent-plane barrier Hessian positivity (algebraic core).**
On any real inner product space `V`, given unit vectors `N₁, N₂ : V` forming a non-obtuse angle
(`0 ≤ ⟪N₁, N₂⟫_ℝ`), positive distances `τ, r > 0`, curvature scale `k₁ > 0`, and barrier parameter
`0 < a ≤ k₁ / 4` on the level set `exp (-a * τ) + exp (-a * r) = 1`, the comparison Hessian form
of `borbelyBarrier` is strictly positive on every nonzero vector `X : V` tangent to the level set.
-/
theorem borbelyBarrier_quadratic_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N₁ N₂ X : V} (hN₁ : ‖N₁‖ = 1) (hN₂ : ‖N₂‖ = 1) (hN₁₂ : 0 ≤ ⟪N₁, N₂⟫_ℝ) (hX : X ≠ 0)
    {τ r k₁ a : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hk₁ : 0 < k₁) (ha : 0 < a) (hak : a ≤ k₁ / 4)
    (hlevel : Real.exp (-a * τ) + Real.exp (-a * r) = 1)
    (htang : Real.exp (-a * τ) * ⟪N₁, X⟫_ℝ + Real.exp (-a * r) * ⟪N₂, X⟫_ℝ = 0) :
    0 < a * Real.exp (-a * τ) *
          (k₁ * Real.tanh (k₁ * τ) * (‖X‖ ^ 2 - ⟪N₁, X⟫_ℝ ^ 2) - a * ⟪N₁, X⟫_ℝ ^ 2) +
        a * Real.exp (-a * r) *
          (k₁ * Real.tanh (k₁ * r) * (‖X‖ ^ 2 - ⟪N₂, X⟫_ℝ ^ 2) - a * ⟪N₂, X⟫_ℝ ^ 2) := by
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  set Y : V := ‖X‖⁻¹ • X
  have hYnorm : ‖Y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hXpos, inv_mul_cancel₀ hXpos.ne']
  have hYtang : Real.exp (-a * τ) * ⟪N₁, Y⟫_ℝ + Real.exp (-a * r) * ⟪N₂, Y⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_smul_right,
      show Real.exp (-a * τ) * (‖X‖⁻¹ * ⟪N₁, X⟫_ℝ) + Real.exp (-a * r) * (‖X‖⁻¹ * ⟪N₂, X⟫_ℝ) =
        ‖X‖⁻¹ * (Real.exp (-a * τ) * ⟪N₁, X⟫_ℝ + Real.exp (-a * r) * ⟪N₂, X⟫_ℝ) by ring,
      htang, mul_zero]
  have hYpos :
      0 < a * Real.exp (-a * τ) *
            (k₁ * Real.tanh (k₁ * τ) * (‖Y‖ ^ 2 - ⟪N₁, Y⟫_ℝ ^ 2) - a * ⟪N₁, Y⟫_ℝ ^ 2) +
          a * Real.exp (-a * r) *
            (k₁ * Real.tanh (k₁ * r) * (‖Y‖ ^ 2 - ⟪N₂, Y⟫_ℝ ^ 2) - a * ⟪N₂, Y⟫_ℝ ^ 2) := by
    rcases le_total (Real.exp (-a * τ)) (1 / 2) with hs | hs
    · exact borbelyBarrier_quadratic_pos_unit_le_half hN₁ hN₂ hN₁₂ hYnorm hτ hr hk₁ ha hak
        hlevel hs hYtang
    · have hswap := borbelyBarrier_quadratic_pos_unit_le_half hN₂ hN₁
        (by rwa [real_inner_comm]) hYnorm hr hτ hk₁ ha hak (by linarith) (by linarith) (by linarith)
      linarith
  have hscale :
      a * Real.exp (-a * τ) *
          (k₁ * Real.tanh (k₁ * τ) * (‖X‖ ^ 2 - ⟪N₁, X⟫_ℝ ^ 2) - a * ⟪N₁, X⟫_ℝ ^ 2) +
        a * Real.exp (-a * r) *
          (k₁ * Real.tanh (k₁ * r) * (‖X‖ ^ 2 - ⟪N₂, X⟫_ℝ ^ 2) - a * ⟪N₂, X⟫_ℝ ^ 2) =
      ‖X‖ ^ 2 *
        (a * Real.exp (-a * τ) *
            (k₁ * Real.tanh (k₁ * τ) * (‖Y‖ ^ 2 - ⟪N₁, Y⟫_ℝ ^ 2) - a * ⟪N₁, Y⟫_ℝ ^ 2) +
          a * Real.exp (-a * r) *
            (k₁ * Real.tanh (k₁ * r) * (‖Y‖ ^ 2 - ⟪N₂, Y⟫_ℝ ^ 2) - a * ⟪N₂, Y⟫_ℝ ^ 2)) := by
    rw [hYnorm, one_pow, real_inner_smul_right, real_inner_smul_right]; field_simp [hXpos.ne']
  rw [hscale]
  exact mul_pos (pow_pos hXpos 2) hYpos

end BorbelyBarrierAlgebra

section BorbelyBarrierManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_add_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y + g y) x = mgradient I f x + mgradient I g x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_mgradient, inner_add_left, inner_mgradient, inner_mgradient]
  exact congrFun (congrArg DFunLike.coe (mvfderiv_add hf hg)) v

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma hessian_add_at {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (v w : TangentSpace I x) :
    hessian I (fun y ↦ f y + g y) x v w = hessian I f x v w + hessian I g x v w := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgf := (contMDiffAt_mgradient (n := 1)
    (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero
  have hgg := (contMDiffAt_mgradient (n := 1)
    (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt one_ne_zero
  have hfg : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y + g y) x := hf.add hg
  have hgfg := (contMDiffAt_mgradient (n := 1)
    (by simpa only [one_add_one_eq_two] using hfg)).mdifferentiableAt one_ne_zero
  have heq : mgradient I (fun y ↦ f y + g y) =ᶠ[𝓝 x] mgradient I f + mgradient I g := by
    filter_upwards [hf.eventually_mdifferentiableAt (by norm_num),
      hg.eventually_mdifferentiableAt (by norm_num)] with y hfy hgy
    exact mgradient_add_at hfy hgy
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [hessian_def, hcov.congr_of_eventuallyEq hgfg (mdifferentiableAt_add_section hgf hgg)
    Filter.univ_mem heq, hcov.add hgf hgg, add_apply, inner_add_left, hessian_def, hessian_def]

private lemma mul_tanh_le_curvatureCotangent_neg_sq {k₁ d : ℝ} (hk₁ : 0 < k₁) (hd : 0 < d) :
    k₁ * Real.tanh (k₁ * d) ≤ curvatureCotangent (-(k₁ ^ 2)) d := by
  rw [curvatureCotangent_of_neg (neg_lt_zero.mpr (pow_pos hk₁ 2)), neg_neg,
    Real.sqrt_sq hk₁.le, Real.tanh_eq_sinh_div_cosh]
  refine mul_le_mul_of_nonneg_left ?_ hk₁.le
  rw [div_le_div_iff₀ (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos hk₁ hd))]
  nlinarith [Real.cosh_sq_sub_sinh_sq (k₁ * d)]

/-- **General Riemannian Hessian positivity of Borbély's convex barrier.**
Let `d₁, d₂ : M → ℝ` be `C ^ 2` at `P` with positive values `0 < d₁ P`, `0 < d₂ P`, unit gradients
`‖mgradient I d₁ P‖ = 1`, `‖mgradient I d₂ P‖ = 1`, and non-obtuse gradient angle
`0 ≤ ⟪mgradient I d₁ P, mgradient I d₂ P⟫_ℝ`. Suppose `0 < k₁`, `0 < a ≤ k₁ / 4`, `P` lies on the
level set `borbelyBarrier a d₁ d₂ P = 1`, and `X : TangentSpace I P` is a nonzero vector orthogonal
to `mgradient I (borbelyBarrier a d₁ d₂) P` at which `d₁` and `d₂` satisfy the Rauch/Hessian
comparison lower bounds
`k₁ * (‖X‖ ^ 2 - ⟪mgradient I d_i P, X⟫_ℝ ^ 2) * tanh (k₁ * d_i P) ≤ hessian I d_i P X X`
(equivalently `k₁ * (1 - ⟪mgradient I d_i P, X⟫_ℝ ^ 2) * tanh (k₁ * d_i P) ≤ hessian I d_i P X X`
for unit `X`). Then `0 < hessian I (borbelyBarrier a d₁ d₂) P X X`. This applies equally to point
distances, half-space distances, and geodesic-ray distances. -/
theorem hessian_borbelyBarrier_pos_of_hessian_ge {d₁ d₂ : M → ℝ} {P : M} {k₁ a : ℝ}
    (hd₁_c2 : ContMDiffAt I 𝓘(ℝ) 2 d₁ P) (hd₂_c2 : ContMDiffAt I 𝓘(ℝ) 2 d₂ P)
    (hd₁_pos : 0 < d₁ P) (hd₂_pos : 0 < d₂ P)
    (hN₁ : ‖mgradient I d₁ P‖ = 1) (hN₂ : ‖mgradient I d₂ P‖ = 1)
    (hangle : 0 ≤ ⟪mgradient I d₁ P, mgradient I d₂ P⟫_ℝ)
    (hlevel : borbelyBarrier a d₁ d₂ P = 1)
    (hk₁ : 0 < k₁) (ha : 0 < a) (hak : a ≤ k₁ / 4)
    {X : TangentSpace I P} (hX : X ≠ 0)
    (htang : ⟪mgradient I (borbelyBarrier a d₁ d₂) P, X⟫_ℝ = 0)
    (hge₁ : k₁ * (‖X‖ ^ 2 - ⟪mgradient I d₁ P, X⟫_ℝ ^ 2) * Real.tanh (k₁ * d₁ P) ≤
      hessian I d₁ P X X)
    (hge₂ : k₁ * (‖X‖ ^ 2 - ⟪mgradient I d₂ P, X⟫_ℝ ^ 2) * Real.tanh (k₁ * d₂ P) ≤
      hessian I d₂ P X X) :
    0 < hessian I (borbelyBarrier a d₁ d₂) P X X := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let h : ℝ → ℝ := fun t ↦ 1 - Real.exp (-a * t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (a * Real.exp (-a * t)) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).const_mul (-a)).exp)).congr_deriv
      (by ring)
  have hh_d1 : deriv h = fun t ↦ a * Real.exp (-a * t) := funext fun t ↦ (hh_deriv t).deriv
  have hh_d2 : ∀ t : ℝ, deriv (fun s : ℝ ↦ a * Real.exp (-a * s)) t =
      -(a ^ 2 * Real.exp (-a * t)) := fun t ↦
    ((((hasDerivAt_id' t).const_mul (-a)).exp).const_mul a).deriv.trans (by ring)
  have hh_c2 : ContDiff ℝ 2 h :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hf1_c2 := hh_c2.contDiffAt.contMDiffAt.comp P hd₁_c2
  have hf2_c2 := hh_c2.contDiffAt.contMDiffAt.comp P hd₂_c2
  have hbar_eq : borbelyBarrier a d₁ d₂ = fun x ↦ (h ∘ d₁) x + (h ∘ d₂) x := funext fun _ ↦ rfl
  have hgrad_bar : mgradient I (borbelyBarrier a d₁ d₂) P =
      (a * Real.exp (-a * d₁ P)) • mgradient I d₁ P +
        (a * Real.exp (-a * d₂ P)) • mgradient I d₂ P := by
    rw [hbar_eq, mgradient_add_at (hf1_c2.mdifferentiableAt (by norm_num))
        (hf2_c2.mdifferentiableAt (by norm_num)),
      mgradient_comp_hasDerivAt (hh_deriv (d₁ P)) (hd₁_c2.mdifferentiableAt (by norm_num)),
      mgradient_comp_hasDerivAt (hh_deriv (d₂ P)) (hd₂_c2.mdifferentiableAt (by norm_num))]
  have htang_eq : Real.exp (-a * d₁ P) * ⟪mgradient I d₁ P, X⟫_ℝ +
      Real.exp (-a * d₂ P) * ⟪mgradient I d₂ P, X⟫_ℝ = 0 := by
    rw [hgrad_bar, inner_add_left, real_inner_smul_left, real_inner_smul_left] at htang
    exact (mul_eq_zero.mp (by linarith : a * (Real.exp (-a * d₁ P) *
      ⟪mgradient I d₁ P, X⟫_ℝ + Real.exp (-a * d₂ P) *
      ⟪mgradient I d₂ P, X⟫_ℝ) = 0)).resolve_left ha.ne'
  have hhess_bar : hessian I (borbelyBarrier a d₁ d₂) P X X =
      a * Real.exp (-a * d₁ P) * (hessian I d₁ P X X - a * ⟪mgradient I d₁ P, X⟫_ℝ ^ 2) +
      a * Real.exp (-a * d₂ P) * (hessian I d₂ P X X - a * ⟪mgradient I d₂ P, X⟫_ℝ ^ 2) := by
    rw [hbar_eq, hessian_add_at hf1_c2 hf2_c2 X X,
      hessian_comp (I := I) hh_c2.contDiffAt hd₁_c2 X X,
      hessian_comp (I := I) hh_c2.contDiffAt hd₂_c2 X X,
      hh_d1, hh_d2, hh_d2, ← inner_mgradient, ← inner_mgradient]; ring
  have hquad := borbelyBarrier_quadratic_pos hN₁ hN₂ hangle hX hd₁_pos hd₂_pos hk₁ ha hak
    (by rw [borbelyBarrier_def] at hlevel; linarith) htang_eq
  rw [hhess_bar]
  have hterm1 := mul_le_mul_of_nonneg_left (by linarith :
      k₁ * Real.tanh (k₁ * d₁ P) * (‖X‖ ^ 2 - ⟪mgradient I d₁ P, X⟫_ℝ ^ 2) -
        a * ⟪mgradient I d₁ P, X⟫_ℝ ^ 2 ≤
      hessian I d₁ P X X - a * ⟪mgradient I d₁ P, X⟫_ℝ ^ 2)
    (mul_nonneg ha.le (Real.exp_pos (-a * d₁ P)).le)
  have hterm2 := mul_le_mul_of_nonneg_left (by linarith :
      k₁ * Real.tanh (k₁ * d₂ P) * (‖X‖ ^ 2 - ⟪mgradient I d₂ P, X⟫_ℝ ^ 2) -
        a * ⟪mgradient I d₂ P, X⟫_ℝ ^ 2 ≤
      hessian I d₂ P X X - a * ⟪mgradient I d₂ P, X⟫_ℝ ^ 2)
    (mul_nonneg ha.le (Real.exp_pos (-a * d₂ P)).le)
  linarith

variable [I.Boundaryless] [IsRiemannianManifold I M]

private lemma hessian_dist_ge_mul_tanh_sub_sq {p P : M} {R k₁ : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 R)) (hP : P ∈ Metric.ball p R) (hne : P ≠ p)
    (hk₁ : 0 < k₁)
    (hK : let v := riemannianLog I M p (Metric.ball 0 R) P; let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p P),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ -(k₁ ^ 2))
    (X : TangentSpace I P) :
    k₁ * Real.tanh (k₁ * dist p P) * (‖X‖ ^ 2 - ⟪mgradient I (dist p) P, X⟫_ℝ ^ 2) ≤
      hessian I (dist p) P X X := by
  have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq hU hP hne
    (fun hpos ↦ absurd hpos (not_lt.mpr (neg_nonpos.mpr (sq_nonneg k₁)))) hK X
  have hcs : 0 ≤ ‖X‖ ^ 2 - ⟪mgradient I (dist p) P, X⟫_ℝ ^ 2 := by
    have h := abs_real_inner_le_norm (mgradient I (dist p) P) X
    rw [norm_mgradient_dist_eq_one hU hP hne, one_mul] at h
    nlinarith [sq_abs ⟪mgradient I (dist p) P, X⟫_ℝ, abs_nonneg ⟪mgradient I (dist p) P, X⟫_ℝ,
      norm_nonneg X]
  exact (mul_le_mul_of_nonneg_right
    (mul_tanh_le_curvatureCotangent_neg_sq hk₁ (dist_pos.mpr hne.symm)) hcs).trans hcomp

/-- **Riemannian Hessian positivity of Borbély's convex barrier for point distances.**
Let `p₁, p₂ ∈ M` have normal balls `Metric.ball 0 R₁` and `Metric.ball 0 R₂`, and let
`P ∈ Metric.ball p₁ R₁ ∩ Metric.ball p₂ R₂` with `P ≠ p₁` and `P ≠ p₂`. Assume all radial
sectional curvatures along the radial geodesics from `p₁` to `P` and from `p₂` to `P` are bounded
above by `-k₁ ^ 2` (`k₁ > 0`), the distance gradients satisfy
`0 ≤ ⟪mgradient I (dist p₁) P, mgradient I (dist p₂) P⟫_ℝ`, and `P` lies on the level set
`borbelyBarrier a (dist p₁) (dist p₂) P = 1` with `0 < a ≤ k₁ / 4`. Then for every nonzero tangent
vector `X : TangentSpace I P` orthogonal to `mgradient I (borbelyBarrier a (dist p₁) (dist p₂)) P`,
`0 < hessian I (borbelyBarrier a (dist p₁) (dist p₂)) P X X`. -/
theorem hessian_borbelyBarrier_pos {p₁ p₂ P : M} {R₁ R₂ k₁ a : ℝ}
    (hU₁ : IsNormalDomain I M p₁ (Metric.ball 0 R₁))
    (hU₂ : IsNormalDomain I M p₂ (Metric.ball 0 R₂))
    (hP₁ : P ∈ Metric.ball p₁ R₁) (hP₂ : P ∈ Metric.ball p₂ R₂)
    (hne₁ : P ≠ p₁) (hne₂ : P ≠ p₂) (hk₁ : 0 < k₁) (ha : 0 < a) (hak : a ≤ k₁ / 4)
    (hK₁ : let v := riemannianLog I M p₁ (Metric.ball 0 R₁) P; let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p₁ P),
        ∀ w : TangentSpace I (riemannianExp I M p₁ (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p₁ (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p₁ (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p₁ (τ • u)) t) ≤ -(k₁ ^ 2))
    (hK₂ : let v := riemannianLog I M p₂ (Metric.ball 0 R₂) P; let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p₂ P),
        ∀ w : TangentSpace I (riemannianExp I M p₂ (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p₂ (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p₂ (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p₂ (τ • u)) t) ≤ -(k₁ ^ 2))
    (hangle : 0 ≤ ⟪mgradient I (dist p₁) P, mgradient I (dist p₂) P⟫_ℝ)
    (hlevel : borbelyBarrier a (dist p₁) (dist p₂) P = 1)
    {X : TangentSpace I P} (hX : X ≠ 0)
    (htang : ⟪mgradient I (borbelyBarrier a (dist p₁) (dist p₂)) P, X⟫_ℝ = 0) :
    0 < hessian I (borbelyBarrier a (dist p₁) (dist p₂)) P X X := by
  have hge₁ := hessian_dist_ge_mul_tanh_sub_sq hU₁ hP₁ hne₁ hk₁ hK₁ X
  have hge₂ := hessian_dist_ge_mul_tanh_sub_sq hU₂ hP₂ hne₂ hk₁ hK₂ X
  exact hessian_borbelyBarrier_pos_of_hessian_ge
    ((contMDiffAt_dist_of_mem_ball_ne hU₁ hP₁ hne₁).of_le (m := 2) (by simp))
    ((contMDiffAt_dist_of_mem_ball_ne hU₂ hP₂ hne₂).of_le (m := 2) (by simp))
    (dist_pos.mpr hne₁.symm) (dist_pos.mpr hne₂.symm)
    (norm_mgradient_dist_eq_one hU₁ hP₁ hne₁) (norm_mgradient_dist_eq_one hU₂ hP₂ hne₂)
    hangle hlevel hk₁ ha hak hX htang (by linarith) (by linarith)

/-- **Sharpness counterexample for the Hessian comparison formula.**
On any normal ball `Metric.ball p R` of any smooth Riemannian manifold `M` and at any point
`P ∈ Metric.ball p R` with `P ≠ p`, the radial direction `X = mgradient I (dist p) P` satisfies
`hessian I (dist p) P X X = 0`, whereas `(k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * tanh (dist p P) > 0` for every
`k₁ > 1`. Consequently, the naive lower bound
`(k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * tanh (dist p P) ≤ hessian I (dist p) P X X` fails for every `k₁ > 1`. -/
theorem not_hessian_dist_ge_sq_sub_sq_mul_tanh {p P : M} {R k₁ : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 R)) (hP : P ∈ Metric.ball p R) (hne : P ≠ p)
    (hk₁ : 1 < k₁) :
    let X : TangentSpace I P := mgradient I (dist p) P
    hessian I (dist p) P X X = 0 ∧
      0 < (k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) ∧
      ¬ ((k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) ≤ hessian I (dist p) P X X) := by
  intro X
  have h0 : hessian I (dist p) P X X = 0 := hessian_dist_mgradient_eq_zero hU hP hne X
  have hXX : ⟪X, X⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_mgradient_dist_eq_one hU hP hne, one_pow]
  have htanh_pos : 0 < Real.tanh (dist p P) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hne.symm)) (Real.cosh_pos _)
  have hpos : 0 < (k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) := by
    rw [hXX, one_pow]; exact mul_pos (by nlinarith) htanh_pos
  exact ⟨h0, hpos, by linarith⟩

end BorbelyBarrierManifold

/-! ### 2. Borbély's sublevel-set geometry and `m`-step measure bound -/

section BorbelyVolumeOptimization

/-- **Exponential tube-radius decay on the Borbély barrier sublevel set.**
If `a > 0`, `exp (-a * τ) < 1 - exp (-a)` (equivalently `a * τ > -log (1 - exp (-a))`), and
`(1 - exp (-a * τ)) + (1 - exp (-a * r)) ≤ 1`, then `r ≤ -(log (1 - exp (-a * τ)) / a)` and
`r < exp (-a * (τ - 1)) / a`. -/
theorem borbely_tube_radius_lt {a τ r : ℝ} (ha : 0 < a)
    (hlevel : (1 - Real.exp (-a * τ)) + (1 - Real.exp (-a * r)) ≤ 1)
    (hsmall : Real.exp (-a * τ) < 1 - Real.exp (-a)) :
    r ≤ -(Real.log (1 - Real.exp (-a * τ)) / a) ∧ r < Real.exp (-a * (τ - 1)) / a := by
  set u : ℝ := Real.exp (-a * τ)
  have hu_pos : 0 < u := Real.exp_pos _
  have h1mu_le : 1 - u ≤ Real.exp (-a * r) := by dsimp only [u]; linarith
  have h1mu_gt : Real.exp (-a) < 1 - u := by dsimp only [u] at *; linarith
  have h1mu_pos : 0 < 1 - u := (Real.exp_pos (-a)).trans h1mu_gt
  have hlog_le : Real.log (1 - u) ≤ -a * r := by
    simpa only [Real.log_exp] using Real.log_le_log h1mu_pos h1mu_le
  have hr_le : r ≤ -(Real.log (1 - u) / a) := by
    rw [← neg_div, le_div_iff₀ ha]; linarith
  have hlog_inv : -Real.log (1 - u) = Real.log (1 / (1 - u)) := by rw [one_div, Real.log_inv]
  have hne : 1 / (1 - u) ≠ 1 := fun h1 ↦ by
    have := (div_eq_one_iff_eq h1mu_pos.ne').mp h1; linarith
  have hlog_lt : Real.log (1 / (1 - u)) < u / (1 - u) := by
    have hlt := Real.log_lt_sub_one_of_pos (div_pos one_pos h1mu_pos) hne
    have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h1mu_pos.ne']; ring
    rwa [hsub] at hlt
  have hdiv_lt : u / (1 - u) < Real.exp (-a * (τ - 1)) := by
    rw [show Real.exp (-a * (τ - 1)) = u / Real.exp (-a) by
      dsimp only [u]; rw [← Real.exp_sub]; congr 1; ring]
    exact div_lt_div_of_pos_left hu_pos (Real.exp_pos (-a)) h1mu_gt
  refine ⟨hr_le, hr_le.trans_lt ?_⟩
  rw [← neg_div, hlog_inv]
  exact div_lt_div_of_pos_right (hlog_lt.trans hdiv_lt) ha

/-- **Borbély's two-set barrier sublevel set** on a pseudometric space `X`:
`{x : X | borbelyBarrier a (Metric.infDist · S₁) (Metric.infDist · S₂) x ≤ 1}`. -/
def borbelyBarrierSet {X : Type*} [PseudoMetricSpace X] (a : ℝ) (S₁ S₂ : Set X) : Set X :=
  {x : X | borbelyBarrier a (Metric.infDist · S₁) (Metric.infDist · S₂) x ≤ 1}

/-- Unfolding identity for `borbelyBarrierSet`. -/
theorem borbelyBarrierSet_def {X : Type*} [PseudoMetricSpace X] (a : ℝ) (S₁ S₂ : Set X) :
    borbelyBarrierSet a S₁ S₂ =
      {x : X | borbelyBarrier a (Metric.infDist · S₁) (Metric.infDist · S₂) x ≤ 1} := by rfl

/-- Membership characterization for `borbelyBarrierSet`. -/
@[simp, grind =]
theorem mem_borbelyBarrierSet_iff {X : Type*} [PseudoMetricSpace X] {a : ℝ} {S₁ S₂ : Set X}
    {x : X} :
    x ∈ borbelyBarrierSet a S₁ S₂ ↔
      borbelyBarrier a (Metric.infDist · S₁) (Metric.infDist · S₂) x ≤ 1 := Iff.rfl

private lemma mem_cthickening_of_infDist_le {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) {δ : ℝ} {x : X} (hle : Metric.infDist x S ≤ δ) :
    x ∈ Metric.cthickening δ S := by
  rw [Metric.mem_cthickening_iff]
  exact (ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hS)
    (Metric.infDist_nonneg.trans hle)).mpr hle

/-- **Uniform `(log 2 / a)`-thickening containment of `borbelyBarrierSet`.**
For `0 < a` and nonempty sets `S₁, S₂` in a pseudometric space `X`, every point of
`borbelyBarrierSet a S₁ S₂` lies within closed distance `log 2 / a` of `S₁ ∪ S₂`. -/
theorem borbelyBarrierSet_subset_cthickening_union {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {S₁ S₂ : Set X} (ha : 0 < a) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    borbelyBarrierSet a S₁ S₂ ⊆ Metric.cthickening (Real.log 2 / a) (S₁ ∪ S₂) := by
  intro x hx
  rw [mem_borbelyBarrierSet_iff, borbelyBarrier_def] at hx
  rcases le_or_gt (1 / 2 : ℝ) (Real.exp (-a * Metric.infDist x S₁)) with h1 | h1
  · have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    exact Metric.cthickening_subset_of_subset _ subset_union_left
      (mem_cthickening_of_infDist_le hS₁ ((le_div_iff₀ ha).mpr (by linarith)))
  · have hlog := Real.log_le_log (by positivity)
      (by linarith : (1 / 2 : ℝ) ≤ Real.exp (-a * Metric.infDist x S₂))
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    exact Metric.cthickening_subset_of_subset _ subset_union_right
      (mem_cthickening_of_infDist_le hS₂ ((le_div_iff₀ ha).mpr (by linarith)))

/-- **Three-part geometric decomposition of `borbelyBarrierSet a S₁ S₂ \ S₁`.**
For any `a > 0`, cutoff `η` with `exp (-a * η) < 1`, basepoint `Q : X`, and nonempty `S₁ : Set X`,
every point of `borbelyBarrierSet a S₁ S₂ \ S₁` lies in the union of:
1. the cutoff ball `Metric.closedBall Q η`,
2. the shell `Metric.cthickening (-(log (1 - exp (-a * η)) / a)) S₁ \ S₁` around `S₁`, and
3. the tube tail `{x ∈ borbelyBarrierSet a S₁ S₂ \ S₁ | infDist x S₂ < η ∧ η < dist x Q}`;
moreover, whenever `x ∈ borbelyBarrierSet a S₁ S₂` satisfies
`exp (-a * infDist x S₁) < 1 - exp (-a)`, its tube distance obeys
`infDist x S₂ < exp (-a * (infDist x S₁ - 1)) / a`. -/
theorem borbelyBarrierSet_sdiff_subset_three_parts {X : Type*} [PseudoMetricSpace X] {a η : ℝ}
    (ha : 0 < a) (Q : X) {S₁ S₂ : Set X} (hS₁ : S₁.Nonempty)
    (hη : Real.exp (-a * η) < 1) :
    borbelyBarrierSet a S₁ S₂ \ S₁ ⊆
        Metric.closedBall Q η ∪
          (Metric.cthickening (-(Real.log (1 - Real.exp (-a * η)) / a)) S₁ \ S₁) ∪
          {x ∈ borbelyBarrierSet a S₁ S₂ \ S₁ | Metric.infDist x S₂ < η ∧ η < dist x Q} ∧
      ∀ x ∈ borbelyBarrierSet a S₁ S₂,
        Real.exp (-a * Metric.infDist x S₁) < 1 - Real.exp (-a) →
        Metric.infDist x S₂ < Real.exp (-a * (Metric.infDist x S₁ - 1)) / a := by
  refine ⟨fun x hx ↦ ?_, fun x hx hsmall ↦ ?_⟩
  · by_cases hQ : dist x Q ≤ η
    · exact Or.inl (Or.inl (Metric.mem_closedBall.mpr hQ))
    · push Not at hQ
      by_cases hd2 : η ≤ Metric.infDist x S₂
      · refine Or.inl (Or.inr ⟨mem_cthickening_of_infDist_le hS₁ ?_, hx.2⟩)
        have hbar := hx.1
        rw [mem_borbelyBarrierSet_iff, borbelyBarrier_def] at hbar
        have hexp2 : Real.exp (-a * Metric.infDist x S₂) ≤ Real.exp (-a * η) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hlog := Real.log_le_log (by linarith)
          (by linarith : 1 - Real.exp (-a * η) ≤ Real.exp (-a * Metric.infDist x S₁))
        rw [Real.log_exp] at hlog
        rw [← neg_div, le_div_iff₀ ha]; linarith
      · push Not at hd2
        exact Or.inr ⟨hx, hd2, hQ⟩
  · rw [mem_borbelyBarrierSet_iff, borbelyBarrier_def] at hx
    exact (borbely_tube_radius_lt ha hx hsmall).2

/-- **Borbély's volume-exponent improvement** `ϖ(ρ, a, k₂, n) = ρ a / ((n - 1)(k₂ + a))`. -/
def borbelyExponent (ρ a k₂ : ℝ) (n : ℕ) : ℝ :=
  ρ * a / (((n : ℝ) - 1) * (k₂ + a))

/-- Unfolding identity for `borbelyExponent`. -/
theorem borbelyExponent_def (ρ a k₂ : ℝ) (n : ℕ) :
    borbelyExponent ρ a k₂ n = ρ * a / (((n : ℝ) - 1) * (k₂ + a)) := by rfl

/-- At `ρ = 0`, `borbelyExponent` vanishes. -/
@[simp]
theorem borbelyExponent_zero_left (a k₂ : ℝ) (n : ℕ) :
    borbelyExponent 0 a k₂ n = 0 := by simp [borbelyExponent_def]

/-- **Borbély's optimal radial cutoff** `η(ρ, a, k₂, n, m) = log (m ^ ρ) / ((n - 1)(k₂ + a))`. -/
def borbelyCutoff (ρ a k₂ : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  Real.log (m ^ ρ) / (((n : ℝ) - 1) * (k₂ + a))

/-- Unfolding identity for `borbelyCutoff`. -/
theorem borbelyCutoff_def (ρ a k₂ : ℝ) (n : ℕ) (m : ℝ) :
    borbelyCutoff ρ a k₂ n m = Real.log (m ^ ρ) / (((n : ℝ) - 1) * (k₂ + a)) := by rfl

/-- At `m = 1`, `borbelyCutoff` vanishes. -/
@[simp]
theorem borbelyCutoff_one (ρ a k₂ : ℝ) (n : ℕ) :
    borbelyCutoff ρ a k₂ n 1 = 0 := by simp [borbelyCutoff_def]

/-- **Single-step Borbély volume-increment optimization.**
For `2 ≤ n`, `0 < k₂`, `0 < a`, `0 ≤ ρ`, `1 ≤ m`, and `0 ≤ C₁`, `0 ≤ C₃`,
evaluating the three-term increment at the cutoff `η = borbelyCutoff ρ a k₂ n m` yields
`C₁ * exp ((n - 1) * k₂ * η) + C₂ * m ^ ρ * exp (-a * η) + C₃ * η ≤`
`(C₁ + C₂ + C₃ / ((n - 1) * k₂)) * m ^ (ρ - borbelyExponent ρ a k₂ n)`. -/
theorem borbely_step_optimization {ρ a k₂ m C₁ C₂ C₃ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hk₂ : 0 < k₂) (ha : 0 < a) (hρ : 0 ≤ ρ) (hm : 1 ≤ m)
    (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) :
    let η := borbelyCutoff ρ a k₂ n m
    C₁ * Real.exp (((n : ℝ) - 1) * k₂ * η) + C₂ * m ^ ρ * Real.exp (-a * η) + C₃ * η ≤
      (C₁ + C₂ + C₃ / (((n : ℝ) - 1) * k₂)) * m ^ (ρ - borbelyExponent ρ a k₂ n) := by
  intro η
  have hm_pos : 0 < m := by linarith
  have hn2_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hka_pos : 0 < k₂ + a := add_pos hk₂ ha
  have hden_pos : 0 < ((n : ℝ) - 1) * (k₂ + a) := mul_pos hn1_pos hka_pos
  have hη_eq : η = ρ * Real.log m / (((n : ℝ) - 1) * (k₂ + a)) := by
    dsimp only [η]; rw [borbelyCutoff_def, Real.log_rpow hm_pos]
  set ϖ : ℝ := borbelyExponent ρ a k₂ n
  have hexp1_le : Real.exp (((n : ℝ) - 1) * k₂ * η) ≤ m ^ (ρ - ϖ) := by
    rw [Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [hη_eq, show ((n : ℝ) - 1) * k₂ * (ρ * Real.log m / (((n : ℝ) - 1) * (k₂ + a))) =
        (ρ * k₂ / (k₂ + a)) * Real.log m by field_simp [hn1_pos.ne', hka_pos.ne'],
      mul_comm (Real.log m) (ρ - ϖ)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hm)
    have hsub : ρ - ϖ - ρ * k₂ / (k₂ + a) =
        ρ * a * ((n : ℝ) - 2) / (((n : ℝ) - 1) * (k₂ + a)) := by
      dsimp only [ϖ]; rw [borbelyExponent_def]; field_simp [hn1_pos.ne', hka_pos.ne']; ring
    have : 0 ≤ ρ * a * ((n : ℝ) - 2) / (((n : ℝ) - 1) * (k₂ + a)) :=
      div_nonneg (mul_nonneg (mul_nonneg hρ ha.le) (by linarith)) hden_pos.le
    linarith
  have hexp2_eq : m ^ ρ * Real.exp (-a * η) = m ^ (ρ - ϖ) := by
    rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
    congr 1; rw [hη_eq]; dsimp only [ϖ]; rw [borbelyExponent_def]
    field_simp [hn1_pos.ne', hka_pos.ne']; ring
  have hlin_le2 : η ≤ m ^ (ρ - ϖ) / (((n : ℝ) - 1) * k₂) := by
    have hc : 0 < ((n : ℝ) - 1) * k₂ := mul_pos hn1_pos hk₂
    have h1 : η ≤ Real.exp (((n : ℝ) - 1) * k₂ * η) / (((n : ℝ) - 1) * k₂) := by
      rw [le_div_iff₀ hc]; linarith [Real.add_one_le_exp (((n : ℝ) - 1) * k₂ * η)]
    exact h1.trans (div_le_div_of_nonneg_right hexp1_le hc.le)
  have ht1 := mul_le_mul_of_nonneg_left hexp1_le hC₁
  have ht2 : C₂ * m ^ ρ * Real.exp (-a * η) = C₂ * m ^ (ρ - ϖ) := by rw [mul_assoc, hexp2_eq]
  have ht3 : C₃ * η ≤ (C₃ / (((n : ℝ) - 1) * k₂)) * m ^ (ρ - ϖ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlin_le2 hC₃
  linarith

/-- **Borbély's `m`-step telescoping volume bound.**
If `v : ℕ → ℝ` satisfies the uniform step bound `v (j + 1) - v j ≤ C_step * (m : ℝ) ^ (ρ - ϖ)` for
all `j < m` (`m ≥ 1`), then `v m ≤ v 0 + C_step * (m : ℝ) ^ (1 + ρ - ϖ)`. -/
theorem borbely_iterated_volume_bound {v : ℕ → ℝ} {C_step ρ ϖ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hstep : ∀ j < m, v (j + 1) - v j ≤ C_step * (m : ℝ) ^ (ρ - ϖ)) :
    v m ≤ v 0 + C_step * (m : ℝ) ^ (1 + ρ - ϖ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have htele : v m - v 0 = ∑ j ∈ Finset.range m, (v (j + 1) - v j) :=
    (Finset.sum_range_sub v m).symm
  have hsum : ∑ j ∈ Finset.range m, (v (j + 1) - v j) ≤
      ∑ _j ∈ Finset.range m, (C_step * (m : ℝ) ^ (ρ - ϖ)) :=
    Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hrpow : (m : ℝ) * (C_step * (m : ℝ) ^ (ρ - ϖ)) = C_step * (m : ℝ) ^ (1 + ρ - ϖ) := by
    rw [show 1 + ρ - ϖ = 1 + (ρ - ϖ) by ring, Real.rpow_add hm_pos, Real.rpow_one]; ring
  linarith

/-- **Three-part outer-measure decomposition.**
For any measure `μ` and sets `T_prev, T_next, G₁, G₂, G₃` with
`T_next ⊆ T_prev ∪ G₁ ∪ G₂ ∪ G₃`, `μ T_next ≤ μ T_prev + μ G₁ + μ G₂ + μ G₃`. -/
theorem measure_le_add_of_three_part_decomp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {T_prev T_next G₁ G₂ G₃ : Set α}
    (hsub : T_next ⊆ T_prev ∪ G₁ ∪ G₂ ∪ G₃) :
    μ T_next ≤ μ T_prev + μ G₁ + μ G₂ + μ G₃ := by
  calc μ T_next ≤ μ (T_prev ∪ G₁ ∪ G₂ ∪ G₃) := measure_mono hsub
    _ ≤ μ (T_prev ∪ G₁ ∪ G₂) + μ G₃ := measure_union_le _ _
    _ ≤ (μ (T_prev ∪ G₁) + μ G₂) + μ G₃ := add_le_add_left (measure_union_le _ _) _
    _ ≤ ((μ T_prev + μ G₁) + μ G₂) + μ G₃ :=
        add_le_add_left (add_le_add_left (measure_union_le _ _) _) _

/-- **Metric-measure `m`-step Borbély iterated-hull volume bound.**
Let `(X, μ)` be a pseudometric measure space, `H : ℕ → Set X` subsets with `μ (H 0) ≠ ⊤`,
`Ray : ℕ → Set X`, `Q : ℕ → X`, and parameters `2 ≤ n`, `0 < k₂`, `0 < a`, `0 ≤ ρ`, `1 ≤ m`,
`0 ≤ C₂`, `0 ≤ C₃`, and `C₄ : ℝ`. Suppose at each step `j < m` with
`η := borbelyCutoff ρ a k₂ n m`:
1. `(H j).Nonempty`, `μ (borbelyBarrierSet a (H j) (Ray j)) ≠ ⊤`, and
   `H (j + 1) ⊆ borbelyBarrierSet a (H j) (Ray j)` (with `H (j + 1) ⊆ H j` if `η = 0`),
2. `μ.real (borbelyBarrierSet a (H j) (Ray j) ∩ Metric.closedBall (Q j) η) ≤
   C₃ * exp (k₂ * (n - 1) * η)`,
3. `μ.real (borbelyBarrierSet a (H j) (Ray j) ∩
   (Metric.cthickening (-(log (1 - exp (-a * η)) / a)) (H j) \ H j)) ≤
   C₄ * m ^ ρ * exp (-a * η)`, and
4. `μ.real {x ∈ borbelyBarrierSet a (H j) (Ray j) \ H j | infDist x (Ray j) < η ∧ η < dist x (Q j)}
   ≤ C₂ * exp (-a * (n - 1) * η)`.
Then `(∀ j ≤ m, μ (H j) ≠ ⊤)` and
`μ.real (H m) ≤ μ.real (H 0) + (C₂ + C₃ + C₄) * (m : ℝ) ^ (1 + ρ - borbelyExponent ρ a k₂ n)`. -/
theorem borbely_iterated_hull_measure_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {H Ray : ℕ → Set X} {Q : ℕ → X} {k₂ a ρ C₂ C₃ C₄ : ℝ} {n m : ℕ}
    (hn : 2 ≤ n) (hk₂ : 0 < k₂) (ha : 0 < a) (hρ : 0 ≤ ρ) (hm : 1 ≤ m)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hfin₀ : μ (H 0) ≠ ⊤)
    (hne : ∀ j < m, (H j).Nonempty)
    (hfin_bar : ∀ j < m, μ (borbelyBarrierSet a (H j) (Ray j)) ≠ ⊤)
    (hsub : ∀ j < m, H (j + 1) ⊆ borbelyBarrierSet a (H j) (Ray j))
    (hzero : borbelyCutoff ρ a k₂ n m = 0 → ∀ j < m, H (j + 1) ⊆ H j)
    (hball : ∀ j < m, let η := borbelyCutoff ρ a k₂ n m
      μ.real (borbelyBarrierSet a (H j) (Ray j) ∩ Metric.closedBall (Q j) η) ≤
        C₃ * Real.exp (k₂ * ((n : ℝ) - 1) * η))
    (hshell : ∀ j < m, let η := borbelyCutoff ρ a k₂ n m
      μ.real (borbelyBarrierSet a (H j) (Ray j) ∩
        (Metric.cthickening (-(Real.log (1 - Real.exp (-a * η)) / a)) (H j) \ H j)) ≤
        C₄ * (m : ℝ) ^ ρ * Real.exp (-a * η))
    (htube : ∀ j < m, let η := borbelyCutoff ρ a k₂ n m
      μ.real {x ∈ borbelyBarrierSet a (H j) (Ray j) \ H j |
        Metric.infDist x (Ray j) < η ∧ η < dist x (Q j)} ≤
        C₂ * Real.exp (-a * ((n : ℝ) - 1) * η)) :
    (∀ j ≤ m, μ (H j) ≠ ⊤) ∧ μ.real (H m) ≤
      μ.real (H 0) + (C₂ + C₃ + C₄) * (m : ℝ) ^ (1 + ρ - borbelyExponent ρ a k₂ n) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set η : ℝ := borbelyCutoff ρ a k₂ n m
  set ϖ : ℝ := borbelyExponent ρ a k₂ n
  have hη_nn : 0 ≤ η := by
    dsimp only [η]; rw [borbelyCutoff_def, Real.log_rpow hm_pos]
    exact div_nonneg (mul_nonneg hρ (Real.log_nonneg hm_real)) (mul_nonneg hn1_pos.le (by linarith))
  have hexp_le : Real.exp (-a * ((n : ℝ) - 1) * η) ≤ Real.exp (((n : ℝ) - 1) * k₂ * η) :=
    Real.exp_le_exp.mpr (by
      have h1 := mul_nonneg (mul_nonneg ha.le hn1_pos.le) hη_nn
      have h2 := mul_nonneg (mul_nonneg hn1_pos.le hk₂.le) hη_nn
      linarith)
  have hopt' : (C₂ + C₃) * Real.exp (((n : ℝ) - 1) * k₂ * η) +
      C₄ * (m : ℝ) ^ ρ * Real.exp (-a * η) ≤ (C₂ + C₃ + C₄) * (m : ℝ) ^ (ρ - ϖ) := by
    simpa only [zero_mul, zero_div, add_zero] using borbely_step_optimization
      (C₁ := C₂ + C₃) (C₂ := C₄) (C₃ := 0) hn hk₂ ha hρ hm_real (add_nonneg hC₂ hC₃) le_rfl
  have hfin_all : ∀ j ≤ m, μ (H j) ≠ ⊤ := fun j hj ↦ by
    cases j with
    | zero => exact hfin₀
    | succ j => exact measure_ne_top_of_subset (hsub j (by omega)) (hfin_bar j (by omega))
  refine ⟨hfin_all, borbely_iterated_volume_bound (v := fun j ↦ μ.real (H j)) hm fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
  · have hmono : μ.real (H (j + 1)) ≤ μ.real (H j) :=
      measureReal_mono (hzero hη0.symm j hj) (hfin_all j (by omega))
    have hstep_nn : 0 ≤ (C₂ + C₃ + C₄) * (m : ℝ) ^ (ρ - ϖ) := by
      have hb1 : 0 ≤ (C₂ + C₃) * Real.exp (((n : ℝ) - 1) * k₂ * η) := by positivity
      have hb2 : 0 ≤ μ.real (borbelyBarrierSet a (H j) (Ray j) ∩
          (Metric.cthickening (-(Real.log (1 - Real.exp (-a * η)) / a)) (H j) \ H j)) :=
        measureReal_nonneg
      linarith [hshell j hj]
    linarith
  · have hexp_lt : Real.exp (-a * η) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hdecomp := (borbelyBarrierSet_sdiff_subset_three_parts (S₂ := Ray j) ha (Q j)
      (hne j hj) hexp_lt).1
    set B : Set X := borbelyBarrierSet a (H j) (Ray j)
    set G₁ : Set X := B ∩ Metric.closedBall (Q j) η
    set G₂ : Set X := B ∩ (Metric.cthickening (-(Real.log (1 - Real.exp (-a * η)) / a)) (H j) \ H j)
    set G₃ : Set X := {x ∈ B \ H j | Metric.infDist x (Ray j) < η ∧ η < dist x (Q j)}
    have hcov : H (j + 1) ⊆ H j ∪ G₁ ∪ G₂ ∪ G₃ := fun x hx ↦ by
      have hxB : x ∈ B := hsub j hj hx
      by_cases hxH : x ∈ H j
      · exact Or.inl (Or.inl (Or.inl hxH))
      · rcases hdecomp ⟨hxB, hxH⟩ with (hQ | hS) | hT
        · exact Or.inl (Or.inl (Or.inr ⟨hxB, hQ⟩))
        · exact Or.inl (Or.inr ⟨hxB, hS⟩)
        · exact Or.inr hT
    have hU_sub : H j ∪ G₁ ∪ G₂ ∪ G₃ ⊆ H j ∪ B := by
      rintro x (((hx | hx) | hx) | hx)
      · exact Or.inl hx
      · exact Or.inr hx.1
      · exact Or.inr hx.1
      · exact Or.inr hx.1.1
    have hU_fin : μ (H j ∪ G₁ ∪ G₂ ∪ G₃) ≠ ⊤ :=
      measure_ne_top_of_subset hU_sub
        (measure_union_lt_top (hfin_all j (by omega)).lt_top (hfin_bar j hj).lt_top).ne
    have hle_sum : μ.real (H (j + 1)) ≤ μ.real (H j) + μ.real G₁ + μ.real G₂ + μ.real G₃ :=
      calc μ.real (H (j + 1))
          ≤ μ.real (H j ∪ G₁ ∪ G₂ ∪ G₃) := measureReal_mono hcov hU_fin
        _ ≤ μ.real (H j ∪ G₁ ∪ G₂) + μ.real G₃ := measureReal_union_le _ _
        _ ≤ (μ.real (H j ∪ G₁) + μ.real G₂) + μ.real G₃ :=
            add_le_add_left (measureReal_union_le _ _) _
        _ ≤ ((μ.real (H j) + μ.real G₁) + μ.real G₂) + μ.real G₃ :=
            add_le_add_left (add_le_add_left (measureReal_union_le _ _) _) _
    have h1 : μ.real G₁ ≤ C₃ * Real.exp (((n : ℝ) - 1) * k₂ * η) := by
      rw [show ((n : ℝ) - 1) * k₂ * η = k₂ * ((n : ℝ) - 1) * η by ring]
      exact hball j hj
    have h2 : μ.real G₂ ≤ C₄ * (m : ℝ) ^ ρ * Real.exp (-a * η) := hshell j hj
    have h3 : μ.real G₃ ≤ C₂ * Real.exp (((n : ℝ) - 1) * k₂ * η) :=
      (htube j hj).trans (mul_le_mul_of_nonneg_left hexp_le hC₂)
    linarith

end BorbelyVolumeOptimization

/-! ### 3. Borisenko `λ`-convex volume lower bounds and hyperbolic disk comparison -/

section BorisenkoVolumeLowerBound

/-- **Two-dimensional hyperbolic disk area-to-perimeter comparison.**
For curvature parameter `k₂ > 0` and radius `r > 0`, the area
`A = 2 * π * (cosh (k₂ * r) - 1) / k₂ ^ 2` and perimeter `L = 2 * π * sinh (k₂ * r) / k₂` of a
geodesic disk of radius `r` in the hyperbolic plane of constant curvature `-k₂ ^ 2` satisfy
`A = ((cosh (k₂ * r) - 1) / (k₂ * sinh (k₂ * r))) * L` and `A ≥ (tanh (k₂ * r / 2) / k₂) * L`. -/
theorem hyperbolicDisk_area_ge_borisenko {k₂ r : ℝ} (hk₂ : 0 < k₂) (hr : 0 < r) :
    let A := 2 * Real.pi * (Real.cosh (k₂ * r) - 1) / k₂ ^ 2
    let L := 2 * Real.pi * Real.sinh (k₂ * r) / k₂
    A = ((Real.cosh (k₂ * r) - 1) / (k₂ * Real.sinh (k₂ * r))) * L ∧
      (Real.tanh (k₂ * r / 2) / k₂) * L ≤ A := by
  intro A L
  have hs_pos : 0 < Real.sinh (k₂ * r) := Real.sinh_pos_iff.mpr (mul_pos hk₂ hr)
  have h1 : A = ((Real.cosh (k₂ * r) - 1) / (k₂ * Real.sinh (k₂ * r))) * L := by
    dsimp only [A, L]; field_simp [hk₂.ne', hs_pos.ne']
  have hhalf : (Real.cosh (k₂ * r) - 1) / Real.sinh (k₂ * r) = Real.tanh (k₂ * r / 2) := by
    set u : ℝ := k₂ * r / 2
    rw [show k₂ * r = 2 * u by dsimp only [u]; ring, Real.tanh_eq_sinh_div_cosh,
      show Real.cosh (2 * u) - 1 = 2 * Real.sinh u ^ 2 by
        linarith [Real.cosh_two_mul u, Real.cosh_sq_sub_sinh_sq u],
      Real.sinh_two_mul u]
    have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr (div_pos (mul_pos hk₂ hr) zero_lt_two)
    have hcu : 0 < Real.cosh u := Real.cosh_pos u
    field_simp [hsu.ne', hcu.ne']
  exact ⟨h1, by rw [h1, ← hhalf]; field_simp [hk₂.ne', hs_pos.ne']; exact le_rfl⟩

/-- **Borisenko inward-normal focal cutoff** for curvature parameter `k₂`, convexity parameter `λ`,
and inradius `r_in`: `min r_in (if λ ≤ k₂ then r_in else artanh (k₂ / λ) / k₂)`. -/
def borisenkoCutoff (k₂ lam r_in : ℝ) : ℝ :=
  min r_in (if lam ≤ k₂ then r_in else Real.artanh (k₂ / lam) / k₂)

/-- Unfolding identity for `borisenkoCutoff`. -/
theorem borisenkoCutoff_def (k₂ lam r_in : ℝ) :
    borisenkoCutoff k₂ lam r_in =
      min r_in (if lam ≤ k₂ then r_in else Real.artanh (k₂ / lam) / k₂) := by rfl

/-- When `lam ≤ k₂`, the Borisenko focal cutoff equals `r_in`. -/
@[simp]
theorem borisenkoCutoff_of_le {k₂ lam : ℝ} (h : lam ≤ k₂) (r_in : ℝ) :
    borisenkoCutoff k₂ lam r_in = r_in := by simp [borisenkoCutoff_def, h]

/-- **Borisenko parallel-slice volume constant**:
`∫ t in 0..borisenkoCutoff k₂ lam r_in, (cosh (k₂ * t) - (lam / k₂) * sinh (k₂ * t)) ^ (n - 1)`. -/
def borisenkoVolConst (n : ℕ) (k₂ lam r_in : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..borisenkoCutoff k₂ lam r_in,
    (Real.cosh (k₂ * t) - (lam / k₂) * Real.sinh (k₂ * t)) ^ (n - 1)

/-- Unfolding identity for `borisenkoVolConst`. -/
theorem borisenkoVolConst_def (n : ℕ) (k₂ lam r_in : ℝ) :
    borisenkoVolConst n k₂ lam r_in =
      ∫ t in (0 : ℝ)..borisenkoCutoff k₂ lam r_in,
        (Real.cosh (k₂ * t) - (lam / k₂) * Real.sinh (k₂ * t)) ^ (n - 1) := by rfl

/-- In dimension `n = 1`, `borisenkoVolConst` equals `borisenkoCutoff`. -/
@[simp]
theorem borisenkoVolConst_one (k₂ lam r_in : ℝ) :
    borisenkoVolConst 1 k₂ lam r_in = borisenkoCutoff k₂ lam r_in := by simp [borisenkoVolConst_def]

/-- Positivity of `borisenkoCutoff k₂ lam r_in` for `k₂ > 0`, `lam > 0`, `r_in > 0`. -/
theorem borisenkoCutoff_pos {k₂ lam r_in : ℝ} (hk₂ : 0 < k₂) (hlam : 0 < lam) (hr : 0 < r_in) :
    0 < borisenkoCutoff k₂ lam r_in := by
  rw [borisenkoCutoff_def]
  split_ifs with h
  · simpa using hr
  · push Not at h
    exact lt_min hr (div_pos (Real.artanh_pos ⟨div_pos hk₂ hlam, (div_lt_one hlam).mpr h⟩) hk₂)

/-- Helper: the Borisenko Jacobi factor `cosh (k₂ * t) - (lam / k₂) * sinh (k₂ * t)` is strictly
positive on `[0, borisenkoCutoff k₂ lam r_in)`. -/
private lemma borisenko_jacobi_pos {k₂ lam r_in t : ℝ} (hk₂ : 0 < k₂) (hlam : 0 < lam)
    (ht0 : 0 ≤ t) (ht1 : t < borisenkoCutoff k₂ lam r_in) :
    0 < Real.cosh (k₂ * t) - (lam / k₂) * Real.sinh (k₂ * t) := by
  have hc_pos : 0 < Real.cosh (k₂ * t) := Real.cosh_pos _
  have hs_nn : 0 ≤ Real.sinh (k₂ * t) := Real.sinh_nonneg_iff.mpr (mul_nonneg hk₂.le ht0)
  rw [borisenkoCutoff_def] at ht1
  by_cases h : lam ≤ k₂
  · have hlt : Real.sinh (k₂ * t) < Real.cosh (k₂ * t) := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(k₂ * t))]
    have := mul_le_of_le_one_left hs_nn ((div_le_one hk₂).mpr h)
    linarith
  · push Not at h
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)] at ht1
    have hkt_lt : k₂ * t < Real.artanh (k₂ / lam) := by
      have := (lt_min_iff.mp ht1).2; rwa [lt_div_iff₀ hk₂, mul_comm] at this
    have hmem : k₂ / lam ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [div_pos hk₂ hlam], (div_lt_one hlam).mpr h⟩
    have htanh_lt : Real.tanh (k₂ * t) < k₂ / lam := by
      rw [← Real.tanh_artanh hmem]; exact tanh_strictMono hkt_lt
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ hc_pos] at htanh_lt
    have hmul := mul_lt_mul_of_pos_left htanh_lt (div_pos hlam hk₂)
    rw [show (lam / k₂) * (k₂ / lam * Real.cosh (k₂ * t)) = Real.cosh (k₂ * t) by
      field_simp [hk₂.ne', hlam.ne']] at hmul
    linarith

/-- Positivity of `borisenkoVolConst n k₂ lam r_in` for `1 ≤ n` and positive `k₂, lam, r_in`. -/
theorem borisenkoVolConst_pos {n : ℕ} (hn : 1 ≤ n) {k₂ lam r_in : ℝ} (hk₂ : 0 < k₂)
    (hlam : 0 < lam) (hr : 0 < r_in) :
    0 < borisenkoVolConst n k₂ lam r_in := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [borisenkoVolConst_def, Nat.add_sub_cancel]
  set t₀ : ℝ := borisenkoCutoff k₂ lam r_in
  have ht₀_pos : 0 < t₀ := borisenkoCutoff_pos hk₂ hlam hr
  let j : ℝ → ℝ := fun t ↦ Real.cosh (k₂ * t) - (lam / k₂) * Real.sinh (k₂ * t)
  have hj_cont : Continuous j :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))
  have hg_nonneg : ∀ t ∈ Icc (0 : ℝ) t₀, 0 ≤ j t ^ m := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have htend : Tendsto j (𝓝[<] t₀) (𝓝 (j t₀)) :=
        hj_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine pow_nonneg (ge_of_tendsto htend ?_) _
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      exact (borisenko_jacobi_pos hk₂ hlam hs.1.le hs.2).le
    · exact pow_nonneg (borisenko_jacobi_pos hk₂ hlam ht.1 hlt).le _
  have hj0 : 0 < j 0 ^ m := by simp [j]
  exact intervalIntegral.integral_pos ht₀_pos (hj_cont.pow m).continuousOn
    (fun t ht ↦ hg_nonneg t ⟨ht.1.le, ht.2⟩) ⟨0, left_mem_Icc.mpr ht₀_pos.le, hj0⟩

/-- **Borisenko `λ`-convex parallel-slice volume lower bound.**
For `1 ≤ n`, if `A : ℝ → ℝ` is continuous on `[0, t₀]` where `t₀ = borisenkoCutoff k₂ lam r_in`
(`k₂, lam, r_in > 0`), and every parallel cross-section area satisfies
`A t ≥ (cosh (k₂ * t) - (lam / k₂) * sinh (k₂ * t)) ^ (n - 1) * A₀` on `[0, t₀]`, then
`borisenkoVolConst n k₂ lam r_in * A₀ ≤ ∫ t in (0 : ℝ)..t₀, A t` with strictly positive constant
`0 < borisenkoVolConst n k₂ lam r_in`. -/
theorem borisenko_volume_lower_bound_of_parallel_area {n : ℕ} (hn : 1 ≤ n)
    {k₂ lam r_in A₀ : ℝ} {A : ℝ → ℝ} (hk₂ : 0 < k₂) (hlam : 0 < lam) (hr : 0 < r_in)
    (hcont : ContinuousOn A (Icc 0 (borisenkoCutoff k₂ lam r_in)))
    (hA : ∀ t ∈ Icc (0 : ℝ) (borisenkoCutoff k₂ lam r_in),
      (Real.cosh (k₂ * t) - (lam / k₂) * Real.sinh (k₂ * t)) ^ (n - 1) * A₀ ≤ A t) :
    borisenkoVolConst n k₂ lam r_in * A₀ ≤ ∫ t in (0 : ℝ)..borisenkoCutoff k₂ lam r_in, A t ∧
      0 < borisenkoVolConst n k₂ lam r_in := by
  set t₀ : ℝ := borisenkoCutoff k₂ lam r_in
  have ht₀_pos : 0 < t₀ := borisenkoCutoff_pos hk₂ hlam hr
  have hg_cont : Continuous (fun t : ℝ ↦
      (Real.cosh (k₂ * t) - (lam / k₂) * Real.sinh (k₂ * t)) ^ (n - 1) * A₀) :=
    ((((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (Real.continuous_sinh.comp
        (continuous_const.mul continuous_id)))).pow _).mul continuous_const)
  have hle := intervalIntegral.integral_mono_on ht₀_pos.le
    (hg_cont.intervalIntegrable (μ := volume) 0 t₀)
    (hcont.intervalIntegrable_of_Icc (μ := volume) ht₀_pos.le) hA
  rw [intervalIntegral.integral_mul_const, ← borisenkoVolConst_def] at hle
  exact ⟨hle, borisenkoVolConst_pos hn hk₂ hlam hr⟩

/-- **Euclidean homothety thickening volume bound from an inball.**
In any finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`, if
`V : Set E` is convex and contains `Metric.closedBall p r_in` (`0 < r_in`), then for every `0 < δ`,
`μ (Metric.cthickening δ V) ≤ ENNReal.ofReal ((1 + δ / r_in) ^ Module.finrank ℝ E) * μ V`. -/
theorem normedSpace_convex_cthickening_le_homothety {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {V : Set E} {p : E} {r_in δ : ℝ}
    (hV : Convex ℝ V) (hr : 0 < r_in) (hball : Metric.closedBall p r_in ⊆ V) (hδ : 0 < δ) :
    μ (Metric.cthickening δ V) ≤
      ENNReal.ofReal ((1 + δ / r_in) ^ Module.finrank ℝ E) * μ V := by
  set c : ℝ := 1 + δ / r_in
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hrδ_pos : 0 < r_in + δ := by positivity
  have hc_inv : c⁻¹ = r_in / (r_in + δ) := by dsimp only [c]; field_simp [hr.ne', hrδ_pos.ne']
  have hV_ne : V.Nonempty := ⟨p, hball (Metric.mem_closedBall_self hr.le)⟩
  have hsub : Metric.cthickening δ V ⊆ AffineMap.homothety p c '' closure V := fun x hx ↦ by
    refine ⟨AffineMap.homothety p c⁻¹ x, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
      (AffineEquiv.homothetyUnitsMulHom p (Units.mk0 c hc_pos.ne')).apply_symm_apply x⟩
    have hinf : Metric.infDist x V ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ.le (Metric.mem_cthickening_iff.mp hx)
    obtain ⟨v, hvV, hxv⟩ := (Metric.infDist_lt_iff hV_ne).mp
      (lt_add_of_le_of_pos hinf (mul_pos hc_pos hε))
    set u : E := x - v
    have hu_lt : ‖u‖ < δ + c * ε := by simpa [u, dist_eq_norm] using hxv
    have hhom_inv : AffineMap.homothety p c⁻¹ x = p + c⁻¹ • (x - p) := by
      simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    have ha : 0 ≤ r_in / (r_in + δ) := by positivity
    have hb : 0 ≤ δ / (r_in + δ) := by positivity
    have hab : r_in / (r_in + δ) + δ / (r_in + δ) = 1 := by field_simp [hrδ_pos.ne']
    have h1 : 1 - r_in / (r_in + δ) = δ / (r_in + δ) := by linarith
    by_cases hle : ‖u‖ ≤ δ
    · refine ⟨AffineMap.homothety p c⁻¹ x, ?_, by simpa using hε⟩
      have hq : p + (r_in / δ) • u ∈ Metric.closedBall p r_in := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hδ]
        nlinarith
      have hcomb := hV hvV (hball hq) ha hb hab
      have heq : (r_in / (r_in + δ)) • v + (δ / (r_in + δ)) • (p + (r_in / δ) • u) =
          p + c⁻¹ • (x - p) := by
        rw [hc_inv, smul_add, smul_smul, show (δ / (r_in + δ)) * (r_in / δ) =
            r_in / (r_in + δ) by field_simp [hδ.ne', hrδ_pos.ne']]
        dsimp only [u]
        calc (r_in / (r_in + δ)) • v + ((δ / (r_in + δ)) • p + (r_in / (r_in + δ)) • (x - v))
            = (δ / (r_in + δ)) • p + (r_in / (r_in + δ)) • (v + (x - v)) := by module
          _ = (1 - r_in / (r_in + δ)) • p + (r_in / (r_in + δ)) • x := by rw [h1, add_sub_cancel]
          _ = p + (r_in / (r_in + δ)) • (x - p) := by module
      rwa [hhom_inv, ← heq]
    · push Not at hle
      have hu_pos : 0 < ‖u‖ := hδ.trans hle
      set t : ℝ := δ / ‖u‖
      have ht_lt : t < 1 := (div_lt_one hu_pos).mpr hle
      have hq : p + (r_in / ‖u‖) • u ∈ Metric.closedBall p r_in := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne']
      set w : E := (r_in / (r_in + δ)) • v + (δ / (r_in + δ)) • (p + (r_in / ‖u‖) • u)
      refine ⟨w, hV hvV (hball hq) ha hb hab, ?_⟩
      have hdiff : AffineMap.homothety p c⁻¹ x - w = (c⁻¹ * (1 - t)) • u := by
        rw [hhom_inv]; dsimp only [w, u, t]
        rw [hc_inv, smul_add, smul_smul, show (r_in / (r_in + δ)) * (1 - δ / ‖u‖) =
            r_in / (r_in + δ) - (δ / (r_in + δ)) * (r_in / ‖u‖) by ring]
        calc p + (r_in / (r_in + δ)) • (x - p) -
              ((r_in / (r_in + δ)) • v + ((δ / (r_in + δ)) • p +
                ((δ / (r_in + δ)) * (r_in / ‖u‖)) • (x - v)))
            = (1 - r_in / (r_in + δ) - δ / (r_in + δ)) • p + (r_in / (r_in + δ)) • (x - v) -
                ((δ / (r_in + δ)) * (r_in / ‖u‖)) • (x - v) := by module
          _ = (r_in / (r_in + δ) - (δ / (r_in + δ)) * (r_in / ‖u‖)) • (x - v) := by
              rw [h1, sub_self, zero_smul, zero_add, sub_smul]
      rw [dist_eq_norm, hdiff, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le) (sub_nonneg.mpr ht_lt.le)),
        mul_assoc, show (1 - t) * ‖u‖ = ‖u‖ - δ by dsimp only [t]; field_simp [hu_pos.ne'],
        inv_mul_lt_iff₀ hc_pos]
      linarith
  have hcl : μ (closure V) = μ V := le_antisymm
    (calc μ (closure V) ≤ μ (V ∪ frontier V) := measure_mono fun x hx ↦ by
            by_cases hxV : x ∈ V
            · exact Or.inl hxV
            · exact Or.inr ⟨hx, fun h ↦ hxV (interior_subset h)⟩
      _ ≤ μ V + μ (frontier V) := measure_union_le V (frontier V)
      _ = μ V := by rw [hV.addHaar_frontier μ, add_zero])
    (measure_mono subset_closure)
  calc μ (Metric.cthickening δ V)
      ≤ μ (AffineMap.homothety p c '' closure V) := measure_mono hsub
    _ = ENNReal.ofReal |c ^ Module.finrank ℝ E| * μ (closure V) :=
        Measure.addHaar_image_homothety μ p c (closure V)
    _ = ENNReal.ofReal (c ^ Module.finrank ℝ E) * μ V := by
        rw [abs_of_nonneg (pow_nonneg hc_pos.le _), hcl]

/-- Helper: tangent-chord convexity bound `sinh u - s * cosh u ≤ sinh (u - s)` for `0 ≤ s ≤ u`. -/
private lemma sinh_sub_ge_sinh_sub_mul_cosh {u s : ℝ} (hs0 : 0 ≤ s) (hsu : s ≤ u) :
    Real.sinh u - s * Real.cosh u ≤ Real.sinh (u - s) := by
  let φ : ℝ → ℝ := fun x ↦ Real.sinh (u - x) - (Real.sinh u - x * Real.cosh u)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (Real.cosh u - Real.cosh (u - x)) x := fun x ↦
    ((Real.hasDerivAt_sinh (u - x)).comp x ((hasDerivAt_const x u).sub (hasDerivAt_id x))).sub
      ((hasDerivAt_const x (Real.sinh u)).sub ((hasDerivAt_id x).mul_const (Real.cosh u)))
      |>.congr_deriv (by simp; ring)
  have hmono : MonotoneOn φ (Icc 0 s) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      ((HasDerivAt.continuousOn fun x _ ↦ hderiv x))
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hxIcc := interior_subset hx
        have hux : 0 ≤ u - x := by linarith [hxIcc.2, hsu]
        have hu0 : 0 ≤ u := by linarith [hs0, hsu]
        rw [(hderiv x).deriv, sub_nonneg, Real.cosh_le_cosh, abs_of_nonneg hux, abs_of_nonneg hu0]
        linarith [hxIcc.1]
  have h0 := hmono (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0) hs0
  dsimp only [φ] at h0
  linarith [show Real.sinh (u - 0) - (Real.sinh u - 0 * Real.cosh u) = 0 by simp]

/-- **Sharp lower bound on the hyperbolic ball volume-to-surface-area ratio.**
For every dimension `n ≥ 1`, curvature scale `k₂ > 0`, and radius `r > 0`, the ratio of the
radial volume integral `∫ t in 0..r, (sinh (k₂ * t) / k₂) ^ (n - 1)` to the boundary sphere factor
`(sinh (k₂ * r) / k₂) ^ (n - 1)` is at least `tanh (k₂ * r) / (n * k₂)`. -/
theorem spaceFormBallVolFactor_div_sphereArea_ge {n : ℕ} (hn : 1 ≤ n) {k₂ r : ℝ}
    (hk₂ : 0 < k₂) (hr : 0 < r) :
    Real.tanh (k₂ * r) / ((n : ℝ) * k₂) ≤
      (∫ t in (0 : ℝ)..r, (Real.sinh (k₂ * t) / k₂) ^ (n - 1)) /
        (Real.sinh (k₂ * r) / k₂) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkr_pos : 0 < k₂ * r := mul_pos hk₂ hr
  have hsh_pos : 0 < Real.sinh (k₂ * r) := Real.sinh_pos_iff.mpr hkr_pos
  have hch_pos : 0 < Real.cosh (k₂ * r) := Real.cosh_pos _
  have hden_pos : 0 < (Real.sinh (k₂ * r) / k₂) ^ (n - 1) := pow_pos (div_pos hsh_pos hk₂) _
  set τ : ℝ := Real.tanh (k₂ * r) / k₂
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hτ_lt_r : τ < r := by
    dsimp only [τ]
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ hk₂, mul_comm r k₂, div_lt_iff₀ hch_pos]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x)
        (x * Real.sinh x) x := fun x ↦
      (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv
        (by ring)
    have hpos_int : 0 < ∫ x in (0 : ℝ)..(k₂ * r), x * Real.sinh x :=
      intervalIntegral.integral_pos hkr_pos (continuous_id.mul Real.continuous_sinh).continuousOn
        (fun x hx ↦ mul_nonneg hx.1.le (Real.sinh_nonneg_iff.mpr hx.1.le))
        ⟨k₂ * r, right_mem_Icc.mpr hkr_pos.le, mul_pos hkr_pos hsh_pos⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((continuous_id.mul Real.continuous_sinh).intervalIntegrable _ _)] at hpos_int
    simp only [zero_mul, Real.sinh_zero, sub_self] at hpos_int
    linarith
  have hr_sub_pos : 0 < r - τ := sub_pos.mpr hτ_lt_r
  let f : ℝ → ℝ := fun t ↦ (Real.sinh (k₂ * t) / k₂) ^ (n - 1)
  let g : ℝ → ℝ := fun t ↦ ((1 - (r - t) / τ) * (Real.sinh (k₂ * r) / k₂)) ^ (n - 1)
  have hf_cont : Continuous f :=
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const k₂).pow _
  have hg_cont : Continuous g :=
    (((continuous_const.sub ((continuous_const.sub continuous_id).div_const τ))).mul
      continuous_const).pow _
  have hsplit : ∫ t in (0 : ℝ)..r, f t =
      (∫ t in (0 : ℝ)..(r - τ), f t) + ∫ t in (r - τ)..r, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 (r - τ)) (hf_cont.intervalIntegrable (r - τ) r)).symm
  have hfirst_nn : 0 ≤ ∫ t in (0 : ℝ)..(r - τ), f t :=
    intervalIntegral.integral_nonneg hr_sub_pos.le fun t ht ↦
      pow_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hk₂.le ht.1)) hk₂.le) _
  have hpw : ∀ t ∈ Icc (r - τ) r, g t ≤ f t := fun t ht ↦ by
    dsimp only [g, f]
    have h1_nn : 0 ≤ 1 - (r - t) / τ :=
      sub_nonneg.mpr ((div_le_one hτ_pos).mpr (by linarith [ht.1]))
    refine pow_le_pow_left₀ (mul_nonneg h1_nn (div_nonneg hsh_pos.le hk₂.le)) ?_ (n - 1)
    have hconv := sinh_sub_ge_sinh_sub_mul_cosh (u := k₂ * r) (s := k₂ * (r - t))
      (mul_nonneg hk₂.le (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hk₂.le)
    rw [show k₂ * r - k₂ * (r - t) = k₂ * t by ring] at hconv
    have hlhs_eq : (1 - (r - t) / τ) * (Real.sinh (k₂ * r) / k₂) =
        (Real.sinh (k₂ * r) - k₂ * (r - t) * Real.cosh (k₂ * r)) / k₂ := by
      dsimp only [τ]; rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hk₂.ne', hsh_pos.ne', hch_pos.ne']
    rw [hlhs_eq]
    exact div_le_div_of_nonneg_right hconv hk₂.le
  have hmono_int := intervalIntegral.integral_mono_on (by linarith : r - τ ≤ r)
    (hg_cont.intervalIntegrable (μ := volume) (r - τ) r)
    (hf_cont.intervalIntegrable (μ := volume) (r - τ) r) hpw
  let G : ℝ → ℝ := fun t ↦ ((τ / (n : ℝ)) * (1 - (r - t) / τ) ^ n) *
    (Real.sinh (k₂ * r) / k₂) ^ (n - 1)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ 1 - (r - t) / τ) (1 / τ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_const t r).sub (hasDerivAt_id t)).div_const τ)).congr_deriv (by ring)
    have h2 := ((h1.pow n).const_mul (τ / (n : ℝ))).mul_const
      ((Real.sinh (k₂ * r) / k₂) ^ (n - 1))
    refine h2.congr_deriv ?_
    dsimp only [g]
    rw [mul_pow]
    field_simp [hn_pos.ne', hτ_pos.ne']
  have hG_int : ∫ t in (r - τ)..r, g t = (τ / (n : ℝ)) * (Real.sinh (k₂ * r) / k₂) ^ (n - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
      (hg_cont.intervalIntegrable _ _)]
    dsimp only [G]
    rw [sub_self, zero_div, sub_zero, one_pow, show r - (r - τ) = τ by ring,
      div_self hτ_pos.ne', sub_self, zero_pow (Nat.ne_of_gt hn)]
    ring
  rw [le_div_iff₀ hden_pos, hsplit]
  have hgoal_eq : Real.tanh (k₂ * r) / ((n : ℝ) * k₂) * (Real.sinh (k₂ * r) / k₂) ^ (n - 1) =
      (τ / (n : ℝ)) * (Real.sinh (k₂ * r) / k₂) ^ (n - 1) := by
    dsimp only [τ]; field_simp [hk₂.ne', hn_pos.ne']
  linarith

/-- **Sharp upper bound on the hyperbolic ball volume-to-surface-area ratio.**
For every dimension `n ≥ 2`, curvature scale `k₂ > 0`, and radius `r > 0`, the ratio of the
radial volume integral `∫ t in 0..r, (sinh (k₂ * t) / k₂) ^ (n - 1)` to the boundary sphere factor
`(sinh (k₂ * r) / k₂) ^ (n - 1)` is strictly less than `1 / ((n - 1) * k₂)`. In particular, as
`r → ∞`, no positive constant growing unboundedly with the inradius can lower-bound the
volume-to-perimeter ratio of geodesic balls in hyperbolic `n`-space (`n ≥ 2`). -/
theorem spaceFormBallVolFactor_div_sphereArea_lt {n : ℕ} (hn : 2 ≤ n) {k₂ r : ℝ}
    (hk₂ : 0 < k₂) (hr : 0 < r) :
    (∫ t in (0 : ℝ)..r, (Real.sinh (k₂ * t) / k₂) ^ (n - 1)) /
      (Real.sinh (k₂ * r) / k₂) ^ (n - 1) < 1 / (((n : ℝ) - 1) * k₂) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hkr_pos : 0 < k₂ * r := mul_pos hk₂ hr
  have hsh_pos : 0 < Real.sinh (k₂ * r) := Real.sinh_pos_iff.mpr hkr_pos
  have hden_pos : 0 < (Real.sinh (k₂ * r) / k₂) ^ (n - 1) := pow_pos (div_pos hsh_pos hk₂) _
  let f : ℝ → ℝ := fun t ↦ (Real.sinh (k₂ * t) / k₂) ^ (n - 1)
  let g : ℝ → ℝ := fun t ↦ (Real.sinh (k₂ * t) / k₂) ^ (n - 2) * (Real.cosh (k₂ * t) / k₂)
  let G : ℝ → ℝ := fun t ↦ (Real.sinh (k₂ * t) / k₂) ^ (n - 1) / (((n : ℝ) - 1) * k₂)
  have hf_cont : Continuous f :=
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const k₂).pow _
  have hg_cont : Continuous g :=
    (((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const k₂).pow _).mul
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div_const k₂)
  have hle : ∀ t ∈ Ioc (0 : ℝ) r, f t ≤ g t := fun t ht ↦ by
    dsimp only [f, g]
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hk₂.le ht.1.le)) hk₂.le) _)
    refine div_le_div_of_nonneg_right ?_ hk₂.le
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(k₂ * t))]
  have hlt_at_r : f r < g r := by
    dsimp only [f, g]
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    refine mul_lt_mul_of_pos_left ?_ (pow_pos (div_pos hsh_pos hk₂) _)
    refine div_lt_div_of_pos_right ?_ hk₂
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(k₂ * r))]
  have hint_lt : ∫ t in (0 : ℝ)..r, f t < ∫ t in (0 : ℝ)..r, g t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr
      hf_cont.continuousOn hg_cont.continuousOn hle ⟨r, right_mem_Icc.mpr hr.le, hlt_at_r⟩
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.sinh (k₂ * t) / k₂) (Real.cosh (k₂ * t)) t :=
      (((Real.hasDerivAt_sinh (k₂ * t)).comp t ((hasDerivAt_id t).const_mul k₂)).div_const
        k₂).congr_deriv (by field_simp [hk₂.ne'])
    have h2 := (h1.pow (n - 1)).div_const (((n : ℝ) - 1) * k₂)
    refine h2.congr_deriv ?_
    dsimp only [g]
    have hsub2 : (n - 1) - 1 = n - 2 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsub2, hcast]
    field_simp [hn1_pos.ne', hk₂.ne']
  have hG_int : ∫ t in (0 : ℝ)..r, g t = G r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
      (hg_cont.intervalIntegrable _ _)]
    dsimp only [G]
    rw [mul_zero, Real.sinh_zero, zero_div, zero_pow (by omega : n - 1 ≠ 0), zero_div, sub_zero]
  rw [div_lt_iff₀ hden_pos]
  rw [hG_int] at hint_lt
  dsimp only [G] at hint_lt
  linarith [show (Real.sinh (k₂ * r) / k₂) ^ (n - 1) / (((n : ℝ) - 1) * k₂) =
      1 / (((n : ℝ) - 1) * k₂) * (Real.sinh (k₂ * r) / k₂) ^ (n - 1) by ring]

end BorisenkoVolumeLowerBound

/-! ### 4. Concrete hyperbolic space-form witnesses -/

section HyperbolicModelWitnesses

private theorem isNormalDomain_ball_of_isometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
    [RiemannianBundle (fun y : N' ↦ TangentSpace I' y)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N' ↦ TangentSpace I' y)]
    (Φ : RiemannianIsometry I' I' M' N') {p : M'} {r : ℝ}
    (hU : IsNormalDomain I' N' (Φ p) (Metric.ball 0 r)) :
    IsNormalDomain I' M' p (Metric.ball 0 r) := by
  have hr : 0 < r := by simpa [mem_ball_zero_iff] using hU.zero_mem
  have hmaps : MapsTo (mfderiv I' I' Φ p) (Metric.ball (0 : TangentSpace I' p) r)
      (Metric.ball (0 : TangentSpace I' (Φ p)) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, Φ.norm_mfderiv]; exact mem_ball_zero_iff.1 hv
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace I' p) r).starConvex (Metric.mem_ball_self hr),
    fun v hv ↦ Φ.mfderiv_mem_expDomain_iff.1 (hU.subset_expDomain (hmaps hv)),
    fun v hv w hw hvw ↦ Φ.mfderiv_injective p (hU.injOn (hmaps hv) (hmaps hw) (by
      rw [Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv, hvw])),
    fun ⟨v, hv⟩ ↦ ?_⟩
  let dΦ := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
  have hdΦ (w : TangentSpace I' p) : dΦ w = mfderiv I' I' Φ p w :=
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) w
  have hcomp : riemannianExp I' M' p = Φ.symm ∘ (riemannianExp I' N' (Φ p) ∘ dΦ) := by
    funext w; simp only [Function.comp_apply, hdΦ, Φ.riemannianExp_mfderiv, Φ.symm_apply_apply]
  have hld1 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I' p) 𝓘(ℝ, TangentSpace I' (Φ p)) ∞ dΦ v := by
    have h := dΦ.toDiffeomorph.isLocalDiffeomorph v
    rwa [ContinuousLinearEquiv.coe_toDiffeomorph] at h
  have hld2 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I' (Φ p)) I' ∞
      (riemannianExp I' N' (Φ p)) (dΦ v) :=
    hU.isLocalDiffeomorphOn ⟨dΦ v, by rw [hdΦ]; exact hmaps hv⟩
  rw [hcomp]
  exact IsLocalDiffeomorphAt.comp I' M' (IsLocalDiffeomorphAt.comp I' N' hld1 hld2)
    (Φ.symm.toDiffeomorph.isLocalDiffeomorph _)

private theorem borbelyBarrier_witness_of_constantCurvature
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {N : Type*} [MetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsRiemannianManifold 𝓘(ℝ, F) N]
    {k₁ : ℝ} (hk₁ : 0 < k₁) {p : N} (hdim_F : Module.finrank ℝ F = 2)
    (hconst : (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) (-(k₁ ^ 2)))
    (hU : IsNormalDomain 𝓘(ℝ, F) N p (Metric.ball 0 (Real.log 2 / (k₁ / 4) + 1))) :
    let a : ℝ := k₁ / 4
    ∃ (P : N) (X : TangentSpace 𝓘(ℝ, F) P),
      P ≠ p ∧ X ≠ 0 ∧ borbelyBarrier a (dist p) (dist p) P = 1 ∧
      ⟪mgradient 𝓘(ℝ, F) (borbelyBarrier a (dist p) (dist p)) P, X⟫_ℝ = 0 ∧
      0 < hessian 𝓘(ℝ, F) (borbelyBarrier a (dist p) (dist p)) P X X := by
  intro a
  have ha : 0 < a := by dsimp only [a]; positivity
  set d₀ : ℝ := Real.log 2 / a; have hd₀_pos : 0 < d₀ := div_pos (Real.log_pos one_lt_two) ha
  set R : ℝ := d₀ + 1
  have hdim_Tp : Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) p) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim_F]
  let bp := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) p)
  set v : TangentSpace 𝓘(ℝ, F) p := d₀ • bp ⟨0, by omega⟩
  have hv_norm : ‖v‖ = d₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd₀_pos, bp.orthonormal.1, mul_one]
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, F) p) R := by
    rw [mem_ball_zero_iff, hv_norm]; linarith
  set P : N := riemannianExp 𝓘(ℝ, F) N p v
  have hdist_P : dist p P = d₀ := by
    rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv_mem, hv_norm]
  have hP_ball : P ∈ Metric.ball p R := by rw [Metric.mem_ball, dist_comm, hdist_P]; linarith
  have hP_ne : P ≠ p := fun h ↦ hd₀_pos.ne (by rwa [h, dist_self] at hdist_P)
  have hlevel : borbelyBarrier a (dist p) (dist p) P = 1 := by
    rw [borbelyBarrier_def, hdist_P, show Real.exp (-a * d₀) = (2 : ℝ)⁻¹ by
      dsimp only [d₀]; rw [show -a * (Real.log 2 / a) = -Real.log 2 by field_simp [ha.ne'],
        Real.exp_neg, Real.exp_log zero_lt_two]]
    norm_num
  have hdim_TP : Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) P) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim_F]
  set g : TangentSpace 𝓘(ℝ, F) P := mgradient 𝓘(ℝ, F) (borbelyBarrier a (dist p) (dist p)) P
  have hexists_X : ∃ X : TangentSpace 𝓘(ℝ, F) P, X ≠ 0 ∧ ⟪g, X⟫_ℝ = 0 := by
    let bP := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) P)
    let j0 : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) P)) := ⟨0, by omega⟩
    let j1 : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) P)) := ⟨1, by omega⟩
    have hjne : j0 ≠ j1 := by simp [j0, j1]
    have hb0 : ⟪bP j0, bP j0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, bP.orthonormal.1, one_pow]
    have hb1 : ⟪bP j1, bP j1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, bP.orthonormal.1, one_pow]
    set c0 : ℝ := ⟪g, bP j0⟫_ℝ; set c1 : ℝ := ⟪g, bP j1⟫_ℝ
    by_cases hc : c0 = 0 ∧ c1 = 0
    · exact ⟨bP j0, bP.orthonormal.ne_zero j0, hc.1⟩
    · refine ⟨c1 • bP j0 - c0 • bP j1, fun hzero ↦ ?_, ?_⟩
      · have h0 := congrArg (inner ℝ (bP j0)) hzero; have h1 := congrArg (inner ℝ (bP j1)) hzero
        rw [inner_zero_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          hb0, bP.orthonormal.2 hjne] at h0
        rw [inner_zero_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          bP.orthonormal.2 hjne.symm, hb1] at h1
        exact hc ⟨by linarith, by linarith⟩
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
        change c1 * c0 - c0 * c1 = 0; ring
  obtain ⟨X, hX_ne, hX_orth⟩ := hexists_X
  have hK : let v' := riemannianLog 𝓘(ℝ, F) N p (Metric.ball 0 R) P; let u' := ‖v'‖⁻¹ • v'
      ∀ t ∈ Ioo (0 : ℝ) (dist p P),
        ∀ w : TangentSpace 𝓘(ℝ, F) (riemannianExp 𝓘(ℝ, F) N p (t • u')),
          LinearIndependent ℝ
            ![w, curveVelocity 𝓘(ℝ, F) (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, F) N p (τ • u')) t] →
          (leviCivitaConnection 𝓘(ℝ, F) N).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F))
            (riemannianExp 𝓘(ℝ, F) N p (t • u')) w
            (curveVelocity 𝓘(ℝ, F) (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, F) N p (τ • u')) t) ≤
            -(k₁ ^ 2) := fun _ _ _ hli ↦
    le_of_eq ((hconst.hasSectionalCurvatureAt _).sectionalCurvature_eq _ _ hli)
  exact ⟨P, X, hP_ne, hX_ne, hlevel, hX_orth,
    hessian_borbelyBarrier_pos hU hU hP_ball hP_ball hP_ne hP_ne hk₁ ha le_rfl hK hK
      real_inner_self_nonneg hlevel hX_ne hX_orth⟩

private theorem radialSharpness_witness_of_normalBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {N : Type*} [MetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsRiemannianManifold 𝓘(ℝ, F) N]
    {k₁ : ℝ} (hk₁ : 1 < k₁) {p : N} (hdim_F : Module.finrank ℝ F = 2)
    (hU : IsNormalDomain 𝓘(ℝ, F) N p (Metric.ball 0 2)) :
    ∃ P : N, P ≠ p ∧ let X : TangentSpace 𝓘(ℝ, F) P := mgradient 𝓘(ℝ, F) (dist p) P
      hessian 𝓘(ℝ, F) (dist p) P X X = 0 ∧
      0 < (k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) ∧
      ¬ ((k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) ≤ hessian 𝓘(ℝ, F) (dist p) P X X) := by
  have hdim_Tp : Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) p) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim_F]
  let bp := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) p)
  set u : TangentSpace 𝓘(ℝ, F) p := bp ⟨0, by omega⟩; have hu1 : ‖u‖ = 1 := bp.orthonormal.1 _
  have hu_mem : u ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, F) p) 2 := by
    rw [mem_ball_zero_iff, hu1]; norm_num
  set P : N := riemannianExp 𝓘(ℝ, F) N p u
  have hdist_P : dist p P = 1 := by
    rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hu_mem, hu1]
  have hP_ball : P ∈ Metric.ball p 2 := by rw [Metric.mem_ball, dist_comm, hdist_P]; norm_num
  have hP_ne : P ≠ p := fun h ↦ zero_ne_one (by rwa [h, dist_self] at hdist_P)
  exact ⟨P, hP_ne, not_hessian_dist_ge_sq_sub_sq_mul_tanh hU hP_ball hP_ne hk₁⟩

private theorem hyperbolicPlane_normalBall_and_curvature {b R : ℝ} (hb : b < 0) (hR : 0 < R) :
    let gH := hyperbolicModelMetric 1 hb; let F := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
    let N := WithMetric gH
    let _ : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
    let p : N := WithMetric.toWithMetric gH (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1)))
    IsNormalDomain 𝓘(ℝ, F) N p (Metric.ball 0 R) ∧
      (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) b ∧
      Module.finrank ℝ F = 2 := by
  intro gH F N hT3 p
  let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ↦
      TangentSpace 𝓘(ℝ, F) x) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ↦
        TangentSpace 𝓘(ℝ, F) x) := Bundle.instIsContMDiffRiemannianBundle gH
  let Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, F) N (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
    { toDiffeomorph := WithMetric.diffeomorph gH ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [show ⇑(WithMetric.diffeomorph gH ∞) = WithMetric.ofWithMetric from
          WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]; rfl }
  have hΦp : Φ p = upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1)) := by
    change (WithMetric.diffeomorph gH ∞) p = _; rw [WithMetric.coe_diffeomorph]
  refine ⟨isNormalDomain_ball_of_isometry Φ
      (hΦp.symm ▸ isNormalDomain_ball_hyperbolicModel 1 hb hR),
    (Φ.hasConstantSectionalCurvature_iff b).1 (hasConstantSectionalCurvature_hyperbolicModel 1 hb),
    ?_⟩
  dsimp only [F]
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- **Concrete hyperbolic space-form witness for `hessian_borbelyBarrier_pos`.**
On `WithMetric (hyperbolicModelMetric 1 hb)` of constant sectional curvature `-(k₁ ^ 2) < 0`
(`k₁ > 0`), for `a = k₁ / 4`, there exist `P ≠ p` and a nonzero tangent vector
`X ⊥ mgradient (borbelyBarrier a (dist p) (dist p)) P` on the level set `= 1` with
`0 < hessian (borbelyBarrier a (dist p) (dist p)) P X X`. -/
theorem hyperbolicModel_hessian_borbelyBarrier_witness {k₁ : ℝ} (hk₁ : 0 < k₁) :
    let hb : -(k₁ ^ 2) < 0 := neg_lt_zero.mpr (pow_pos hk₁ 2)
    let gH := hyperbolicModelMetric 1 hb; let F := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
    let N := WithMetric gH
    let _ : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
    let _ : PreconnectedSpace N :=
      DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
        (WithMetric.homeomorph gH).symm.continuous
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
    let a : ℝ := k₁ / 4
    let p : N := WithMetric.toWithMetric gH (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1)))
    ∃ (P : N) (X : TangentSpace 𝓘(ℝ, F) P),
      P ≠ p ∧ X ≠ 0 ∧ borbelyBarrier a (dist p) (dist p) P = 1 ∧
      ⟪mgradient 𝓘(ℝ, F) (borbelyBarrier a (dist p) (dist p)) P, X⟫_ℝ = 0 ∧
      0 < hessian 𝓘(ℝ, F) (borbelyBarrier a (dist p) (dist p)) P X X := by
  intro hb gH F N hT3 hPre hMS a p
  obtain ⟨hU, hconst, hdim⟩ := hyperbolicPlane_normalBall_and_curvature hb
    (R := Real.log 2 / (k₁ / 4) + 1)
    (add_pos (div_pos (Real.log_pos one_lt_two) (by positivity)) one_pos)
  exact borbelyBarrier_witness_of_constantCurvature hk₁ hdim hconst hU

/-- **Concrete hyperbolic space-form witness for `not_hessian_dist_ge_sq_sub_sq_mul_tanh`.**
On `WithMetric (hyperbolicModelMetric 1 hb)` of constant sectional curvature `-(k₁ ^ 2)`
(`k₁ > 1`), there exists `P ≠ p` whose radial direction `X = mgradient (dist p) P` satisfies
`hessian (dist p) P X X = 0` and
`¬ ((k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * tanh (dist p P) ≤ hessian (dist p) P X X)`. -/
theorem hyperbolicModel_not_hessian_dist_ge_sq_sub_sq_mul_tanh_witness {k₁ : ℝ} (hk₁ : 1 < k₁) :
    let hb : -(k₁ ^ 2) < 0 := neg_lt_zero.mpr (pow_pos (by linarith : 0 < k₁) 2)
    let gH := hyperbolicModelMetric 1 hb; let F := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
    let N := WithMetric gH
    let _ : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
    let _ : PreconnectedSpace N :=
      DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
        (WithMetric.homeomorph gH).symm.continuous
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
    let p : N := WithMetric.toWithMetric gH (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1)))
    ∃ P : N, P ≠ p ∧ let X : TangentSpace 𝓘(ℝ, F) P := mgradient 𝓘(ℝ, F) (dist p) P
      hessian 𝓘(ℝ, F) (dist p) P X X = 0 ∧
      0 < (k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) ∧
      ¬ ((k₁ ^ 2 - ⟪X, X⟫_ℝ ^ 2) * Real.tanh (dist p P) ≤ hessian 𝓘(ℝ, F) (dist p) P X X) := by
  intro hb gH F N hT3 hPre hMS p
  obtain ⟨hU, _, hdim⟩ := hyperbolicPlane_normalBall_and_curvature hb (R := 2) (by norm_num)
  exact radialSharpness_witness_of_normalBall hk₁ hdim hU

end HyperbolicModelWitnesses

end TauCeti.Manifold
