/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.PDE.GreenFunction.Disk

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Biot–Savart operator on the tangent unit disk

Dirichlet Green function, Biot–Savart kernel, and Biot–Savart velocity operator on the open unit
disk `D = B₁(i) ⊂ ℂ` tangent to the real axis at `0`, with vertical reflection symmetry, exact
boundary tangency, uniform `L^∞` velocity bound, and log-Lipschitz regularity in both arguments.

## Main declarations

* `PlanarEuler.diskUnit`, `PlanarEuler.diskUnitClosed`, `PlanarEuler.diskUnitRight`,
  `PlanarEuler.diskUnitLeft`, `PlanarEuler.reflectVert`, `PlanarEuler.kelvinReflect`:
  domain, half-disks, vertical reflection, and Kelvin inversion.
* `PlanarEuler.diskGreen`, `PlanarEuler.diskGreen_eq_kelvin`,
  `PlanarEuler.diskGreen_eq_neg_planarGreenKernelDisk`: Dirichlet Green function and `TauCeti`
  bridge.
* `PlanarEuler.diskBiotSavartKernel`, `PlanarEuler.diskBiotSavartFoldedKernel`,
  `PlanarEuler.diskBiotSavart`: Biot–Savart kernel, folded kernel on `D⁺`, and velocity operator.
* `PlanarEuler.inner_diskBiotSavartKernel_boundary`, `PlanarEuler.inner_diskBiotSavart_boundary`,
  `PlanarEuler.diskBiotSavart_reflectVert`, `PlanarEuler.diskBiotSavart_re_eq_zero`,
  `PlanarEuler.diskBiotSavart_eq_folded`: boundary tangency and odd-vorticity symmetries.
* `PlanarEuler.norm_diskBiotSavart_le`, `PlanarEuler.norm_diskBiotSavart_sub_le`,
  `PlanarEuler.continuousOn_diskBiotSavart`,
  `PlanarEuler.integral_norm_diskBiotSavartKernel_sub_snd_le`: uniform bound and log-Lipschitz
  estimates in both kernel arguments.
-/

public section

noncomputable section

namespace PlanarEuler

open Complex MeasureTheory Metric Set
open scoped Real ENNReal

/-! ### 1. Domain and reflections -/

/-- The open unit disk `D = B₁(i)` centered at `Complex.I` and tangent to the real axis at `0`. -/
def diskUnit : Set ℂ := Metric.ball Complex.I 1

/-- The closed unit disk `overline{D} = closedBall i 1`. -/
def diskUnitClosed : Set ℂ := Metric.closedBall Complex.I 1

/-- The right half-disk `D⁺ = {x ∈ D | 0 < x.re}`. -/
def diskUnitRight : Set ℂ := {x ∈ diskUnit | 0 < x.re}

/-- The left half-disk `D⁻ = {x ∈ D | x.re < 0}`. -/
def diskUnitLeft : Set ℂ := {x ∈ diskUnit | x.re < 0}

/-- Reflection across the vertical axis `Re y = 0`, sending `(y₁, y₂)` to `(-y₁, y₂)`. -/
def reflectVert (y : ℂ) : ℂ := -starRingEnd ℂ y

/-- Kelvin inversion across the boundary circle `∂D = {y : ‖y - i‖ = 1}`. -/
def kelvinReflect (y : ℂ) : ℂ :=
  Complex.I + (((‖y - Complex.I‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (y - Complex.I)

lemma diskUnit_def : diskUnit = Metric.ball Complex.I 1 := by rfl

lemma diskUnitClosed_def : diskUnitClosed = Metric.closedBall Complex.I 1 := by rfl

lemma diskUnitRight_def : diskUnitRight = {x ∈ diskUnit | 0 < x.re} := by rfl

lemma diskUnitLeft_def : diskUnitLeft = {x ∈ diskUnit | x.re < 0} := by rfl

lemma reflectVert_def (y : ℂ) : reflectVert y = -starRingEnd ℂ y := by rfl

lemma kelvinReflect_def (y : ℂ) :
    kelvinReflect y = Complex.I + (((‖y - Complex.I‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (y - Complex.I) := by
  rfl

@[simp, grind =] lemma mem_diskUnit_iff {x : ℂ} : x ∈ diskUnit ↔ ‖x - Complex.I‖ < 1 := by
  simp [diskUnit, Metric.mem_ball, dist_eq_norm]

@[simp, grind =] lemma mem_diskUnitClosed_iff {x : ℂ} :
    x ∈ diskUnitClosed ↔ ‖x - Complex.I‖ ≤ 1 := by
  simp [diskUnitClosed, Metric.mem_closedBall, dist_eq_norm]

@[simp, grind =] lemma mem_diskUnitRight_iff {x : ℂ} :
    x ∈ diskUnitRight ↔ x ∈ diskUnit ∧ 0 < x.re := by rfl

@[simp, grind =] lemma mem_diskUnitLeft_iff {x : ℂ} :
    x ∈ diskUnitLeft ↔ x ∈ diskUnit ∧ x.re < 0 := by rfl

lemma diskUnit_subset_diskUnitClosed : diskUnit ⊆ diskUnitClosed := Metric.ball_subset_closedBall

lemma measurableSet_diskUnit : MeasurableSet diskUnit := Metric.isOpen_ball.measurableSet

lemma measurableSet_diskUnitClosed : MeasurableSet diskUnitClosed :=
  Metric.isClosed_closedBall.measurableSet

lemma measurableSet_diskUnitRight : MeasurableSet diskUnitRight :=
  measurableSet_diskUnit.inter (isOpen_lt continuous_const Complex.continuous_re).measurableSet

lemma measurableSet_diskUnitLeft : MeasurableSet diskUnitLeft :=
  measurableSet_diskUnit.inter (isOpen_lt Complex.continuous_re continuous_const).measurableSet

@[simp, grind =] lemma reflectVert_re (y : ℂ) : (reflectVert y).re = -y.re := by simp [reflectVert]

@[simp, grind =] lemma reflectVert_im (y : ℂ) : (reflectVert y).im = y.im := by simp [reflectVert]

@[simp, grind =] lemma reflectVert_reflectVert (y : ℂ) : reflectVert (reflectVert y) = y := by
  simp [reflectVert]

lemma reflectVert_involutive : Function.Involutive reflectVert := reflectVert_reflectVert

@[simp, grind =] lemma reflectVert_I : reflectVert Complex.I = Complex.I := by simp [reflectVert]

@[simp, grind =] lemma reflectVert_add (x y : ℂ) :
    reflectVert (x + y) = reflectVert x + reflectVert y := by simp [reflectVert, add_comm]

@[simp, grind =] lemma reflectVert_sub (x y : ℂ) :
    reflectVert (x - y) = reflectVert x - reflectVert y := by simp [reflectVert]; ring

@[simp, grind =] lemma reflectVert_ofReal_mul (r : ℝ) (y : ℂ) :
    reflectVert ((r : ℂ) * y) = (r : ℂ) * reflectVert y := by simp [reflectVert]

@[simp, grind =] lemma norm_reflectVert (y : ℂ) : ‖reflectVert y‖ = ‖y‖ := by simp [reflectVert]

@[simp, grind =] lemma norm_reflectVert_sub_I (y : ℂ) :
    ‖reflectVert y - Complex.I‖ = ‖y - Complex.I‖ := by
  conv_lhs => rw [← reflectVert_I, ← reflectVert_sub, norm_reflectVert]

@[grind =] lemma mem_diskUnit_reflectVert {y : ℂ} :
    reflectVert y ∈ diskUnit ↔ y ∈ diskUnit := by simp

@[grind =] lemma mem_diskUnitClosed_reflectVert {y : ℂ} :
    reflectVert y ∈ diskUnitClosed ↔ y ∈ diskUnitClosed := by simp

lemma reflectVert_maps_diskUnitRight : Set.MapsTo reflectVert diskUnitRight diskUnitLeft :=
  fun _ hy ↦ ⟨mem_diskUnit_reflectVert.mpr hy.1, by simp [hy.2]⟩

private def reflectVertMeasurableEquiv : ℂ ≃ᵐ ℂ :=
  (Homeomorph.mk ⟨reflectVert, reflectVert, reflectVert_involutive, reflectVert_involutive⟩
    Complex.continuous_conj.neg Complex.continuous_conj.neg).toMeasurableEquiv

/-- Vertical reflection preserves planar Lebesgue measure on `ℂ`. -/
theorem measurePreserving_reflectVert : MeasurePreserving reflectVert volume volume := by
  have h1 : MeasurePreserving (Prod.map (fun t : ℝ ↦ -t) (id : ℝ → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  rw [show reflectVert =
      Complex.equivRealProd.symm ∘ Prod.map (fun t : ℝ ↦ -t) id ∘ Complex.equivRealProd by
    ext y; apply Complex.ext <;> simp [reflectVert]]
  exact Complex.volume_preserving_equiv_real_prod.symm.comp
    (h1.comp Complex.volume_preserving_equiv_real_prod)

/-- Vertical reflection commutes with Kelvin inversion across `∂D`. -/
theorem kelvinReflect_reflectVert (y : ℂ) :
    kelvinReflect (reflectVert y) = reflectVert (kelvinReflect y) := by
  rw [kelvinReflect_def, kelvinReflect_def, reflectVert_add, reflectVert_I,
    reflectVert_ofReal_mul, reflectVert_sub, reflectVert_I, norm_reflectVert_sub_I]

private lemma kelvinReflect_sub_I_eq_inv_conj {y : ℂ} (hy : y ≠ Complex.I) :
    kelvinReflect y - Complex.I = (starRingEnd ℂ (y - Complex.I))⁻¹ := by
  rw [kelvinReflect_def, add_sub_cancel_left, Complex.ofReal_inv, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, mul_inv, mul_comm (y - Complex.I)⁻¹, mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr hy), mul_one]

/-! ### 2. Dirichlet Green function and bridge to `TauCeti` -/

/-- The Dirichlet Green function of `D = B₁(i)` with sign convention `Δ_x G(x, y) = δ_y`. -/
def diskGreen (x y : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    Real.log (‖x - y‖ ^ 2 / ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ ^ 2)

lemma diskGreen_def (x y : ℂ) :
    diskGreen x y =
      (4 * Real.pi)⁻¹ *
        Real.log (‖x - y‖ ^ 2 / ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ ^ 2) := by
  rfl

private lemma norm_kelvinDenom_eq_tauCeti (x y : ℂ) :
    ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ =
      ‖(1 : ℂ) - starRingEnd ℂ (y - Complex.I) * (x - Complex.I)‖ := by
  rw [← Complex.norm_conj ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1)]
  simp only [map_sub, map_mul, map_one, Complex.conj_conj, norm_sub_rev]

/-- Fundamental algebraic identity for the squared modulus of the Kelvin denominator. -/
theorem norm_sq_kelvinDenom (x y : ℂ) :
    ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ ^ 2 =
      ‖x - y‖ ^ 2 + (1 - ‖x - Complex.I‖ ^ 2) * (1 - ‖y - Complex.I‖ ^ 2) := by
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (x - Complex.I) (y - Complex.I)
  rw [sub_sub_sub_cancel_right] at h
  rw [norm_kelvinDenom_eq_tauCeti]; linarith

/-- On `overline{D} × overline{D}`, the Kelvin denominator dominates the Euclidean distance. -/
theorem norm_sub_le_norm_kelvinDenom {x y : ℂ}
    (hx : x ∈ diskUnitClosed) (hy : y ∈ diskUnitClosed) :
    ‖x - y‖ ≤ ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ := by
  have hx' := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_diskUnitClosed_iff.mp hx) (n := 2))
  have hy' := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_diskUnitClosed_iff.mp hy) (n := 2))
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_kelvinDenom]; nlinarith

/-- The Kelvin denominator is strictly positive when `x ∈ overline{D}` and `y ∈ D`. -/
theorem norm_kelvinDenom_pos {x y : ℂ} (hx : x ∈ diskUnitClosed) (hy : y ∈ diskUnit) :
    0 < ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ := by
  rw [norm_kelvinDenom_eq_tauCeti]
  exact TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_diskUnitClosed_iff.mp hx) (mem_diskUnit_iff.mp hy)

/-- Method-of-images representation of `diskGreen` via Kelvin inversion. -/
theorem diskGreen_eq_kelvin (x : ℂ) {y : ℂ} (hy : y ≠ Complex.I) :
    diskGreen x y =
      (2 * Real.pi)⁻¹ * Real.log (‖x - y‖ / (‖x - kelvinReflect y‖ * ‖y - Complex.I‖)) := by
  have hyne : starRingEnd ℂ (y - Complex.I) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hy)
  have hden : ‖(y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1‖ =
      ‖x - kelvinReflect y‖ * ‖y - Complex.I‖ := by
    rw [show x - kelvinReflect y =
        ((x - Complex.I) * starRingEnd ℂ (y - Complex.I) - 1) / starRingEnd ℂ (y - Complex.I) by
          rw [show x - kelvinReflect y = (x - Complex.I) - (kelvinReflect y - Complex.I) by ring,
            kelvinReflect_sub_I_eq_inv_conj hy]; field_simp [hyne],
      norm_div, Complex.norm_conj, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)),
      norm_kelvinDenom_eq_tauCeti, norm_kelvinDenom_eq_tauCeti,
      ← Complex.norm_conj ((1 : ℂ) - starRingEnd ℂ (x - Complex.I) * (y - Complex.I))]
    simp only [map_sub, map_mul, map_one, Complex.conj_conj, mul_comm]
  rw [diskGreen_def, hden, ← div_pow, Real.log_pow]; push_cast; ring

/-- `diskGreen` is the negation of `TauCeti.planarGreenKernelDisk Complex.I 1`. -/
theorem diskGreen_eq_neg_planarGreenKernelDisk {x y : ℂ}
    (hx : x ∈ diskUnit) (hy : y ∈ diskUnit) (hxy : x ≠ y) :
    diskGreen x y = -TauCeti.planarGreenKernelDisk Complex.I 1 y x := by
  rw [diskGreen_def, ← div_pow, Real.log_pow,
    Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
      (norm_kelvinDenom_pos (diskUnit_subset_diskUnitClosed hx) hy).ne',
    TauCeti.planarGreenKernelDisk_def, TauCeti.planarGreenKernel_def]
  simp only [inv_one, one_smul, sub_sub_sub_cancel_right, TauCeti.planarNewtonianKernel_def,
    ← norm_kelvinDenom_eq_tauCeti]
  push_cast; ring

/-! ### 3. Biot–Savart kernel, operator, boundary tangency, and symmetry -/

/-- The Biot–Savart kernel `K(x, y) = ∇_x⊥ G(x, y)` on the tangent unit disk `D = B₁(i)`. -/
def diskBiotSavartKernel (x y : ℂ) : ℂ :=
  -((Complex.I / (2 * Real.pi : ℂ)) *
    ((starRingEnd ℂ (x - y))⁻¹ -
      (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1)))

/-- Vertically folded Biot–Savart kernel `K(x, y) - K(x, reflectVert y)` on `D⁺`. -/
def diskBiotSavartFoldedKernel (x y : ℂ) : ℂ :=
  diskBiotSavartKernel x y - diskBiotSavartKernel x (reflectVert y)

/-- The Biot–Savart velocity operator `u(x) = ∫_D ω(y) K(x, y) dy` on `D`. -/
def diskBiotSavart (ω : ℂ → ℝ) (x : ℂ) : ℂ :=
  ∫ y in diskUnit, (ω y : ℂ) * diskBiotSavartKernel x y

lemma diskBiotSavartKernel_def (x y : ℂ) :
    diskBiotSavartKernel x y =
      -((Complex.I / (2 * Real.pi : ℂ)) *
        ((starRingEnd ℂ (x - y))⁻¹ -
          (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1))) := by rfl

lemma diskBiotSavartFoldedKernel_def (x y : ℂ) :
    diskBiotSavartFoldedKernel x y =
      diskBiotSavartKernel x y - diskBiotSavartKernel x (reflectVert y) := by rfl

lemma diskBiotSavart_def (ω : ℂ → ℝ) (x : ℂ) :
    diskBiotSavart ω x = ∫ y in diskUnit, (ω y : ℂ) * diskBiotSavartKernel x y := by rfl

private lemma inv_conj_eq_div_norm_sq (z : ℂ) :
    (starRingEnd ℂ z)⁻¹ = z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, div_mul_cancel_left₀ hz]

private lemma norm_neg_I_div_two_pi : ‖-(Complex.I / (2 * Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_neg, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_div]

/-- Method-of-images formula for `diskBiotSavartKernel` in terms of `kelvinReflect`. -/
theorem diskBiotSavartKernel_eq_kelvin (x : ℂ) {y : ℂ} (hy : y ≠ Complex.I) :
    diskBiotSavartKernel x y =
      -(((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (Complex.I * (x - y) / ((‖x - y‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * (x - kelvinReflect y) / ((‖x - kelvinReflect y‖ ^ 2 : ℝ) : ℂ))) := by
  have h2 : (starRingEnd ℂ (x - kelvinReflect y))⁻¹ =
      (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) := by
    rw [show x - kelvinReflect y = (x - Complex.I) - (kelvinReflect y - Complex.I) by ring,
      kelvinReflect_sub_I_eq_inv_conj hy, map_sub, map_inv₀, Complex.conj_conj,
      show starRingEnd ℂ (x - Complex.I) - (y - Complex.I)⁻¹ =
        ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) / (y - Complex.I) by
          field_simp [sub_ne_zero.mpr hy], inv_div]
  rw [diskBiotSavartKernel_def, ← h2, inv_conj_eq_div_norm_sq (x - y),
    inv_conj_eq_div_norm_sq (x - kelvinReflect y)]
  push_cast; ring

private lemma diskBiotSavartKernel_boundary_eq {x y : ℂ}
    (hx : ‖x - Complex.I‖ = 1) (hy : y ∈ diskUnit) :
    diskBiotSavartKernel x y =
      ((-((1 - ‖y - Complex.I‖ ^ 2) / (2 * Real.pi * ‖x - y‖ ^ 2)) : ℝ) : ℂ) *
        (Complex.I * (x - Complex.I)) := by
  have hxne : x - Complex.I ≠ 0 := fun h ↦ by simp [h] at hx
  have hxy : x - y ≠ 0 := fun h ↦ by
    have hy' := mem_diskUnit_iff.mp hy
    rw [← show x - Complex.I = y - Complex.I by linear_combination h, hx] at hy'
    exact lt_irrefl 1 hy'
  have hxmul : (x - Complex.I) * starRingEnd ℂ (x - Complex.I) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; norm_num
  have hcx : starRingEnd ℂ (x - Complex.I) ≠ 0 := (map_ne_zero _).mpr hxne
  have hterm : (starRingEnd ℂ (x - y))⁻¹ -
      (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1) =
      (x - Complex.I) * (((1 - ‖y - Complex.I‖ ^ 2 : ℝ) : ℂ) / ((‖x - y‖ ^ 2 : ℝ) : ℂ)) := by
    rw [show (y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1 =
          -(x - y) * starRingEnd ℂ (x - Complex.I) by linear_combination hxmul,
      ← Complex.normSq_eq_norm_sq (x - y), ← Complex.mul_conj (x - y), Complex.ofReal_sub,
      Complex.ofReal_one, ← Complex.normSq_eq_norm_sq (y - Complex.I),
      ← Complex.mul_conj (y - Complex.I), inv_eq_one_div,
      div_sub_div _ _ ((map_ne_zero _).mpr hxy) (mul_ne_zero (neg_ne_zero.mpr hxy) hcx),
      ← mul_div_assoc,
      show 1 * (-(x - y) * starRingEnd ℂ (x - Complex.I)) -
          starRingEnd ℂ (x - y) * (y - Complex.I) =
        -((x - Complex.I) * (1 - (y - Complex.I) * starRingEnd ℂ (y - Complex.I))) *
          starRingEnd ℂ (x - Complex.I) by
        rw [show starRingEnd ℂ (x - y) =
          starRingEnd ℂ (x - Complex.I) - starRingEnd ℂ (y - Complex.I) by
            rw [← map_sub]; congr 1; ring]
        linear_combination -(y - Complex.I) * starRingEnd ℂ (y - Complex.I) * hxmul,
      show starRingEnd ℂ (x - y) * (-(x - y) * starRingEnd ℂ (x - Complex.I)) =
        -((x - y) * starRingEnd ℂ (x - y)) * starRingEnd ℂ (x - Complex.I) by ring,
      mul_div_mul_right _ _ hcx, neg_div_neg_eq]
  rw [diskBiotSavartKernel_def, hterm]; push_cast; ring

/-- Exact boundary tangency of `diskBiotSavartKernel` on `∂D` for every interior source `y ∈ D`. -/
theorem inner_diskBiotSavartKernel_boundary {x y : ℂ}
    (hx : ‖x - Complex.I‖ = 1) (hy : y ∈ diskUnit) :
    inner ℝ (diskBiotSavartKernel x y) (x - Complex.I) = 0 := by
  rw [diskBiotSavartKernel_boundary_eq hx hy]
  change inner ℝ (((-((1 - ‖y - Complex.I‖ ^ 2) / (2 * Real.pi * ‖x - y‖ ^ 2))) : ℝ) •
    (Complex.I * (x - Complex.I))) (x - Complex.I) = 0
  rw [real_inner_smul_left, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, zero_mul, one_mul, zero_sub, sub_zero]
  ring

/-- Vertical reflection symmetry of the Biot–Savart kernel (pseudovector transformation law):
`K(reflectVert x, reflectVert y) = -reflectVert (K x y)`. -/
theorem diskBiotSavartKernel_reflectVert (x y : ℂ) :
    diskBiotSavartKernel (reflectVert x) (reflectVert y) =
      -reflectVert (diskBiotSavartKernel x y) := by
  rw [diskBiotSavartKernel_def, diskBiotSavartKernel_def, reflectVert_def, reflectVert_def,
    reflectVert_def, neg_neg]
  simp only [map_neg, map_mul, map_div₀, map_sub, map_add, map_inv₀, map_one, Complex.conj_conj,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat, sub_neg_eq_add]
  rw [show (-x + y)⁻¹ = -(x - y)⁻¹ by rw [show -x + y = -(x - y) by ring, inv_neg],
    show (-starRingEnd ℂ y - Complex.I) * (-x + Complex.I) - 1 =
      (starRingEnd ℂ y + Complex.I) * (x - Complex.I) - 1 by ring,
    show -starRingEnd ℂ y - Complex.I = -(starRingEnd ℂ y + Complex.I) by ring, neg_div]
  ring

/-- Odd vorticity produces a vertically symmetric velocity field:
`u(reflectVert x) = reflectVert (u x)`. -/
theorem diskBiotSavart_reflectVert {ω : ℂ → ℝ}
    (hω : ∀ y ∈ diskUnit, ω (reflectVert y) = -ω y) (x : ℂ) :
    diskBiotSavart ω (reflectVert x) = reflectVert (diskBiotSavart ω x) := by
  have hchg := measurePreserving_reflectVert.setIntegral_preimage_emb
    reflectVertMeasurableEquiv.measurableEmbedding
    (fun y ↦ (ω y : ℂ) * diskBiotSavartKernel (reflectVert x) y) diskUnit
  rw [show reflectVert ⁻¹' diskUnit = diskUnit by ext y; simp] at hchg
  have hcongr : ∫ y in diskUnit, (ω (reflectVert y) : ℂ) *
        diskBiotSavartKernel (reflectVert x) (reflectVert y) =
      ∫ y in diskUnit, reflectVert ((ω y : ℂ) * diskBiotSavartKernel x y) :=
    setIntegral_congr_fun measurableSet_diskUnit fun y hy ↦ by
      rw [hω y hy, diskBiotSavartKernel_reflectVert, reflectVert_ofReal_mul]; push_cast; ring
  rw [diskBiotSavart_def, diskBiotSavart_def, ← hchg, hcongr]
  simp only [reflectVert_def, integral_neg, integral_conj]

/-- For odd vorticity, the horizontal velocity component vanishes on the vertical symmetry axis. -/
theorem diskBiotSavart_re_eq_zero {ω : ℂ → ℝ}
    (hω : ∀ y ∈ diskUnit, ω (reflectVert y) = -ω y) (x₂ : ℝ) :
    (diskBiotSavart ω ⟨0, x₂⟩).re = 0 := by
  have hfix : reflectVert ⟨0, x₂⟩ = ⟨0, x₂⟩ := by apply Complex.ext <;> simp
  have h := congr_arg Complex.re (diskBiotSavart_reflectVert hω ⟨0, x₂⟩)
  rw [hfix, reflectVert_re] at h; linarith

/-! ### 4. Pointwise kernel bounds -/

private lemma norm_inv_conj_sub_inv_conj {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(starRingEnd ℂ a)⁻¹ - (starRingEnd ℂ b)⁻¹‖ = ‖b - a‖ / (‖a‖ * ‖b‖) := by
  rw [inv_eq_one_div, inv_eq_one_div,
    div_sub_div _ _ ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb), one_mul, mul_one,
    ← map_sub, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj]

private lemma norm_kernel_diff_of_bounds {s₁ s₂ r₁ r₂ : ℂ} {d a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hs : ‖s₁ - s₂‖ ≤ d / (a * b)) (hr : ‖r₁ - r₂‖ ≤ d / (a * b)) :
    ‖-((Complex.I / (2 * Real.pi : ℂ)) * (s₁ - r₁)) -
      (-((Complex.I / (2 * Real.pi : ℂ)) * (s₂ - r₂)))‖ ≤ d / (Real.pi * a * b) := by
  rw [show -((Complex.I / (2 * Real.pi : ℂ)) * (s₁ - r₁)) -
        (-((Complex.I / (2 * Real.pi : ℂ)) * (s₂ - r₂))) =
      -(Complex.I / (2 * Real.pi : ℂ)) * ((s₁ - s₂) - (r₁ - r₂)) by ring,
    norm_mul, norm_neg_I_div_two_pi]
  have htri := (norm_sub_le (s₁ - s₂) (r₁ - r₂)).trans (add_le_add hs hr)
  calc (2 * Real.pi)⁻¹ * ‖(s₁ - s₂) - (r₁ - r₂)‖
      ≤ (2 * Real.pi)⁻¹ * (d / (a * b) + d / (a * b)) := by gcongr
    _ = d / (Real.pi * a * b) := by field_simp [Real.pi_ne_zero, ha.ne', hb.ne']; ring

/-- Pointwise `1 / (π |x - y|)` bound on the Biot–Savart kernel on `overline{D}`. -/
theorem norm_diskBiotSavartKernel_le {x y : ℂ}
    (hx : x ∈ diskUnitClosed) (hy : y ∈ diskUnitClosed) (hxy : x ≠ y) :
    ‖diskBiotSavartKernel x y‖ ≤ 1 / (Real.pi * ‖x - y‖) := by
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hterm2 : ‖(y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1)‖ ≤
      ‖x - y‖⁻¹ := by
    rw [norm_div, inv_eq_one_div]
    exact div_le_div₀ zero_le_one (mem_diskUnitClosed_iff.mp hy) hxy_pos
      (norm_sub_le_norm_kelvinDenom hx hy)
  have htri : ‖(starRingEnd ℂ (x - y))⁻¹ -
      (y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1)‖ ≤
      2 * ‖x - y‖⁻¹ := by
    have h1 := norm_sub_le (starRingEnd ℂ (x - y))⁻¹
      ((y - Complex.I) / ((y - Complex.I) * starRingEnd ℂ (x - Complex.I) - 1))
    rw [norm_inv, Complex.norm_conj] at h1; linarith
  rw [diskBiotSavartKernel_def, ← neg_mul, norm_mul, norm_neg_I_div_two_pi]
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * ‖x - y‖⁻¹) := by gcongr
    _ = 1 / (Real.pi * ‖x - y‖) := by field_simp [Real.pi_ne_zero, hxy_pos.ne']

/-- Pointwise kernel difference bound in the first argument `x`. -/
theorem norm_diskBiotSavartKernel_sub_le {x₁ x₂ y : ℂ}
    (hx₁ : x₁ ∈ diskUnitClosed) (hx₂ : x₂ ∈ diskUnitClosed) (hy : y ∈ diskUnitClosed)
    (h1 : x₁ ≠ y) (h2 : x₂ ≠ y) :
    ‖diskBiotSavartKernel x₁ y - diskBiotSavartKernel x₂ y‖ ≤
      ‖x₁ - x₂‖ / (Real.pi * ‖x₁ - y‖ * ‖x₂ - y‖) := by
  have h1p : 0 < ‖x₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have h2p : 0 < ‖x₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
  have hden1 := norm_sub_le_norm_kelvinDenom hx₁ hy
  have hden2 := norm_sub_le_norm_kelvinDenom hx₂ hy
  rw [diskBiotSavartKernel_def, diskBiotSavartKernel_def]
  refine norm_kernel_diff_of_bounds h1p h2p ?_ ?_
  · rw [norm_inv_conj_sub_inv_conj (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2),
      show (x₂ - y) - (x₁ - y) = x₂ - x₁ by ring, norm_sub_rev]
  · rw [div_sub_div _ _ (norm_pos_iff.mp (lt_of_lt_of_le h1p hden1))
        (norm_pos_iff.mp (lt_of_lt_of_le h2p hden2)),
      show (y - Complex.I) * ((y - Complex.I) * starRingEnd ℂ (x₂ - Complex.I) - 1) -
          ((y - Complex.I) * starRingEnd ℂ (x₁ - Complex.I) - 1) * (y - Complex.I) =
        (y - Complex.I) ^ 2 * (starRingEnd ℂ (x₂ - Complex.I) - starRingEnd ℂ (x₁ - Complex.I)) by
          ring,
      ← map_sub, show (x₂ - Complex.I) - (x₁ - Complex.I) = x₂ - x₁ by ring,
      norm_div, norm_mul, norm_pow, Complex.norm_conj, norm_sub_rev x₂ x₁, norm_mul]
    exact div_le_div₀ (norm_nonneg _)
      (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_diskUnitClosed_iff.mp hy)))
      (mul_pos h1p h2p) (mul_le_mul hden1 hden2 h2p.le (norm_nonneg _))

/-- Pointwise kernel difference bound in the second argument `z`. -/
theorem norm_diskBiotSavartKernel_sub_snd_le {y z₁ z₂ : ℂ}
    (hy : y ∈ diskUnitClosed) (hz₁ : z₁ ∈ diskUnitClosed) (hz₂ : z₂ ∈ diskUnitClosed)
    (h1 : y ≠ z₁) (h2 : y ≠ z₂) :
    ‖diskBiotSavartKernel y z₁ - diskBiotSavartKernel y z₂‖ ≤
      ‖z₁ - z₂‖ / (Real.pi * ‖y - z₁‖ * ‖y - z₂‖) := by
  have h1p : 0 < ‖y - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have h2p : 0 < ‖y - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
  have hden1 := norm_sub_le_norm_kelvinDenom hy hz₁
  have hden2 := norm_sub_le_norm_kelvinDenom hy hz₂
  rw [diskBiotSavartKernel_def, diskBiotSavartKernel_def]
  refine norm_kernel_diff_of_bounds h1p h2p ?_ ?_
  · rw [norm_inv_conj_sub_inv_conj (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2),
      show (y - z₂) - (y - z₁) = z₁ - z₂ by ring]
  · rw [div_sub_div _ _ (norm_pos_iff.mp (lt_of_lt_of_le h1p hden1))
        (norm_pos_iff.mp (lt_of_lt_of_le h2p hden2)),
      show (z₁ - Complex.I) * ((z₂ - Complex.I) * starRingEnd ℂ (y - Complex.I) - 1) -
          ((z₁ - Complex.I) * starRingEnd ℂ (y - Complex.I) - 1) * (z₂ - Complex.I) =
        z₂ - z₁ by ring,
      norm_div, norm_sub_rev z₂ z₁, norm_mul]
    exact div_le_div₀ (norm_nonneg _) le_rfl (mul_pos h1p h2p)
      (mul_le_mul hden1 hden2 h2p.le (norm_nonneg _))

/-! ### 5. Radial integrals, integrability, and uniform bounds -/

private lemma ae_ne_restrict_diskUnit (x : ℂ) : ∀ᵐ y ∂volume.restrict diskUnit, y ≠ x := by
  rw [ae_iff]; exact measure_mono_null (t := {x}) (fun y hy ↦ by simpa using hy) (by simp)

private lemma lintegral_radial_set_zero {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in {z : ℂ | ‖z‖ ∈ s}, g ‖z‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in s, ENNReal.ofReal r * g r := by
  rw [← lintegral_indicator (show MeasurableSet {z : ℂ | ‖z‖ ∈ s} from
        continuous_norm.measurable hs),
    ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      {z : ℂ | ‖z‖ ∈ s}.indicator (fun z ↦ g ‖z‖) (Complex.polarCoord.symm p) =
      ∫⁻ p in polarCoord.target,
        (s ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun p ↦ ENNReal.ofReal p.1 * g p.1) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases hmem : p.1 ∈ s
    · rw [Set.indicator_of_mem (show Complex.polarCoord.symm p ∈ _ by
            change ‖Complex.polarCoord.symm p‖ ∈ s; rw [hnorm]; exact hmem),
        Set.indicator_of_mem (⟨hmem, hp.2⟩ : p ∈ s ×ˢ _), hnorm, smul_eq_mul]
    · rw [Set.indicator_of_notMem (show Complex.polarCoord.symm p ∉ _ by
            change ‖Complex.polarCoord.symm p‖ ∉ s; rw [hnorm]; exact hmem),
        Set.indicator_of_notMem (fun h : p ∈ s ×ˢ _ ↦ hmem h.1), smul_zero]
  rw [hcongr, lintegral_indicator (hs.prod measurableSet_Ioo),
    Measure.restrict_restrict (hs.prod measurableSet_Ioo),
    Set.inter_eq_left.mpr (show s ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from
      Set.prod_mono hpos Subset.rfl),
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g p.1)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul]
  rw [lintegral_mul_const _
    (show Measurable (fun r : ℝ ↦ ENNReal.ofReal r * g r) from ENNReal.measurable_ofReal.mul hg),
    mul_comm]

private lemma integrableOn_and_integral_sub_left {h : ℂ → ℝ} {A B : Set ℂ} {C : ℝ} (x : ℂ)
    (hm : Measurable h) (hnn : ∀ z, 0 ≤ h z) (hC : 0 ≤ C)
    (hpre : (fun y : ℂ ↦ x - y) ⁻¹' A = B)
    (hlint : ∫⁻ z in A, ENNReal.ofReal (h z) = ENNReal.ofReal C) :
    IntegrableOn (fun y : ℂ ↦ h (x - y)) B volume ∧ ∫ y in B, h (x - y) = C := by
  have h0 : IntegrableOn h A volume := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]; exact ENNReal.ofReal_lt_top⟩
  have hint_eq : ∫ z in A, h z = C := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable, hlint,
      ENNReal.toReal_ofReal hC]
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
  have h1 :=
    (hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft x) (f := h) (s := A)).mpr h0
  have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_subLeft x) h A
  rw [hpre] at h1 h2; exact ⟨h1, h2.trans hint_eq⟩

private lemma inv_norm_sub_ball_spec (x : ℂ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖⁻¹) (Metric.ball x R) volume ∧
      ∫ y in Metric.ball x R, ‖x - y‖⁻¹ = 2 * Real.pi * R := by
  refine integrableOn_and_integral_sub_left (h := fun z : ℂ ↦ ‖z‖⁻¹) (A := Metric.ball (0 : ℂ) R) x
    (measurable_inv.comp continuous_norm.measurable) (fun z ↦ inv_nonneg.mpr (norm_nonneg z))
    (by positivity) (by ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]) ?_
  have hae : Metric.ball (0 : ℂ) R =ᵐ[volume] {z : ℂ | ‖z‖ ∈ Set.Ioo (0 : ℝ) R} := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (t := {0}) (fun z ⟨h1, h2⟩ ↦ by
        by_contra hz; exact h2 ⟨norm_pos_iff.mpr hz, by simpa [Metric.mem_ball] using h1⟩)
      (by simp), measure_mono_null (t := ∅)
      (fun _ ⟨h1, h2⟩ ↦ h2 (by simpa [Metric.mem_ball] using h1.2)) (by simp)⟩
  rw [setLIntegral_congr hae,
    lintegral_radial_set_zero (g := fun r : ℝ ↦ ENNReal.ofReal r⁻¹)
      measurableSet_Ioo Set.Ioo_subset_Ioi_self (ENNReal.measurable_ofReal.comp measurable_inv),
    setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞)) fun r hr ↦ by
      rw [← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one],
    setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]

private lemma inv_norm_sq_annulus_spec (x : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun y : ℂ ↦ (‖x - y‖ ^ 2)⁻¹) (Metric.ball x R \ Metric.ball x r) volume ∧
      ∫ y in Metric.ball x R \ Metric.ball x r, (‖x - y‖ ^ 2)⁻¹ =
        2 * Real.pi * Real.log (R / r) := by
  refine integrableOn_and_integral_sub_left (h := fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹)
    (A := Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) r) x
    ((continuous_norm.pow 2).measurable.inv) (fun z ↦ inv_nonneg.mpr (sq_nonneg _))
    (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hr).mpr hrR)))
    (by ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]) ?_
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume r R :=
    ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun t ht ↦ by
      rw [Set.uIcc_of_le hrR] at ht; exact (lt_of_lt_of_le hr ht.1).ne')
  rw [show Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) r = {z : ℂ | ‖z‖ ∈ Set.Ico r R} by
      ext z; simp [Metric.mem_ball, dist_eq_norm, and_comm],
    lintegral_radial_set_zero (g := fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ 2)⁻¹)
      measurableSet_Ico (fun _ ht ↦ lt_of_lt_of_le hr ht.1)
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)),
    setLIntegral_congr_fun measurableSet_Ico (g := fun ρ : ℝ ↦ ENNReal.ofReal ρ⁻¹) fun ρ hρ ↦ by
      have hρp : 0 < ρ := lt_of_lt_of_le hr hρ.1
      rw [← ENNReal.ofReal_mul hρp.le]; congr 1; field_simp [hρp.ne'],
    setLIntegral_congr Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint_inv.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        inv_nonneg.mpr (lt_of_lt_of_le hr ht.1.le).le),
    ← intervalIntegral.integral_of_le hrR, integral_inv_of_pos hr (lt_of_lt_of_le hr hrR),
    ← ENNReal.ofReal_mul (by positivity)]

private lemma diskUnit_subset_ball_two {x : ℂ} (hx : x ∈ diskUnitClosed) :
    diskUnit ⊆ Metric.ball x 2 := fun y hy ↦ by
  rw [Metric.mem_ball, dist_eq_norm]
  have htri : ‖y - x‖ ≤ ‖y - Complex.I‖ + ‖x - Complex.I‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (y - Complex.I) (x - Complex.I)
  linarith [mem_diskUnit_iff.mp hy, mem_diskUnitClosed_iff.mp hx]

/-- The singular weight `y ↦ ‖x - y‖⁻¹` is integrable on `diskUnit` for every `x : ℂ`. -/
theorem integrableOn_inv_norm_sub_diskUnit (x : ℂ) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖⁻¹) diskUnit volume := by
  refine (inv_norm_sub_ball_spec x (by positivity : (0 : ℝ) < ‖x - Complex.I‖ + 1)).1.mono_set
    fun y hy ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm]
  have htri : ‖y - x‖ ≤ ‖y - Complex.I‖ + ‖x - Complex.I‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (y - Complex.I) (x - Complex.I)
  linarith [mem_diskUnit_iff.mp hy]

/-- Explicit `4π` upper bound on `∫_D ‖x - y‖⁻¹ dy` for every `x ∈ overline{D}`. -/
theorem integral_inv_norm_sub_diskUnit_le {x : ℂ} (hx : x ∈ diskUnitClosed) :
    ∫ y in diskUnit, ‖x - y‖⁻¹ ≤ 4 * Real.pi := by
  have hball := inv_norm_sub_ball_spec x two_pos
  linarith [setIntegral_mono_set hball.1 (ae_of_all _ fun y ↦ inv_nonneg.mpr (norm_nonneg _))
    (diskUnit_subset_ball_two hx).eventuallySubset, hball.2]

private lemma measurable_diskBiotSavartKernel_snd (x : ℂ) :
    Measurable (fun y : ℂ ↦ diskBiotSavartKernel x y) := by
  simp only [diskBiotSavartKernel_def]
  exact (measurable_const.mul
    (((Complex.continuous_conj.measurable.comp (measurable_const.sub measurable_id)).inv).sub
      ((measurable_id.sub measurable_const).div
        (((measurable_id.sub measurable_const).mul measurable_const).sub measurable_const)))).neg

private lemma measurable_diskBiotSavartKernel_fst (z : ℂ) :
    Measurable (fun y : ℂ ↦ diskBiotSavartKernel y z) := by
  simp only [diskBiotSavartKernel_def]
  exact (measurable_const.mul
    (((Complex.continuous_conj.measurable.comp (measurable_id.sub measurable_const)).inv).sub
      (measurable_const.div
        ((measurable_const.mul
          (Complex.continuous_conj.measurable.comp (measurable_id.sub measurable_const))).sub
          measurable_const)))).neg

/-- Integrability of `y ↦ diskBiotSavartKernel x y` on `diskUnit` for `x ∈ overline{D}`. -/
theorem integrableOn_diskBiotSavartKernel (x : ℂ) (hx : x ∈ diskUnitClosed) :
    IntegrableOn (fun y ↦ diskBiotSavartKernel x y) diskUnit volume := by
  refine ((integrableOn_inv_norm_sub_diskUnit x).const_mul Real.pi⁻¹).mono'
    (measurable_diskBiotSavartKernel_snd x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_diskUnit, ae_ne_restrict_diskUnit x] with y hy hne
  simpa only [one_div, mul_inv] using
    norm_diskBiotSavartKernel_le hx (diskUnit_subset_diskUnitClosed hy) hne.symm

/-- Integrability of `y ↦ diskBiotSavartKernel y z` on `diskUnit` for `z ∈ overline{D}`. -/
theorem integrableOn_diskBiotSavartKernel_snd (z : ℂ) (hz : z ∈ diskUnitClosed) :
    IntegrableOn (fun y ↦ diskBiotSavartKernel y z) diskUnit volume := by
  refine ((integrableOn_inv_norm_sub_diskUnit z).const_mul Real.pi⁻¹).mono'
    (measurable_diskBiotSavartKernel_fst z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_diskUnit, ae_ne_restrict_diskUnit z] with y hy hne
  simpa only [one_div, mul_inv, norm_sub_rev] using
    norm_diskBiotSavartKernel_le (diskUnit_subset_diskUnitClosed hy) hz hne

private lemma integrableOn_vorticity_mul_kernel {ω : ℂ → ℝ} {M : ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x : ℂ} (hx : x ∈ diskUnitClosed) :
    IntegrableOn (fun y ↦ (ω y : ℂ) * diskBiotSavartKernel x y) diskUnit volume := by
  refine ((integrableOn_diskBiotSavartKernel x hx).norm.const_mul M).mono'
    ((Complex.continuous_ofReal.measurable.comp hωm).mul
      (measurable_diskBiotSavartKernel_snd x)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_diskUnit] with y hy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hωb y hy) (norm_nonneg _)

/-- Folded half-disk representation of `diskBiotSavart ω` for bounded measurable odd vorticity. -/
theorem diskBiotSavart_eq_folded {ω : ℂ → ℝ} {M : ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    (hωodd : ∀ y ∈ diskUnit, ω (reflectVert y) = -ω y)
    {x : ℂ} (hx : x ∈ diskUnitClosed) :
    diskBiotSavart ω x =
      ∫ y in diskUnitRight, (ω y : ℂ) * diskBiotSavartFoldedKernel x y := by
  have hint := integrableOn_vorticity_mul_kernel hωm hωb hx
  have haxis : volume ({y : ℂ | y.re = 0}) = 0 := by
    change volume (LinearMap.ker Complex.reCLM.toLinearMap : Set ℂ) = 0
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : (1 : ℂ) ∈ LinearMap.ker Complex.reCLM.toLinearMap := htop.symm ▸ trivial
    simp at hmem
  have hae : (diskUnitRight ∪ diskUnitLeft : Set ℂ) =ᵐ[volume] diskUnit := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (t := ∅) (fun _ ⟨h1, h2⟩ ↦ h2 (h1.elim And.left And.left))
      (by simp), measure_mono_null (t := {y : ℂ | y.re = 0}) (fun y ⟨h1, h2⟩ ↦ ?_) haxis⟩
    by_contra hne
    exact h2 ((lt_or_gt_of_ne hne).elim (fun hlt ↦ Or.inr ⟨h1, hlt⟩) (fun hgt ↦ Or.inl ⟨h1, hgt⟩))
  have hRsub : diskUnitRight ⊆ diskUnit := fun _ h ↦ h.1
  have hLsub : diskUnitLeft ⊆ diskUnit := fun _ h ↦ h.1
  have hpreL : reflectVert ⁻¹' diskUnitLeft = diskUnitRight := by
    ext y; simp [mem_diskUnitLeft_iff, mem_diskUnitRight_iff]
  have hchg := measurePreserving_reflectVert.setIntegral_preimage_emb
    reflectVertMeasurableEquiv.measurableEmbedding
    (fun y ↦ (ω y : ℂ) * diskBiotSavartKernel x y) diskUnitLeft
  have hmp := (measurePreserving_reflectVert.integrableOn_comp_preimage
    reflectVertMeasurableEquiv.measurableEmbedding).mpr (hint.mono_set hLsub)
  rw [hpreL] at hchg hmp
  have hleft : ∫ y in diskUnitLeft, (ω y : ℂ) * diskBiotSavartKernel x y =
      -∫ y in diskUnitRight, (ω y : ℂ) * diskBiotSavartKernel x (reflectVert y) := by
    rw [← hchg, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_diskUnitRight fun y hy ↦ by
      rw [hωodd y hy.1]; push_cast; ring
  have hint_refl : IntegrableOn (fun y ↦ (ω y : ℂ) * diskBiotSavartKernel x (reflectVert y))
      diskUnitRight volume :=
    hmp.neg.congr_fun (fun y hy ↦ by
      simp only [Pi.neg_apply, Function.comp_apply, hωodd y hy.1]; push_cast; ring)
      measurableSet_diskUnitRight
  rw [diskBiotSavart_def, ← setIntegral_congr_set hae,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.2])
      measurableSet_diskUnitLeft (hint.mono_set hRsub) (hint.mono_set hLsub),
    hleft, ← sub_eq_add_neg, ← integral_sub (hint.mono_set hRsub) hint_refl]
  exact setIntegral_congr_fun measurableSet_diskUnitRight fun _ _ ↦ by
    rw [diskBiotSavartFoldedKernel_def, mul_sub]

/-- Exact boundary tangency of `diskBiotSavart ω` on `∂D` for any bounded measurable `ω`. -/
theorem inner_diskBiotSavart_boundary {ω : ℂ → ℝ} {M : ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x : ℂ} (hx : ‖x - Complex.I‖ = 1) :
    inner ℝ (diskBiotSavart ω x) (x - Complex.I) = 0 := by
  have hint := integrableOn_vorticity_mul_kernel hωm hωb (mem_diskUnitClosed_iff.mpr hx.le)
  rw [diskBiotSavart_def, real_inner_comm]
  change (innerSL ℝ (x - Complex.I)) (∫ y in diskUnit, (ω y : ℂ) * diskBiotSavartKernel x y) = 0
  rw [← (innerSL ℝ (x - Complex.I)).integral_comp_comm hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  change inner ℝ (x - Complex.I) ((ω y : ℝ) • diskBiotSavartKernel x y) = 0
  rw [real_inner_smul_right, real_inner_comm, inner_diskBiotSavartKernel_boundary hx hy, mul_zero]

/-- Uniform `L^∞` velocity bound: `‖diskBiotSavart ω x‖ ≤ 4 M` on `overline{D}`. -/
theorem norm_diskBiotSavart_le {ω : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x : ℂ} (hx : x ∈ diskUnitClosed) :
    ‖diskBiotSavart ω x‖ ≤ 4 * M := by
  have hdom := ((integrableOn_inv_norm_sub_diskUnit x).const_mul Real.pi⁻¹).const_mul M
  calc ‖diskBiotSavart ω x‖
      ≤ ∫ y in diskUnit, ‖(ω y : ℂ) * diskBiotSavartKernel x y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in diskUnit, M * (Real.pi⁻¹ * ‖x - y‖⁻¹) := by
        refine integral_mono_ae (integrableOn_vorticity_mul_kernel hωm hωb hx).norm hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_diskUnit, ae_ne_restrict_diskUnit x]
          with y hy hne
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hk := norm_diskBiotSavartKernel_le hx (diskUnit_subset_diskUnitClosed hy) hne.symm
        simp only [one_div, mul_inv] at hk
        exact mul_le_mul (hωb y hy) hk (norm_nonneg _) hM
    _ = M * (Real.pi⁻¹ * ∫ y in diskUnit, ‖x - y‖⁻¹) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ M * (Real.pi⁻¹ * (4 * Real.pi)) := by gcongr; exact integral_inv_norm_sub_diskUnit_le hx
    _ = 4 * M := by field_simp [Real.pi_ne_zero]

/-! ### 6. Uniform log-Lipschitz continuity and `L¹` kernel log-Lipschitz bound -/

private lemma setIntegral_near_bound {x₁ x₂ : ℂ} {S : Set ℂ} {R₁ R₂ : ℝ} {f : ℂ → ℝ}
    (hS : MeasurableSet S) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (h1 : S ⊆ Metric.ball x₁ R₁) (h2 : S ⊆ Metric.ball x₂ R₂) (hSD : S ⊆ diskUnit)
    (hf_int : IntegrableOn f S volume)
    (hf_near : ∀ y ∈ diskUnit, y ≠ x₁ → y ≠ x₂ →
      f y ≤ Real.pi⁻¹ * ‖x₁ - y‖⁻¹ + Real.pi⁻¹ * ‖x₂ - y‖⁻¹) :
    ∫ y in S, f y ≤ 2 * (R₁ + R₂) := by
  have hb1 := inv_norm_sub_ball_spec x₁ hR₁
  have hb2 := inv_norm_sub_ball_spec x₂ hR₂
  have hi1 := (hb1.1.mono_set h1).const_mul Real.pi⁻¹
  have hi2 := (hb2.1.mono_set h2).const_mul Real.pi⁻¹
  have hm1 := (setIntegral_mono_set hb1.1
    (ae_of_all _ fun y ↦ inv_nonneg.mpr (norm_nonneg _)) h1.eventuallySubset).trans_eq hb1.2
  have hm2 := (setIntegral_mono_set hb2.1
    (ae_of_all _ fun y ↦ inv_nonneg.mpr (norm_nonneg _)) h2.eventuallySubset).trans_eq hb2.2
  calc ∫ y in S, f y
      ≤ ∫ y in S, (Real.pi⁻¹ * ‖x₁ - y‖⁻¹ + Real.pi⁻¹ * ‖x₂ - y‖⁻¹) := by
        refine integral_mono_ae hf_int (hi1.add hi2) ?_
        filter_upwards [ae_restrict_mem hS,
          ae_restrict_of_ae_restrict_of_subset hSD (ae_ne_restrict_diskUnit x₁),
          ae_restrict_of_ae_restrict_of_subset hSD (ae_ne_restrict_diskUnit x₂)] with y hy hne1 hne2
        exact hf_near y (hSD hy) hne1 hne2
    _ = Real.pi⁻¹ * (∫ y in S, ‖x₁ - y‖⁻¹) + Real.pi⁻¹ * (∫ y in S, ‖x₂ - y‖⁻¹) := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    _ ≤ Real.pi⁻¹ * (2 * Real.pi * R₁) + Real.pi⁻¹ * (2 * Real.pi * R₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 (by positivity))
          (mul_le_mul_of_nonneg_left hm2 (by positivity))
    _ = 2 * (R₁ + R₂) := by field_simp [Real.pi_ne_zero]

private lemma integral_logLipschitz_majorant {x₁ x₂ : ℂ} {f : ℂ → ℝ}
    (hx₁ : x₁ ∈ diskUnitClosed) (hx₂ : x₂ ∈ diskUnitClosed) (hx : x₁ ≠ x₂)
    (hf_int : IntegrableOn f diskUnit volume)
    (hf_near : ∀ y ∈ diskUnit, y ≠ x₁ → y ≠ x₂ →
      f y ≤ Real.pi⁻¹ * ‖x₁ - y‖⁻¹ + Real.pi⁻¹ * ‖x₂ - y‖⁻¹)
    (hf_far : ∀ y ∈ diskUnit, y ≠ x₁ → y ≠ x₂ →
      f y ≤ ‖x₁ - x₂‖ / (Real.pi * ‖x₁ - y‖ * ‖x₂ - y‖)) :
    ∫ y in diskUnit, f y ≤
      32 * (‖x₁ - x₂‖ * (2 - Real.log (min ‖x₁ - x₂‖ 1))) := by
  set d := ‖x₁ - x₂‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  by_cases hd1 : 1 ≤ d
  · rw [min_eq_right hd1, Real.log_one, sub_zero]
    linarith [setIntegral_near_bound measurableSet_diskUnit two_pos two_pos
      (diskUnit_subset_ball_two hx₁) (diskUnit_subset_ball_two hx₂) Subset.rfl hf_int hf_near]
  · push Not at hd1
    rw [min_eq_left hd1.le]
    set S₁ := diskUnit ∩ Metric.ball x₁ (2 * d)
    set S₂ := diskUnit \ Metric.ball x₁ (2 * d)
    have hS₁m : MeasurableSet S₁ := measurableSet_diskUnit.inter Metric.isOpen_ball.measurableSet
    have hS₂m : MeasurableSet S₂ := measurableSet_diskUnit.diff Metric.isOpen_ball.measurableSet
    have hsplit : ∫ y in diskUnit, f y = (∫ y in S₁, f y) + (∫ y in S₂, f y) := by
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      rw [← Set.inter_union_sdiff diskUnit (Metric.ball x₁ (2 * d)), setIntegral_union hdisj hS₂m
        (hf_int.mono_set Set.inter_subset_left) (hf_int.mono_set Set.sdiff_subset)]
    have hS₁_sub2 : S₁ ⊆ Metric.ball x₂ (3 * d) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hy1 : ‖y - x₁‖ < 2 * d := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
      have htri : ‖y - x₂‖ ≤ ‖y - x₁‖ + ‖x₁ - x₂‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y - x₁) (x₁ - x₂)
      linarith
    have hS₁_bound : ∫ y in S₁, f y ≤ 10 * d := by
      linarith [setIntegral_near_bound hS₁m (by linarith : 0 < 2 * d) (by linarith : 0 < 3 * d)
        Set.inter_subset_right hS₁_sub2 Set.inter_subset_left
        (hf_int.mono_set Set.inter_subset_left) hf_near]
    have hS₂_sub : S₂ ⊆ Metric.ball x₁ 2 \ Metric.ball x₁ (2 * d) :=
      fun _ hy ↦ ⟨diskUnit_subset_ball_two hx₁ hy.1, hy.2⟩
    have hS₂_bound : ∫ y in S₂, f y ≤ -4 * d * Real.log d := by
      have hann := inv_norm_sq_annulus_spec x₁ (by linarith : 0 < 2 * d) (by linarith : 2 * d ≤ 2)
      have hann_int : IntegrableOn (fun y : ℂ ↦ (2 * d * Real.pi⁻¹) * (‖x₁ - y‖ ^ 2)⁻¹)
          (Metric.ball x₁ 2 \ Metric.ball x₁ (2 * d)) volume :=
        hann.1.const_mul (2 * d * Real.pi⁻¹)
      calc ∫ y in S₂, f y
          ≤ ∫ y in S₂, (2 * d * Real.pi⁻¹) * (‖x₁ - y‖ ^ 2)⁻¹ := by
            refine integral_mono_ae (hf_int.mono_set Set.sdiff_subset)
              (hann_int.mono_set hS₂_sub) ?_
            filter_upwards [ae_restrict_mem hS₂m] with y hy
            have hy1_ge : 2 * d ≤ ‖x₁ - y‖ := by
              rw [norm_sub_rev]
              exact le_of_not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2)
            have hy1_pos : 0 < ‖x₁ - y‖ := lt_of_lt_of_le (by linarith) hy1_ge
            have hy2_ge : ‖x₁ - y‖ / 2 ≤ ‖x₂ - y‖ := by
              linarith [show ‖x₁ - y‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ by
                simpa only [sub_add_sub_cancel] using norm_add_le (x₁ - x₂) (x₂ - y)]
            have hy2_pos : 0 < ‖x₂ - y‖ := lt_of_lt_of_le (by linarith) hy2_ge
            calc f y ≤ d / (Real.pi * ‖x₁ - y‖ * ‖x₂ - y‖) :=
                  hf_far y hy.1 (fun h ↦ by simp [h] at hy1_pos) (fun h ↦ by simp [h] at hy2_pos)
              _ ≤ d / (Real.pi * ‖x₁ - y‖ * (‖x₁ - y‖ / 2)) := by gcongr
              _ = (2 * d * Real.pi⁻¹) * (‖x₁ - y‖ ^ 2)⁻¹ := by
                  field_simp [Real.pi_ne_zero, hy1_pos.ne']
        _ ≤ ∫ y in Metric.ball x₁ 2 \ Metric.ball x₁ (2 * d),
              (2 * d * Real.pi⁻¹) * (‖x₁ - y‖ ^ 2)⁻¹ :=
            setIntegral_mono_set hann_int
              (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _)))
              hS₂_sub.eventuallySubset
        _ = (2 * d * Real.pi⁻¹) * (2 * Real.pi * Real.log (2 / (2 * d))) := by
            rw [integral_const_mul, hann.2]
        _ = -4 * d * Real.log d := by
            rw [show (2 : ℝ) / (2 * d) = d⁻¹ by field_simp [hd.ne'], Real.log_inv]
            field_simp [Real.pi_ne_zero]; ring
    have hlog_prod : 0 < d * (-Real.log d) := mul_pos hd (neg_pos.mpr (Real.log_neg hd hd1))
    rw [hsplit]; nlinarith

/-- Uniform log-Lipschitz continuity of `diskBiotSavart ω` on `overline{D}` for any bounded
measurable vorticity `ω`. -/
theorem norm_diskBiotSavart_sub_le {ω : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x₁ x₂ : ℂ} (hx₁ : x₁ ∈ diskUnitClosed) (hx₂ : x₂ ∈ diskUnitClosed) (hx : x₁ ≠ x₂) :
    ‖diskBiotSavart ω x₁ - diskBiotSavart ω x₂‖ ≤
      32 * M * (‖x₁ - x₂‖ * (2 - Real.log (min ‖x₁ - x₂‖ 1))) := by
  have hint1 := integrableOn_vorticity_mul_kernel hωm hωb hx₁
  have hint2 := integrableOn_vorticity_mul_kernel hωm hωb hx₂
  have hk_int : IntegrableOn (fun y ↦ ‖diskBiotSavartKernel x₁ y - diskBiotSavartKernel x₂ y‖)
      diskUnit volume :=
    ((integrableOn_diskBiotSavartKernel x₁ hx₁).sub (integrableOn_diskBiotSavartKernel x₂ hx₂)).norm
  have hkern := integral_logLipschitz_majorant hx₁ hx₂ hx hk_int
    (fun y hy h1 h2 ↦ (norm_sub_le _ _).trans <| by
      simpa only [one_div, mul_inv] using add_le_add
        (norm_diskBiotSavartKernel_le hx₁ (diskUnit_subset_diskUnitClosed hy) h1.symm)
        (norm_diskBiotSavartKernel_le hx₂ (diskUnit_subset_diskUnitClosed hy) h2.symm))
    (fun y hy h1 h2 ↦ norm_diskBiotSavartKernel_sub_le hx₁ hx₂
      (diskUnit_subset_diskUnitClosed hy) h1.symm h2.symm)
  calc ‖diskBiotSavart ω x₁ - diskBiotSavart ω x₂‖
      ≤ ∫ y in diskUnit, ‖(ω y : ℂ) * diskBiotSavartKernel x₁ y -
          (ω y : ℂ) * diskBiotSavartKernel x₂ y‖ := by
        rw [diskBiotSavart_def, diskBiotSavart_def, ← integral_sub hint1 hint2]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ y in diskUnit, M * ‖diskBiotSavartKernel x₁ y - diskBiotSavartKernel x₂ y‖ := by
        refine integral_mono_ae (hint1.sub hint2).norm (hk_int.const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_diskUnit] with y hy
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hωb y hy) (norm_nonneg _)
    _ = M * ∫ y in diskUnit, ‖diskBiotSavartKernel x₁ y - diskBiotSavartKernel x₂ y‖ :=
        integral_const_mul _ _
    _ ≤ 32 * M * (‖x₁ - x₂‖ * (2 - Real.log (min ‖x₁ - x₂‖ 1))) :=
        (mul_le_mul_of_nonneg_left hkern hM).trans_eq (by ring)

/-- Continuity of `diskBiotSavart ω` on `overline{D}` for any bounded measurable vorticity `ω`. -/
theorem continuousOn_diskBiotSavart {ω : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M) :
    ContinuousOn (diskBiotSavart ω) diskUnitClosed := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hcont : Continuous (fun r : ℝ ↦ 32 * M * (2 * r - r * Real.log r)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub Real.continuous_mul_log)
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀pos one_pos, fun x hx hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  by_cases hxx₀ : x = x₀
  · simpa [hxx₀] using hε
  · have hbound := norm_diskBiotSavart_sub_le hM hωm hωb hx hx₀ hxx₀
    rw [min_eq_left (lt_of_lt_of_le hdist (min_le_right _ _)).le] at hbound
    have hsmall : |32 * M * (2 * ‖x - x₀‖ - ‖x - x₀‖ * Real.log ‖x - x₀‖)| < ε := by
      simpa [Real.dist_eq] using hδ₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact lt_of_lt_of_le hdist (min_le_left _ _))
    exact lt_of_le_of_lt (hbound.trans_eq (by ring)) (lt_of_le_of_lt (le_abs_self _) hsmall)

/-- `L¹` log-Lipschitz estimate for `diskBiotSavartKernel` in its second argument `z`. -/
theorem integral_norm_diskBiotSavartKernel_sub_snd_le {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ diskUnitClosed) (hz₂ : z₂ ∈ diskUnitClosed) (hz : z₁ ≠ z₂) :
    ∫ y in diskUnit, ‖diskBiotSavartKernel y z₁ - diskBiotSavartKernel y z₂‖ ≤
      32 * (‖z₁ - z₂‖ * (2 - Real.log (min ‖z₁ - z₂‖ 1))) :=
  integral_logLipschitz_majorant hz₁ hz₂ hz
    (((integrableOn_diskBiotSavartKernel_snd z₁ hz₁).sub
      (integrableOn_diskBiotSavartKernel_snd z₂ hz₂)).norm)
    (fun y hy h1 h2 ↦ (norm_sub_le _ _).trans <| by
      simpa only [one_div, mul_inv, norm_sub_rev] using add_le_add
        (norm_diskBiotSavartKernel_le (diskUnit_subset_diskUnitClosed hy) hz₁ h1)
        (norm_diskBiotSavartKernel_le (diskUnit_subset_diskUnitClosed hy) hz₂ h2))
    (fun y hy h1 h2 ↦ by
      simpa only [norm_sub_rev z₁ y, norm_sub_rev z₂ y] using
        norm_diskBiotSavartKernel_sub_snd_le (diskUnit_subset_diskUnitClosed hy) hz₁ hz₂ h1 h2)

/-! ### 7. Non-vacuity and sharpness witnesses -/

/-- The Biot–Savart kernel is nontrivial on `overline{D} × D`. -/
theorem diskBiotSavartKernel_witness_ne_zero :
    diskBiotSavartKernel (0 : ℂ) ⟨1 / 2, 1 / 2⟩ ≠ 0 := by
  have hy : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ diskUnit := by
    rw [mem_diskUnit_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; norm_num
  rw [diskBiotSavartKernel_boundary_eq (by simp) hy,
    show (‖(⟨1 / 2, 1 / 2⟩ : ℂ) - Complex.I‖ ^ 2 : ℝ) = 1 / 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num,
    show (‖(0 : ℂ) - ⟨1 / 2, 1 / 2⟩‖ ^ 2 : ℝ) = 1 / 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num,
    show -((1 - (1 / 2 : ℝ)) / (2 * Real.pi * (1 / 2))) = -(2 * Real.pi)⁻¹ by
      field_simp [Real.pi_ne_zero]; ring,
    show ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.I * ((0 : ℂ) - Complex.I)) =
      -((2 * Real.pi : ℂ)⁻¹) by push_cast; simp]
  exact neg_ne_zero.mpr (inv_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- Nonzero witness for `diskBiotSavart`: the bounded odd vorticity `ω(y) = y.re` produces a
strictly positive vertical velocity at the center `Complex.I` of `diskUnit`. -/
theorem diskBiotSavart_witness_ne_zero :
    diskBiotSavart (fun y : ℂ ↦ y.re) Complex.I ≠ 0 := by
  have hint := integrableOn_vorticity_mul_kernel Complex.continuous_re.measurable
    (fun y hy ↦ by
      rw [show |y.re| = |(y - Complex.I).re| by simp]
      exact (Complex.abs_re_le_norm (y - Complex.I)).trans (mem_diskUnit_iff.mp hy).le)
    (mem_diskUnitClosed_iff.mpr (by simp : ‖Complex.I - Complex.I‖ ≤ 1))
  have him_eq : (diskBiotSavart (fun y : ℂ ↦ y.re) Complex.I).im =
      ∫ y in diskUnit, y.re * (diskBiotSavartKernel Complex.I y).im := by
    rw [diskBiotSavart_def]
    change Complex.imCLM (∫ y in diskUnit, (y.re : ℂ) * diskBiotSavartKernel Complex.I y) = _
    rw [← Complex.imCLM.integral_comp_comm hint]
    exact setIntegral_congr_fun measurableSet_diskUnit fun _ _ ↦ by simp
  have hker_im : ∀ y ∈ diskUnit, y ≠ Complex.I →
      y.re * (diskBiotSavartKernel Complex.I y).im =
        (2 * Real.pi)⁻¹ * y.re ^ 2 * ((‖y - Complex.I‖ ^ 2)⁻¹ - 1) := by
    intro y _ hy
    rw [diskBiotSavartKernel_def, sub_self, map_zero, mul_zero, zero_sub, div_neg, div_one,
      sub_neg_eq_add, inv_conj_eq_div_norm_sq, show Complex.I - y = -(y - Complex.I) by ring,
      norm_neg, neg_div,
      show -((Complex.I / (2 * Real.pi : ℂ)) *
          (-((y - Complex.I) / ((‖y - Complex.I‖ ^ 2 : ℝ) : ℂ)) + (y - Complex.I))) =
        ((((2 * Real.pi)⁻¹ * ((‖y - Complex.I‖ ^ 2)⁻¹ - 1) : ℝ) : ℂ)) *
          (Complex.I * (y - Complex.I)) by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.I_mul_im]
    simp only [Complex.sub_re, Complex.I_re, sub_zero]; ring
  have hnonneg : 0 ≤ᵐ[volume.restrict diskUnit]
      fun y : ℂ ↦ y.re * (diskBiotSavartKernel Complex.I y).im := by
    filter_upwards [ae_restrict_mem measurableSet_diskUnit, ae_ne_restrict_diskUnit Complex.I]
      with y hy hne
    rw [hker_im y hy hne]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (sub_nonneg.mpr ((one_le_inv₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)).mpr
        (pow_lt_one₀ (norm_nonneg _) (mem_diskUnit_iff.mp hy) two_ne_zero).le))
  have hint_im : IntegrableOn (fun y : ℂ ↦ y.re * (diskBiotSavartKernel Complex.I y).im)
      diskUnit volume := by convert hint.im using 1; ext y; simp
  have hsupp : diskUnitRight ⊆
      Function.support (fun y : ℂ ↦ y.re * (diskBiotSavartKernel Complex.I y).im) ∩ diskUnit :=
    fun y hy ↦ ⟨by
      have hne : y ≠ Complex.I := fun h ↦ by simpa [h] using hy.2
      rw [Function.mem_support, hker_im y hy.1 hne]
      exact (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hy.2))
        (sub_pos.mpr ((one_lt_inv₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)).mpr
          (pow_lt_one₀ (norm_nonneg _) (mem_diskUnit_iff.mp hy.1) two_ne_zero)))).ne', hy.1⟩
  have hneR : diskUnitRight.Nonempty := ⟨⟨1 / 2, 1⟩, mem_diskUnit_iff.mpr <| by
    rw [show (⟨1 / 2, 1⟩ : ℂ) - Complex.I = ((1 / 2 : ℝ) : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num, by norm_num⟩
  have him_pos : 0 < (diskBiotSavart (fun y : ℂ ↦ y.re) Complex.I).im := by
    rw [him_eq, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_im]
    exact lt_of_lt_of_le
      ((Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)).measure_pos
        volume hneR) (measure_mono hsupp)
  intro hzero; rw [hzero, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos

@[simp, grind =] theorem diskBiotSavart_zero (x : ℂ) : diskBiotSavart 0 x = 0 := by
  simp [diskBiotSavart]

theorem I_mem_diskUnit : Complex.I ∈ diskUnit := by simp

theorem zero_notMem_diskUnit : (0 : ℂ) ∉ diskUnit := by simp

theorem zero_mem_diskUnitClosed : (0 : ℂ) ∈ diskUnitClosed := by simp

end PlanarEuler

end

end
