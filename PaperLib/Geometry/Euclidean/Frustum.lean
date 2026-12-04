/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PaperLib.Geometry.Euclidean.DirectionalCone

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 3D Right Circular Frustums, Lebesgue Volume, and Cross-Section Disjointness

Right circular frustums in `EuclideanSpace ℝ (Fin 3)` aligned with the first coordinate axis,
linear radius interpolation `EuclideanGeometry.frustumRadiusAt`, transverse planar projection
`EuclideanGeometry.frustumSlice`, closed and open frustums `EuclideanGeometry.xFrustum` and
`EuclideanGeometry.xOpenFrustum`, topological and measurability properties, exact 3D Lebesgue
volume via Fubini slicing and the fundamental theorem of calculus, exact 3D-to-2D disjointness
reductions to endpoint disk separation, bridges to `EuclideanGeometry.directionalCone` intersected
with slabs, and concrete non-vacuity and sharpness witnesses. All declarations live in
`namespace EuclideanGeometry` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `EuclideanGeometry.frustumRadiusAt`: affine radius profile along `[x₀, x₁]` interpolating from
  `r₀` at `x₀` to `r₁` at `x₁`.
- `EuclideanGeometry.frustumSlice`: continuous transverse projection `(p 1, p 2)` orthogonal to the
  first coordinate axis.
- `EuclideanGeometry.xFrustum`, `EuclideanGeometry.xOpenFrustum`: closed and open right circular
  frustums along `[x₀, x₁]` (resp. `(x₀, x₁)`) with transverse center `c` and endpoint radii
  `r₀, r₁`.
- `EuclideanGeometry.frustumVolume`: frustum volume functional
  `(1 / 3) * π * h * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2)`.

## Main results

- `EuclideanGeometry.frustumRadiusAt_nonneg`, `EuclideanGeometry.frustumRadiusAt_pos_of_mem_Ioo`,
  `EuclideanGeometry.frustumRadiusAt_add_le_max`, `EuclideanGeometry.frustumRadiusAt_add_lt_of_lt`,
  `EuclideanGeometry.lt_frustumRadiusAt_add_of_lt`: nonnegativity, strict positivity, and endpoint
  convex-combination bounds for `frustumRadiusAt`.
- `EuclideanGeometry.isOpen_xOpenFrustum`, `EuclideanGeometry.isClosed_xFrustum`,
  `EuclideanGeometry.measurableSet_xOpenFrustum`, `EuclideanGeometry.measurableSet_xFrustum`,
  `EuclideanGeometry.xFrustum_subset_box`: openness, closedness, Borel measurability, and
  coordinate bounding box.
- `EuclideanGeometry.volume_xOpenFrustum_eq`, `EuclideanGeometry.volume_xFrustum_eq`,
  `EuclideanGeometry.volume_real_xOpenFrustum_eq`, `EuclideanGeometry.volume_real_xFrustum_eq`:
  exact 3D Lebesgue measure and real volume of open and closed frustums.
- `EuclideanGeometry.disjoint_xOpenFrustum_iff`, `EuclideanGeometry.disjoint_xFrustum_iff`,
  `EuclideanGeometry.disjoint_xFrustum_self_iff`: exact 3D-to-2D disjointness criteria in terms
  of endpoint disks, including the degenerate zero-length slab case `x₀ = x₁`.
- `EuclideanGeometry.directionalCone_inter_slab_eq_xFrustum_pos`,
  `EuclideanGeometry.directionalCone_inter_slab_eq_xFrustum_neg`: identification of slab-truncated
  directional cones along `±!₂[1, 0, 0]` with closed frustums.
- `EuclideanGeometry.exists_xOpenFrustum_volume_witness`,
  `EuclideanGeometry.exists_disjoint_xOpenFrustum_witness`,
  `EuclideanGeometry.exists_not_disjoint_xOpenFrustum_witness`,
  `EuclideanGeometry.exists_not_disjoint_xFrustum_eq_endpoints`: concrete non-vacuity and
  sharpness witnesses.

## References

- M. Berger, *Geometry I*, Universitext, Springer, 1987, `doi:10.1007/978-3-540-93815-6`,
  `ISBN 978-3-540-11658-5`.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press,
  2025, `doi:10.1201/9781003583004`, `ISBN 978-1-032-94644-3`.
- S. Li, *Concise Formulas for the Area and Volume of a Hyperspherical Cap*, Asian J. Math. Stat.
  **4** (2011), 66–70, `doi:10.3923/ajms.2011.66.70`.
- G. Schechtman and J. Zinn, *On the Volume of the Intersection of Two $L_p^n$ Balls*, Proc.
  Amer. Math. Soc. **110** (1990), 217–224, `doi:10.2307/2048262`.

## Tags

right circular frustum, Euclidean volume, Fubini slicing, disk disjointness, directional cone
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace EuclideanGeometry

section RadiusProfile

/-- Affine radius profile along `[x₀, x₁]` interpolating linearly from `r₀` at `x₀` to `r₁` at
`x₁`: `r₀ + ((r₁ - r₀) / (x₁ - x₀)) * (x - x₀)`. -/
@[expose] noncomputable def frustumRadiusAt (x₀ x₁ r₀ r₁ x : ℝ) : ℝ :=
  r₀ + ((r₁ - r₀) / (x₁ - x₀)) * (x - x₀)

/-- Definitional unfolding of `EuclideanGeometry.frustumRadiusAt`. -/
theorem frustumRadiusAt_def (x₀ x₁ r₀ r₁ x : ℝ) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x = r₀ + ((r₁ - r₀) / (x₁ - x₀)) * (x - x₀) :=
  rfl

/-- Evaluating `frustumRadiusAt` at the left endpoint `x₀` always returns `r₀`. -/
@[simp]
theorem frustumRadiusAt_left (x₀ x₁ r₀ r₁ : ℝ) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x₀ = r₀ := by
  simp [frustumRadiusAt]

/-- Evaluating `frustumRadiusAt` at the right endpoint `x₁` returns `r₁` whenever `x₀ ≠ x₁`. -/
@[simp]
theorem frustumRadiusAt_right {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (r₀ r₁ : ℝ) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x₁ = r₁ := by
  have hsub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [frustumRadiusAt_def, div_mul_cancel₀ _ hsub]
  ring

private lemma frustumRadiusAt_eq_of_lt {x₀ x₁ : ℝ} (h : x₀ < x₁) (r₀ r₁ x : ℝ) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x = ((x₁ - x) * r₀ + (x - x₀) * r₁) / (x₁ - x₀) := by
  have hsub : x₁ - x₀ ≠ 0 := (sub_pos.mpr h).ne'
  rw [frustumRadiusAt_def]
  field_simp
  ring

/-- On `Set.Icc x₀ x₁`, `frustumRadiusAt x₀ x₁ r₀ r₁ x` is nonnegative whenever `0 ≤ r₀` and
`0 ≤ r₁`. -/
theorem frustumRadiusAt_nonneg {x₀ x₁ r₀ r₁ x : ℝ} (hx : x ∈ Set.Icc x₀ x₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    0 ≤ frustumRadiusAt x₀ x₁ r₀ r₁ x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · have hxeq : x = x₀ := le_antisymm hx.2 hx.1
    subst hxeq
    simpa using hr₀
  · rw [frustumRadiusAt_eq_of_lt hlt]
    have hx₀ : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1
    have hx₁ : 0 ≤ x₁ - x := sub_nonneg.mpr hx.2
    have hden : 0 < x₁ - x₀ := sub_pos.mpr hlt
    exact div_nonneg (add_nonneg (mul_nonneg hx₁ hr₀) (mul_nonneg hx₀ hr₁)) hden.le

/-- On the open interval `Set.Ioo x₀ x₁`, `frustumRadiusAt x₀ x₁ r₀ r₁ x` is strictly positive
whenever `0 ≤ r₀`, `0 ≤ r₁`, and `0 < r₀ + r₁`. -/
theorem frustumRadiusAt_pos_of_mem_Ioo {x₀ x₁ r₀ r₁ x : ℝ} (hx : x ∈ Set.Ioo x₀ x₁)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr : 0 < r₀ + r₁) :
    0 < frustumRadiusAt x₀ x₁ r₀ r₁ x := by
  have hlt : x₀ < x₁ := hx.1.trans hx.2
  rw [frustumRadiusAt_eq_of_lt hlt]
  have hx₀ : 0 < x - x₀ := sub_pos.mpr hx.1
  have hx₁ : 0 < x₁ - x := sub_pos.mpr hx.2
  have hden : 0 < x₁ - x₀ := sub_pos.mpr hlt
  refine div_pos ?_ hden
  rcases lt_or_ge 0 r₀ with hr₀_pos | hr₀_nonpos
  · exact add_pos_of_pos_of_nonneg (mul_pos hx₁ hr₀_pos) (mul_nonneg hx₀.le hr₁)
  · have hr₁_pos : 0 < r₁ := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hx₁.le hr₀) (mul_pos hx₀ hr₁_pos)

private lemma frustumRadiusAt_le_max {x₀ x₁ r₀ r₁ x : ℝ} (hx : x ∈ Set.Icc x₀ x₁) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x ≤ max r₀ r₁ := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · have hxeq : x = x₀ := le_antisymm hx.2 hx.1; subst hxeq; simp
  · rw [frustumRadiusAt_eq_of_lt hlt]
    have hx₀ : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1
    have hx₁ : 0 ≤ x₁ - x := sub_nonneg.mpr hx.2
    rw [div_le_iff₀ (sub_pos.mpr hlt)]
    have h1 : (x₁ - x) * r₀ ≤ (x₁ - x) * max r₀ r₁ :=
      mul_le_mul_of_nonneg_left (le_max_left r₀ r₁) hx₁
    have h2 : (x - x₀) * r₁ ≤ (x - x₀) * max r₀ r₁ :=
      mul_le_mul_of_nonneg_left (le_max_right r₀ r₁) hx₀
    linarith

private lemma frustumRadiusAt_neg (x₀ x₁ r₀ r₁ x : ℝ) :
    frustumRadiusAt x₀ x₁ (-r₀) (-r₁) x = -frustumRadiusAt x₀ x₁ r₀ r₁ x := by
  simp only [frustumRadiusAt_def]
  ring

private lemma min_le_frustumRadiusAt {x₀ x₁ r₀ r₁ x : ℝ} (hx : x ∈ Set.Icc x₀ x₁) :
    min r₀ r₁ ≤ frustumRadiusAt x₀ x₁ r₀ r₁ x := by
  have h := frustumRadiusAt_le_max (r₀ := -r₀) (r₁ := -r₁) hx
  rw [frustumRadiusAt_neg] at h
  rcases le_max_iff.mp h with h0 | h1
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

private lemma frustumRadiusAt_add (x₀ x₁ r₀ r₁ s₀ s₁ x : ℝ) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x + frustumRadiusAt x₀ x₁ s₀ s₁ x =
      frustumRadiusAt x₀ x₁ (r₀ + s₀) (r₁ + s₁) x := by
  simp only [frustumRadiusAt_def]
  ring

/-- For `x ∈ Set.Icc x₀ x₁`, the sum of two frustum radius profiles is bounded above by the
maximum of the endpoint sums `max (r₀ + s₀) (r₁ + s₁)`. -/
theorem frustumRadiusAt_add_le_max {x₀ x₁ r₀ r₁ s₀ s₁ x : ℝ} (hx : x ∈ Set.Icc x₀ x₁) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x + frustumRadiusAt x₀ x₁ s₀ s₁ x ≤
      max (r₀ + s₀) (r₁ + s₁) := by
  rw [frustumRadiusAt_add]
  exact frustumRadiusAt_le_max hx

/-- For `x ∈ Set.Icc x₀ x₁`, if both endpoint radius sums are strictly less than `d`, then the
sum of the two frustum radius profiles at `x` is strictly less than `d`. -/
theorem frustumRadiusAt_add_lt_of_lt {x₀ x₁ r₀ r₁ s₀ s₁ d x : ℝ} (hx : x ∈ Set.Icc x₀ x₁)
    (h₀ : r₀ + s₀ < d) (h₁ : r₁ + s₁ < d) :
    frustumRadiusAt x₀ x₁ r₀ r₁ x + frustumRadiusAt x₀ x₁ s₀ s₁ x < d :=
  (frustumRadiusAt_add_le_max hx).trans_lt (max_lt h₀ h₁)

/-- For `x ∈ Set.Icc x₀ x₁`, if `d` is strictly less than both endpoint radius sums, then `d` is
strictly less than the sum of the two frustum radius profiles at `x`. -/
theorem lt_frustumRadiusAt_add_of_lt {x₀ x₁ r₀ r₁ s₀ s₁ d x : ℝ} (hx : x ∈ Set.Icc x₀ x₁)
    (h₀ : d < r₀ + s₀) (h₁ : d < r₁ + s₁) :
    d < frustumRadiusAt x₀ x₁ r₀ r₁ x + frustumRadiusAt x₀ x₁ s₀ s₁ x := by
  rw [frustumRadiusAt_add]
  exact (lt_min h₀ h₁).trans_le (min_le_frustumRadiusAt hx)

private lemma exists_mem_Ioo_lt_frustumRadiusAt_left {x₀ x₁ a₀ a₁ d : ℝ} (hx : x₀ < x₁)
    (hd : d < a₀) :
    ∃ x ∈ Set.Ioo x₀ x₁, d < frustumRadiusAt x₀ x₁ a₀ a₁ x := by
  -- Step 1: Pick a small interior step `t ∈ (0, 1/2]` keeping slope variation below `δ / 2`.
  set M := |a₁ - a₀| + 1
  have hM_pos : 0 < M := by positivity
  have hsub_ne : x₁ - x₀ ≠ 0 := (sub_pos.mpr hx).ne'
  set δ := a₀ - d
  have hδ_pos : 0 < δ := sub_pos.mpr hd
  set t := min (1 / 2 : ℝ) (δ / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_bound : t ≤ δ / (2 * M) := min_le_right _ _
  -- Step 2: Evaluate `frustumRadiusAt` at `x₀ + t * (x₁ - x₀)` and bound `|a₁ - a₀|` by `M`.
  refine ⟨x₀ + t * (x₁ - x₀), ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [frustumRadiusAt_def, add_sub_cancel_left]
  have hmul : ((a₁ - a₀) / (x₁ - x₀)) * (t * (x₁ - x₀)) = t * (a₁ - a₀) := by field_simp
  rw [hmul]
  have habs : -(t * |a₁ - a₀|) ≤ t * (a₁ - a₀) := by
    have := neg_abs_le (t * (a₁ - a₀))
    rwa [abs_mul, abs_of_pos ht_pos] at this
  have hbound : t * |a₁ - a₀| ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) ht_pos.le).trans
      ((mul_le_mul_of_nonneg_right ht_le_bound hM_pos.le).trans_eq (by field_simp))
  linarith

private lemma exists_mem_Ioo_lt_frustumRadiusAt_add {x₀ x₁ r₀ r₁ s₀ s₁ d : ℝ} (hx : x₀ < x₁)
    (hd : d < r₀ + s₀ ∨ d < r₁ + s₁) :
    ∃ x ∈ Set.Ioo x₀ x₁,
      d < frustumRadiusAt x₀ x₁ r₀ r₁ x + frustumRadiusAt x₀ x₁ s₀ s₁ x := by
  simp_rw [frustumRadiusAt_add]
  rcases hd with hd₀ | hd₁
  · exact exists_mem_Ioo_lt_frustumRadiusAt_left hx hd₀
  · obtain ⟨y, hy, hlt⟩ := exists_mem_Ioo_lt_frustumRadiusAt_left hx hd₁
    refine ⟨x₀ + x₁ - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    have hsub_ne : x₁ - x₀ ≠ 0 := (sub_pos.mpr hx).ne'
    have hsymm : frustumRadiusAt x₀ x₁ (r₀ + s₀) (r₁ + s₁) (x₀ + x₁ - y) =
        frustumRadiusAt x₀ x₁ (r₁ + s₁) (r₀ + s₀) y := by
      simp only [frustumRadiusAt_def]
      field_simp
      ring
    rwa [hsymm]

end RadiusProfile

section FrustumSets

/-- Transverse `(x₁, x₂)`-plane projection `EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)`
orthogonal to the axial coordinate `p 0`. -/
@[expose] def frustumSlice (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 1, p 2]

/-- Definitional unfolding of `EuclideanGeometry.frustumSlice`. -/
theorem frustumSlice_def (p : EuclideanSpace ℝ (Fin 3)) :
    frustumSlice p = !₂[p 1, p 2] :=
  rfl

/-- First transverse coordinate of `frustumSlice p`. -/
@[simp, grind =]
theorem frustumSlice_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    frustumSlice p 0 = p 1 :=
  rfl

/-- Second transverse coordinate of `frustumSlice p`. -/
@[simp, grind =]
theorem frustumSlice_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    frustumSlice p 1 = p 2 :=
  rfl

/-- Action of `frustumSlice` on explicit 3-coordinate points `!₂[x, y, z]`. -/
@[simp, grind =]
theorem frustumSlice_mk (x y z : ℝ) :
    frustumSlice !₂[x, y, z] = !₂[y, z] :=
  rfl

private lemma frustumSlice_mk_fin_two (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    frustumSlice !₂[x, y 0, y 1] = y := by
  ext i
  fin_cases i <;> rfl

/-- Linearity of `frustumSlice` under subtraction. -/
@[simp]
theorem frustumSlice_sub (p q : EuclideanSpace ℝ (Fin 3)) :
    frustumSlice (p - q) = frustumSlice p - frustumSlice q := by
  ext i
  fin_cases i <;> rfl

/-- Continuity of the transverse projection `frustumSlice`. -/
@[continuity, fun_prop]
theorem continuous_frustumSlice : Continuous frustumSlice := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _

/-- Closed 3D right circular frustum along `[x₀, x₁]` with transverse center
`c : EuclideanSpace ℝ (Fin 2)` and endpoint radii `r₀, r₁ : ℝ`. -/
@[expose] noncomputable def xFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p : EuclideanSpace ℝ (Fin 3) |
    x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ ‖frustumSlice p - c‖ ≤ frustumRadiusAt x₀ x₁ r₀ r₁ (p 0)}

/-- Definitional unfolding of `EuclideanGeometry.xFrustum`. -/
theorem xFrustum_def (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    xFrustum x₀ x₁ c r₀ r₁ =
      {p : EuclideanSpace ℝ (Fin 3) |
        x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ ‖frustumSlice p - c‖ ≤ frustumRadiusAt x₀ x₁ r₀ r₁ (p 0)} :=
  rfl

/-- Open 3D right circular frustum along `(x₀, x₁)` with transverse center
`c : EuclideanSpace ℝ (Fin 2)` and endpoint radii `r₀, r₁ : ℝ`. -/
@[expose] noncomputable def xOpenFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p : EuclideanSpace ℝ (Fin 3) |
    x₀ < p 0 ∧ p 0 < x₁ ∧ ‖frustumSlice p - c‖ < frustumRadiusAt x₀ x₁ r₀ r₁ (p 0)}

/-- Definitional unfolding of `EuclideanGeometry.xOpenFrustum`. -/
theorem xOpenFrustum_def (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    xOpenFrustum x₀ x₁ c r₀ r₁ =
      {p : EuclideanSpace ℝ (Fin 3) |
        x₀ < p 0 ∧ p 0 < x₁ ∧ ‖frustumSlice p - c‖ < frustumRadiusAt x₀ x₁ r₀ r₁ (p 0)} :=
  rfl

/-- Membership characterization of `EuclideanGeometry.xFrustum` in norm form. -/
@[simp, grind =]
theorem mem_xFrustum_iff {x₀ x₁ : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ xFrustum x₀ x₁ c r₀ r₁ ↔
      x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ ‖frustumSlice p - c‖ ≤ frustumRadiusAt x₀ x₁ r₀ r₁ (p 0) :=
  Iff.rfl

/-- Membership characterization of `EuclideanGeometry.xOpenFrustum` in norm form. -/
@[simp, grind =]
theorem mem_xOpenFrustum_iff {x₀ x₁ : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ xOpenFrustum x₀ x₁ c r₀ r₁ ↔
      x₀ < p 0 ∧ p 0 < x₁ ∧ ‖frustumSlice p - c‖ < frustumRadiusAt x₀ x₁ r₀ r₁ (p 0) :=
  Iff.rfl

/-- Membership characterization of `EuclideanGeometry.xFrustum` using `dist`. -/
theorem mem_xFrustum_iff_dist {x₀ x₁ : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ xFrustum x₀ x₁ c r₀ r₁ ↔
      x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ dist (frustumSlice p) c ≤ frustumRadiusAt x₀ x₁ r₀ r₁ (p 0) := by
  simp [dist_eq_norm]

/-- Membership characterization of `EuclideanGeometry.xOpenFrustum` using `dist`. -/
theorem mem_xOpenFrustum_iff_dist {x₀ x₁ : ℝ} {c : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ xOpenFrustum x₀ x₁ c r₀ r₁ ↔
      x₀ < p 0 ∧ p 0 < x₁ ∧ dist (frustumSlice p) c < frustumRadiusAt x₀ x₁ r₀ r₁ (p 0) := by
  simp [dist_eq_norm]

/-- Every open frustum is contained in the corresponding closed frustum. -/
theorem xOpenFrustum_subset_xFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    xOpenFrustum x₀ x₁ c r₀ r₁ ⊆ xFrustum x₀ x₁ c r₀ r₁ :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

/-- Every open right circular frustum `xOpenFrustum x₀ x₁ c r₀ r₁` is topologically open. -/
theorem isOpen_xOpenFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    IsOpen (xOpenFrustum x₀ x₁ c r₀ r₁) := by
  have hset :
      xOpenFrustum x₀ x₁ c r₀ r₁ =
        {p : EuclideanSpace ℝ (Fin 3) | x₀ < p 0} ∩
          ({p : EuclideanSpace ℝ (Fin 3) | p 0 < x₁} ∩
            {p : EuclideanSpace ℝ (Fin 3) |
              ‖frustumSlice p - c‖ < frustumRadiusAt x₀ x₁ r₀ r₁ (p 0)}) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_xOpenFrustum_iff]
  rw [hset]
  refine (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    ((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0) continuous_const).inter
      (isOpen_lt ?_ ?_))
  · fun_prop
  · unfold frustumRadiusAt
    fun_prop

/-- Every closed right circular frustum `xFrustum x₀ x₁ c r₀ r₁` is topologically closed. -/
theorem isClosed_xFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    IsClosed (xFrustum x₀ x₁ c r₀ r₁) := by
  have hset :
      xFrustum x₀ x₁ c r₀ r₁ =
        {p : EuclideanSpace ℝ (Fin 3) | x₀ ≤ p 0} ∩
          ({p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ x₁} ∩
            {p : EuclideanSpace ℝ (Fin 3) |
              ‖frustumSlice p - c‖ ≤ frustumRadiusAt x₀ x₁ r₀ r₁ (p 0)}) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_xFrustum_iff]
  rw [hset]
  refine (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
    ((isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0) continuous_const).inter
      (isClosed_le ?_ ?_))
  · fun_prop
  · unfold frustumRadiusAt
    fun_prop

/-- Every open right circular frustum `xOpenFrustum x₀ x₁ c r₀ r₁` is Borel measurable. -/
@[measurability]
theorem measurableSet_xOpenFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    MeasurableSet (xOpenFrustum x₀ x₁ c r₀ r₁) :=
  (isOpen_xOpenFrustum x₀ x₁ c r₀ r₁).measurableSet

/-- Every closed right circular frustum `xFrustum x₀ x₁ c r₀ r₁` is Borel measurable. -/
@[measurability]
theorem measurableSet_xFrustum (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    MeasurableSet (xFrustum x₀ x₁ c r₀ r₁) :=
  (isClosed_xFrustum x₀ x₁ c r₀ r₁).measurableSet

/-- Coordinate bounding-box inclusion for `xFrustum x₀ x₁ c r₀ r₁` in terms of `max r₀ r₁`. -/
theorem xFrustum_subset_box (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ) :
    xFrustum x₀ x₁ c r₀ r₁ ⊆
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ∈ Set.Icc x₀ x₁ ∧
          p 1 ∈ Set.Icc (c 0 - max r₀ r₁) (c 0 + max r₀ r₁) ∧
          p 2 ∈ Set.Icc (c 1 - max r₀ r₁) (c 1 + max r₀ r₁)} := by
  intro p hp
  rw [mem_xFrustum_iff] at hp
  have hx : p 0 ∈ Set.Icc x₀ x₁ := ⟨hp.1, hp.2.1⟩
  have hrad : ‖frustumSlice p - c‖ ≤ max r₀ r₁ :=
    hp.2.2.trans (frustumRadiusAt_le_max hx)
  have hp1 : |p 1 - c 0| ≤ max r₀ r₁ := by
    have hcomp := PiLp.norm_apply_le (frustumSlice p - c) 0
    simp only [PiLp.sub_apply, frustumSlice_apply_zero, Real.norm_eq_abs] at hcomp
    exact hcomp.trans hrad
  have hp2 : |p 2 - c 1| ≤ max r₀ r₁ := by
    have hcomp := PiLp.norm_apply_le (frustumSlice p - c) 1
    simp only [PiLp.sub_apply, frustumSlice_apply_one, Real.norm_eq_abs] at hcomp
    exact hcomp.trans hrad
  rw [abs_sub_le_iff] at hp1 hp2
  exact ⟨hx, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end FrustumSets

section Volume

/-- Volume `(1 / 3) * π * h * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2)` of a right circular frustum of height
`h` and endpoint radii `r₀, r₁`. -/
@[expose] noncomputable def frustumVolume (h r₀ r₁ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.pi * h * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.frustumVolume`. -/
theorem frustumVolume_def (h r₀ r₁ : ℝ) :
    frustumVolume h r₀ r₁ = (1 / 3 : ℝ) * Real.pi * h * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) :=
  rfl

/-- Symmetry of `frustumVolume` under swapping the two endpoint radii. -/
theorem frustumVolume_symm (h r₀ r₁ : ℝ) :
    frustumVolume h r₀ r₁ = frustumVolume h r₁ r₀ := by
  simp only [frustumVolume_def]
  ring

/-- Nonnegativity of `frustumVolume h r₀ r₁` whenever `0 ≤ h`. -/
theorem frustumVolume_nonneg {h : ℝ} (hh : 0 ≤ h) (r₀ r₁ : ℝ) :
    0 ≤ frustumVolume h r₀ r₁ := by
  rw [frustumVolume_def]
  have hquad : 0 ≤ r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2 := by
    nlinarith [sq_nonneg (r₀ + r₁), sq_nonneg r₀, sq_nonneg r₁]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hh) hquad

private noncomputable def frustumSplitEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma volume_preserving_frustumSplitEquiv :
    MeasurePreserving frustumSplitEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))))

private lemma frustumSplitEquiv_symm_zero (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (frustumSplitEquiv.symm (x, y)) 0 = x :=
  rfl

private lemma frustumSlice_frustumSplitEquiv_symm (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    frustumSlice (frustumSplitEquiv.symm (x, y)) = y := by
  ext i
  fin_cases i <;> rfl

private lemma integral_pi_frustumRadiusAt_sq {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (r₀ r₁ : ℝ) :
    (∫ x in x₀..x₁, Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ x) ^ 2) =
      frustumVolume (x₁ - x₀) r₀ r₁ := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [frustumVolume]
  · -- Step 1: Write `frustumRadiusAt` as `r₀ + m * (x - x₀)` with a cubic antiderivative.
    set m : ℝ := (r₁ - r₀) / (x₁ - x₀)
    have hsub_ne : x₁ - x₀ ≠ 0 := (sub_pos.mpr hlt).ne'
    have hm_mul : m * (x₁ - x₀) = r₁ - r₀ := div_mul_cancel₀ _ hsub_ne
    let F : ℝ → ℝ := fun x ↦
      Real.pi * (r₀ ^ 2 * (x - x₀) + r₀ * m * (x - x₀) ^ 2 + (1 / 3 : ℝ) * m ^ 2 * (x - x₀) ^ 3)
    have hderiv : ∀ x ∈ Set.uIcc x₀ x₁,
        HasDerivAt F (Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 2) (2 * (x - x₀)) x := by
        convert h1.pow 2 using 1
        ring
      have h3 : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 3) (3 * (x - x₀) ^ 2) x := by
        convert h1.pow 3 using 1
        ring
      have hF : HasDerivAt F
          (Real.pi * (r₀ ^ 2 * 1 + r₀ * m * (2 * (x - x₀)) +
            (1 / 3 : ℝ) * m ^ 2 * (3 * (x - x₀) ^ 2))) x :=
        (((h1.const_mul (r₀ ^ 2)).add (h2.const_mul (r₀ * m))).add
          (h3.const_mul ((1 / 3 : ℝ) * m ^ 2))).const_mul Real.pi
      convert hF using 1
      rw [frustumRadiusAt_def]
      change Real.pi * (r₀ + m * (x - x₀)) ^ 2 = _
      ring
    -- Step 2: Apply the fundamental theorem of calculus and factor out `x₁ - x₀`.
    have hint : IntervalIntegrable (fun x ↦ Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ x) ^ 2)
        volume x₀ x₁ := by
      refine Continuous.intervalIntegrable ?_ x₀ x₁
      unfold frustumRadiusAt
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hFx₀ : F x₀ = 0 := by simp [F]
    rw [hFx₀, sub_zero]
    dsimp [F]
    calc
      Real.pi * (r₀ ^ 2 * (x₁ - x₀) + r₀ * m * (x₁ - x₀) ^ 2 +
          (1 / 3 : ℝ) * m ^ 2 * (x₁ - x₀) ^ 3)
          = Real.pi * (x₁ - x₀) * (r₀ ^ 2 + r₀ * (m * (x₁ - x₀)) +
              (1 / 3 : ℝ) * (m * (x₁ - x₀)) ^ 2) := by ring
      _ = Real.pi * (x₁ - x₀) * (r₀ ^ 2 + r₀ * (r₁ - r₀) +
              (1 / 3 : ℝ) * (r₁ - r₀) ^ 2) := by rw [hm_mul]
      _ = (1 / 3 : ℝ) * Real.pi * (x₁ - x₀) * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) := by ring
      _ = frustumVolume (x₁ - x₀) r₀ r₁ := rfl

private lemma lintegral_pi_frustumRadiusAt_sq {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (r₀ r₁ : ℝ) :
    (∫⁻ x in Set.Ioo x₀ x₁, ENNReal.ofReal (Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ x) ^ 2)) =
      ENNReal.ofReal (frustumVolume (x₁ - x₀) r₀ r₁) := by
  let g : ℝ → ℝ := fun x ↦ Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ x) ^ 2
  have hg_cont : Continuous g := by
    dsimp [g]
    unfold frustumRadiusAt
    fun_prop
  have hg_int : IntegrableOn g (Set.Ioc x₀ x₁) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc x₀ x₁)] g :=
    Filter.Eventually.of_forall fun _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have hofReal :
      ENNReal.ofReal (∫ x in Set.Ioc x₀ x₁, g x) = ∫⁻ x in Set.Ioc x₀ x₁, ENNReal.ofReal (g x) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nn
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← hofReal,
    ← intervalIntegral.integral_of_le hx, integral_pi_frustumRadiusAt_sq hx r₀ r₁]

private lemma volume_frustum_aux {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (r₀ r₁ : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : MeasurableSet s)
    {I : Set ℝ} (hI : MeasurableSet I) (hI_ae : (Set.Ioo x₀ x₁ : Set ℝ) =ᵐ[volume] I)
    (hslice_in : ∀ x ∈ I,
      volume (Prod.mk x ⁻¹' (frustumSplitEquiv.symm ⁻¹' s)) =
        ENNReal.ofReal (Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ x) ^ 2))
    (hslice_out : ∀ x ∉ I,
      Prod.mk x ⁻¹' (frustumSplitEquiv.symm ⁻¹' s) = ∅) :
    volume s = ENNReal.ofReal (frustumVolume (x₁ - x₀) r₀ r₁) := by
  -- Step 1: Pull `volume s` back via `frustumSplitEquiv` and apply Tonelli on `ℝ × ℝ²`.
  have hpre_meas : MeasurableSet (frustumSplitEquiv.symm ⁻¹' s) :=
    hs.preimage frustumSplitEquiv.symm.measurable
  rw [← volume_preserving_frustumSplitEquiv.symm.measure_preimage hs.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hpre_meas]
  -- Step 2: Rewrite the slice measure as an indicator on `I` and integrate over `(x₀, x₁)`.
  have hslice : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' (frustumSplitEquiv.symm ⁻¹' s)) =
        I.indicator (fun t ↦ ENNReal.ofReal (Real.pi * (frustumRadiusAt x₀ x₁ r₀ r₁ t) ^ 2)) x := by
    intro x
    by_cases hmem : x ∈ I
    · rw [hslice_in x hmem, Set.indicator_of_mem hmem]
    · rw [hslice_out x hmem, measure_empty, Set.indicator_of_notMem hmem]
  simp_rw [hslice]
  rw [lintegral_indicator hI, setLIntegral_congr hI_ae.symm]
  exact lintegral_pi_frustumRadiusAt_sq hx r₀ r₁

/-- Exact 3D Lebesgue measure (`ℝ≥0∞`-valued) of an open right circular frustum `xOpenFrustum`. -/
theorem volume_xOpenFrustum_eq {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (c : EuclideanSpace ℝ (Fin 2))
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    volume (xOpenFrustum x₀ x₁ c r₀ r₁) = ENNReal.ofReal (frustumVolume (x₁ - x₀) r₀ r₁) := by
  refine volume_frustum_aux hx r₀ r₁ (measurableSet_xOpenFrustum x₀ x₁ c r₀ r₁)
    measurableSet_Ioo Filter.EventuallyEqSet.rfl (fun x hmem ↦ ?_) (fun x hmem ↦ ?_)
  · have hset :
        Prod.mk x ⁻¹' (frustumSplitEquiv.symm ⁻¹' xOpenFrustum x₀ x₁ c r₀ r₁) =
          Metric.ball c (frustumRadiusAt x₀ x₁ r₀ r₁ x) := by
      ext y
      simp [frustumSplitEquiv_symm_zero, frustumSlice_frustumSplitEquiv_symm,
        Metric.mem_ball, dist_eq_norm, hmem.1, hmem.2]
    rw [hset, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (frustumRadiusAt_nonneg (Set.Ioo_subset_Icc_self hmem) hr₀ hr₁),
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  · ext y
    simp only [Set.mem_preimage, mem_xOpenFrustum_iff, frustumSplitEquiv_symm_zero,
      frustumSlice_frustumSplitEquiv_symm, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 _ ↦ hmem ⟨h1, h2⟩

/-- Exact 3D Lebesgue measure (`ℝ≥0∞`-valued) of a closed right circular frustum `xFrustum`. -/
theorem volume_xFrustum_eq {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (c : EuclideanSpace ℝ (Fin 2))
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    volume (xFrustum x₀ x₁ c r₀ r₁) = ENNReal.ofReal (frustumVolume (x₁ - x₀) r₀ r₁) := by
  refine volume_frustum_aux hx r₀ r₁ (measurableSet_xFrustum x₀ x₁ c r₀ r₁)
    measurableSet_Icc Ioo_ae_eq_Icc (fun x hmem ↦ ?_) (fun x hmem ↦ ?_)
  · have hset :
        Prod.mk x ⁻¹' (frustumSplitEquiv.symm ⁻¹' xFrustum x₀ x₁ c r₀ r₁) =
          Metric.closedBall c (frustumRadiusAt x₀ x₁ r₀ r₁ x) := by
      ext y
      simp [frustumSplitEquiv_symm_zero, frustumSlice_frustumSplitEquiv_symm,
        Metric.mem_closedBall, dist_eq_norm, hmem.1, hmem.2]
    rw [hset, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (frustumRadiusAt_nonneg hmem hr₀ hr₁),
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  · ext y
    simp only [Set.mem_preimage, mem_xFrustum_iff, frustumSplitEquiv_symm_zero,
      frustumSlice_frustumSplitEquiv_symm, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 _ ↦ hmem ⟨h1, h2⟩

/-- Exact real 3D Lebesgue volume of an open right circular frustum `xOpenFrustum`. -/
theorem volume_real_xOpenFrustum_eq {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (c : EuclideanSpace ℝ (Fin 2))
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    volume.real (xOpenFrustum x₀ x₁ c r₀ r₁) = frustumVolume (x₁ - x₀) r₀ r₁ := by
  rw [Measure.real_def, volume_xOpenFrustum_eq hx c hr₀ hr₁,
    ENNReal.toReal_ofReal (frustumVolume_nonneg (sub_nonneg.mpr hx) r₀ r₁)]

/-- Exact real 3D Lebesgue volume of a closed right circular frustum `xFrustum`. -/
theorem volume_real_xFrustum_eq {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (c : EuclideanSpace ℝ (Fin 2))
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    volume.real (xFrustum x₀ x₁ c r₀ r₁) = frustumVolume (x₁ - x₀) r₀ r₁ := by
  rw [Measure.real_def, volume_xFrustum_eq hx c hr₀ hr₁,
    ENNReal.toReal_ofReal (frustumVolume_nonneg (sub_nonneg.mpr hx) r₀ r₁)]

end Volume

section Disjointness

private lemma dist_weighted_midpoint {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : 0 < r + s) :
    dist (c₁ + (r / (r + s)) • (c₂ - c₁)) c₁ = (r / (r + s)) * dist c₁ c₂ ∧
      dist (c₁ + (r / (r + s)) • (c₂ - c₁)) c₂ = (s / (r + s)) * dist c₁ c₂ := by
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr hrs.le), ← dist_eq_norm, dist_comm]
  · have hsub : c₁ + (r / (r + s)) • (c₂ - c₁) - c₂ = (s / (r + s)) • (c₁ - c₂) := by
      have h1 : (1 : ℝ) - r / (r + s) = s / (r + s) := by field_simp [hrs.ne']; ring
      calc
        c₁ + (r / (r + s)) • (c₂ - c₁) - c₂
            = (1 : ℝ) • (c₁ - c₂) - (r / (r + s)) • (c₁ - c₂) := by
              rw [one_smul, ← neg_sub c₁ c₂, smul_neg]
              abel
        _ = ((1 : ℝ) - r / (r + s)) • (c₁ - c₂) := (sub_smul _ _ _).symm
        _ = (s / (r + s)) • (c₁ - c₂) := by rw [h1]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hs hrs.le), ← dist_eq_norm]

private lemma exists_mem_closedBall_inter_closedBall {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : dist c₁ c₂ ≤ r + s) :
    ∃ y : EuclideanSpace ℝ (Fin 2), dist y c₁ ≤ r ∧ dist y c₂ ≤ s := by
  rcases eq_or_lt_of_le (add_nonneg hr hs) with hrs | hrs
  · have hr0 : r = 0 := by linarith
    have hs0 : s = 0 := by linarith
    have hc : c₁ = c₂ := dist_le_zero.mp (by linarith)
    subst hr0 hs0 hc
    exact ⟨c₁, by simp, by simp⟩
  · obtain ⟨hd1, hd2⟩ := dist_weighted_midpoint hr hs hrs
    refine ⟨c₁ + (r / (r + s)) • (c₂ - c₁), ?_, ?_⟩
    · rw [hd1]
      exact (mul_le_mul_of_nonneg_left hd (div_nonneg hr hrs.le)).trans_eq
        (div_mul_cancel₀ _ hrs.ne')
    · rw [hd2]
      exact (mul_le_mul_of_nonneg_left hd (div_nonneg hs hrs.le)).trans_eq
        (div_mul_cancel₀ _ hrs.ne')

private lemma exists_mem_ball_inter_ball {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : dist c₁ c₂ < r + s) :
    ∃ y : EuclideanSpace ℝ (Fin 2), dist y c₁ < r ∧ dist y c₂ < s := by
  have hrs : 0 < r + s := add_pos hr hs
  obtain ⟨hd1, hd2⟩ := dist_weighted_midpoint hr.le hs.le hrs
  refine ⟨c₁ + (r / (r + s)) • (c₂ - c₁), ?_, ?_⟩
  · rw [hd1]
    exact (mul_lt_mul_of_pos_left hd (div_pos hr hrs)).trans_eq (div_mul_cancel₀ _ hrs.ne')
  · rw [hd2]
    exact (mul_lt_mul_of_pos_left hd (div_pos hs hrs)).trans_eq (div_mul_cancel₀ _ hrs.ne')

private lemma mk_mem_xOpenFrustum_of_dist {x₀ x₁ x : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    {r₀ r₁ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ < x) (hx₁ : x < x₁)
    (hy : dist y c < frustumRadiusAt x₀ x₁ r₀ r₁ x) :
    !₂[x, y 0, y 1] ∈ xOpenFrustum x₀ x₁ c r₀ r₁ := by
  rw [mem_xOpenFrustum_iff_dist, frustumSlice_mk_fin_two]
  exact ⟨hx₀, hx₁, hy⟩

private lemma mk_mem_xFrustum_of_dist {x₀ x₁ x : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    {r₀ r₁ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≤ x) (hx₁ : x ≤ x₁)
    (hy : dist y c ≤ frustumRadiusAt x₀ x₁ r₀ r₁ x) :
    !₂[x, y 0, y 1] ∈ xFrustum x₀ x₁ c r₀ r₁ := by
  rw [mem_xFrustum_iff_dist, frustumSlice_mk_fin_two]
  exact ⟨hx₀, hx₁, hy⟩

/-- Exact 3D-to-2D disjointness characterization for open right circular frustums: two
nondegenerate open frustums over `(x₀, x₁)` are disjoint in `ℝ³` if and only if their open
endpoint disks at `x₀` and `x₁` are disjoint in `ℝ²` (`r₀ + s₀ ≤ dist c₁ c₂` and
`r₁ + s₁ ≤ dist c₁ c₂`). -/
theorem disjoint_xOpenFrustum_iff {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₀ r₁ s₀ s₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hr : 0 < r₀ + r₁) (hs : 0 < s₀ + s₁) :
    Disjoint (xOpenFrustum x₀ x₁ c₁ r₀ r₁) (xOpenFrustum x₀ x₁ c₂ s₀ s₁) ↔
      r₀ + s₀ ≤ dist c₁ c₂ ∧ r₁ + s₁ ≤ dist c₁ c₂ := by
  constructor
  · -- Step 1: If either endpoint disk pair overlaps, find an interior slice with positive radii.
    intro hdisj
    by_contra! hnot
    have hlt : dist c₁ c₂ < r₀ + s₀ ∨ dist c₁ c₂ < r₁ + s₁ := by
      by_cases h0 : r₀ + s₀ ≤ dist c₁ c₂
      · exact Or.inr (hnot h0)
      · exact Or.inl (lt_of_not_ge h0)
    obtain ⟨x, hxIoo, hsum⟩ := exists_mem_Ioo_lt_frustumRadiusAt_add hx hlt
    have hr_pos : 0 < frustumRadiusAt x₀ x₁ r₀ r₁ x :=
      frustumRadiusAt_pos_of_mem_Ioo hxIoo hr₀ hr₁ hr
    have hs_pos : 0 < frustumRadiusAt x₀ x₁ s₀ s₁ x :=
      frustumRadiusAt_pos_of_mem_Ioo hxIoo hs₀ hs₁ hs
    obtain ⟨y, hy₁, hy₂⟩ := exists_mem_ball_inter_ball hr_pos hs_pos hsum
    exact Set.disjoint_left.mp hdisj
      (mk_mem_xOpenFrustum_of_dist hxIoo.1 hxIoo.2 hy₁)
      (mk_mem_xOpenFrustum_of_dist hxIoo.1 hxIoo.2 hy₂)
  · -- Step 2: Conversely, triangle inequality + convexity bound exclude any shared point.
    rintro ⟨h₀, h₁⟩
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_xOpenFrustum_iff_dist] at hp1 hp2
    have hxIcc : p 0 ∈ Set.Icc x₀ x₁ := ⟨hp1.1.le, hp1.2.1.le⟩
    have htri : dist c₁ c₂ ≤ dist c₁ (frustumSlice p) + dist (frustumSlice p) c₂ :=
      dist_triangle c₁ (frustumSlice p) c₂
    have hrad :
        frustumRadiusAt x₀ x₁ r₀ r₁ (p 0) + frustumRadiusAt x₀ x₁ s₀ s₁ (p 0) ≤
          max (r₀ + s₀) (r₁ + s₁) :=
      frustumRadiusAt_add_le_max hxIcc
    have hmax : max (r₀ + s₀) (r₁ + s₁) ≤ dist c₁ c₂ := max_le h₀ h₁
    rw [dist_comm c₁ (frustumSlice p)] at htri
    linarith

private lemma exists_mem_xFrustum_inter_of_le {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁)
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₀ r₁ s₀ s₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hnot : r₀ + s₀ < dist c₁ c₂ → dist c₁ c₂ ≤ r₁ + s₁) (hxne : x₀ ≠ x₁) :
    ¬ Disjoint (xFrustum x₀ x₁ c₁ r₀ r₁) (xFrustum x₀ x₁ c₂ s₀ s₁) := by
  intro hdisj
  by_cases h0 : r₀ + s₀ < dist c₁ c₂
  · obtain ⟨y, hy₁, hy₂⟩ := exists_mem_closedBall_inter_closedBall hr₁ hs₁ (hnot h0)
    rw [← frustumRadiusAt_right hxne r₀ r₁] at hy₁
    rw [← frustumRadiusAt_right hxne s₀ s₁] at hy₂
    exact Set.disjoint_left.mp hdisj
      (mk_mem_xFrustum_of_dist hx le_rfl hy₁)
      (mk_mem_xFrustum_of_dist hx le_rfl hy₂)
  · obtain ⟨y, hy₁, hy₂⟩ := exists_mem_closedBall_inter_closedBall hr₀ hs₀ (le_of_not_gt h0)
    rw [← frustumRadiusAt_left x₀ x₁ r₀ r₁] at hy₁
    rw [← frustumRadiusAt_left x₀ x₁ s₀ s₁] at hy₂
    exact Set.disjoint_left.mp hdisj
      (mk_mem_xFrustum_of_dist le_rfl hx hy₁)
      (mk_mem_xFrustum_of_dist le_rfl hx hy₂)

/-- Exact 3D-to-2D disjointness characterization for closed right circular frustums over a
nondegenerate axial interval `x₀ < x₁`: two closed frustums are disjoint in `ℝ³` if and only if
their closed endpoint disks at `x₀` and `x₁` are strictly disjoint in `ℝ²`
(`r₀ + s₀ < dist c₁ c₂` and `r₁ + s₁ < dist c₁ c₂`). -/
theorem disjoint_xFrustum_iff {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₀ r₁ s₀ s₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) :
    Disjoint (xFrustum x₀ x₁ c₁ r₀ r₁) (xFrustum x₀ x₁ c₂ s₀ s₁) ↔
      r₀ + s₀ < dist c₁ c₂ ∧ r₁ + s₁ < dist c₁ c₂ := by
  refine ⟨fun hdisj ↦ ?_, ?_⟩
  · -- Step 1: Witness an intersection point at an overlapping endpoint disk if either bound fails.
    by_contra! hnot
    exact exists_mem_xFrustum_inter_of_le hx.le c₁ c₂ hr₀ hr₁ hs₀ hs₁ hnot hx.ne hdisj
  · -- Step 2: Strict endpoint disk separation rules out common points via `frustumRadiusAt_add_lt`.
    rintro ⟨h₀, h₁⟩
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_xFrustum_iff_dist] at hp1 hp2
    have hxIcc : p 0 ∈ Set.Icc x₀ x₁ := ⟨hp1.1, hp1.2.1⟩
    have htri : dist c₁ c₂ ≤ dist c₁ (frustumSlice p) + dist (frustumSlice p) c₂ :=
      dist_triangle c₁ (frustumSlice p) c₂
    have hsum :
        frustumRadiusAt x₀ x₁ r₀ r₁ (p 0) + frustumRadiusAt x₀ x₁ s₀ s₁ (p 0) < dist c₁ c₂ :=
      frustumRadiusAt_add_lt_of_lt hxIcc h₀ h₁
    rw [dist_comm c₁ (frustumSlice p)] at htri
    linarith

/-- Degenerate zero-length slab case `x₀ = x₁` for `xFrustum`: `xFrustum x₀ x₀ c r₀ r₁` reduces to
the closed disk of radius `r₀` in `p 0 = x₀`, so disjointness depends only on `r₀ + s₀`. -/
theorem disjoint_xFrustum_self_iff (x₀ : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2))
    {r₀ r₁ s₀ s₁ : ℝ} (hr₀ : 0 ≤ r₀) (hs₀ : 0 ≤ s₀) :
    Disjoint (xFrustum x₀ x₀ c₁ r₀ r₁) (xFrustum x₀ x₀ c₂ s₀ s₁) ↔
      r₀ + s₀ < dist c₁ c₂ := by
  constructor
  · intro hdisj
    by_contra! hle
    obtain ⟨y, hy₁, hy₂⟩ := exists_mem_closedBall_inter_closedBall hr₀ hs₀ hle
    rw [← frustumRadiusAt_left x₀ x₀ r₀ r₁] at hy₁
    rw [← frustumRadiusAt_left x₀ x₀ s₀ s₁] at hy₂
    exact Set.disjoint_left.mp hdisj
      (mk_mem_xFrustum_of_dist le_rfl le_rfl hy₁)
      (mk_mem_xFrustum_of_dist le_rfl le_rfl hy₂)
  · intro hlt
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_xFrustum_iff_dist] at hp1 hp2
    have hp0 : p 0 = x₀ := le_antisymm hp1.2.1 hp1.1
    rw [hp0, frustumRadiusAt_left] at hp1 hp2
    have htri : dist c₁ c₂ ≤ dist c₁ (frustumSlice p) + dist (frustumSlice p) c₂ :=
      dist_triangle c₁ (frustumSlice p) c₂
    rw [dist_comm c₁ (frustumSlice p)] at htri
    linarith

end Disjointness

section DirectionalConeBridge

private lemma norm_e₀_eq_one : ‖(!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  nlinarith [norm_nonneg (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))]

private lemma neg_e₀_eq :
    (!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = -!₂[(1 : ℝ), 0, 0] := by
  ext i
  fin_cases i <;> simp

private lemma norm_neg_e₀_eq_one : ‖(!₂[(-1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [neg_e₀_eq, norm_neg, norm_e₀_eq_one]

private lemma inner_e₀_apply (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪!₂[(1 : ℝ), 0, 0], v⟫_ℝ = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp
  rfl

private lemma frustumSlice_sub_mk_apex (p : EuclideanSpace ℝ (Fin 3)) (xa : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) :
    frustumSlice (p - !₂[xa, c 0, c 1]) = frustumSlice p - c := by
  ext i
  fin_cases i <;> simp

private lemma norm_orthComplProj_e₀ (v : EuclideanSpace ℝ (Fin 3)) :
    ‖orthComplProj !₂[(1 : ℝ), 0, 0] v‖ = ‖frustumSlice v‖ := by
  rw [orthComplProj_apply_of_norm_eq_one norm_e₀_eq_one, inner_e₀_apply]
  have hvec : v - v 0 • !₂[(1 : ℝ), 0, 0] = !₂[0, v 1, v 2] := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

private lemma norm_orthComplProj_neg_e₀ (v : EuclideanSpace ℝ (Fin 3)) :
    ‖orthComplProj !₂[(-1 : ℝ), 0, 0] v‖ = ‖frustumSlice v‖ := by
  rw [neg_e₀_eq, orthComplProj_neg, norm_orthComplProj_e₀]

private lemma frustumRadiusAt_slab_pos_eq {xa xb x : ℝ} (hp0 : 0 ≤ x) (hpxb : x ≤ xb)
    (t : ℝ) :
    frustumRadiusAt 0 xb (-xa * t) ((xb - xa) * t) x = t * (x - xa) := by
  rcases eq_or_ne xb 0 with rfl | hxb
  · have hpz : x = 0 := le_antisymm hpxb hp0
    subst hpz
    simp [mul_comm]
  · rw [frustumRadiusAt_def, sub_zero, sub_zero]
    field_simp
    ring

private lemma frustumRadiusAt_slab_neg_eq {xa xb x : ℝ} (hp0 : 0 ≤ x) (hpxb : x ≤ xb)
    (t : ℝ) :
    frustumRadiusAt 0 xb (xa * t) ((xa - xb) * t) x = t * (xa - x) := by
  have h := frustumRadiusAt_slab_pos_eq (xa := xa) (xb := xb) hp0 hpxb (-t)
  have hr₀ : -xa * -t = xa * t := by ring
  have hr₁ : (xb - xa) * -t = (xa - xb) * t := by ring
  rw [hr₀, hr₁] at h
  linarith

/-- Intersecting a forward `directionalCone` at apex `!₂[xa, c 0, c 1]` along `!₂[1, 0, 0]` with
half-angle `α ∈ (0, π / 2)` against the slab `{p | 0 ≤ p 0 ∧ p 0 ≤ xb}` yields the closed right
circular frustum `xFrustum 0 xb c (-xa * Real.tan α) ((xb - xa) * Real.tan α)`. -/
theorem directionalCone_inter_slab_eq_xFrustum_pos (xa xb : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    directionalCone !₂[xa, c 0, c 1] !₂[1, 0, 0] α ∩
        {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0 ∧ p 0 ≤ xb} =
      xFrustum 0 xb c (-xa * Real.tan α) ((xb - xa) * Real.tan α) := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_xFrustum_iff]
  rw [directionalCone_eq_slopeCone !₂[xa, c 0, c 1] norm_e₀_eq_one hα, mem_slopeCone_iff,
    norm_orthComplProj_e₀, frustumSlice_sub_mk_apex, inner_e₀_apply]
  have h0 : (p - !₂[xa, c 0, c 1]) 0 = p 0 - xa := rfl
  rw [h0]
  exact ⟨fun ⟨hcone, hp0, hpxb⟩ ↦ ⟨hp0, hpxb,
      by simpa only [frustumRadiusAt_slab_pos_eq hp0 hpxb (Real.tan α)] using hcone⟩,
    fun ⟨hp0, hpxb, hfr⟩ ↦ ⟨by
      simpa only [frustumRadiusAt_slab_pos_eq hp0 hpxb (Real.tan α)] using hfr, hp0, hpxb⟩⟩

/-- Intersecting a backward `directionalCone` at apex `!₂[xa, c 0, c 1]` along `!₂[-1, 0, 0]` with
half-angle `α ∈ (0, π / 2)` against the slab `{p | 0 ≤ p 0 ∧ p 0 ≤ xb}` yields the closed right
circular frustum `xFrustum 0 xb c (xa * Real.tan α) ((xa - xb) * Real.tan α)`. -/
theorem directionalCone_inter_slab_eq_xFrustum_neg (xa xb : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    directionalCone !₂[xa, c 0, c 1] !₂[-1, 0, 0] α ∩
        {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0 ∧ p 0 ≤ xb} =
      xFrustum 0 xb c (xa * Real.tan α) ((xa - xb) * Real.tan α) := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_xFrustum_iff]
  rw [directionalCone_eq_slopeCone !₂[xa, c 0, c 1] norm_neg_e₀_eq_one hα, mem_slopeCone_iff,
    norm_orthComplProj_neg_e₀, frustumSlice_sub_mk_apex, neg_e₀_eq, inner_neg_left,
    inner_e₀_apply]
  have h0 : -((p - !₂[xa, c 0, c 1]) 0) = xa - p 0 := neg_sub (p 0) xa
  rw [h0]
  exact ⟨fun ⟨hcone, hp0, hpxb⟩ ↦ ⟨hp0, hpxb,
      by simpa only [frustumRadiusAt_slab_neg_eq hp0 hpxb (Real.tan α)] using hcone⟩,
    fun ⟨hp0, hpxb, hfr⟩ ↦ ⟨by
      simpa only [frustumRadiusAt_slab_neg_eq hp0 hpxb (Real.tan α)] using hfr, hp0, hpxb⟩⟩

end DirectionalConeBridge

section Witnesses

private lemma dist_fin_two_x_axis {d : ℝ} (hd : 0 ≤ d) :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[d, 0] = d := by
  rw [dist_eq_norm]
  have hsq : ‖(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[d, 0]‖ ^ 2 = d ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) hd).mp hsq

private lemma frustumSlice_sub_self (x y z : ℝ) :
    frustumSlice !₂[x, y, z] - !₂[y, z] = 0 := by
  ext i
  fin_cases i <;> simp

/-- Non-vacuity witness: a nondegenerate non-cylindrical open right circular frustum on `[0, 3]`
with endpoint radii `1` and `2` is nonempty and has exact 3D Lebesgue volume `7 * π`. -/
theorem exists_xOpenFrustum_volume_witness :
    ∃ (x₀ x₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ),
      x₀ < x₁ ∧ 0 < r₀ ∧ 0 < r₁ ∧ r₀ ≠ r₁ ∧
        (xOpenFrustum x₀ x₁ c r₀ r₁).Nonempty ∧
        volume.real (xOpenFrustum x₀ x₁ c r₀ r₁) = frustumVolume (x₁ - x₀) r₀ r₁ ∧
        volume.real (xOpenFrustum x₀ x₁ c r₀ r₁) = 7 * Real.pi := by
  refine ⟨0, 3, !₂[0, 0], 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨!₂[1, 0, 0], mem_xOpenFrustum_iff.mpr ⟨by norm_num, by norm_num, ?_⟩⟩
    rw [frustumSlice_sub_self, norm_zero, frustumRadiusAt_def]
    norm_num
  · exact volume_real_xOpenFrustum_eq (by norm_num) !₂[0, 0] (by norm_num) (by norm_num)
  · rw [volume_real_xOpenFrustum_eq (by norm_num) !₂[0, 0] (by norm_num) (by norm_num),
      frustumVolume_def]
    ring

/-- Disjointness witness: two alternating upside-down open frustums on `[0, 1]` with endpoint
radii `(1, 2)` and `(2, 1)` centered at `(0, 0)` and `(3, 0)` are nonempty and disjoint in `ℝ³`,
while their closed counterparts touch at the boundary (`¬ Disjoint`). -/
theorem exists_disjoint_xOpenFrustum_witness :
    ∃ (x₀ x₁ : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ s₀ s₁ : ℝ),
      x₀ < x₁ ∧ 0 < r₀ ∧ 0 < r₁ ∧ 0 < s₀ ∧ 0 < s₁ ∧
        (xOpenFrustum x₀ x₁ c₁ r₀ r₁).Nonempty ∧
        (xOpenFrustum x₀ x₁ c₂ s₀ s₁).Nonempty ∧
        Disjoint (xOpenFrustum x₀ x₁ c₁ r₀ r₁) (xOpenFrustum x₀ x₁ c₂ s₀ s₁) ∧
        ¬ Disjoint (xFrustum x₀ x₁ c₁ r₀ r₁) (xFrustum x₀ x₁ c₂ s₀ s₁) := by
  have hdist : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] = 3 :=
    dist_fin_two_x_axis (by norm_num)
  refine ⟨0, 1, !₂[0, 0], !₂[3, 0], 1, 2, 2, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨!₂[1 / 2, 0, 0], mem_xOpenFrustum_iff.mpr ⟨by norm_num, by norm_num, ?_⟩⟩
    rw [frustumSlice_sub_self, norm_zero, frustumRadiusAt_def]
    norm_num
  · refine ⟨!₂[1 / 2, 3, 0], mem_xOpenFrustum_iff.mpr ⟨by norm_num, by norm_num, ?_⟩⟩
    rw [frustumSlice_sub_self, norm_zero, frustumRadiusAt_def]
    norm_num
  · rw [disjoint_xOpenFrustum_iff (by norm_num) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hdist]
    norm_num
  · rw [disjoint_xFrustum_iff (by norm_num) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), hdist]
    norm_num

/-- Sharpness witness for `disjoint_xOpenFrustum_iff`: two open frustums on `[0, 1]` whose left
endpoint disks at `x₀ = 0` are strictly disjoint (`r₀ + s₀ = 2 < 3 = dist c₁ c₂`) nevertheless
overlap in `ℝ³` because their right endpoint disks at `x₁ = 1` overlap
(`r₁ + s₁ = 4 > 3 = dist c₁ c₂`). -/
theorem exists_not_disjoint_xOpenFrustum_witness :
    ∃ (x₀ x₁ : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ s₀ s₁ : ℝ),
      x₀ < x₁ ∧ 0 < r₀ ∧ 0 < r₁ ∧ 0 < s₀ ∧ 0 < s₁ ∧
        r₀ + s₀ < dist c₁ c₂ ∧ dist c₁ c₂ < r₁ + s₁ ∧
        ¬ Disjoint (xOpenFrustum x₀ x₁ c₁ r₀ r₁) (xOpenFrustum x₀ x₁ c₂ s₀ s₁) := by
  have hdist : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] = 3 :=
    dist_fin_two_x_axis (by norm_num)
  refine ⟨0, 1, !₂[0, 0], !₂[3, 0], 1, 2, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, ?_⟩
  rw [disjoint_xOpenFrustum_iff (by norm_num) _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hdist]
  norm_num

/-- Counterexample witness showing why strict endpoint inequality `x₀ < x₁` is required in
`disjoint_xFrustum_iff`: at `x₀ = x₁ = 0`, `xFrustum 0 0 c₁ 0 2` and `xFrustum 0 0 c₂ 0 2` at
distance `1` are disjoint singletons, even though `r₁ + s₁ = 4 > 1`. -/
theorem exists_not_disjoint_xFrustum_eq_endpoints :
    ∃ (x₀ : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ s₀ s₁ : ℝ),
      0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ s₀ ∧ 0 ≤ s₁ ∧
        Disjoint (xFrustum x₀ x₀ c₁ r₀ r₁) (xFrustum x₀ x₀ c₂ s₀ s₁) ∧
        ¬ (r₀ + s₀ < dist c₁ c₂ ∧ r₁ + s₁ < dist c₁ c₂) := by
  have hdist : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 :=
    dist_fin_two_x_axis (by norm_num)
  refine ⟨0, !₂[0, 0], !₂[1, 0], 0, 2, 0, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [disjoint_xFrustum_self_iff 0 _ _ (by norm_num) (by norm_num), hdist]
    norm_num
  · rw [hdist]
    norm_num

end Witnesses

end EuclideanGeometry
