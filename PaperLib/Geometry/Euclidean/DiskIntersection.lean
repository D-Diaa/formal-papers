/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Disk Intersection Geometry and Radial Polar Integration

Planar Lebesgue measure of intersecting closed Euclidean disks in `EuclideanSpace ℝ (Fin 2)` and
planar radial polar-coordinate integration, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Planar disk intersection area and rigid-motion invariance**:
  `PaperLib.EuclideanSpace.diskIntersectionArea` and
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal` measuring
  `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁` intersected with
  `Metric.closedBall (EuclideanSpace.single 0 d) r₂`, with finiteness, nonnegativity,
  radius-exchange and separation-sign symmetries, and exact reduction of
  `Metric.closedBall x r₁ ∩ Metric.closedBall y r₂` for arbitrary centers `x, y` via translation
  and an explicit planar orthogonal linear isometry equivalence.
* **Exact regimes, geometric lens bounds, and regularity**:
  exact containment area `π * (min r₁ r₂) ^ 2` for `0 ≤ d ≤ |r₁ - r₂|`, disjoint vanishing for
  `r₁ + r₂ < d`, universal cap `≤ π * (min r₁ r₂) ^ 2`, inscribed lens disk
  `PaperLib.EuclideanSpace.closedBall_subset_inter_closedBall` yielding lower bound
  `(π / 4) * (r₁ + r₂ - d) ^ 2`, circumscribed coordinate rectangle yielding upper bound
  `2 * min r₁ r₂ * (r₁ + r₂ - d)` for `|r₁ - r₂| ≤ d ≤ r₁ + r₂`, and continuity/measurability
  in `d`.
* **Planar radial polar-coordinate integration**:
  `PaperLib.EuclideanSpace.integral_radial_fin_two`,
  `PaperLib.EuclideanSpace.integrable_radial_fin_two_iff`, and
  `PaperLib.EuclideanSpace.lintegral_radial_fin_two` factoring radial integrals on
  `EuclideanSpace ℝ (Fin 2)` into `2 * π` times the radial integral over `Set.Ioi (0 : ℝ)` with
  weight `r`.

## Main definitions

* `PaperLib.EuclideanSpace.diskIntersectionArea`: extended planar Lebesgue measure of the
  intersection of two closed disks of radii `r₁, r₂` at horizontal separation `d`.
* `PaperLib.EuclideanSpace.diskIntersectionAreaReal`: real-valued planar Lebesgue area of the
  intersection of two closed disks of radii `r₁, r₂` at horizontal separation `d`.

## Main results

* `PaperLib.EuclideanSpace.diskIntersectionArea_def`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_def`,
  `PaperLib.EuclideanSpace.diskIntersectionArea_lt_top`,
  `PaperLib.EuclideanSpace.ofReal_diskIntersectionAreaReal`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_nonneg`,
  `PaperLib.EuclideanSpace.diskIntersectionArea_comm`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_comm`,
  `PaperLib.EuclideanSpace.diskIntersectionArea_neg_dist`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_neg_dist`,
  `PaperLib.EuclideanSpace.volume_closedBall_inter_closedBall`,
  `PaperLib.EuclideanSpace.volumeReal_closedBall_inter_closedBall`.
* `PaperLib.EuclideanSpace.diskIntersectionAreaReal_eq_pi_mul_min_sq_of_le`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_eq_zero_of_lt`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_le_pi_mul_min_sq`,
  `PaperLib.EuclideanSpace.closedBall_subset_inter_closedBall`,
  `PaperLib.EuclideanSpace.pi_div_four_mul_sq_le_diskIntersectionAreaReal`,
  `PaperLib.EuclideanSpace.diskIntersectionAreaReal_le_two_mul_min_mul`,
  `PaperLib.EuclideanSpace.measurable_diskIntersectionArea`,
  `PaperLib.EuclideanSpace.measurable_diskIntersectionAreaReal`,
  `PaperLib.EuclideanSpace.continuous_diskIntersectionAreaReal`.
* `PaperLib.EuclideanSpace.integral_radial_fin_two`,
  `PaperLib.EuclideanSpace.integrable_radial_fin_two_iff`,
  `PaperLib.EuclideanSpace.lintegral_radial_fin_two`.

## References

* S. Li, *Concise formulas for the area and volume of a hyperspherical cap*, Asian J. Math. Stat.
  **4** (2011), 66–70, doi:10.3923/ajms.2011.66.70.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN 0-07-100276-6.
* G. Schechtman and J. Zinn, *On the volume of the intersection of two $L_p^n$ balls*, Proc. Amer.
  Math. Soc. **110** (1990), 217–224, doi:10.2307/2048262.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Encyclopedia of Mathematics and Its
  Applications **44**, Cambridge Univ. Press, 1993, doi:10.1017/cbo9780511526282,
  ISBN 978-0-521-35220-8.

## Tags

disk intersection, Euclidean plane, Lebesgue measure, lens bounds, radial polar integration
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace PaperLib.EuclideanSpace

/-! ### Planar Disk Intersection Area and Rigid-Motion Invariance -/

section DiskIntersectionArea

/-- Extended planar Lebesgue measure of the intersection of two closed disks in
`EuclideanSpace ℝ (Fin 2)` of radii `r₁` and `r₂` whose centers are separated by `d` along the
first coordinate axis. -/
@[expose]
noncomputable def diskIntersectionArea (r₁ r₂ d : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
    Metric.closedBall (EuclideanSpace.single 0 d) r₂)

/-- Real-valued planar Lebesgue area of the intersection of two closed disks in
`EuclideanSpace ℝ (Fin 2)` of radii `r₁` and `r₂` separated by `d` along the first coordinate
axis. -/
@[expose]
noncomputable def diskIntersectionAreaReal (r₁ r₂ d : ℝ) : ℝ :=
  (diskIntersectionArea r₁ r₂ d).toReal

/-- Definitional unfolding of `PaperLib.EuclideanSpace.diskIntersectionArea`. -/
lemma diskIntersectionArea_def (r₁ r₂ d : ℝ) :
    diskIntersectionArea r₁ r₂ d =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
        Metric.closedBall (EuclideanSpace.single 0 d) r₂) :=
  rfl

/-- Definitional unfolding of `PaperLib.EuclideanSpace.diskIntersectionAreaReal`. -/
lemma diskIntersectionAreaReal_def (r₁ r₂ d : ℝ) :
    diskIntersectionAreaReal r₁ r₂ d = (diskIntersectionArea r₁ r₂ d).toReal :=
  rfl

/-- `PaperLib.EuclideanSpace.diskIntersectionArea` is always finite. -/
theorem diskIntersectionArea_lt_top (r₁ r₂ d : ℝ) : diskIntersectionArea r₁ r₂ d < ⊤ :=
  (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top

/-- Lifting `PaperLib.EuclideanSpace.diskIntersectionAreaReal` back to `ℝ≥0∞` recovers
`PaperLib.EuclideanSpace.diskIntersectionArea`. -/
@[simp, grind =]
theorem ofReal_diskIntersectionAreaReal (r₁ r₂ d : ℝ) :
    ENNReal.ofReal (diskIntersectionAreaReal r₁ r₂ d) = diskIntersectionArea r₁ r₂ d :=
  ENNReal.ofReal_toReal (diskIntersectionArea_lt_top r₁ r₂ d).ne

/-- `PaperLib.EuclideanSpace.diskIntersectionAreaReal` is always nonnegative. -/
theorem diskIntersectionAreaReal_nonneg (r₁ r₂ d : ℝ) : 0 ≤ diskIntersectionAreaReal r₁ r₂ d :=
  ENNReal.toReal_nonneg

/-- Radius-exchange symmetry of `PaperLib.EuclideanSpace.diskIntersectionArea`. -/
theorem diskIntersectionArea_comm (r₁ r₂ d : ℝ) :
    diskIntersectionArea r₁ r₂ d = diskIntersectionArea r₂ r₁ d := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ EuclideanSpace.single 0 d + -p
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume (EuclideanSpace.single 0 d)).comp
      (LinearIsometryEquiv.neg ℝ).measurePreserving
  have hm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ ∩
      Metric.closedBall (EuclideanSpace.single 0 d) r₁) :=
    isClosed_closedBall.measurableSet.inter isClosed_closedBall.measurableSet
  have hpre : f ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ ∩
      Metric.closedBall (EuclideanSpace.single 0 d) r₁) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
        Metric.closedBall (EuclideanSpace.single 0 d) r₂ := by
    ext p
    simp only [f, mem_preimage, mem_inter_iff, mem_closedBall, dist_eq_norm, sub_zero,
      ← sub_eq_add_neg, sub_sub_cancel_left]
    rw [norm_sub_rev (EuclideanSpace.single 0 d) p, and_comm, norm_neg]
  rw [diskIntersectionArea_def, diskIntersectionArea_def, ← hpre,
    hf.measure_preimage hm.nullMeasurableSet]

/-- Radius-exchange symmetry of `PaperLib.EuclideanSpace.diskIntersectionAreaReal`. -/
theorem diskIntersectionAreaReal_comm (r₁ r₂ d : ℝ) :
    diskIntersectionAreaReal r₁ r₂ d = diskIntersectionAreaReal r₂ r₁ d := by
  rw [diskIntersectionAreaReal_def, diskIntersectionAreaReal_def, diskIntersectionArea_comm]

private lemma norm_sq_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma norm_single_zero (x : ℝ) :
    ‖(EuclideanSpace.single 0 x : EuclideanSpace ℝ (Fin 2))‖ = |x| := by
  simp [PiLp.norm_single]

private lemma dist_single_zero (x y : ℝ) :
    dist (EuclideanSpace.single 0 x : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 y) = |x - y| := by
  rw [dist_eq_norm, ← PiLp.single_sub, norm_single_zero]

private def reflectFirstAxis :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![-p 0, p 1]
  invFun p := WithLp.toLp 2 ![-p 0, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    have hsq : ‖WithLp.toLp 2 ![-p 0, p 1]‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_fin_two, norm_sq_fin_two]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg p)).mp hsq

/-- Sign symmetry of `PaperLib.EuclideanSpace.diskIntersectionArea` in the signed separation
`d`. -/
@[simp, grind =]
theorem diskIntersectionArea_neg_dist (r₁ r₂ d : ℝ) :
    diskIntersectionArea r₁ r₂ (-d) = diskIntersectionArea r₁ r₂ d := by
  have hm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
      Metric.closedBall (EuclideanSpace.single 0 d) r₂) :=
    isClosed_closedBall.measurableSet.inter isClosed_closedBall.measurableSet
  have hsingle : reflectFirstAxis (EuclideanSpace.single 0 (-d)) = EuclideanSpace.single 0 d := by
    ext i
    fin_cases i <;> simp [reflectFirstAxis]
  have hpre : reflectFirstAxis ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
      Metric.closedBall (EuclideanSpace.single 0 d) r₂) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
        Metric.closedBall (EuclideanSpace.single 0 (-d)) r₂ := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_closedBall]
    rw [← reflectFirstAxis.isometry.dist_eq p 0, reflectFirstAxis.map_zero,
      ← reflectFirstAxis.isometry.dist_eq p (EuclideanSpace.single 0 (-d)), hsingle]
  rw [diskIntersectionArea_def, diskIntersectionArea_def, ← hpre,
    reflectFirstAxis.measurePreserving.measure_preimage hm.nullMeasurableSet]

/-- Sign symmetry of `PaperLib.EuclideanSpace.diskIntersectionAreaReal` in the signed separation
`d`. -/
@[simp, grind =]
theorem diskIntersectionAreaReal_neg_dist (r₁ r₂ d : ℝ) :
    diskIntersectionAreaReal r₁ r₂ (-d) = diskIntersectionAreaReal r₁ r₂ d := by
  rw [diskIntersectionAreaReal_def, diskIntersectionAreaReal_def, diskIntersectionArea_neg_dist]

/-- Explicit 2D orthogonal linear isometry equivalence mapping `v : EuclideanSpace ℝ (Fin 2)` to
`EuclideanSpace.single 0 ‖v‖`. -/
private noncomputable def alignFirstAxis (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let c : ℝ := if v = 0 then 1 else v 0 / ‖v‖
  let s : ℝ := if v = 0 then 0 else v 1 / ‖v‖
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    by_cases hv : v = 0
    · simp [c, s, hv]
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_fin_two v).symm
      simp only [c, s, hv, ↓reduceIte]
      calc (v 0 / ‖v‖) ^ 2 + (v 1 / ‖v‖) ^ 2
          = (v 0 ^ 2 + v 1 ^ 2) / ‖v‖ ^ 2 := by ring
        _ = ‖v‖ ^ 2 / ‖v‖ ^ 2 := by rw [hsq]
        _ = 1 := div_self (pow_ne_zero 2 hnv)
  { toFun := fun p ↦ WithLp.toLp 2 ![c * p 0 + s * p 1, -s * p 0 + c * p 1]
    invFun := fun q ↦ WithLp.toLp 2 ![c * q 0 - s * q 1, s * q 0 + c * q 1]
    left_inv := fun p ↦ by
      ext i
      fin_cases i
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        calc c * (c * p 0 + s * p 1) - s * (-s * p 0 + c * p 1)
            = (c ^ 2 + s ^ 2) * p 0 := by ring
          _ = p 0 := by rw [hcs, one_mul]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        calc s * (c * p 0 + s * p 1) + c * (-s * p 0 + c * p 1)
            = (c ^ 2 + s ^ 2) * p 1 := by ring
          _ = p 1 := by rw [hcs, one_mul]
    right_inv := fun q ↦ by
      ext i
      fin_cases i
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        calc c * (c * q 0 - s * q 1) + s * (s * q 0 + c * q 1)
            = (c ^ 2 + s ^ 2) * q 0 := by ring
          _ = q 0 := by rw [hcs, one_mul]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        calc -s * (c * q 0 - s * q 1) + c * (s * q 0 + c * q 1)
            = (c ^ 2 + s ^ 2) * q 1 := by ring
          _ = q 1 := by rw [hcs, one_mul]
    map_add' := fun p q ↦ by
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := fun a p ↦ by
      ext i
      fin_cases i <;> simp <;> ring
    norm_map' := fun p ↦ by
      have hsq : ‖WithLp.toLp 2 ![c * p 0 + s * p 1, -s * p 0 + c * p 1]‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [norm_sq_fin_two, norm_sq_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (c * p 0 + s * p 1) ^ 2 + (-s * p 0 + c * p 1) ^ 2
            = (c ^ 2 + s ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
          _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hcs, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg p)).mp hsq }

private lemma alignFirstAxis_self (v : EuclideanSpace ℝ (Fin 2)) :
    alignFirstAxis v v = EuclideanSpace.single 0 ‖v‖ := by
  ext i
  fin_cases i
  · change (if v = 0 then (1 : ℝ) else v 0 / ‖v‖) * v 0 +
      (if v = 0 then (0 : ℝ) else v 1 / ‖v‖) * v 1 = (EuclideanSpace.single 0 ‖v‖) 0
    rw [PiLp.single_eq_same]
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_fin_two v).symm
      simp only [hv, ↓reduceIte]
      calc (v 0 / ‖v‖) * v 0 + (v 1 / ‖v‖) * v 1
          = (v 0 ^ 2 + v 1 ^ 2) / ‖v‖ := by ring
        _ = ‖v‖ ^ 2 / ‖v‖ := by rw [hsq]
        _ = ‖v‖ := by field_simp
  · change -(if v = 0 then (0 : ℝ) else v 1 / ‖v‖) * v 0 +
      (if v = 0 then (1 : ℝ) else v 0 / ‖v‖) * v 1 = (EuclideanSpace.single 0 ‖v‖) 1
    rw [PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0)]
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      ring

/-- **Euclidean rigid-motion invariance of planar disk intersection area**: for any two centers
`x, y : EuclideanSpace ℝ (Fin 2)` and any radii `r₁, r₂ : ℝ`, the planar Lebesgue measure of
`Metric.closedBall x r₁ ∩ Metric.closedBall y r₂` equals
`PaperLib.EuclideanSpace.diskIntersectionArea r₁ r₂ (dist x y)`. -/
theorem volume_closedBall_inter_closedBall (x y : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    volume (Metric.closedBall x r₁ ∩ Metric.closedBall y r₂) =
      diskIntersectionArea r₁ r₂ (dist x y) := by
  let R := alignFirstAxis (y - x)
  have hm₁ : MeasurableSet (Metric.closedBall x r₁ ∩ Metric.closedBall y r₂) :=
    isClosed_closedBall.measurableSet.inter isClosed_closedBall.measurableSet
  have hm₂ : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
      Metric.closedBall (y - x) r₂) :=
    isClosed_closedBall.measurableSet.inter isClosed_closedBall.measurableSet
  have htr : (fun q : EuclideanSpace ℝ (Fin 2) ↦ q + x) ⁻¹'
      (Metric.closedBall x r₁ ∩ Metric.closedBall y r₂) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩ Metric.closedBall (y - x) r₂ := by
    ext q
    simp only [mem_preimage, mem_inter_iff, mem_closedBall, dist_zero_right]
    rw [dist_eq_norm, add_sub_cancel_right, dist_eq_norm, dist_eq_norm,
      show q + x - y = q - (y - x) by abel]
  have hrot : R.symm ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
      Metric.closedBall (y - x) r₂) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
        Metric.closedBall (EuclideanSpace.single 0 (dist x y)) r₂ := by
    ext q
    have h1 : dist (R.symm q) 0 = dist q 0 := by
      rw [← R.symm.map_zero]
      simp
    have h2 : dist (R.symm q) (y - x) = dist q (EuclideanSpace.single 0 (dist x y)) := by
      rw [← R.symm_apply_apply (y - x), R.symm.isometry.dist_eq, alignFirstAxis_self]
      simp [dist_eq_norm']
    simp only [mem_preimage, mem_inter_iff, mem_closedBall, h1, h2]
  rw [diskIntersectionArea_def, ← hrot,
    R.symm.measurePreserving.measure_preimage hm₂.nullMeasurableSet, ← htr,
    (measurePreserving_add_right volume x).measure_preimage hm₁.nullMeasurableSet]

/-- Real-valued Euclidean rigid-motion invariance of planar disk intersection area. -/
theorem volumeReal_closedBall_inter_closedBall (x y : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    volume.real (Metric.closedBall x r₁ ∩ Metric.closedBall y r₂) =
      diskIntersectionAreaReal r₁ r₂ (dist x y) := by
  rw [Measure.real_def, volume_closedBall_inter_closedBall, diskIntersectionAreaReal_def]

end DiskIntersectionArea

/-! ### Exact Regimes, Geometric Lens Bounds, and Regularity -/

section DiskIntersectionBounds

private lemma volume_real_closedBall_fin_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  rw [Measure.real_def, InnerProductSpace.volume_closedBall_of_dim_even
    (k := 1) (by rw [finrank_euclideanSpace_fin]) c r]
  simp [hr, Real.pi_pos.le, mul_comm]

/-- Vanishing of `PaperLib.EuclideanSpace.diskIntersectionArea` when the first radius is `0`. -/
@[simp, grind =]
theorem diskIntersectionArea_zero_left (r₂ d : ℝ) : diskIntersectionArea 0 r₂ d = 0 :=
  le_antisymm ((measure_mono inter_subset_left).trans (by simp)) bot_le

/-- Vanishing of `PaperLib.EuclideanSpace.diskIntersectionArea` when the second radius is `0`. -/
@[simp, grind =]
theorem diskIntersectionArea_zero_right (r₁ d : ℝ) : diskIntersectionArea r₁ 0 d = 0 := by
  rw [diskIntersectionArea_comm, diskIntersectionArea_zero_left]

/-- Vanishing of `PaperLib.EuclideanSpace.diskIntersectionAreaReal` when the first radius is
`0`. -/
@[simp, grind =]
theorem diskIntersectionAreaReal_zero_left (r₂ d : ℝ) : diskIntersectionAreaReal 0 r₂ d = 0 := by
  simp [diskIntersectionAreaReal_def]

/-- Vanishing of `PaperLib.EuclideanSpace.diskIntersectionAreaReal` when the second radius is
`0`. -/
@[simp, grind =]
theorem diskIntersectionAreaReal_zero_right (r₁ d : ℝ) : diskIntersectionAreaReal r₁ 0 d = 0 := by
  simp [diskIntersectionAreaReal_def]

/-- **Exact containment value**: when `0 ≤ r₁`, `0 ≤ r₂`, and `0 ≤ d ≤ |r₁ - r₂|`, one disk lies
inside the other and `diskIntersectionAreaReal r₁ r₂ d = Real.pi * (min r₁ r₂) ^ 2`. -/
theorem diskIntersectionAreaReal_eq_pi_mul_min_sq_of_le {r₁ r₂ d : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₀ : 0 ≤ d) (hd : d ≤ |r₁ - r₂|) :
    diskIntersectionAreaReal r₁ r₂ d = Real.pi * (min r₁ r₂) ^ 2 := by
  wlog hr : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [diskIntersectionAreaReal_comm, min_comm]
    exact this hr₂ hr₁ (by rwa [abs_sub_comm]) (le_of_not_ge hr)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ⊆
      Metric.closedBall (EuclideanSpace.single 0 d) r₂ := by
    intro p hp
    rw [mem_closedBall] at hp ⊢
    have hdist0 : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 d) = d := by
      rw [dist_zero_left, norm_single_zero, abs_of_nonneg hd₀]
    have habs : |r₁ - r₂| = r₂ - r₁ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
    calc dist p (EuclideanSpace.single 0 d)
        ≤ dist p 0 + dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 d) :=
          dist_triangle p 0 (EuclideanSpace.single 0 d)
      _ ≤ r₁ + d := add_le_add hp hdist0.le
      _ ≤ r₂ := by linarith
  rw [diskIntersectionAreaReal_def, diskIntersectionArea_def, inter_eq_left.mpr hsub,
    ← Measure.real_def, volume_real_closedBall_fin_two 0 hr₁, min_eq_left hr]

/-- **Exact disjoint value**: when `r₁ + r₂ < d`, the two closed disks are disjoint and
`diskIntersectionAreaReal r₁ r₂ d = 0`. -/
theorem diskIntersectionAreaReal_eq_zero_of_lt {r₁ r₂ d : ℝ} (hd : r₁ + r₂ < d) :
    diskIntersectionAreaReal r₁ r₂ d = 0 := by
  have hempty : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
      Metric.closedBall (EuclideanSpace.single 0 d) r₂ = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false, not_and]
    intro hp₁ hp₂
    have hdist0 : d ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 d) := by
      rw [dist_zero_left, norm_single_zero]
      exact le_abs_self d
    have htri : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 d) ≤ r₁ + r₂ := by
      calc dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 d)
          ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) p + dist p (EuclideanSpace.single 0 d) :=
            dist_triangle _ _ _
        _ ≤ r₁ + r₂ := add_le_add (by simpa [dist_comm] using hp₁) hp₂
    linarith
  rw [diskIntersectionAreaReal_def, diskIntersectionArea_def, hempty, measure_empty,
    ENNReal.toReal_zero]

/-- **Universal disk intersection area upper bound**: for all `r₁, r₂, d : ℝ`,
`diskIntersectionAreaReal r₁ r₂ d ≤ Real.pi * (min r₁ r₂) ^ 2`. -/
theorem diskIntersectionAreaReal_le_pi_mul_min_sq (r₁ r₂ d : ℝ) :
    diskIntersectionAreaReal r₁ r₂ d ≤ Real.pi * (min r₁ r₂) ^ 2 := by
  wlog hr : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [diskIntersectionAreaReal_comm, min_comm]
    exact this r₂ r₁ (le_of_not_ge hr)
  rw [min_eq_left hr]
  rcases lt_or_ge r₁ 0 with hr₁ | hr₁
  · have hempty : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ = ∅ :=
      Metric.closedBall_eq_empty.mpr hr₁
    rw [diskIntersectionAreaReal_def, diskIntersectionArea_def, hempty, empty_inter, measure_empty,
      ENNReal.toReal_zero]
    positivity
  · rw [diskIntersectionAreaReal_def, diskIntersectionArea_def, ← Measure.real_def,
      ← volume_real_closedBall_fin_two 0 hr₁]
    exact measureReal_mono inter_subset_left measure_closedBall_lt_top.ne

/-- **Inscribed lens disk**: when `|r₁ - r₂| ≤ d`, the closed disk centered at
`EuclideanSpace.single 0 ((r₁ - r₂ + d) / 2)` of radius `(r₁ + r₂ - d) / 2` is contained in the
intersection of the two closed disks. -/
theorem closedBall_subset_inter_closedBall {r₁ r₂ d : ℝ} (hd : |r₁ - r₂| ≤ d) :
    Metric.closedBall (EuclideanSpace.single 0 ((r₁ - r₂ + d) / 2)) ((r₁ + r₂ - d) / 2) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
        Metric.closedBall (EuclideanSpace.single 0 d) r₂ := by
  intro p hp
  rw [mem_closedBall] at hp
  have habs := abs_le.mp hd
  have hc0_nonneg : 0 ≤ (r₁ - r₂ + d) / 2 := by linarith
  have hcd_nonpos : (r₁ - r₂ + d) / 2 - d ≤ 0 := by linarith
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((r₁ - r₂ + d) / 2)
  have hc0 : dist c 0 = (r₁ - r₂ + d) / 2 := by
    rw [dist_zero_right, norm_single_zero, abs_of_nonneg hc0_nonneg]
  have hcd : dist c (EuclideanSpace.single 0 d) = (d + r₂ - r₁) / 2 := by
    rw [dist_single_zero, abs_of_nonpos hcd_nonpos]
    ring
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall]
    calc dist p 0
        ≤ dist p c + dist c 0 := dist_triangle p c 0
      _ ≤ (r₁ + r₂ - d) / 2 + (r₁ - r₂ + d) / 2 := add_le_add hp hc0.le
      _ = r₁ := by ring
  · rw [mem_closedBall]
    calc dist p (EuclideanSpace.single 0 d)
        ≤ dist p c + dist c (EuclideanSpace.single 0 d) :=
          dist_triangle p c (EuclideanSpace.single 0 d)
      _ ≤ (r₁ + r₂ - d) / 2 + (d + r₂ - r₁) / 2 := add_le_add hp hcd.le
      _ = r₂ := by ring

/-- **Geometric lens lower bound**: when `|r₁ - r₂| ≤ d` and `d ≤ r₁ + r₂`,
`(Real.pi / 4) * (r₁ + r₂ - d) ^ 2 ≤ diskIntersectionAreaReal r₁ r₂ d`. -/
theorem pi_div_four_mul_sq_le_diskIntersectionAreaReal {r₁ r₂ d : ℝ}
    (hd₁ : |r₁ - r₂| ≤ d) (hd₂ : d ≤ r₁ + r₂) :
    (Real.pi / 4) * (r₁ + r₂ - d) ^ 2 ≤ diskIntersectionAreaReal r₁ r₂ d := by
  have hrad : 0 ≤ (r₁ + r₂ - d) / 2 := by linarith
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((r₁ - r₂ + d) / 2)
  have hvol : volume.real (Metric.closedBall c ((r₁ + r₂ - d) / 2)) =
      (Real.pi / 4) * (r₁ + r₂ - d) ^ 2 := by
    rw [volume_real_closedBall_fin_two c hrad]
    ring
  rw [← hvol, diskIntersectionAreaReal_def, diskIntersectionArea_def, ← Measure.real_def]
  exact measureReal_mono (closedBall_subset_inter_closedBall hd₁)
    (diskIntersectionArea_lt_top r₁ r₂ d).ne

private def planarCoordEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planarCoordEquiv :
    MeasurePreserving planarCoordEquiv volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- **Geometric lens upper bound via circumscribed coordinate rectangle**: when `|r₁ - r₂| ≤ d`
and `d ≤ r₁ + r₂`, the disk intersection is contained in `[d - r₂, r₁] × [-min r₁ r₂, min r₁ r₂]`
and satisfies `diskIntersectionAreaReal r₁ r₂ d ≤ 2 * min r₁ r₂ * (r₁ + r₂ - d)`. -/
theorem diskIntersectionAreaReal_le_two_mul_min_mul {r₁ r₂ d : ℝ}
    (hd₁ : |r₁ - r₂| ≤ d) (hd₂ : d ≤ r₁ + r₂) :
    diskIntersectionAreaReal r₁ r₂ d ≤ 2 * min r₁ r₂ * (r₁ + r₂ - d) := by
  have habs := abs_le.mp hd₁
  have hr₁ : 0 ≤ r₁ := by linarith
  have hr₂ : 0 ≤ r₂ := by linarith
  let rect : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (d - r₂) r₁ ∧ p 1 ∈ Set.Icc (-min r₁ r₂) (min r₁ r₂)}
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ∩
      Metric.closedBall (EuclideanSpace.single 0 d) r₂ ⊆ rect := by
    intro p hp
    rcases hp with ⟨hp₁, hp₂⟩
    rw [mem_closedBall, dist_zero_right] at hp₁
    rw [mem_closedBall, dist_eq_norm] at hp₂
    have hsq₁ : p 0 ^ 2 + p 1 ^ 2 ≤ r₁ ^ 2 := by
      rw [← norm_sq_fin_two]
      exact (sq_le_sq₀ (norm_nonneg p) hr₁).mpr hp₁
    have hsq₂ : (p 0 - d) ^ 2 + p 1 ^ 2 ≤ r₂ ^ 2 := by
      have hcoord : ‖p - EuclideanSpace.single 0 d‖ ^ 2 = (p 0 - d) ^ 2 + p 1 ^ 2 := by
        rw [norm_sq_fin_two]
        simp
      rw [← hcoord]
      exact (sq_le_sq₀ (norm_nonneg _) hr₂).mpr hp₂
    have hp0_le : p 0 ≤ r₁ := by
      have h0sq : p 0 ^ 2 ≤ r₁ ^ 2 := by linarith [sq_nonneg (p 1)]
      exact (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hr₁).mp (by simpa [sq_abs] using h0sq))).2
    have hd_sub_le : d - r₂ ≤ p 0 := by
      have h0sq : (p 0 - d) ^ 2 ≤ r₂ ^ 2 := by linarith [sq_nonneg (p 1)]
      have habs0 := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hr₂).mp (by simpa [sq_abs] using h0sq))
      linarith
    have hp1_le₁ : |p 1| ≤ r₁ := by
      have h1sq : p 1 ^ 2 ≤ r₁ ^ 2 := by linarith [sq_nonneg (p 0)]
      exact (sq_le_sq₀ (abs_nonneg _) hr₁).mp (by simpa [sq_abs] using h1sq)
    have hp1_le₂ : |p 1| ≤ r₂ := by
      have h1sq : p 1 ^ 2 ≤ r₂ ^ 2 := by linarith [sq_nonneg (p 0 - d)]
      exact (sq_le_sq₀ (abs_nonneg _) hr₂).mp (by simpa [sq_abs] using h1sq)
    exact ⟨⟨hd_sub_le, hp0_le⟩, abs_le.mp (le_min hp1_le₁ hp1_le₂)⟩
  have hpre : rect =
      planarCoordEquiv ⁻¹' (Set.Icc (d - r₂) r₁ ×ˢ Set.Icc (-min r₁ r₂) (min r₁ r₂)) := by
    ext p
    rfl
  have hrect_vol : volume rect =
      ENNReal.ofReal (r₁ + r₂ - d) * ENNReal.ofReal (2 * min r₁ r₂) := by
    rw [hpre, volume_preserving_planarCoordEquiv.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    congr 2 <;> ring
  have hrect_ne_top : volume rect ≠ ⊤ := by
    rw [hrect_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hrect_real : volume.real rect = 2 * min r₁ r₂ * (r₁ + r₂ - d) := by
    have hmin_nn : 0 ≤ min r₁ r₂ := le_min hr₁ hr₂
    rw [Measure.real_def, hrect_vol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), mul_comm]
  rw [← hrect_real, diskIntersectionAreaReal_def, diskIntersectionArea_def, ← Measure.real_def]
  exact measureReal_mono hsub hrect_ne_top

/-- Continuity of `d ↦ diskIntersectionAreaReal r₁ r₂ d` in the separation parameter `d`. -/
@[fun_prop]
theorem continuous_diskIntersectionAreaReal (r₁ r₂ : ℝ) :
    Continuous (diskIntersectionAreaReal r₁ r₂) := by
  rw [continuous_iff_seqContinuous]
  intro u d₀ hu
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 r₁
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun d ↦
    (B₁ ∩ Metric.closedBall (EuclideanSpace.single 0 d) r₂).indicator 1
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := B₁.indicator 1
  have hS : ∀ d : ℝ, MeasurableSet (B₁ ∩ Metric.closedBall (EuclideanSpace.single 0 d) r₂) :=
    fun d ↦ isClosed_closedBall.measurableSet.inter isClosed_closedBall.measurableSet
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F (u n)) volume := fun n ↦
    aestronglyMeasurable_const.indicator (hS (u n))
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hbound_le : ∀ n : ℕ, ∀ᵐ p ∂volume, ‖F (u n) p‖ ≤ bound p := by
    intro n
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp₁ : p ∈ B₁
    · simp only [bound, Set.indicator_of_mem hp₁, Pi.one_apply]
      by_cases hp₂ : p ∈ Metric.closedBall (EuclideanSpace.single 0 (u n)) r₂ <;>
        simp [F, hp₁, hp₂]
    · simp [F, bound, hp₁]
  have hsingle : Continuous (fun d : ℝ ↦ (EuclideanSpace.single 0 d : EuclideanSpace ℝ (Fin 2))) :=
    Isometry.continuous fun d₁ d₂ ↦ by simp only [edist_dist, dist_single_zero, Real.dist_eq]
  have hae : ∀ᵐ p ∂volume, Tendsto (fun n ↦ F (u n) p) atTop (𝓝 (F d₀ p)) := by
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere (EuclideanSpace.single 0 d₀) r₂
    have hnull : S₀ᶜ ∈ ae volume := mem_ae_iff.mpr (by
      simpa [S₀] using Measure.addHaar_sphere volume (EuclideanSpace.single 0 d₀) r₂)
    filter_upwards [hnull] with p hp
    have hne : dist p (EuclideanSpace.single 0 d₀) ≠ r₂ := Metric.mem_sphere.not.mp hp
    have hdist_tendsto : Tendsto (fun n ↦ dist p (EuclideanSpace.single 0 (u n))) atTop
        (𝓝 (dist p (EuclideanSpace.single 0 d₀))) :=
      (continuous_const.dist hsingle).continuousAt.tendsto.comp hu
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ n in atTop, dist p (EuclideanSpace.single 0 (u n)) < r₂ :=
        hdist_tendsto.eventually (Iio_mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hmem₀ : p ∈ Metric.closedBall (EuclideanSpace.single 0 d₀) r₂ :=
        Metric.mem_closedBall.mpr hlt.le
      have hmemₙ : p ∈ Metric.closedBall (EuclideanSpace.single 0 (u n)) r₂ :=
        Metric.mem_closedBall.mpr hn.le
      by_cases hp₁ : p ∈ B₁ <;> simp [F, hp₁, hmem₀, hmemₙ]
    · have hev : ∀ᶠ n in atTop, r₂ < dist p (EuclideanSpace.single 0 (u n)) :=
        hdist_tendsto.eventually (Ioi_mem_nhds hgt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hnot₀ : p ∉ Metric.closedBall (EuclideanSpace.single 0 d₀) r₂ :=
        fun h ↦ not_lt_of_ge (Metric.mem_closedBall.mp h) hgt
      have hnotₙ : p ∉ Metric.closedBall (EuclideanSpace.single 0 (u n)) r₂ :=
        fun h ↦ not_lt_of_ge (Metric.mem_closedBall.mp h) hn
      simp [F, hnot₀, hnotₙ]
  have hint_eq : ∀ d : ℝ, ∫ p, F d p = diskIntersectionAreaReal r₁ r₂ d := by
    intro d
    rw [integral_indicator_one (hS d), diskIntersectionAreaReal_def, diskIntersectionArea_def,
      Measure.real_def]
  simpa only [Function.comp_def, hint_eq] using
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hbound_le hae

/-- Borel measurability of `d ↦ diskIntersectionAreaReal r₁ r₂ d`. -/
@[fun_prop]
theorem measurable_diskIntersectionAreaReal (r₁ r₂ : ℝ) :
    Measurable (diskIntersectionAreaReal r₁ r₂) :=
  (continuous_diskIntersectionAreaReal r₁ r₂).measurable

/-- Borel measurability of `d ↦ diskIntersectionArea r₁ r₂ d`. -/
@[fun_prop]
theorem measurable_diskIntersectionArea (r₁ r₂ : ℝ) :
    Measurable (diskIntersectionArea r₁ r₂) := by
  have heq : diskIntersectionArea r₁ r₂ =
      fun d ↦ ENNReal.ofReal (diskIntersectionAreaReal r₁ r₂ d) :=
    funext fun d ↦ (ofReal_diskIntersectionAreaReal r₁ r₂ d).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (measurable_diskIntersectionAreaReal r₁ r₂)

end DiskIntersectionBounds

/-! ### Planar Radial Polar-Coordinate Integration -/

section PlanarRadialPolar

/-- **Planar radial polar-coordinate Bochner integral**: for any `f : ℝ → ℝ`,
`∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖ = (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * f r`. -/
theorem integral_radial_fin_two (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖ =
      (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * f r := by
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real_def, InnerProductSpace.volume_ball_of_dim_even
      (k := 1) (by rw [finrank_euclideanSpace_fin]) (0 : EuclideanSpace ℝ (Fin 2)) 1]
    simp [Real.pi_pos.le]
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) f,
    finrank_euclideanSpace_fin, hball]
  simp [smul_eq_mul, mul_assoc]

/-- **Planar radial polar-coordinate integrability equivalence**: `fun x ↦ f ‖x‖` is integrable
on `EuclideanSpace ℝ (Fin 2)` if and only if `fun r ↦ r * f r` is integrable on `Set.Ioi 0`. -/
theorem integrable_radial_fin_two_iff (f : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖) ↔
      IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi 0) := by
  simpa [finrank_euclideanSpace_fin, smul_eq_mul] using
    integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) (f := f)

/-- **Planar radial polar-coordinate `lintegral`**: for any measurable `g : ℝ → ℝ≥0∞`,
`∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g r`. -/
theorem lintegral_radial_fin_two {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hsphere : (volume : Measure E).toSphere Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      InnerProductSpace.volume_ball_of_dim_even (k := 1) (by rw [finrank_euclideanSpace_fin])
        (0 : E) 1]
    simp [ENNReal.ofReal_mul]
  calc ∫⁻ x : E, g ‖x‖
      = ∫⁻ x : ({(0 : E)}ᶜ : Set E), g ‖x.1‖ ∂(volume.comap Subtype.val) := by
          rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl (fun x ↦ g ‖x‖),
            restrict_compl_singleton]
    _ = ∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ), g p.2.1
          ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (2 - 1))) := by
          simpa [E, finrank_euclideanSpace_fin, Function.comp_def,
            homeomorphUnitSphereProd_apply_snd_coe] using
            (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
              (Homeomorph.measurableEmbedding _)
              (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ g p.2.1)
    _ = (volume : Measure E).toSphere Set.univ *
          ∫⁻ r : Set.Ioi (0 : ℝ), g r.1 ∂(Measure.volumeIoiPow 1) := by
          have hm : Measurable fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ g p.2.1 :=
            hg.comp (measurable_subtype_coe.comp measurable_snd)
          rw [lintegral_prod (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ g p.2.1)
            hm.aemeasurable]
          simp [lintegral_const, mul_comm]
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
          rw [hsphere]
          congr 1
          have hw : Measurable fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ 1) :=
            ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 1)
          have hg' : Measurable fun r : Set.Ioi (0 : ℝ) ↦ g r.1 := hg.comp measurable_subtype_coe
          rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hw hg']
          simpa only [Pi.mul_apply, pow_one] using lintegral_subtype_comap measurableSet_Ioi
            (fun r : ℝ ↦ ENNReal.ofReal r * g r)

end PlanarRadialPolar

end PaperLib.EuclideanSpace
