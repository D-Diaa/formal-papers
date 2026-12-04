module

public import PaperLib.Geometry.Sphere.LambertProjection.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lambert Preimages of Spherical Cap Boundaries: Parametrization and Variation

This module parametrizes Lambert preimages of spherical cap boundaries `∂C(w, t)` in height
coordinate `z = 1 - 2y ∈ (-1, 1)` and analyzes the angular branch function `lambertCapAngle`,
proving continuity up to endpoints, explicit first and second derivatives, and the total variation
bound `eVariationOn (lambertCapAngle w.1 t) [z_min, z_max] ≤ ENNReal.ofReal (1 / 2)`.

## Main declarations

- `Geometry.Sphere.sphericalCapBoundary`, `Geometry.Sphere.lambertCapRadius`,
  `Geometry.Sphere.lambertZMin`, `Geometry.Sphere.lambertZMax`, `Geometry.Sphere.lambertCapQuad`,
  `Geometry.Sphere.lambertCapCos`, `Geometry.Sphere.lambertCapAngle`,
  `Geometry.Sphere.lambertCapAngleDeriv`, `Geometry.Sphere.lambertCapSecondDerivPoly`,
  `Geometry.Sphere.lambertAzimuth`, `Geometry.Sphere.lambertHorizontalBranch`,
  `Geometry.Sphere.lambertBranchPlus`, `Geometry.Sphere.lambertBranchMinus`: cap-boundary
  parametrization and differential invariants.
- `Geometry.Sphere.preimage_sphericalCapBoundary_of_radius_zero`,
  `Geometry.Sphere.mem_preimage_sphericalCapBoundary_iff_of_radius_pos`: exact preimage formulas.
- `Geometry.Sphere.continuousOn_lambertCapAngle`, `Geometry.Sphere.hasDerivAt_lambertCapAngle`,
  `Geometry.Sphere.hasDerivAt_lambertCapAngleDeriv`,
  `Geometry.Sphere.eVariationOn_lambertCapAngle_le`: continuity, derivatives, and total variation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace

namespace Geometry.Sphere

private lemma sphere_fin3_coord_sq_sum (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
  simpa [Real.norm_eq_abs, sq_abs] using hn

/-! ### 3. Spherical Cap Boundaries, Branches, Derivatives, and Total Variation -/

/-- Spherical cap boundary `∂C(w, t) = {x ∈ S² | ⟪(x : ℝ³), (w : ℝ³)⟫ = t}`. -/
def sphericalCapBoundary (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | ⟪(x : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ = t}

theorem sphericalCapBoundary_def (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    sphericalCapBoundary w t = {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ = t} := rfl

@[simp, grind =]
theorem mem_sphericalCapBoundary_iff {w x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ} :
    x ∈ sphericalCapBoundary w t ↔
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ = t := Iff.rfl

theorem isClosed_sphericalCapBoundary (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    IsClosed (sphericalCapBoundary w t) :=
  isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const

/-- Horizontal projection radius `√(w₀² + w₁²)` of a direction vector `w ∈ ℝ³`. -/
def lambertCapRadius (w : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)

/-- Lower vertical height endpoint `t w₂ - lambertCapRadius w · √(1 - t²)` of `∂C(w, t)`. -/
def lambertZMin (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  t * w 2 - lambertCapRadius w * Real.sqrt (1 - t ^ 2)

/-- Upper vertical height endpoint `t w₂ + lambertCapRadius w · √(1 - t²)` of `∂C(w, t)`. -/
def lambertZMax (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  t * w 2 + lambertCapRadius w * Real.sqrt (1 - t ^ 2)

/-- Discriminant quadratic `lambertCapRadius w ^ 2 - t² + 2 t w₂ z - z²` in height `z`. -/
def lambertCapQuad (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) : ℝ :=
  lambertCapRadius w ^ 2 - t ^ 2 + 2 * t * w 2 * z - z ^ 2

/-- Cosine ratio `(t - w₂ z) / (lambertCapRadius w · √(1 - z²))` along `∂C(w, t)` at height `z`. -/
def lambertCapCos (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) : ℝ :=
  (t - w 2 * z) / (lambertCapRadius w * Real.sqrt (1 - z ^ 2))

/-- Normalized azimuthal half-width `(1 / (2π)) arccos (lambertCapCos w t z)` at height `z`. -/
def lambertCapAngle (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.arccos (lambertCapCos w t z)

/-- First derivative `-(t z - w₂) / (2π (1 - z²) √(lambertCapQuad w t z))` of `lambertCapAngle`. -/
def lambertCapAngleDeriv (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) : ℝ :=
  -(t * z - w 2) / (2 * Real.pi * (1 - z ^ 2) * Real.sqrt (lambertCapQuad w t z))

/-- Quartic numerator polynomial governing the second derivative of `lambertCapAngle w t`. -/
def lambertCapSecondDerivPoly (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 * t) * Polynomial.X ^ 4 -
    Polynomial.C (3 * w 2 * (1 + t ^ 2)) * Polynomial.X ^ 3 +
    Polynomial.C (t * (t ^ 2 + 6 * w 2 ^ 2 - 1)) * Polynomial.X ^ 2 +
    Polynomial.C (w 2 * (3 - 2 * w 2 ^ 2 - 3 * t ^ 2)) * Polynomial.X +
    Polynomial.C (t * (t ^ 2 - 1))

@[simp]
theorem lambertCapSecondDerivPoly_eval (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) :
    (lambertCapSecondDerivPoly w t).eval z =
      2 * t * z ^ 4 - 3 * w 2 * (1 + t ^ 2) * z ^ 3 + t * (t ^ 2 + 6 * w 2 ^ 2 - 1) * z ^ 2 +
        w 2 * (3 - 2 * w 2 ^ 2 - 3 * t ^ 2) * z + t * (t ^ 2 - 1) := by
  simp [lambertCapSecondDerivPoly]

/-- Normalized azimuth `lambertInvRaw w 0 ∈ [0, 1)` of a unit vector `w ∈ S²`. -/
def lambertAzimuth (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := lambertInvRaw w 0

/-- Horizontal segment parametrization `s ↦ (s, (1 - t / w₂) / 2)` for polar cap boundaries. -/
def lambertHorizontalBranch (w : EuclideanSpace ℝ (Fin 3)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s, (1 - t / w 2) / 2]

/-- Upper azimuthal branch `z ↦ (lambertAzimuth w + lambertCapAngle w.1 t z, (1 - z) / 2)`. -/
def lambertBranchPlus (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![lambertAzimuth w + lambertCapAngle w.1 t z, (1 - z) / 2]

/-- Lower azimuthal branch `z ↦ (lambertAzimuth w - lambertCapAngle w.1 t z, (1 - z) / 2)`. -/
def lambertBranchMinus (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![lambertAzimuth w - lambertCapAngle w.1 t z, (1 - z) / 2]

@[simp, grind =]
theorem lambertHorizontalBranch_apply_zero (w : EuclideanSpace ℝ (Fin 3)) (t s : ℝ) :
    lambertHorizontalBranch w t s 0 = s := rfl

@[simp, grind =]
theorem lambertHorizontalBranch_apply_one (w : EuclideanSpace ℝ (Fin 3)) (t s : ℝ) :
    lambertHorizontalBranch w t s 1 = (1 - t / w 2) / 2 := rfl

@[simp, grind =]
theorem lambertBranchPlus_apply_zero (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertBranchPlus w t z 0 = lambertAzimuth w + lambertCapAngle w.1 t z := rfl

@[simp, grind =]
theorem lambertBranchPlus_apply_one (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertBranchPlus w t z 1 = (1 - z) / 2 := rfl

@[simp, grind =]
theorem lambertBranchMinus_apply_zero (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertBranchMinus w t z 0 = lambertAzimuth w - lambertCapAngle w.1 t z := rfl

@[simp, grind =]
theorem lambertBranchMinus_apply_one (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertBranchMinus w t z 1 = (1 - z) / 2 := rfl

theorem lambertCapRadius_def (w : EuclideanSpace ℝ (Fin 3)) :
    lambertCapRadius w = Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := rfl

theorem lambertZMin_def (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lambertZMin w t = t * w 2 - lambertCapRadius w * Real.sqrt (1 - t ^ 2) := rfl

theorem lambertZMax_def (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lambertZMax w t = t * w 2 + lambertCapRadius w * Real.sqrt (1 - t ^ 2) := rfl

theorem lambertCapQuad_def (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) :
    lambertCapQuad w t z = lambertCapRadius w ^ 2 - t ^ 2 + 2 * t * w 2 * z - z ^ 2 := rfl

theorem lambertCapCos_def (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) :
    lambertCapCos w t z = (t - w 2 * z) / (lambertCapRadius w * Real.sqrt (1 - z ^ 2)) := rfl

theorem lambertCapAngle_def (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) :
    lambertCapAngle w t z = (1 / (2 * Real.pi)) * Real.arccos (lambertCapCos w t z) := rfl

theorem lambertCapAngleDeriv_def (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) :
    lambertCapAngleDeriv w t z =
      -(t * z - w 2) / (2 * Real.pi * (1 - z ^ 2) * Real.sqrt (lambertCapQuad w t z)) := rfl

theorem lambertCapSecondDerivPoly_def (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lambertCapSecondDerivPoly w t =
      Polynomial.C (2 * t) * Polynomial.X ^ 4 -
        Polynomial.C (3 * w 2 * (1 + t ^ 2)) * Polynomial.X ^ 3 +
        Polynomial.C (t * (t ^ 2 + 6 * w 2 ^ 2 - 1)) * Polynomial.X ^ 2 +
        Polynomial.C (w 2 * (3 - 2 * w 2 ^ 2 - 3 * t ^ 2)) * Polynomial.X +
        Polynomial.C (t * (t ^ 2 - 1)) := rfl

theorem lambertCapSecondDerivPoly_coeff_four (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (lambertCapSecondDerivPoly w t).coeff 4 = 2 * t := by
  simp only [lambertCapSecondDerivPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

theorem lambertCapSecondDerivPoly_natDegree_le (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (lambertCapSecondDerivPoly w t).natDegree ≤ 4 := by
  rw [lambertCapSecondDerivPoly]; compute_degree!

theorem lambertCapSecondDerivPoly_neg (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lambertCapSecondDerivPoly (-w) (-t) = -lambertCapSecondDerivPoly w t := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun z _ ↦ ?_)
  simp only [mem_ofPred_eq, Polynomial.eval_neg, lambertCapSecondDerivPoly_eval,
    PiLp.neg_apply]; ring

theorem lambertAzimuth_def (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lambertAzimuth w = lambertInvRaw w 0 := rfl

theorem lambertHorizontalBranch_def (w : EuclideanSpace ℝ (Fin 3)) (t s : ℝ) :
    lambertHorizontalBranch w t s = WithLp.toLp 2 ![s, (1 - t / w 2) / 2] := rfl

theorem lambertBranchPlus_def (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertBranchPlus w t z =
      WithLp.toLp 2 ![lambertAzimuth w + lambertCapAngle w.1 t z, (1 - z) / 2] := rfl

theorem lambertBranchMinus_def (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertBranchMinus w t z =
      WithLp.toLp 2 ![lambertAzimuth w - lambertCapAngle w.1 t z, (1 - z) / 2] := rfl

theorem lambertCapRadius_nonneg (w : EuclideanSpace ℝ (Fin 3)) : 0 ≤ lambertCapRadius w :=
  Real.sqrt_nonneg _

theorem lambertCapRadius_sq (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lambertCapRadius w.1 ^ 2 = 1 - w.1 2 ^ 2 := by
  rw [lambertCapRadius, Real.sq_sqrt (by positivity)]; linarith [sphere_fin3_coord_sq_sum w]

theorem lambertZMin_lt_lambertZMax {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    lambertZMin w.1 t < lambertZMax w.1 t := by
  have hs : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  rw [lambertZMin, lambertZMax]; linarith [mul_pos hr hs]

private lemma zMin_zMax_circle_id (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    lambertZMin w.1 t ^ 2 + (t * lambertCapRadius w.1 + w.1 2 * Real.sqrt (1 - t ^ 2)) ^ 2 = 1 ∧
    lambertZMax w.1 t ^ 2 + (t * lambertCapRadius w.1 - w.1 2 * Real.sqrt (1 - t ^ 2)) ^ 2 = 1 := by
  have h1 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have h2 := lambertCapRadius_sq w
  constructor <;> · simp only [lambertZMin, lambertZMax]
                    linear_combination (w.1 2 ^ 2 + lambertCapRadius w.1 ^ 2) * h1 + h2

theorem neg_one_le_lambertZMin (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : -1 ≤ lambertZMin w.1 t := by
  have h := (zMin_zMax_circle_id w ht).1
  nlinarith [sq_nonneg (t * lambertCapRadius w.1 + w.1 2 * Real.sqrt (1 - t ^ 2))]

theorem lambertZMax_le_one (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : lambertZMax w.1 t ≤ 1 := by
  have h := (zMin_zMax_circle_id w ht).2
  nlinarith [sq_nonneg (t * lambertCapRadius w.1 - w.1 2 * Real.sqrt (1 - t ^ 2))]

theorem neg_one_lt_lambertZMin_iff {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : -1 < lambertZMin w.1 t ↔ w.1 2 ≠ -t := by
  have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have hr2 := lambertCapRadius_sq w
  rw [lt_iff_le_and_ne, and_iff_right (neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)), ne_comm]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : t * lambertCapRadius w.1 + w.1 2 * Real.sqrt (1 - t ^ 2) = 0 := by
      nlinarith [(zMin_zMax_circle_id w (Ioo_subset_Icc_self ht)).1, h]
    simp only [lambertZMin] at h h0
    linear_combination -w.1 2 * hs + t * h + Real.sqrt (1 - t ^ 2) * h0
  · have hrn : lambertCapRadius w.1 = Real.sqrt (1 - t ^ 2) := by
      rw [← Real.sqrt_sq (lambertCapRadius_nonneg _), hr2, h]; ring_nf
    rw [lambertZMin, h, hrn]; linear_combination -hs

theorem lambertZMax_lt_one_iff {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : lambertZMax w.1 t < 1 ↔ w.1 2 ≠ t := by
  have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have hr2 := lambertCapRadius_sq w
  rw [lt_iff_le_and_ne, and_iff_right (lambertZMax_le_one w (Ioo_subset_Icc_self ht))]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : t * lambertCapRadius w.1 - w.1 2 * Real.sqrt (1 - t ^ 2) = 0 := by
      nlinarith [(zMin_zMax_circle_id w (Ioo_subset_Icc_self ht)).2, h]
    simp only [lambertZMax] at h h0
    linear_combination -w.1 2 * hs + t * h - Real.sqrt (1 - t ^ 2) * h0
  · have hrn : lambertCapRadius w.1 = Real.sqrt (1 - t ^ 2) := by
      rw [← Real.sqrt_sq (lambertCapRadius_nonneg _), hr2, h]
    rw [lambertZMax, h, hrn]; linear_combination hs

theorem lambertCapQuad_eq_mul (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (z : ℝ) :
    lambertCapQuad w.1 t z = (z - lambertZMin w.1 t) * (lambertZMax w.1 t - z) := by
  have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  have hr2 := lambertCapRadius_sq w
  simp only [lambertCapQuad, lambertZMin, lambertZMax]
  linear_combination -(lambertCapRadius w.1 ^ 2) * hs + t ^ 2 * hr2

theorem lambertCapQuad_eq_sub (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t z : ℝ) :
    lambertCapQuad w.1 t z = lambertCapRadius w.1 ^ 2 * (1 - z ^ 2) - (t - w.1 2 * z) ^ 2 := by
  have hr2 := lambertCapRadius_sq w
  simp only [lambertCapQuad]; linear_combination z ^ 2 * hr2

theorem lambertCapQuad_pos_of_mem_Ioo {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t z : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t)) :
    0 < lambertCapQuad w.1 t z := by
  rw [lambertCapQuad_eq_mul w ht]; exact mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)

theorem one_sub_lambertCapCos_sq {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) (t : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    1 - lambertCapCos w.1 t z ^ 2 =
      lambertCapQuad w.1 t z / (lambertCapRadius w.1 ^ 2 * (1 - z ^ 2)) := by
  have hz1 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [lambertCapCos, lambertCapQuad_eq_sub w t z, div_pow, mul_pow, Real.sq_sqrt hz1.le]
  field_simp [hr.ne', hz1.ne']

theorem abs_lambertCapCos_lt_one_of_mem_Ioo {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t)) :
    |lambertCapCos w.1 t z| < 1 := by
  have hz1 : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w ht).trans_lt hz.1, hz.2.trans_le (lambertZMax_le_one w ht)⟩
  have hQ := lambertCapQuad_pos_of_mem_Ioo ht hz
  have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
  have hsub : 0 < 1 - lambertCapCos w.1 t z ^ 2 := by
    rw [one_sub_lambertCapCos_sq hr t hz1]; positivity
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem lambertCapCos_mem_Icc_of_mem_Icc {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) :
    lambertCapCos w.1 t z ∈ Icc (-1 : ℝ) 1 := by
  by_cases hz1 : z ∈ Ioo (-1 : ℝ) 1
  · have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
    have hQ : 0 ≤ lambertCapQuad w.1 t z := by
      rw [lambertCapQuad_eq_mul w ht]; exact mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)
    have hsub : 0 ≤ 1 - lambertCapCos w.1 t z ^ 2 := by
      rw [one_sub_lambertCapCos_sq hr t hz1]; positivity
    exact ⟨by nlinarith, by nlinarith⟩
  · have hze : z = -1 ∨ z = 1 := by
      have hz' : -1 ≤ z ∧ z ≤ 1 := ⟨(neg_one_le_lambertZMin w ht).trans hz.1,
        hz.2.trans (lambertZMax_le_one w ht)⟩
      rcases eq_or_lt_of_le hz'.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hz'.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h, h2⟩ hz1
    rcases hze with rfl | rfl <;> simp [lambertCapCos]

private lemma capCos_pole_cancel {r t u : ℝ} (hr : r ≠ 0) (h1mu : 0 < 1 - u) (h1pu : 0 < 1 + u) :
    (t * (1 + u)) / (r * Real.sqrt (1 - u ^ 2)) =
      (t / r) * Real.sqrt (1 + u) / Real.sqrt (1 - u) ∧
    (t * (1 - u)) / (r * Real.sqrt (1 - u ^ 2)) =
      (t / r) * Real.sqrt (1 - u) / Real.sqrt (1 + u) := by
  have hsq : Real.sqrt (1 - u ^ 2) = Real.sqrt (1 - u) * Real.sqrt (1 + u) := by
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.sqrt_mul h1mu.le]
  have h1 : 1 + u = Real.sqrt (1 + u) * Real.sqrt (1 + u) := (Real.mul_self_sqrt h1pu.le).symm
  have h2 : 1 - u = Real.sqrt (1 - u) * Real.sqrt (1 - u) := (Real.mul_self_sqrt h1mu.le).symm
  have hne1 : Real.sqrt (1 + u) ≠ 0 := (Real.sqrt_pos.mpr h1pu).ne'
  have hne2 : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1mu).ne'
  constructor
  · calc (t * (1 + u)) / (r * Real.sqrt (1 - u ^ 2))
        = (t * (Real.sqrt (1 + u) * Real.sqrt (1 + u))) /
            (r * (Real.sqrt (1 - u) * Real.sqrt (1 + u))) := by rw [← h1, hsq]
      _ = (t / r) * Real.sqrt (1 + u) / Real.sqrt (1 - u) := by field_simp [hr, hne1, hne2]
  · calc (t * (1 - u)) / (r * Real.sqrt (1 - u ^ 2))
        = (t * (Real.sqrt (1 - u) * Real.sqrt (1 - u))) /
            (r * (Real.sqrt (1 - u) * Real.sqrt (1 + u))) := by rw [← h2, hsq]
      _ = (t / r) * Real.sqrt (1 - u) / Real.sqrt (1 + u) := by field_simp [hr, hne1, hne2]

theorem continuousOn_lambertCapCos {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (lambertCapCos w.1 t) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) := by
  intro z hz
  by_cases hz1 : z ∈ Ioo (-1 : ℝ) 1
  · have hden : lambertCapRadius w.1 * Real.sqrt (1 - z ^ 2) ≠ 0 := by
      have : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
      positivity
    exact ((ContinuousAt.div
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      (continuous_const.mul (continuous_sqrt.comp
        (continuous_const.sub (continuous_pow 2)))).continuousAt hden)).continuousWithinAt
  · have hze : z = -1 ∨ z = 1 := by
      have hz' : -1 ≤ z ∧ z ≤ 1 := ⟨(neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)).trans hz.1,
        hz.2.trans (lambertZMax_le_one w (Ioo_subset_Icc_self ht))⟩
      rcases eq_or_lt_of_le hz'.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hz'.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h, h2⟩ hz1
    rcases hze with rfl | rfl
    · have hw : w.1 2 = -t := by
        by_contra hne
        exact absurd ((neg_one_lt_lambertZMin_iff ht).mpr hne) (not_lt_of_ge hz.1)
      have heq : EqOn (lambertCapCos w.1 t)
          (fun u ↦ (t / lambertCapRadius w.1) * Real.sqrt (1 + u) / Real.sqrt (1 - u))
          (Ico (-1 : ℝ) 1) := fun u hu ↦ by
        rcases eq_or_lt_of_le hu.1 with rfl | hu1
        · simp [lambertCapCos]
        · rw [lambertCapCos, hw, show t - -t * u = t * (1 + u) by ring]
          exact (capCos_pole_cancel hr.ne' (sub_pos.mpr hu.2) (by linarith)).1
      have hcont : ContinuousAt
          (fun u ↦ (t / lambertCapRadius w.1) * Real.sqrt (1 + u) / Real.sqrt (1 - u)) (-1) :=
        ContinuousAt.div (continuous_const.mul (continuous_sqrt.comp
          (continuous_const.add continuous_id))).continuousAt
          (continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt (by norm_num)
      have hsub : Icc (lambertZMin w.1 t) (lambertZMax w.1 t) ∩ Iio (1 : ℝ) ⊆ Ico (-1 : ℝ) 1 :=
        fun u hu ↦ ⟨(neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)).trans hu.1.1, hu.2⟩
      exact (((hcont.continuousWithinAt (s := Ico (-1) 1)).mono hsub).congr (heq.mono hsub)
        (by simp [lambertCapCos])).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num)))
    · have hw : w.1 2 = t := by
        by_contra hne
        exact absurd ((lambertZMax_lt_one_iff ht).mpr hne) (not_lt_of_ge hz.2)
      have heq : EqOn (lambertCapCos w.1 t)
          (fun u ↦ (t / lambertCapRadius w.1) * Real.sqrt (1 - u) / Real.sqrt (1 + u))
          (Ioc (-1 : ℝ) 1) := fun u hu ↦ by
        rcases eq_or_lt_of_le hu.2 with rfl | hu2
        · simp [lambertCapCos]
        · rw [lambertCapCos, hw, show t - t * u = t * (1 - u) by ring]
          exact (capCos_pole_cancel hr.ne' (sub_pos.mpr hu2) (by linarith [hu.1])).2
      have hcont : ContinuousAt
          (fun u ↦ (t / lambertCapRadius w.1) * Real.sqrt (1 - u) / Real.sqrt (1 + u)) 1 :=
        ContinuousAt.div (continuous_const.mul (continuous_sqrt.comp
          (continuous_const.sub continuous_id))).continuousAt
          (continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt (by norm_num)
      have hsub : Icc (lambertZMin w.1 t) (lambertZMax w.1 t) ∩ Ioi (-1 : ℝ) ⊆ Ioc (-1 : ℝ) 1 :=
        fun u hu ↦ ⟨hu.2, hu.1.2.trans (lambertZMax_le_one w (Ioo_subset_Icc_self ht))⟩
      exact (((hcont.continuousWithinAt (s := Ioc (-1) 1)).mono hsub).congr (heq.mono hsub)
        (by simp [lambertCapCos])).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num)))

theorem continuousOn_lambertCapAngle {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (lambertCapAngle w.1 t) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) :=
  continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
    (continuousOn_lambertCapCos hr ht))

theorem lambertCapAngle_mem_Icc (w : EuclideanSpace ℝ (Fin 3)) (t z : ℝ) :
    lambertCapAngle w t z ∈ Icc (0 : ℝ) (1 / 2) := by
  rw [lambertCapAngle]
  exact ⟨mul_nonneg (by positivity) (Real.arccos_nonneg _),
    calc (1 / (2 * Real.pi)) * Real.arccos (lambertCapCos w t z)
        ≤ (1 / (2 * Real.pi)) * Real.pi :=
          mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (by positivity)
      _ = 1 / 2 := by field_simp⟩

theorem lambertAzimuth_mem_Ico (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lambertAzimuth w ∈ Ico (0 : ℝ) 1 := by
  have hm := lambertAngle_mem_Ico (((w : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
    ((w : EuclideanSpace ℝ (Fin 3)) 1 : ℂ) * Complex.I)
  rw [lambertAzimuth, lambertInvRaw_apply_zero]
  exact ⟨div_nonneg hm.1 (by positivity), (div_lt_one (by positivity)).mpr hm.2⟩

theorem preimage_sphericalCapBoundary_of_one_lt_abs
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : 1 < |t|) :
    lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  have h1 := abs_real_inner_le_norm (lambertMap p : EuclideanSpace ℝ (Fin 3)) w.1
  rw [mem_sphere_zero_iff_norm.mp (lambertMap p).2, mem_sphere_zero_iff_norm.mp w.2,
    mul_one] at h1
  have heq : ⟪(lambertMap p : EuclideanSpace ℝ (Fin 3)), w.1⟫ = t := hp.2
  linarith [heq ▸ h1]

theorem preimage_sphericalCapBoundary_subset_singleton_of_abs_eq_one
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : |t| = 1) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t ⊆ {x₀} := by
  rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
  · refine ⟨lambertInvRaw w, fun p hp ↦ ?_⟩
    have hp_eq : ⟪(lambertMap p : EuclideanSpace ℝ (Fin 3)), w.1⟫ = 1 := hp.2
    have hmp : lambertMap p = w := Subtype.ext <|
      (inner_eq_one_iff_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (lambertMap p).2)
        (mem_sphere_zero_iff_norm.mp w.2)).mp hp_eq
    simp [← hmp, lambertInvRaw_lambertMap hp.1]
  · refine ⟨lambertInvRaw (-w), fun p hp ↦ ?_⟩
    have hinner : ⟪(lambertMap p : EuclideanSpace ℝ (Fin 3)), (-w : EuclideanSpace ℝ (Fin 3))⟫ =
        1 := by
      have heq : ⟪(lambertMap p : EuclideanSpace ℝ (Fin 3)), w.1⟫ = -1 := hp.2
      rw [inner_neg_right, heq, neg_neg]
    have hmp : lambertMap p = -w := Subtype.ext <|
      (inner_eq_one_iff_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (lambertMap p).2)
        (by simp [mem_sphere_zero_iff_norm.mp w.2])).mp hinner
    simp [← hmp, lambertInvRaw_lambertMap hp.1]

theorem preimage_sphericalCapBoundary_of_radius_zero
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : lambertCapRadius w.1 = 0)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t =
      lambertHorizontalBranch w.1 t '' Ico 0 1 := by
  have hw01 : w.1 0 = 0 ∧ w.1 1 = 0 := by
    have hr2 : w.1 0 ^ 2 + w.1 1 ^ 2 = 0 := by
      have := congrArg (· ^ 2) hr; rw [lambertCapRadius, Real.sq_sqrt (by positivity)] at this
      linarith
    exact ⟨by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)],
      by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]⟩
  have hw2 : w.1 2 ^ 2 = 1 := by have := lambertCapRadius_sq w; rw [hr] at this; linarith
  have hy_mem : (1 - t / w.1 2) / 2 ∈ Ioo (0 : ℝ) 1 := by
    rcases sq_eq_one_iff.mp hw2 with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  ext p
  simp only [mem_inter_iff, mem_lambertSquare_iff, mem_preimage, mem_sphericalCapBoundary_iff,
    mem_image]
  constructor
  · rintro ⟨⟨hp0, hp1⟩, hinner⟩
    rw [coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hp1), PiLp.inner_apply, Fin.sum_univ_three]
      at hinner
    simp only [RCLike.inner_apply, conj_trivial, hw01.1, hw01.2, zero_mul, zero_add,
      lambertMapRaw_apply_two] at hinner
    refine ⟨p 0, hp0, PiLp.ext fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · dsimp [lambertHorizontalBranch]
      rcases sq_eq_one_iff.mp hw2 with h | h <;> rw [h] at hinner ⊢ <;> linarith
  · rintro ⟨s, hs, rfl⟩
    have hy1 : (lambertHorizontalBranch w.1 t s) 1 ∈ Ioo (0 : ℝ) 1 := by
      simpa [lambertHorizontalBranch_apply_one] using hy_mem
    refine ⟨⟨hs, hy1⟩, ?_⟩
    rw [coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hy1), PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hw01.1, hw01.2, zero_mul, zero_add,
      lambertMapRaw_apply_two, lambertHorizontalBranch_apply_one]
    rcases sq_eq_one_iff.mp hw2 with h | h <;> rw [h] <;> ring

private lemma cos_two_pi_sub_eq_cos_two_pi_iff {x α ψ : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Real.cos (2 * Real.pi * (x - α)) = Real.cos (2 * Real.pi * ψ) ↔
      x = Int.fract (α + ψ) ∨ x = Int.fract (α - ψ) := by
  rw [Real.cos_eq_cos_iff]
  have hfract (u : ℝ) : (∃ k : ℤ, 2 * Real.pi * (u - x) = (k : ℝ) * (2 * Real.pi)) ↔
      x = Int.fract u := by
    constructor
    · rintro ⟨k, hk⟩
      have hux : x = u - k := by
        nlinarith [mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
          (by linarith : 2 * Real.pi * (u - x) = 2 * Real.pi * k)]
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, hux]
    · intro h; refine ⟨⌊u⌋, ?_⟩; rw [h, Int.fract]; ring
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ((hfract (α + ψ)).mp ⟨k, by linarith⟩)
    · exact Or.inr ((hfract (α - ψ)).mp ⟨-k, by push_cast; linarith⟩)
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := (hfract (α + ψ)).mpr h; exact ⟨k, Or.inl (by linarith)⟩
    · obtain ⟨k, hk⟩ := (hfract (α - ψ)).mpr h; exact ⟨-k, Or.inr (by push_cast; linarith)⟩

private lemma lambert_inner_eq_iff_cos_capCos {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp1 : p 1 ∈ Ioo (0 : ℝ) 1) :
    lambertMap p ∈ sphericalCapBoundary w t ↔
      Real.cos (2 * Real.pi * (p 0 - lambertAzimuth w)) =
        lambertCapCos w.1 t (1 - 2 * p 1) := by
  have hz1 : 1 - 2 * p 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
  have h1mz : 0 < 1 - (1 - 2 * p 1) ^ 2 := by nlinarith [hz1.1, hz1.2]
  have hsqrt_rad : 2 * Real.sqrt (p 1 - p 1 ^ 2) = Real.sqrt (1 - (1 - 2 * p 1) ^ 2) := by
    have : 0 ≤ p 1 - p 1 ^ 2 := by nlinarith [hp1.1, hp1.2]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (p 1 - p 1 ^ 2)), mul_pow,
      Real.sq_sqrt this]; congr 1; ring
  have hden : lambertCapRadius w.1 * Real.sqrt (1 - (1 - 2 * p 1) ^ 2) ≠ 0 := by positivity
  obtain ⟨hw0, hw1⟩ := lambertInvRaw_polar_zero_one w
  have hw0' : w.1 0 = lambertCapRadius w.1 * Real.cos (2 * Real.pi * lambertInvRaw w 0) := hw0
  have hw1' : w.1 1 = lambertCapRadius w.1 * Real.sin (2 * Real.pi * lambertInvRaw w 0) := hw1
  rw [mem_sphericalCapBoundary_iff, coe_lambertMap_of_mem_Icc (Ioo_subset_Icc_self hp1),
    PiLp.inner_apply, Fin.sum_univ_three, lambertCapCos, eq_div_iff hden, lambertAzimuth,
    show 2 * Real.pi * (p 0 - lambertInvRaw w 0) =
      2 * Real.pi * p 0 - 2 * Real.pi * lambertInvRaw w 0 by ring, Real.cos_sub]
  simp only [RCLike.inner_apply, conj_trivial, lambertMapRaw_apply_zero,
    lambertMapRaw_apply_one, lambertMapRaw_apply_two]
  rw [hw0', hw1', hsqrt_rad]
  have heq : lambertCapRadius w.1 * Real.cos (2 * Real.pi * lambertInvRaw w 0) *
        (Real.sqrt (1 - (1 - 2 * p 1) ^ 2) * Real.cos (2 * Real.pi * p 0)) +
      lambertCapRadius w.1 * Real.sin (2 * Real.pi * lambertInvRaw w 0) *
        (Real.sqrt (1 - (1 - 2 * p 1) ^ 2) * Real.sin (2 * Real.pi * p 0)) +
      w.1 2 * (1 - 2 * p 1) =
    (Real.cos (2 * Real.pi * p 0) * Real.cos (2 * Real.pi * lambertInvRaw w 0) +
      Real.sin (2 * Real.pi * p 0) * Real.sin (2 * Real.pi * lambertInvRaw w 0)) *
        (lambertCapRadius w.1 * Real.sqrt (1 - (1 - 2 * p 1) ^ 2)) +
      w.1 2 * (1 - 2 * p 1) := by ring
  rw [heq]
  constructor <;> intro h <;> linarith

theorem mem_preimage_sphericalCapBoundary_iff_of_radius_pos
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lambertSquare ∩ lambertMap ⁻¹' sphericalCapBoundary w t ↔
      p 0 ∈ Ico (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 ∧
        (1 - 2 * p 1) ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t) ∧
        (p 0 = Int.fract (lambertAzimuth w + lambertCapAngle w.1 t (1 - 2 * p 1)) ∨
          p 0 = Int.fract (lambertAzimuth w - lambertCapAngle w.1 t (1 - 2 * p 1))) := by
  constructor
  · rintro ⟨⟨hp0, hp1⟩, hmem⟩
    have hcos_eq := (lambert_inner_eq_iff_cos_capCos hr t hp1).mp hmem
    have hg_icc : lambertCapCos w.1 t (1 - 2 * p 1) ∈ Icc (-1 : ℝ) 1 := by
      rw [← hcos_eq]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hz1 : 1 - 2 * p 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
    have h1mz : 0 < 1 - (1 - 2 * p 1) ^ 2 := by nlinarith [hz1.1, hz1.2]
    have hQ : 0 ≤ lambertCapQuad w.1 t (1 - 2 * p 1) := by
      have h1 := one_sub_lambertCapCos_sq hr t hz1
      have hnn : 0 ≤ 1 - lambertCapCos w.1 t (1 - 2 * p 1) ^ 2 := by nlinarith [hg_icc.1, hg_icc.2]
      have hD : 0 < lambertCapRadius w.1 ^ 2 * (1 - (1 - 2 * p 1) ^ 2) := by positivity
      have hmul := mul_nonneg hnn hD.le
      rwa [h1, div_mul_cancel₀ _ hD.ne'] at hmul
    rw [lambertCapQuad_eq_mul w (Ioo_subset_Icc_self ht)] at hQ
    have hz_mem : (1 - 2 * p 1) ∈ Icc (lambertZMin w.1 t) (lambertZMax w.1 t) := by
      have hlt := lambertZMin_lt_lambertZMax hr ht
      by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2 <;> nlinarith
    have hcos2 : Real.cos (2 * Real.pi * (p 0 - lambertAzimuth w)) =
        Real.cos (2 * Real.pi * lambertCapAngle w.1 t (1 - 2 * p 1)) := by
      rw [lambertCapAngle, show 2 * Real.pi * ((1 / (2 * Real.pi)) * Real.arccos _) =
        Real.arccos (lambertCapCos w.1 t (1 - 2 * p 1)) by field_simp,
        Real.cos_arccos hg_icc.1 hg_icc.2, hcos_eq]
    exact ⟨hp0, hp1, hz_mem, (cos_two_pi_sub_eq_cos_two_pi_iff hp0).mp hcos2⟩
  · rintro ⟨hp0, hp1, hz_mem, hx_eq⟩
    refine ⟨⟨hp0, hp1⟩, (lambert_inner_eq_iff_cos_capCos hr t hp1).mpr ?_⟩
    have hg_icc := lambertCapCos_mem_Icc_of_mem_Icc hr (Ioo_subset_Icc_self ht) hz_mem
    have hcos2 := (cos_two_pi_sub_eq_cos_two_pi_iff hp0).mpr hx_eq
    rwa [lambertCapAngle, show 2 * Real.pi * ((1 / (2 * Real.pi)) * Real.arccos _) =
      Real.arccos (lambertCapCos w.1 t (1 - 2 * p 1)) by field_simp,
      Real.cos_arccos hg_icc.1 hg_icc.2] at hcos2

theorem hasDerivAt_lambertCapCos {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t)) :
    HasDerivAt (lambertCapCos w.1 t)
      ((t * z - w.1 2) / (lambertCapRadius w.1 * (1 - z ^ 2) * Real.sqrt (1 - z ^ 2))) z := by
  have hz1 : 0 < 1 - z ^ 2 := by
    have := (neg_one_le_lambertZMin w ht).trans_lt hz.1
    have := hz.2.trans_le (lambertZMax_le_one w ht); nlinarith
  have hnum : HasDerivAt (fun u ↦ t - w.1 2 * u) (-w.1 2) z := by
    simpa using (hasDerivAt_const z t).fun_sub ((hasDerivAt_id z).const_mul (w.1 2))
  have h1u : HasDerivAt (fun u ↦ 1 - u ^ 2) (-2 * z) z := by
    simpa [mul_comm] using (hasDerivAt_const z 1).fun_sub ((hasDerivAt_id z).fun_pow 2)
  have hden : HasDerivAt (fun u ↦ lambertCapRadius w.1 * Real.sqrt (1 - u ^ 2))
      (lambertCapRadius w.1 * ((-2 * z) / (2 * Real.sqrt (1 - z ^ 2)))) z := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_sqrt hz1.ne').comp z h1u).const_mul (lambertCapRadius w.1)
  have hden_ne : lambertCapRadius w.1 * Real.sqrt (1 - z ^ 2) ≠ 0 := by positivity
  change HasDerivAt (fun u ↦ (t - w.1 2 * u) / (lambertCapRadius w.1 * Real.sqrt (1 - u ^ 2))) _ z
  convert hnum.fun_div hden hden_ne using 1
  have hsqrt_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hz1).ne'
  field_simp [hr.ne', hsqrt_ne]; rw [Real.sq_sqrt hz1.le]; ring

theorem hasDerivAt_lambertCapAngle {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t)) :
    HasDerivAt (lambertCapAngle w.1 t) (lambertCapAngleDeriv w.1 t z) z := by
  have hz1 : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w ht).trans_lt hz.1, hz.2.trans_le (lambertZMax_le_one w ht)⟩
  have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
  have hQ := lambertCapQuad_pos_of_mem_Ioo ht hz
  have hcos_abs := abs_lambertCapCos_lt_one_of_mem_Ioo hr ht hz
  have harc := (Real.hasDerivAt_arccos (abs_lt.mp hcos_abs).1.ne'
    (abs_lt.mp hcos_abs).2.ne).comp z (hasDerivAt_lambertCapCos hr ht hz)
  change HasDerivAt (fun u ↦ (1 / (2 * Real.pi)) * Real.arccos (lambertCapCos w.1 t u)) _ z
  refine (harc.const_mul (1 / (2 * Real.pi))).congr_deriv ?_
  rw [lambertCapAngleDeriv, one_sub_lambertCapCos_sq hr t hz1,
    Real.sqrt_div hQ.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have hne1 : Real.sqrt (lambertCapQuad w.1 t z) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hne2 : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
  field_simp [hr.ne', hne1, hne2]

theorem hasDerivAt_lambertCapAngleDeriv {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t)) :
    HasDerivAt (lambertCapAngleDeriv w.1 t)
      ((lambertCapSecondDerivPoly w.1 t).eval z /
        (2 * Real.pi * (1 - z ^ 2) ^ 2 * lambertCapQuad w.1 t z *
          Real.sqrt (lambertCapQuad w.1 t z))) z := by
  have hz1 : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w ht).trans_lt hz.1, hz.2.trans_le (lambertZMax_le_one w ht)⟩
  have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
  have hQ := lambertCapQuad_pos_of_mem_Ioo ht hz
  have hnum : HasDerivAt (fun u ↦ -(t * u - w.1 2)) (-t) z := by
    simpa using (((hasDerivAt_id z).const_mul t).fun_sub (hasDerivAt_const z (w.1 2))).fun_neg
  have hQ_deriv : HasDerivAt (lambertCapQuad w.1 t) (2 * t * w.1 2 - 2 * z) z := by
    change HasDerivAt (fun u ↦ lambertCapRadius w.1 ^ 2 - t ^ 2 + 2 * t * w.1 2 * u - u ^ 2) _ z
    simpa [mul_comm] using
      ((hasDerivAt_const z _).fun_add ((hasDerivAt_id z).const_mul _)).fun_sub
        ((hasDerivAt_id z).fun_pow 2)
  have hsqrtQ : HasDerivAt (fun u ↦ Real.sqrt (lambertCapQuad w.1 t u))
      ((2 * t * w.1 2 - 2 * z) / (2 * Real.sqrt (lambertCapQuad w.1 t z))) z := by
    refine (hQ_deriv.sqrt hQ.ne').congr_deriv ?_
    ring
  have h1u : HasDerivAt (fun u ↦ 2 * Real.pi * (1 - u ^ 2)) (-(4 * Real.pi * z)) z := by
    have hp := ((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id' z).fun_pow 2)).const_mul
      (2 * Real.pi)
    refine hp.congr_deriv ?_
    simp; ring
  have hden_ne : 2 * Real.pi * (1 - z ^ 2) * Real.sqrt (lambertCapQuad w.1 t z) ≠ 0 := by positivity
  change HasDerivAt (fun u ↦ -(t * u - w.1 2) /
    (2 * Real.pi * (1 - u ^ 2) * Real.sqrt (lambertCapQuad w.1 t u))) _ z
  refine (hnum.fun_div (h1u.fun_mul hsqrtQ) hden_ne).congr_deriv ?_
  have hsq : Real.sqrt (lambertCapQuad w.1 t z) ^ 2 = lambertCapQuad w.1 t z := Real.sq_sqrt hQ.le
  have hsqrt_ne : Real.sqrt (lambertCapQuad w.1 t z) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hr2 := lambertCapRadius_sq w
  field_simp [h1z.ne', hsqrt_ne, Real.pi_ne_zero]
  rw [show Real.sqrt (lambertCapQuad w.1 t z) ^ 2 = lambertCapQuad w.1 t z from hsq]
  simp only [lambertCapQuad, lambertCapSecondDerivPoly_eval, hr2]; ring

theorem criticalPoint_mem_Ioo_iff {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    w.1 2 / t ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t) ↔ |w.1 2| < |t| := by
  have hQ : lambertCapQuad w.1 t (w.1 2 / t) = (t ^ 2 - w.1 2 ^ 2) * (1 - t ^ 2) / t ^ 2 := by
    rw [lambertCapQuad, lambertCapRadius_sq w]; field_simp [ht0]; ring
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hQ_pos : 0 < lambertCapQuad w.1 t (w.1 2 / t) ↔ |w.1 2| < |t| := by
    rw [hQ, div_pos_iff_of_pos_right (sq_pos_of_ne_zero ht0), mul_pos_iff_of_pos_right h1mt,
      sub_pos, sq_lt_sq]
  rw [← hQ_pos, lambertCapQuad_eq_mul w (Ioo_subset_Icc_self ht)]
  have hzle : lambertZMin w.1 t ≤ lambertZMax w.1 t := by
    rw [lambertZMin, lambertZMax]
    linarith [mul_nonneg (lambertCapRadius_nonneg w.1) (Real.sqrt_nonneg (1 - t ^ 2))]
  constructor
  · intro h; exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  · intro h
    refine ⟨?_, ?_⟩ <;> by_contra hle <;> push Not at hle
    · have : 0 ≤ (lambertZMin w.1 t - w.1 2 / t) * (lambertZMax w.1 t - w.1 2 / t) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · have : 0 ≤ (w.1 2 / t - lambertZMin w.1 t) * (w.1 2 / t - lambertZMax w.1 t) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

theorem lambertCapAngle_criticalPoint_le_quarter {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hw : |w.1 2| < t) :
    lambertCapAngle w.1 t (w.1 2 / t) ≤ 1 / 4 := by
  have htpos : 0 < t := lt_of_le_of_lt (abs_nonneg _) hw
  have hz_mem := (criticalPoint_mem_Ioo_iff ht htpos.ne').mpr (by rwa [abs_of_pos htpos])
  have hz1 : w.1 2 / t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)).trans_lt hz_mem.1,
      hz_mem.2.trans_le (lambertZMax_le_one w (Ioo_subset_Icc_self ht))⟩
  have hg_pos : 0 ≤ lambertCapCos w.1 t (w.1 2 / t) := by
    have h1z : 0 < 1 - (w.1 2 / t) ^ 2 := by nlinarith [hz1.1, hz1.2]
    have hnum : 0 ≤ t - w.1 2 * (w.1 2 / t) := by
      rw [show t - w.1 2 * (w.1 2 / t) = (t ^ 2 - w.1 2 ^ 2) / t by field_simp [htpos.ne']]
      exact div_nonneg (by nlinarith [abs_lt.mp hw]) htpos.le
    rw [lambertCapCos]
    exact div_nonneg hnum (mul_nonneg (lambertCapRadius_nonneg _) (Real.sqrt_nonneg _))
  rw [lambertCapAngle]
  calc (1 / (2 * Real.pi)) * Real.arccos (lambertCapCos w.1 t (w.1 2 / t))
      ≤ (1 / (2 * Real.pi)) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.arccos_le_pi_div_two.mpr hg_pos) (by positivity)
    _ = 1 / 4 := by field_simp; norm_num

theorem quarter_le_lambertCapAngle_criticalPoint {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hw : |w.1 2| < -t) :
    1 / 4 ≤ lambertCapAngle w.1 t (w.1 2 / t) := by
  have htneg : t < 0 := by linarith [abs_nonneg (w.1 2)]
  have hz_mem := (criticalPoint_mem_Ioo_iff ht htneg.ne).mpr (by rwa [abs_of_neg htneg])
  have hz1 : w.1 2 / t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)).trans_lt hz_mem.1,
      hz_mem.2.trans_le (lambertZMax_le_one w (Ioo_subset_Icc_self ht))⟩
  have hg_nonpos : lambertCapCos w.1 t (w.1 2 / t) ≤ 0 := by
    have h1z : 0 < 1 - (w.1 2 / t) ^ 2 := by nlinarith [hz1.1, hz1.2]
    have hnum : t - w.1 2 * (w.1 2 / t) ≤ 0 := by
      rw [show t - w.1 2 * (w.1 2 / t) = (t ^ 2 - w.1 2 ^ 2) / t by field_simp [htneg.ne]]
      exact div_nonpos_of_nonneg_of_nonpos (by nlinarith [abs_lt.mp hw]) htneg.le
    rw [lambertCapCos]
    exact div_nonpos_of_nonpos_of_nonneg hnum
      (mul_nonneg (lambertCapRadius_nonneg _) (Real.sqrt_nonneg _))
  rw [lambertCapAngle]
  calc 1 / 4 = (1 / (2 * Real.pi)) * (Real.pi / 2) := by field_simp; norm_num
    _ ≤ (1 / (2 * Real.pi)) * Real.arccos (lambertCapCos w.1 t (w.1 2 / t)) :=
        mul_le_mul_of_nonneg_left (Real.pi_div_two_le_arccos.mpr hg_nonpos) (by positivity)

private lemma eVariationOn_neg_eq {α : Type*} [LinearOrder α] (f : α → ℝ) (s : Set α) :
    eVariationOn (fun x ↦ -f x) s = eVariationOn f s := by
  unfold eVariationOn; congr 1 with p; congr 1 with i
  simp [edist_dist, Real.dist_eq, abs_sub_comm]

private lemma eVariationOn_lambertCapAngle_of_monotone_interval
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t a b : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hab : a ≤ b)
    (ha : lambertZMin w.1 t ≤ a) (hb : b ≤ lambertZMax w.1 t)
    (hsign : (∀ z ∈ Ioo a b, 0 ≤ -(t * z - w.1 2)) ∨
      (∀ z ∈ Ioo a b, -(t * z - w.1 2) ≤ 0)) :
    eVariationOn (lambertCapAngle w.1 t) (Icc a b) =
      ENNReal.ofReal |lambertCapAngle w.1 t b - lambertCapAngle w.1 t a| ∧
    ((∀ z ∈ Ioo a b, 0 ≤ -(t * z - w.1 2)) →
      lambertCapAngle w.1 t a ≤ lambertCapAngle w.1 t b) ∧
    ((∀ z ∈ Ioo a b, -(t * z - w.1 2) ≤ 0) →
      lambertCapAngle w.1 t b ≤ lambertCapAngle w.1 t a) := by
  have hcont := (continuousOn_lambertCapAngle hr ht).mono (Icc_subset_Icc ha hb)
  have hderiv : ∀ z ∈ interior (Icc a b), HasDerivWithinAt (lambertCapAngle w.1 t)
      (lambertCapAngleDeriv w.1 t z) (interior (Icc a b)) z := fun z hz ↦ by
    rw [interior_Icc] at hz
    exact (hasDerivAt_lambertCapAngle hr (Ioo_subset_Icc_self ht)
      ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩).hasDerivWithinAt
  have hden_pos : ∀ z ∈ Ioo a b, 0 ≤ 2 * Real.pi * (1 - z ^ 2) *
      Real.sqrt (lambertCapQuad w.1 t z) := fun z hz ↦ by
    have hz1 : z ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)).trans_lt (ha.trans_lt hz.1),
        (hz.2.trans_le hb).trans_le (lambertZMax_le_one w (Ioo_subset_Icc_self ht))⟩
    have : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
    positivity
  have mono_ev (hpos : ∀ z ∈ Ioo a b, 0 ≤ -(t * z - w.1 2)) :
      eVariationOn (lambertCapAngle w.1 t) (Icc a b) =
        ENNReal.ofReal (lambertCapAngle w.1 t b - lambertCapAngle w.1 t a) ∧
      lambertCapAngle w.1 t a ≤ lambertCapAngle w.1 t b := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont hderiv fun z hz ↦ by
      rw [interior_Icc] at hz; exact div_nonneg (hpos z hz) (hden_pos z hz)
    have hev := hm.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [inter_self] at hev
    exact ⟨hev, hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab⟩
  have anti_ev (hneg : ∀ z ∈ Ioo a b, -(t * z - w.1 2) ≤ 0) :
      eVariationOn (lambertCapAngle w.1 t) (Icc a b) =
        ENNReal.ofReal (lambertCapAngle w.1 t a - lambertCapAngle w.1 t b) ∧
      lambertCapAngle w.1 t b ≤ lambertCapAngle w.1 t a := by
    have ha' := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hderiv fun z hz ↦ by
      rw [interior_Icc] at hz; exact div_nonpos_of_nonpos_of_nonneg (hneg z hz) (hden_pos z hz)
    have hev := ha'.neg.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    rw [inter_self, eVariationOn_neg_eq, neg_sub_neg] at hev
    exact ⟨hev, ha' (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab⟩
  refine ⟨?_, fun hp ↦ (mono_ev hp).2, fun hn ↦ (anti_ev hn).2⟩
  rcases hsign with hpos | hneg
  · obtain ⟨hev, hle⟩ := mono_ev hpos
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
  · obtain ⟨hev, hle⟩ := anti_ev hneg
    rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

/-- Total variation bound for `ψ = lambertCapAngle w.1 t` on `[z_min, z_max]`:
`eVariationOn ψ (Icc z_min z_max) ≤ ENNReal.ofReal (1 / 2)`. -/
theorem eVariationOn_lambertCapAngle_le {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hr : 0 < lambertCapRadius w.1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    eVariationOn (lambertCapAngle w.1 t) (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) ≤
      ENNReal.ofReal (1 / 2) := by
  have hzlt := lambertZMin_lt_lambertZMax hr ht
  have hrange : ∀ z, lambertCapAngle w.1 t z ∈ Icc (0 : ℝ) (1 / 2) := lambertCapAngle_mem_Icc w.1 t
  by_cases hlt : |w.1 2| < |t|
  · have ht0 : t ≠ 0 := fun h0 ↦ by simp only [h0, abs_zero] at hlt; linarith [abs_nonneg (w.1 2)]
    have hz_mem := (criticalPoint_mem_Ioo_iff ht ht0).mpr hlt
    have hsplit : eVariationOn (lambertCapAngle w.1 t)
        (Icc (lambertZMin w.1 t) (lambertZMax w.1 t)) =
        eVariationOn (lambertCapAngle w.1 t) (Icc (lambertZMin w.1 t) (w.1 2 / t)) +
        eVariationOn (lambertCapAngle w.1 t) (Icc (w.1 2 / t) (lambertZMax w.1 t)) := by
      simpa only [univ_inter] using (eVariationOn.Icc_add_Icc (lambertCapAngle w.1 t) (s := univ)
        hz_mem.1.le hz_mem.2.le (mem_univ _)).symm
    rw [hsplit]
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have h1 : ∀ z ∈ Ioo (lambertZMin w.1 t) (w.1 2 / t), -(t * z - w.1 2) ≤ 0 := fun z hz ↦ by
        have : t * (w.1 2 / t) < t * z := mul_lt_mul_of_neg_left hz.2 htneg
        rw [mul_div_cancel₀ _ htneg.ne] at this; linarith
      have h2 : ∀ z ∈ Ioo (w.1 2 / t) (lambertZMax w.1 t), 0 ≤ -(t * z - w.1 2) := fun z hz ↦ by
        have : t * z < t * (w.1 2 / t) := mul_lt_mul_of_neg_left hz.1 htneg
        rw [mul_div_cancel₀ _ htneg.ne] at this; linarith
      obtain ⟨hv1, _, hle1⟩ := eVariationOn_lambertCapAngle_of_monotone_interval hr ht hz_mem.1.le
        le_rfl hz_mem.2.le (Or.inr h1)
      obtain ⟨hv2, hle2, _⟩ := eVariationOn_lambertCapAngle_of_monotone_interval hr ht hz_mem.2.le
        hz_mem.1.le le_rfl (Or.inl h2)
      have hle1' := hle1 h1
      have hle2' := hle2 h2
      have hcrit := quarter_le_lambertCapAngle_criticalPoint ht (by rwa [abs_of_neg htneg] at hlt)
      rw [hv1, hv2, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        abs_of_nonpos (sub_nonpos.mpr hle1'), abs_of_nonneg (sub_nonneg.mpr hle2')]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [(hrange (lambertZMin w.1 t)).2, (hrange (lambertZMax w.1 t)).2])
    · have h1 : ∀ z ∈ Ioo (lambertZMin w.1 t) (w.1 2 / t), 0 ≤ -(t * z - w.1 2) := fun z hz ↦ by
        have : t * z < t * (w.1 2 / t) := mul_lt_mul_of_pos_left hz.2 htpos
        rw [mul_div_cancel₀ _ htpos.ne'] at this; linarith
      have h2 : ∀ z ∈ Ioo (w.1 2 / t) (lambertZMax w.1 t), -(t * z - w.1 2) ≤ 0 := fun z hz ↦ by
        have : t * (w.1 2 / t) < t * z := mul_lt_mul_of_pos_left hz.1 htpos
        rw [mul_div_cancel₀ _ htpos.ne'] at this; linarith
      obtain ⟨hv1, hle1, _⟩ := eVariationOn_lambertCapAngle_of_monotone_interval hr ht hz_mem.1.le
        le_rfl hz_mem.2.le (Or.inl h1)
      obtain ⟨hv2, _, hle2⟩ := eVariationOn_lambertCapAngle_of_monotone_interval hr ht hz_mem.2.le
        hz_mem.1.le le_rfl (Or.inr h2)
      have hle1' := hle1 h1
      have hle2' := hle2 h2
      have hcrit := lambertCapAngle_criticalPoint_le_quarter ht (by rwa [abs_of_pos htpos] at hlt)
      rw [hv1, hv2, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        abs_of_nonneg (sub_nonneg.mpr hle1'), abs_of_nonpos (sub_nonpos.mpr hle2')]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [(hrange (lambertZMin w.1 t)).1, (hrange (lambertZMax w.1 t)).1])
  · push Not at hlt
    have hsign : (∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t), 0 ≤ -(t * z - w.1 2)) ∨
        (∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t), -(t * z - w.1 2) ≤ 0) := by
      have hmul : ∀ z ∈ Ioo (lambertZMin w.1 t) (lambertZMax w.1 t), |t * z| ≤ |t| := fun z hz ↦ by
        have hz1 : |z| < 1 := abs_lt.mpr
          ⟨(neg_one_le_lambertZMin w (Ioo_subset_Icc_self ht)).trans_lt hz.1,
            hz.2.trans_le (lambertZMax_le_one w (Ioo_subset_Icc_self ht))⟩
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz1.le
      rcases le_total 0 (w.1 2) with hw0 | hw0
      · refine Or.inl fun z hz ↦ ?_
        have hle : |t * z| ≤ w.1 2 := (hmul z hz).trans (by simpa [abs_of_nonneg hw0] using hlt)
        linarith [(le_abs_self (t * z)).trans hle]
      · refine Or.inr fun z hz ↦ ?_
        have hle : |t * z| ≤ -w.1 2 := (hmul z hz).trans (by simpa [abs_of_nonpos hw0] using hlt)
        linarith [neg_le_of_abs_le hle]
    rw [(eVariationOn_lambertCapAngle_of_monotone_interval hr ht hzlt.le le_rfl le_rfl hsign).1]
    refine ENNReal.ofReal_le_ofReal (abs_le.mpr ?_)
    have h1 := hrange (lambertZMin w.1 t); have h2 := hrange (lambertZMax w.1 t)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem two_mul_eVariationOn_lambertCapAngle_toReal_le
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hr : 0 < lambertCapRadius w.1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    2 * (eVariationOn (lambertCapAngle w.1 t)
      (Icc (lambertZMin w.1 t) (lambertZMax w.1 t))).toReal ≤ 1 := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (eVariationOn_lambertCapAngle_le hr ht)
  rw [ENNReal.toReal_ofReal (by norm_num)] at hle; linarith

theorem lambertCapAngle_zero_zero {w : EuclideanSpace ℝ (Fin 3)} (hw2 : w 2 = 0) :
    lambertCapSecondDerivPoly w 0 = 0 ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, lambertCapAngle w 0 z = 1 / 4 := by
  refine ⟨by simp [lambertCapSecondDerivPoly, hw2], fun z _ ↦ ?_⟩
  simp only [lambertCapAngle, lambertCapCos, hw2, zero_mul, sub_zero, zero_div, Real.arccos_zero]
  field_simp; ring


end Geometry.Sphere
