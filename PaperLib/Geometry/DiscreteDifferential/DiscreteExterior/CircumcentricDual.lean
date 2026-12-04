/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Well-Centered Simplices, Cotangent Dual Edges, and Circumcentric Dual Cells

Circumcentric (Voronoi) dual geometry of Euclidean simplices and affinely independent realizations
of abstract simplicial complexes, forming the geometric foundation of discrete exterior calculus
(DEC).

## Main declarations

* `PaperLib.Affine.Simplex.IsWellCentered`, `PaperLib.Affine.Simplex.IsStrictlyWellCentered`,
  `PaperLib.Affine.Simplex.IsStrictlyWellCentered.isWellCentered`,
  `PaperLib.Affine.Simplex.isWellCentered_zero`,
  `PaperLib.Affine.Simplex.isStrictlyWellCentered_zero`,
  `PaperLib.Affine.Simplex.circumcenter_one_eq_midpoint`,
  `PaperLib.Affine.Simplex.isStrictlyWellCentered_one`,
  `PaperLib.Affine.Simplex.isWellCentered_one`,
  `PaperLib.Affine.Simplex.isWellCentered_reindex`,
  `PaperLib.Affine.Simplex.isStrictlyWellCentered_reindex`.
* `PaperLib.Affine.Simplex.inner_circumcenter_vsub_midpoint_vsub_eq_zero`,
  `PaperLib.Affine.Simplex.circumcentricDualHalfEdge`,
  `PaperLib.Affine.Simplex.circumcentricKiteArea`,
  `PaperLib.Affine.Simplex.IsNonObtuseTriangle`, `PaperLib.Affine.Simplex.IsAcuteTriangle`.
* `PaperLib.Affine.Simplex.circumcenter_eq_midpoint_of_angle_eq_pi_div_two`,
  `PaperLib.Affine.Simplex.circumcentricDualHalfEdge_eq_zero_of_angle_eq_pi_div_two`,
  `PaperLib.Affine.Simplex.circumcentricDualHalfEdge_eq_half_dist_mul_cot`,
  `PaperLib.Affine.Simplex.sum_circumcentricKiteArea_eq_volume`,
  `PaperLib.Affine.Simplex.isWellCentered_iff_isNonObtuseTriangle`,
  `PaperLib.Affine.Simplex.isStrictlyWellCentered_iff_isAcuteTriangle`.
* `PaperLib.AbstractSimplicialComplex.faceCircumcenter`,
  `PaperLib.AbstractSimplicialComplex.faceCircumradius`,
  `PaperLib.AbstractSimplicialComplex.IsFaceChain`,
  `PaperLib.AbstractSimplicialComplex.circumcentricDualCell`,
  `PaperLib.AbstractSimplicialComplex.faceCircumcenter_mem_circumcentricDualCell`,
  `PaperLib.AbstractSimplicialComplex.faceCircumcenter_singleton`,
  `PaperLib.AbstractSimplicialComplex.faceCircumcenter_pair`.
* `PaperLib.EuclideanGeometry.equilateralTriangle2D`,
  `PaperLib.EuclideanGeometry.rightTriangle2D`,
  `PaperLib.EuclideanGeometry.obtuseTriangle2D`.

## References

* U. Pinkall and K. Polthier, *Computing Discrete Minimal Surfaces and Their Conjugates*,
  Experimental Mathematics (1993), DOI: `10.1080/10586458.1993.10504266`.
* D. N. Arnold, R. S. Falk, and R. Winther, *Finite element exterior calculus, homological
  techniques, and applications*, Acta Numerica (2006), DOI: `10.1017/S0962492906210018`.
* A. I. Bobenko and Y. B. Suris, *Discrete Differential Geometry: Integrable Structure*,
  American Mathematical Society (2008), DOI: `10.1090/gsm/098`.
* A. I. Bobenko, P. Schröder, J. M. Sullivan, and G. M. Ziegler (eds.),
  *Discrete Differential Geometry*, Birkhäuser Basel (2008), DOI: `10.1007/978-3-7643-8621-4`.
-/

public section

noncomputable section

open Finset Set EuclideanGeometry
open scoped Real RealInnerProductSpace

/-! ### Section 1: Well-Centered and Strictly Well-Centered Simplices -/

namespace PaperLib.Affine.Simplex

section WellCentered

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {m n : ℕ}

/-- A Euclidean `n`-simplex `s` in a real inner product space `P` is *well-centered* if its
circumcenter lies in the convex hull of its vertices. -/
def IsWellCentered (s : Affine.Simplex ℝ P n) : Prop :=
  s.circumcenter ∈ convexHull ℝ (Set.range s.points)

theorem isWellCentered_def (s : Affine.Simplex ℝ P n) :
    IsWellCentered s = (s.circumcenter ∈ convexHull ℝ (Set.range s.points)) := by rfl

@[simp, grind =]
theorem isWellCentered_iff (s : Affine.Simplex ℝ P n) :
    IsWellCentered s ↔ s.circumcenter ∈ convexHull ℝ (Set.range s.points) := by rfl

/-- A Euclidean `n`-simplex `s` in a real inner product space `P` is *strictly well-centered* if
its circumcenter lies in the intrinsic (relative) interior of the convex hull of its vertices. -/
def IsStrictlyWellCentered (s : Affine.Simplex ℝ P n) : Prop :=
  s.circumcenter ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))

theorem isStrictlyWellCentered_def (s : Affine.Simplex ℝ P n) :
    IsStrictlyWellCentered s =
      (s.circumcenter ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points))) := by rfl

@[simp, grind =]
theorem isStrictlyWellCentered_iff (s : Affine.Simplex ℝ P n) :
    IsStrictlyWellCentered s ↔
      s.circumcenter ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range s.points)) := by rfl

/-- Every strictly well-centered Euclidean simplex is well-centered. -/
theorem IsStrictlyWellCentered.isWellCentered {s : Affine.Simplex ℝ P n}
    (h : IsStrictlyWellCentered s) : IsWellCentered s :=
  intrinsicInterior_subset h

/-- Every Euclidean `0`-simplex is strictly well-centered at its unique vertex. -/
theorem isStrictlyWellCentered_zero (s : Affine.Simplex ℝ P 0) : IsStrictlyWellCentered s := by
  have hrange : Set.range s.points = {s.points 0} := by ext x; simp [eq_comm]
  rw [isStrictlyWellCentered_iff, s.circumcenter_eq_point 0, hrange, convexHull_singleton,
    intrinsicInterior_singleton]
  exact Set.mem_singleton _

/-- Every Euclidean `0`-simplex is well-centered. -/
theorem isWellCentered_zero (s : Affine.Simplex ℝ P 0) : IsWellCentered s :=
  (isStrictlyWellCentered_zero s).isWellCentered

/-- Every Euclidean `1`-simplex is strictly well-centered at its midpoint. -/
theorem isStrictlyWellCentered_one (s : Affine.Simplex ℝ P 1) : IsStrictlyWellCentered s := by
  rw [isStrictlyWellCentered_iff, s.circumcenter_eq_centroid]
  exact s.independent.centroid_mem_intrinsicInterior_convexHull

/-- Every Euclidean `1`-simplex is well-centered. -/
theorem isWellCentered_one (s : Affine.Simplex ℝ P 1) : IsWellCentered s :=
  (isStrictlyWellCentered_one s).isWellCentered

/-- Reindexing the vertices of a simplex preserves well-centeredness. -/
@[grind =]
theorem isWellCentered_reindex (s : Affine.Simplex ℝ P m) (e : Fin (m + 1) ≃ Fin (n + 1)) :
    IsWellCentered (s.reindex e) ↔ IsWellCentered s := by
  simp [isWellCentered_iff, s.reindex_range_points e]

/-- Reindexing the vertices of a simplex preserves strict well-centeredness. -/
@[grind =]
theorem isStrictlyWellCentered_reindex (s : Affine.Simplex ℝ P m)
    (e : Fin (m + 1) ≃ Fin (n + 1)) :
    IsStrictlyWellCentered (s.reindex e) ↔ IsStrictlyWellCentered s := by
  simp [isStrictlyWellCentered_iff, s.reindex_range_points e]

end WellCentered

/-! ### Section 2: Triangle Circumcentric Dual Half-Edges, Cotangent Identity, and Kite Areas -/

section TriangleTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The circumcenter of a Euclidean `1`-simplex coincides with the midpoint of its two vertices. -/
theorem circumcenter_one_eq_midpoint (s : Affine.Simplex ℝ P 1) :
    s.circumcenter = midpoint ℝ (s.points 0) (s.points 1) := by
  symm
  refine s.eq_circumcenter_of_dist_eq
    (AffineMap.lineMap_mem (⅟2 : ℝ)
      (subset_affineSpan ℝ _ (Set.mem_range_self 0))
      (subset_affineSpan ℝ _ (Set.mem_range_self 1)))
    (r := dist (s.points 0) (midpoint ℝ (s.points 0) (s.points 1))) fun i ↦ ?_
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, dist_right_midpoint, dist_left_midpoint]

/-- For any triangle `t` and vertex indices `i, j`, the vector from the edge midpoint
`midpoint ℝ (t.points i) (t.points j)` to `t.circumcenter` is orthogonal to the edge vector
`t.points j -ᵥ t.points i`. -/
theorem inner_circumcenter_vsub_midpoint_vsub_eq_zero (t : Affine.Triangle ℝ P) (i j : Fin 3) :
    ⟪t.circumcenter -ᵥ midpoint ℝ (t.points i) (t.points j),
      t.points j -ᵥ t.points i⟫ = 0 := by
  refine inner_vsub_vsub_of_dist_eq_of_dist_eq ?_ ?_
  · rw [dist_left_midpoint, dist_right_midpoint]
  · rw [t.dist_circumcenter_eq_circumradius i, t.dist_circumcenter_eq_circumradius j]

/-- The *circumcentric dual half-edge length* of a triangle `t` across the edge between vertices
`i` and `j`, defined as the Euclidean distance from `t.circumcenter` to
`midpoint ℝ (t.points i) (t.points j)`. -/
def circumcentricDualHalfEdge (t : Affine.Triangle ℝ P) (i j : Fin 3) : ℝ :=
  dist t.circumcenter (midpoint ℝ (t.points i) (t.points j))

theorem circumcentricDualHalfEdge_def (t : Affine.Triangle ℝ P) (i j : Fin 3) :
    circumcentricDualHalfEdge t i j =
      dist t.circumcenter (midpoint ℝ (t.points i) (t.points j)) := by rfl

/-- Symmetry of the circumcentric dual half-edge length in the two endpoint indices. -/
theorem circumcentricDualHalfEdge_comm (t : Affine.Triangle ℝ P) (i j : Fin 3) :
    circumcentricDualHalfEdge t i j = circumcentricDualHalfEdge t j i := by
  rw [circumcentricDualHalfEdge_def, circumcentricDualHalfEdge_def, midpoint_comm]

/-- Nonnegativity of the circumcentric dual half-edge length. -/
theorem circumcentricDualHalfEdge_nonneg (t : Affine.Triangle ℝ P) (i j : Fin 3) :
    0 ≤ circumcentricDualHalfEdge t i j :=
  dist_nonneg

/-- At coinciding vertex indices, `circumcentricDualHalfEdge` reduces to `t.circumradius`. -/
@[simp, grind =]
theorem circumcentricDualHalfEdge_self (t : Affine.Triangle ℝ P) (i : Fin 3) :
    circumcentricDualHalfEdge t i i = t.circumradius := by
  rw [circumcentricDualHalfEdge_def, midpoint_self, t.dist_circumcenter_eq_circumradius' i]

@[simp, grind =]
theorem circumcentricDualHalfEdge_reindex (t : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3)
    (i j : Fin 3) :
    circumcentricDualHalfEdge (t.reindex e) i j =
      circumcentricDualHalfEdge t (e.symm i) (e.symm j) := by
  simp [circumcentricDualHalfEdge_def]

/-- The *circumcentric corner kite area* of a triangle `t` at vertex `i : Fin 3`, equal to the sum
of the areas of the two right triangles formed by `t.points i`, `t.circumcenter`, and the midpoints
of the two edges incident to `t.points i`. -/
def circumcentricKiteArea (t : Affine.Triangle ℝ P) (i : Fin 3) : ℝ :=
  (1 / 4) * dist (t.points i) (t.points (i + 1)) * circumcentricDualHalfEdge t i (i + 1) +
    (1 / 4) * dist (t.points i) (t.points (i + 2)) * circumcentricDualHalfEdge t i (i + 2)

theorem circumcentricKiteArea_def (t : Affine.Triangle ℝ P) (i : Fin 3) :
    circumcentricKiteArea t i =
      (1 / 4) * dist (t.points i) (t.points (i + 1)) * circumcentricDualHalfEdge t i (i + 1) +
        (1 / 4) * dist (t.points i) (t.points (i + 2)) *
          circumcentricDualHalfEdge t i (i + 2) := by rfl

/-- Every corner circumcentric kite area of a Euclidean triangle is nonnegative. -/
theorem circumcentricKiteArea_nonneg (t : Affine.Triangle ℝ P) (i : Fin 3) :
    0 ≤ circumcentricKiteArea t i := by
  rw [circumcentricKiteArea_def]
  have h1 := circumcentricDualHalfEdge_nonneg t i (i + 1)
  have h2 := circumcentricDualHalfEdge_nonneg t i (i + 2)
  positivity

/-- A Euclidean triangle `t` is *non-obtuse* if every interior angle at a vertex is at most
`π / 2`. -/
def IsNonObtuseTriangle (t : Affine.Triangle ℝ P) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∠ (t.points i) (t.points k) (t.points j) ≤ Real.pi / 2

theorem isNonObtuseTriangle_def (t : Affine.Triangle ℝ P) :
    IsNonObtuseTriangle t =
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ∠ (t.points i) (t.points k) (t.points j) ≤ Real.pi / 2) := by rfl

theorem isNonObtuseTriangle_iff (t : Affine.Triangle ℝ P) :
    IsNonObtuseTriangle t ↔
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ∠ (t.points i) (t.points k) (t.points j) ≤ Real.pi / 2 := by rfl

/-- A Euclidean triangle `t` is *acute* if every interior angle at a vertex is strictly less than
`π / 2`. -/
def IsAcuteTriangle (t : Affine.Triangle ℝ P) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∠ (t.points i) (t.points k) (t.points j) < Real.pi / 2

theorem isAcuteTriangle_def (t : Affine.Triangle ℝ P) :
    IsAcuteTriangle t =
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ∠ (t.points i) (t.points k) (t.points j) < Real.pi / 2) := by rfl

theorem isAcuteTriangle_iff (t : Affine.Triangle ℝ P) :
    IsAcuteTriangle t ↔
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        ∠ (t.points i) (t.points k) (t.points j) < Real.pi / 2 := by rfl

/-- Every acute Euclidean triangle is non-obtuse. -/
theorem IsAcuteTriangle.isNonObtuseTriangle {t : Affine.Triangle ℝ P} (ht : IsAcuteTriangle t) :
    IsNonObtuseTriangle t :=
  fun i j k hij hik hjk ↦ (ht i j k hij hik hjk).le

/-- `IsAcuteTriangle` agrees with `Affine.Simplex.AcuteAngled` on `2`-simplices. -/
theorem isAcuteTriangle_iff_acuteAngled (t : Affine.Triangle ℝ P) :
    IsAcuteTriangle t ↔ t.AcuteAngled :=
  ⟨fun h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃ ↦ h i₁ i₃ i₂ h₁₃ h₁₂ h₂₃.symm,
    fun h i j k hij hik hjk ↦ h i k j hik hij hjk.symm⟩

@[simp, grind =]
theorem isNonObtuseTriangle_reindex (t : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    IsNonObtuseTriangle (t.reindex e) ↔ IsNonObtuseTriangle t := by
  refine ⟨fun h i j k hij hik hjk ↦ ?_, fun h i j k hij hik hjk ↦ ?_⟩
  · simpa using h (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
  · simpa using h (e.symm i) (e.symm j) (e.symm k) (e.symm.injective.ne hij)
      (e.symm.injective.ne hik) (e.symm.injective.ne hjk)

@[simp, grind =]
theorem isAcuteTriangle_reindex (t : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    IsAcuteTriangle (t.reindex e) ↔ IsAcuteTriangle t := by
  rw [isAcuteTriangle_iff_acuteAngled, isAcuteTriangle_iff_acuteAngled, t.acuteAngled_reindex_iff]

private lemma circumcentricDualHalfEdge_sq_eq (t : Affine.Triangle ℝ P) (i j : Fin 3) :
    circumcentricDualHalfEdge t i j ^ 2 =
      t.circumradius ^ 2 - (dist (t.points i) (t.points j) / 2) ^ 2 := by
  have hap := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    t.circumcenter (t.points i) (t.points j)
  rw [t.dist_circumcenter_eq_circumradius' i, t.dist_circumcenter_eq_circumradius' j,
    ← circumcentricDualHalfEdge_def] at hap
  linarith

private lemma sin_angle_pos_of_ne (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < Real.sin (∠ (t.points i) (t.points k) (t.points j)) :=
  sin_pos_of_not_collinear
    ((affineIndependent_iff_not_collinear_of_ne hik hij hjk.symm).mp t.independent)

private lemma dist_eq_two_mul_circumradius_mul_sin (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (t.points i) (t.points j) =
      2 * t.circumradius * Real.sin (∠ (t.points i) (t.points k) (t.points j)) :=
  (div_eq_iff (sin_angle_pos_of_ne t hij hik hjk).ne').mp
    (t.dist_div_sin_angle_eq_two_mul_circumradius hik hij hjk.symm)

/-- If the interior angle at `t.points k` is `π / 2`, the circumcentric dual half-edge opposite `k`
vanishes. -/
theorem circumcentricDualHalfEdge_eq_zero_of_angle_eq_pi_div_two (t : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hright : ∠ (t.points i) (t.points k) (t.points j) = Real.pi / 2) :
    circumcentricDualHalfEdge t i j = 0 := by
  have hd := dist_eq_two_mul_circumradius_mul_sin t hij hik hjk
  rw [hright, Real.sin_pi_div_two, mul_one] at hd
  have hsq := circumcentricDualHalfEdge_sq_eq t i j
  rw [hd] at hsq
  exact sq_eq_zero_iff.mp (by linarith)

/-- **Right-angle circumcenter specialization**: if `∠ (t.points i) (t.points k) (t.points j) =
π / 2` for distinct vertices `i, j, k`, then `t.circumcenter` is the midpoint of the hypotenuse
between `t.points i` and `t.points j`. -/
theorem circumcenter_eq_midpoint_of_angle_eq_pi_div_two (t : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hright : ∠ (t.points i) (t.points k) (t.points j) = Real.pi / 2) :
    t.circumcenter = midpoint ℝ (t.points i) (t.points j) :=
  dist_eq_zero.mp (circumcentricDualHalfEdge_eq_zero_of_angle_eq_pi_div_two t hij hik hjk hright)

/-- **Cotangent dual half-edge identity**: on a non-obtuse Euclidean triangle `t`, for any distinct
vertex indices `i, j, k : Fin 3`, the circumcentric dual half-edge length across `{i, j}` equals
`(1 / 2) * dist (t.points i) (t.points j) * cot (∠ (t.points i) (t.points k) (t.points j))`. -/
theorem circumcentricDualHalfEdge_eq_half_dist_mul_cot {t : Affine.Triangle ℝ P}
    (ht : IsNonObtuseTriangle t) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    circumcentricDualHalfEdge t i j =
      (1 / 2) * dist (t.points i) (t.points j) *
        Real.cot (∠ (t.points i) (t.points k) (t.points j)) := by
  set γ := ∠ (t.points i) (t.points k) (t.points j)
  have hsin_pos : 0 < Real.sin γ := sin_angle_pos_of_ne t hij hik hjk
  have hcos_nonneg : 0 ≤ Real.cos γ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg (t.points i) (t.points k) (t.points j),
      Real.pi_pos], ht i j k hij hik hjk⟩
  have hc : dist (t.points i) (t.points j) = 2 * t.circumradius * Real.sin γ :=
    dist_eq_two_mul_circumradius_mul_sin t hij hik hjk
  have hsq : circumcentricDualHalfEdge t i j ^ 2 =
      ((1 / 2) * dist (t.points i) (t.points j) * Real.cot γ) ^ 2 := by
    rw [circumcentricDualHalfEdge_sq_eq, Real.cot_eq_cos_div_sin, hc]
    field_simp [hsin_pos.ne']
    linear_combination -t.circumradius ^ 2 * Real.sin_sq_add_cos_sq γ
  have hrhs_nonneg : 0 ≤ (1 / 2) * dist (t.points i) (t.points j) * Real.cot γ := by
    rw [Real.cot_eq_cos_div_sin]; positivity
  exact (sq_eq_sq₀ (circumcentricDualHalfEdge_nonneg t i j) hrhs_nonneg).mp hsq

/-- **Circumcentric kite area partition**: on a non-obtuse Euclidean triangle `t`, the three corner
circumcentric kite areas sum to the two-dimensional Euclidean area `t.volume`. -/
theorem sum_circumcentricKiteArea_eq_volume {t : Affine.Triangle ℝ P}
    (ht : IsNonObtuseTriangle t) :
    ∑ i : Fin 3, circumcentricKiteArea t i = t.volume := by
  rw [Fin.sum_univ_three]
  simp only [circumcentricKiteArea_def, Fin.isValue, show (0 : Fin 3) + 1 = 1 by decide,
    show (0 : Fin 3) + 2 = 2 by decide, show (1 : Fin 3) + 1 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 1 = 0 by decide,
    show (2 : Fin 3) + 2 = 1 by decide]
  rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 0),
    dist_comm (t.points 2) (t.points 1), circumcentricDualHalfEdge_comm t 1 0,
    circumcentricDualHalfEdge_comm t 2 0, circumcentricDualHalfEdge_comm t 2 1,
    circumcentricDualHalfEdge_eq_half_dist_mul_cot ht (k := 2) (by decide) (by decide)
      (by decide),
    circumcentricDualHalfEdge_eq_half_dist_mul_cot ht (k := 1) (by decide) (by decide)
      (by decide),
    circumcentricDualHalfEdge_eq_half_dist_mul_cot ht (k := 0) (by decide) (by decide)
      (by decide)]
  set γ₀ := ∠ (t.points 1) (t.points 0) (t.points 2)
  set γ₁ := ∠ (t.points 0) (t.points 1) (t.points 2)
  set γ₂ := ∠ (t.points 0) (t.points 2) (t.points 1)
  have hd01 : dist (t.points 0) (t.points 1) = 2 * t.circumradius * Real.sin γ₂ :=
    dist_eq_two_mul_circumradius_mul_sin t (by decide) (by decide) (by decide)
  have hd02 : dist (t.points 0) (t.points 2) = 2 * t.circumradius * Real.sin γ₁ :=
    dist_eq_two_mul_circumradius_mul_sin t (by decide) (by decide) (by decide)
  have hd12 : dist (t.points 1) (t.points 2) = 2 * t.circumradius * Real.sin γ₀ :=
    dist_eq_two_mul_circumradius_mul_sin t (by decide) (by decide) (by decide)
  have hvol : t.volume =
      2⁻¹ * dist (t.points 0) (t.points 1) * dist (t.points 0) (t.points 2) * Real.sin γ₀ := by
    rw [dist_comm (t.points 0) (t.points 1)]
    exact Affine.Triangle.volume_eq_mul_sin t (by decide) (by decide) (by decide)
  have hs0 : Real.sin γ₀ ≠ 0 := (sin_angle_pos_of_ne t (by decide) (by decide) (by decide)).ne'
  have hs1 : Real.sin γ₁ ≠ 0 := (sin_angle_pos_of_ne t (by decide) (by decide) (by decide)).ne'
  have hs2 : Real.sin γ₂ ≠ 0 := (sin_angle_pos_of_ne t (by decide) (by decide) (by decide)).ne'
  have hγ₂_eq : γ₂ = Real.pi - (γ₀ + γ₁) := by
    have hp := angle_add_angle_add_angle_eq_pi (t.points 2)
      (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
    have hc1 : ∠ (t.points 1) (t.points 2) (t.points 0) = γ₂ := angle_comm _ _ _
    have hc2 : ∠ (t.points 2) (t.points 0) (t.points 1) = γ₀ := angle_comm _ _ _
    linarith
  have hsin₂ : Real.sin γ₂ = Real.sin γ₀ * Real.cos γ₁ + Real.cos γ₀ * Real.sin γ₁ := by
    rw [hγ₂_eq, Real.sin_pi_sub, Real.sin_add]
  have hcos₂ : Real.cos γ₂ = Real.sin γ₀ * Real.sin γ₁ - Real.cos γ₀ * Real.cos γ₁ := by
    rw [hγ₂_eq, Real.cos_pi_sub, Real.cos_add]; ring
  rw [hvol, hd01, hd02, hd12, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin]
  field_simp [hs0, hs1, hs2]
  rw [hsin₂, hcos₂]
  linear_combination
    (2 * t.circumradius ^ 2 * Real.sin γ₁ * Real.cos γ₁) * (Real.sin_sq_add_cos_sq γ₀).symm +
    (2 * t.circumradius ^ 2 * Real.sin γ₀ * Real.cos γ₀) * (Real.sin_sq_add_cos_sq γ₁).symm

end TriangleTorsor

section TriangleWellCentered

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

private def triangleGramDet (t : Affine.Triangle ℝ P) : ℝ :=
  ‖t.points 1 - t.points 0‖ ^ 2 * ‖t.points 2 - t.points 0‖ ^ 2 -
    ⟪t.points 1 - t.points 0, t.points 2 - t.points 0⟫ ^ 2

private lemma triangleGramDet_pos (t : Affine.Triangle ℝ P) : 0 < triangleGramDet t := by
  have hsin : 0 < Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) :=
    sin_angle_pos_of_ne t (by decide) (by decide) (by decide)
  have hn1 : 0 < ‖t.points 1 - t.points 0‖ :=
    norm_sub_pos_iff.mpr (t.independent.injective.ne (by decide))
  have hn2 : 0 < ‖t.points 2 - t.points 0‖ :=
    norm_sub_pos_iff.mpr (t.independent.injective.ne (by decide))
  have hprod : 0 < Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) *
      (‖t.points 1 - t.points 0‖ * ‖t.points 2 - t.points 0‖) := by positivity
  rw [angle, vsub_eq_sub, vsub_eq_sub,
    InnerProductGeometry.sin_angle_mul_norm_mul_norm] at hprod
  simpa only [triangleGramDet, real_inner_self_eq_norm_sq, sq] using Real.sqrt_pos.mp hprod

private def triangleCircumcenterWeight (t : Affine.Triangle ℝ P) : Fin 3 → ℝ :=
  ![‖t.points 1 - t.points 2‖ ^ 2 *
      ⟪t.points 1 - t.points 0, t.points 2 - t.points 0⟫ / (2 * triangleGramDet t),
    ‖t.points 2 - t.points 0‖ ^ 2 *
      ⟪t.points 2 - t.points 1, t.points 0 - t.points 1⟫ / (2 * triangleGramDet t),
    ‖t.points 0 - t.points 1‖ ^ 2 *
      ⟪t.points 0 - t.points 2, t.points 1 - t.points 2⟫ / (2 * triangleGramDet t)]

private lemma sum_triangleCircumcenterWeight (t : Affine.Triangle ℝ P) :
    ∑ i : Fin 3, triangleCircumcenterWeight t i = 1 := by
  have hG : triangleGramDet t ≠ 0 := (triangleGramDet_pos t).ne'
  rw [Fin.sum_univ_three]
  simp only [triangleCircumcenterWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hG]
  set e₁ := t.points 1 - t.points 0
  set e₂ := t.points 2 - t.points 0
  have he₁ : t.points 1 - t.points 0 = e₁ := rfl
  have he₂ : t.points 2 - t.points 0 = e₂ := rfl
  have h12 : t.points 1 - t.points 2 = e₁ - e₂ := by simp [e₁, e₂]
  have h21 : t.points 2 - t.points 1 = e₂ - e₁ := by simp [e₁, e₂]
  have h01 : t.points 0 - t.points 1 = -e₁ := by simp [e₁]
  have h02 : t.points 0 - t.points 2 = -e₂ := by simp [e₂]
  dsimp [triangleGramDet]
  rw [he₁, he₂, h12, h21, h01, h02]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_comm e₂ e₁]
  ring

private lemma circumcenter_eq_affineCombination_weight (t : Affine.Triangle ℝ P) :
    Finset.univ.affineCombination ℝ t.points (triangleCircumcenterWeight t) = t.circumcenter := by
  set w := triangleCircumcenterWeight t
  set q := Finset.univ.affineCombination ℝ t.points w
  have hw : ∑ i : Fin 3, w i = 1 := sum_triangleCircumcenterWeight t
  have hG : triangleGramDet t ≠ 0 := (triangleGramDet_pos t).ne'
  set e₁ := t.points 1 - t.points 0
  set e₂ := t.points 2 - t.points 0
  have hqp₀ : q - t.points 0 = w 1 • e₁ + w 2 • e₂ := by
    have hlin : q = w 0 • t.points 0 + w 1 • t.points 1 + w 2 • t.points 2 := by
      rw [show q = ∑ i : Fin 3, w i • t.points i from
        Finset.affineCombination_eq_linear_combination Finset.univ t.points w hw,
        Fin.sum_univ_three]
    have hw3 : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw
    calc
      q - t.points 0 = (w 0 • t.points 0 + w 1 • t.points 1 + w 2 • t.points 2) -
          (w 0 + w 1 + w 2) • t.points 0 := by rw [hlin, hw3, one_smul]
      _ = w 1 • (t.points 1 - t.points 0) + w 2 • (t.points 2 - t.points 0) := by module
  have he₁ : t.points 1 - t.points 0 = e₁ := rfl
  have he₂ : t.points 2 - t.points 0 = e₂ := rfl
  have h12 : t.points 1 - t.points 2 = e₁ - e₂ := by simp [e₁, e₂]
  have h21 : t.points 2 - t.points 1 = e₂ - e₁ := by simp [e₁, e₂]
  have h01 : t.points 0 - t.points 1 = -e₁ := by simp [e₁]
  have h02 : t.points 0 - t.points 2 = -e₂ := by simp [e₂]
  have hinner1 : 2 * ⟪q - t.points 0, e₁⟫ = ‖e₁‖ ^ 2 := by
    rw [hqp₀, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [w, triangleCircumcenterWeight, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hG]
    dsimp [triangleGramDet]
    rw [he₁, he₂, h21, h01, h02, h12]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_neg_left,
      inner_neg_right, real_inner_comm e₂ e₁]
    ring
  have hinner2 : 2 * ⟪q - t.points 0, e₂⟫ = ‖e₂‖ ^ 2 := by
    rw [hqp₀, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [w, triangleCircumcenterWeight, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hG]
    dsimp [triangleGramDet]
    rw [he₁, he₂, h21, h01, h02, h12]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_neg_left,
      inner_neg_right, real_inner_comm e₂ e₁]
    ring
  have hd1 : dist (t.points 1) q = dist (t.points 0) q := by
    rw [dist_comm (t.points 1) q, dist_comm (t.points 0) q, dist_eq_norm, dist_eq_norm,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      show q - t.points 1 = (q - t.points 0) - e₁ by simp [e₁], norm_sub_sq_real]
    linarith
  have hd2 : dist (t.points 2) q = dist (t.points 0) q := by
    rw [dist_comm (t.points 2) q, dist_comm (t.points 0) q, dist_eq_norm, dist_eq_norm,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      show q - t.points 2 = (q - t.points 0) - e₂ by simp [e₂], norm_sub_sq_real]
    linarith
  refine t.eq_circumcenter_of_dist_eq (affineCombination_mem_affineSpan hw t.points)
    (r := dist (t.points 0) q) fun i ↦ ?_
  fin_cases i
  · rfl
  · exact hd1
  · exact hd2

private lemma triangleCircumcenterWeight_exists_pos_mul_cos (t : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hw : triangleCircumcenterWeight t k =
      ‖t.points i - t.points j‖ ^ 2 *
        ⟪t.points i - t.points k, t.points j - t.points k⟫ / (2 * triangleGramDet t)) :
    ∃ c > 0, triangleCircumcenterWeight t k =
      c * Real.cos (∠ (t.points i) (t.points k) (t.points j)) := by
  have hG : 0 < 2 * triangleGramDet t := by linarith [triangleGramDet_pos t]
  have hnorm : 0 < ‖t.points i - t.points j‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (t.independent.injective.ne hij))
  have hd1 : 0 < ‖t.points i - t.points k‖ :=
    norm_sub_pos_iff.mpr (t.independent.injective.ne hik)
  have hd2 : 0 < ‖t.points j - t.points k‖ :=
    norm_sub_pos_iff.mpr (t.independent.injective.ne hjk)
  refine ⟨‖t.points i - t.points j‖ ^ 2 *
    (‖t.points i - t.points k‖ * ‖t.points j - t.points k‖) / (2 * triangleGramDet t),
    by positivity, ?_⟩
  rw [hw, angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  ring

private lemma triangleCircumcenterWeight_nonneg_iff (t : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hw : triangleCircumcenterWeight t k =
      ‖t.points i - t.points j‖ ^ 2 *
        ⟪t.points i - t.points k, t.points j - t.points k⟫ / (2 * triangleGramDet t)) :
    0 ≤ triangleCircumcenterWeight t k ↔
      ∠ (t.points i) (t.points k) (t.points j) ≤ Real.pi / 2 := by
  obtain ⟨c, hc_pos, hwc⟩ := triangleCircumcenterWeight_exists_pos_mul_cos t hij hik hjk hw
  rw [hwc, mul_nonneg_iff_of_pos_left hc_pos, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩

private lemma triangleCircumcenterWeight_pos_iff (t : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hw : triangleCircumcenterWeight t k =
      ‖t.points i - t.points j‖ ^ 2 *
        ⟪t.points i - t.points k, t.points j - t.points k⟫ / (2 * triangleGramDet t)) :
    0 < triangleCircumcenterWeight t k ↔
      ∠ (t.points i) (t.points k) (t.points j) < Real.pi / 2 := by
  obtain ⟨c, hc_pos, hwc⟩ := triangleCircumcenterWeight_exists_pos_mul_cos t hij hik hjk hw
  rw [hwc, mul_pos_iff_of_pos_left hc_pos, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩

/-- Every non-obtuse Euclidean triangle is well-centered. -/
theorem IsNonObtuseTriangle.isWellCentered {t : Affine.Triangle ℝ P}
    (ht : IsNonObtuseTriangle t) : IsWellCentered t := by
  rw [isWellCentered_iff, ← circumcenter_eq_affineCombination_weight t]
  refine affineCombination_mem_convexHull (fun k _ ↦ ?_) (sum_triangleCircumcenterWeight t)
  fin_cases k
  · exact (triangleCircumcenterWeight_nonneg_iff t (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) rfl).mpr (ht 1 2 0 (by decide) (by decide) (by decide))
  · exact (triangleCircumcenterWeight_nonneg_iff t (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) rfl).mpr (ht 2 0 1 (by decide) (by decide) (by decide))
  · exact (triangleCircumcenterWeight_nonneg_iff t (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) rfl).mpr (ht 0 1 2 (by decide) (by decide) (by decide))

/-- A Euclidean triangle is well-centered if and only if it is non-obtuse. -/
theorem isWellCentered_iff_isNonObtuseTriangle (t : Affine.Triangle ℝ P) :
    IsWellCentered t ↔ IsNonObtuseTriangle t := by
  refine ⟨fun hwc ↦ ?_, IsNonObtuseTriangle.isWellCentered⟩
  rw [isWellCentered_iff, t.convexHull_eq_closedInterior,
    ← circumcenter_eq_affineCombination_weight,
    t.affineCombination_mem_closedInterior_iff (sum_triangleCircumcenterWeight t)] at hwc
  have h0 := (triangleCircumcenterWeight_nonneg_iff t (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide) rfl).mp (hwc 0).1
  have h1 := (triangleCircumcenterWeight_nonneg_iff t (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide) rfl).mp (hwc 1).1
  have h2 := (triangleCircumcenterWeight_nonneg_iff t (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) rfl).mp (hwc 2).1
  have h0' : ∠ (t.points 2) (t.points 0) (t.points 1) ≤ Real.pi / 2 :=
    angle_comm (t.points 1) (t.points 0) (t.points 2) ▸ h0
  have h1' : ∠ (t.points 0) (t.points 1) (t.points 2) ≤ Real.pi / 2 :=
    angle_comm (t.points 2) (t.points 1) (t.points 0) ▸ h1
  have h2' : ∠ (t.points 1) (t.points 2) (t.points 0) ≤ Real.pi / 2 :=
    angle_comm (t.points 0) (t.points 2) (t.points 1) ▸ h2
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [*] at *

/-- Every acute Euclidean triangle is strictly well-centered. -/
theorem IsAcuteTriangle.isStrictlyWellCentered {t : Affine.Triangle ℝ P}
    (ht : IsAcuteTriangle t) : IsStrictlyWellCentered t := by
  rw [isStrictlyWellCentered_iff, t.independent.mem_intrinsicInterior_convexHull_iff]
  refine ⟨triangleCircumcenterWeight t, fun k ↦ ?_, sum_triangleCircumcenterWeight t,
    circumcenter_eq_affineCombination_weight t⟩
  fin_cases k
  · exact (triangleCircumcenterWeight_pos_iff t (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) rfl).mpr (ht 1 2 0 (by decide) (by decide) (by decide))
  · exact (triangleCircumcenterWeight_pos_iff t (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) rfl).mpr (ht 2 0 1 (by decide) (by decide) (by decide))
  · exact (triangleCircumcenterWeight_pos_iff t (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) rfl).mpr (ht 0 1 2 (by decide) (by decide) (by decide))

/-- A Euclidean triangle is strictly well-centered if and only if it is acute. -/
theorem isStrictlyWellCentered_iff_isAcuteTriangle (t : Affine.Triangle ℝ P) :
    IsStrictlyWellCentered t ↔ IsAcuteTriangle t := by
  refine ⟨fun hswc ↦ ?_, IsAcuteTriangle.isStrictlyWellCentered⟩
  rw [isStrictlyWellCentered_iff, t.independent.mem_intrinsicInterior_convexHull_iff] at hswc
  obtain ⟨w, hw_pos, hw_sum, hw_eq⟩ := hswc
  have hw_eq' : ∀ k ∈ (Finset.univ : Finset (Fin 3)), w k = triangleCircumcenterWeight t k :=
    (t.independent.affineCombination_eq_iff_eq hw_sum (sum_triangleCircumcenterWeight t)).mp
      (hw_eq.trans (circumcenter_eq_affineCombination_weight t).symm)
  have h0 := (triangleCircumcenterWeight_pos_iff t (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide) rfl).mp (hw_eq' 0 (Finset.mem_univ _) ▸ hw_pos 0)
  have h1 := (triangleCircumcenterWeight_pos_iff t (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide) rfl).mp (hw_eq' 1 (Finset.mem_univ _) ▸ hw_pos 1)
  have h2 := (triangleCircumcenterWeight_pos_iff t (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) rfl).mp (hw_eq' 2 (Finset.mem_univ _) ▸ hw_pos 2)
  rw [isAcuteTriangle_iff_acuteAngled]
  exact Affine.Triangle.acuteAngled_iff_angle_lt.mpr
    ⟨angle_comm (t.points 2) (t.points 1) (t.points 0) ▸ h1,
      angle_comm (t.points 0) (t.points 2) (t.points 1) ▸ h2,
      angle_comm (t.points 1) (t.points 0) (t.points 2) ▸ h0⟩

end TriangleWellCentered

end PaperLib.Affine.Simplex

/-! ### Section 3: Simplicial Flags and Circumcentric Dual Cells -/

namespace PaperLib.AbstractSimplicialComplex

variable {ι P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

private def faceCircumsphere (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces) :
    Sphere P :=
  have : Nonempty σ.1 := (K.isRelLowerSet_faces σ.2).1.to_subtype
  (hInd σ.1 σ.2).existsUnique_dist_eq.choose

private lemma faceCircumsphere_spec (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces) :
    ((faceCircumsphere K emb hInd σ).center ∈ affineSpan ℝ (emb '' (σ.1 : Set ι)) ∧
      emb '' (σ.1 : Set ι) ⊆ (faceCircumsphere K emb hInd σ : Set P)) ∧
      ∀ cs : Sphere P,
        cs.center ∈ affineSpan ℝ (emb '' (σ.1 : Set ι)) ∧ emb '' (σ.1 : Set ι) ⊆ (cs : Set P) →
          cs = faceCircumsphere K emb hInd σ := by
  have : Nonempty σ.1 := (K.isRelLowerSet_faces σ.2).1.to_subtype
  have hrange : Set.range (fun x : σ.1 ↦ emb x.1) = emb '' (σ.1 : Set ι) := by ext p; simp
  simpa only [faceCircumsphere, hrange] using (hInd σ.1 σ.2).existsUnique_dist_eq.choose_spec

/-- The circumcenter of an embedded face `σ` of an abstract simplicial complex `K` under an
affinely independent vertex map `emb : ι → P`. -/
def faceCircumcenter (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces) : P :=
  (faceCircumsphere K emb hInd σ).center

/-- The circumradius of an embedded face `σ` of an abstract simplicial complex `K` under an
affinely independent vertex map `emb : ι → P`. -/
def faceCircumradius (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces) : ℝ :=
  (faceCircumsphere K emb hInd σ).radius

/-- The circumcenter of a face `σ` lies in the affine span of its embedded vertices. -/
theorem faceCircumcenter_mem_affineSpan (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces) :
    faceCircumcenter K emb hInd σ ∈ affineSpan ℝ (emb '' (σ.1 : Set ι)) :=
  (faceCircumsphere_spec K emb hInd σ).1.1

/-- Every embedded vertex of `σ` has distance `faceCircumradius` from `faceCircumcenter`. -/
@[simp]
theorem dist_emb_faceCircumcenter_eq_faceCircumradius (K : AbstractSimplicialComplex ι)
    (emb : ι → P) (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1))
    (σ : K.faces) {v : ι} (hv : v ∈ σ.1) :
    dist (emb v) (faceCircumcenter K emb hInd σ) = faceCircumradius K emb hInd σ :=
  dist_of_mem_subset_sphere (Set.mem_image_of_mem emb hv) (faceCircumsphere_spec K emb hInd σ).1.2

/-- All embedded vertices of `σ` are equidistant from `faceCircumcenter`. -/
theorem dist_emb_faceCircumcenter_eq (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1))
    (σ : K.faces) {u w : ι} (hu : u ∈ σ.1) (hw : w ∈ σ.1) :
    dist (emb u) (faceCircumcenter K emb hInd σ) =
      dist (emb w) (faceCircumcenter K emb hInd σ) := by
  rw [dist_emb_faceCircumcenter_eq_faceCircumradius K emb hInd σ hu,
    dist_emb_faceCircumcenter_eq_faceCircumradius K emb hInd σ hw]

/-- Uniqueness characterization of `faceCircumcenter`: any point in the affine span of `emb '' σ`
equidistant from all embedded vertices of `σ` equals `faceCircumcenter K emb hInd σ`. -/
theorem eq_faceCircumcenter_of_dist_eq (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces)
    {p : P} (hp : p ∈ affineSpan ℝ (emb '' (σ.1 : Set ι)))
    {r : ℝ} (hr : ∀ v ∈ σ.1, dist (emb v) p = r) :
    p = faceCircumcenter K emb hInd σ := by
  have hsub : emb '' (σ.1 : Set ι) ⊆ (⟨p, r⟩ : Sphere P) := by
    rintro _ ⟨v, hv, rfl⟩; exact hr v hv
  exact congrArg Sphere.center ((faceCircumsphere_spec K emb hInd σ).2 ⟨p, r⟩ ⟨hp, hsub⟩)

/-- Agreement of `faceCircumcenter` with `Affine.Simplex.circumcenter` for any indexed Euclidean
simplex spanning the same embedded vertex set. -/
theorem faceCircumcenter_eq_simplex_circumcenter (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ : K.faces)
    {n : ℕ} (s : Affine.Simplex ℝ P n) (hs : Set.range s.points = emb '' (σ.1 : Set ι)) :
    faceCircumcenter K emb hInd σ = s.circumcenter := by
  symm
  refine eq_faceCircumcenter_of_dist_eq K emb hInd σ
    (hs ▸ s.circumcenter_mem_affineSpan) (r := s.circumradius) fun v hv ↦ ?_
  obtain ⟨i, hi⟩ : emb v ∈ Set.range s.points := hs ▸ Set.mem_image_of_mem emb hv
  rw [← hi, s.dist_circumcenter_eq_circumradius i]

/-- A list of faces of `K` is a *strict face chain* (or *face flag*) starting at `σ₀` if it is
nonempty, begins with `σ₀`, and satisfies `a.1 ⊂ b.1` for every consecutive pair `(a, b)`. -/
def IsFaceChain (K : AbstractSimplicialComplex ι) (σ₀ : K.faces) (chain : List K.faces) : Prop :=
  chain ≠ [] ∧ chain.head? = some σ₀ ∧ chain.IsChain (fun a b ↦ a.1 ⊂ b.1)

theorem isFaceChain_def (K : AbstractSimplicialComplex ι) (σ₀ : K.faces) (chain : List K.faces) :
    IsFaceChain K σ₀ chain =
      (chain ≠ [] ∧ chain.head? = some σ₀ ∧ chain.IsChain (fun a b ↦ a.1 ⊂ b.1)) := by rfl

@[grind =]
theorem isFaceChain_iff (K : AbstractSimplicialComplex ι) (σ₀ : K.faces) (chain : List K.faces) :
    IsFaceChain K σ₀ chain ↔
      chain ≠ [] ∧ chain.head? = some σ₀ ∧ chain.IsChain (fun a b ↦ a.1 ⊂ b.1) := by rfl

/-- The singleton list `[σ₀]` is a valid face chain starting at `σ₀`. -/
theorem isFaceChain_singleton (K : AbstractSimplicialComplex ι) (σ₀ : K.faces) :
    IsFaceChain K σ₀ [σ₀] :=
  ⟨by simp, rfl, List.IsChain.singleton σ₀⟩

/-- A two-face flag `[σ₀, σ₁]` with `σ₀.1 ⊂ σ₁.1` is a valid face chain starting at `σ₀`. -/
theorem isFaceChain_pair (K : AbstractSimplicialComplex ι) {σ₀ σ₁ : K.faces}
    (h : σ₀.1 ⊂ σ₁.1) : IsFaceChain K σ₀ [σ₀, σ₁] :=
  ⟨by simp, rfl, List.isChain_cons_cons.mpr ⟨h, List.IsChain.singleton σ₁⟩⟩

/-- The *circumcentric dual cell* `D(σ₀)` of a face `σ₀ ∈ K` in an affinely independent Euclidean
realization `(K, emb)`, defined as the union over all strict face chains `σ₀ ⊂ σ₁ ⊂ ⋯ ⊂ σᵣ` in
`K` of the intrinsic interior of the convex hull of `{c(σ₀), c(σ₁), …, c(σᵣ)}`. -/
def circumcentricDualCell (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ₀ : K.faces) :
    Set P :=
  ⋃ (chain : {L : List K.faces // IsFaceChain K σ₀ L}),
    intrinsicInterior ℝ
      (convexHull ℝ (Set.range fun x : {f // f ∈ chain.1} ↦ faceCircumcenter K emb hInd x.1))

theorem circumcentricDualCell_def (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ₀ : K.faces) :
    circumcentricDualCell K emb hInd σ₀ =
      ⋃ (chain : {L : List K.faces // IsFaceChain K σ₀ L}),
        intrinsicInterior ℝ (convexHull ℝ
          (Set.range fun x : {f // f ∈ chain.1} ↦ faceCircumcenter K emb hInd x.1)) := by rfl

/-- Every face circumcenter `c(σ₀)` belongs to its own circumcentric dual cell `D(σ₀)` via the
singleton chain `[σ₀]`. -/
theorem faceCircumcenter_mem_circumcentricDualCell (K : AbstractSimplicialComplex ι)
    (emb : ι → P) (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1))
    (σ₀ : K.faces) :
    faceCircumcenter K emb hInd σ₀ ∈ circumcentricDualCell K emb hInd σ₀ := by
  rw [circumcentricDualCell_def, Set.mem_iUnion]
  refine ⟨⟨[σ₀], isFaceChain_singleton K σ₀⟩, ?_⟩
  have hrange : (Set.range fun x : {f // f ∈ ([σ₀] : List K.faces)} ↦
      faceCircumcenter K emb hInd x.1) = {faceCircumcenter K emb hInd σ₀} := by
    ext p; simp [eq_comm]
  rw [hrange, convexHull_singleton, intrinsicInterior_singleton]
  exact Set.mem_singleton _

/-- Every circumcentric dual cell `D(σ₀)` is nonempty. -/
theorem circumcentricDualCell_nonempty (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1)) (σ₀ : K.faces) :
    (circumcentricDualCell K emb hInd σ₀).Nonempty :=
  ⟨faceCircumcenter K emb hInd σ₀, faceCircumcenter_mem_circumcentricDualCell K emb hInd σ₀⟩

/-- The circumcenter of a singleton `0`-face `{v}` equals the embedded vertex `emb v`. -/
theorem faceCircumcenter_singleton (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1))
    {σ : K.faces} {v : ι} (hσ : σ.1 = {v}) :
    faceCircumcenter K emb hInd σ = emb v := by
  symm
  refine eq_faceCircumcenter_of_dist_eq K emb hInd σ ?_ (r := 0) fun x hx ↦ ?_
  · rw [hσ, Finset.coe_singleton, Set.image_singleton]
    exact subset_affineSpan ℝ _ (Set.mem_singleton _)
  · rw [hσ, Finset.mem_singleton] at hx; simp [hx]

/-- The circumcenter of a pair face `{u, w}` equals the midpoint `midpoint ℝ (emb u) (emb w)`. -/
theorem faceCircumcenter_pair [DecidableEq ι] (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ σ ∈ K.faces, AffineIndependent ℝ (fun x : σ ↦ emb x.1))
    {σ : K.faces} {u w : ι} (hσ : σ.1 = {u, w}) :
    faceCircumcenter K emb hInd σ = midpoint ℝ (emb u) (emb w) := by
  symm
  refine eq_faceCircumcenter_of_dist_eq K emb hInd σ ?_
    (r := dist (emb u) (midpoint ℝ (emb u) (emb w))) fun x hx ↦ ?_
  · rw [hσ, Finset.coe_pair, Set.image_pair]
    exact AffineMap.lineMap_mem (⅟2 : ℝ)
      (subset_affineSpan ℝ _ (Set.mem_insert _ _))
      (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [hσ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · simp only [dist_right_midpoint, dist_left_midpoint]

end PaperLib.AbstractSimplicialComplex

/-! ### Section 4: Concrete Planar Triangle Archetypes in `EuclideanSpace ℝ (Fin 2)` -/

namespace PaperLib.EuclideanGeometry

private lemma affineIndependent_fin3_2d {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hg0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hg1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg0 hg1
  have hmul1 : g ⟨1, by decide⟩ *
      ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) = 0 := by
    linear_combination (p₂ 1 - p₀ 1) * hg0 - (p₂ 0 - p₀ 0) * hg1
  have hmul2 : g ⟨2, by decide⟩ *
      ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) = 0 := by
    linear_combination -(p₁ 1 - p₀ 1) * hg0 + (p₁ 0 - p₀ 0) * hg1
  rcases i with ⟨x, hx⟩
  fin_cases x
  · contradiction
  · exact (mul_eq_zero.mp hmul1).resolve_right hdet
  · exact (mul_eq_zero.mp hmul2).resolve_right hdet

private lemma dist_toLp_fin2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq]

private lemma mem_affineSpan_triangle2D (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : p ∈ affineSpan ℝ (Set.range t.points) := by
  have htop : affineSpan ℝ (Set.range t.points) = ⊤ :=
    t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  rw [htop]; trivial

/-- The unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)` with vertices `(0, 0)`, `(1, 0)`,
and `(1 / 2, √3 / 2)`. -/
def equilateralTriangle2D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, √3 / 2]]
  independent := affineIndependent_fin3_2d (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 - 0) * (√3 / 2 - 0) - (0 - 0) * (1 / 2 - 0) = √3 / 2 by ring]; positivity)

/-- Explicit vertex tuple of `equilateralTriangle2D`. -/
theorem equilateralTriangle2D_points :
    equilateralTriangle2D.points =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, √3 / 2]] := by
  rfl

/-- `equilateralTriangle2D` has unit side lengths and is equilateral. -/
theorem equilateralTriangle2D_equilateral : equilateralTriangle2D.Equilateral := by
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  dsimp [equilateralTriangle2D]
  rw [dist_toLp_fin2, dist_toLp_fin2, dist_toLp_fin2]
  have h3 : (√3 / 2) ^ 2 = (3 : ℝ) / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor <;> (congr 1; linarith)

private lemma equilateralTriangle2D_dist {i j : Fin 3} (hij : i ≠ j) :
    dist (equilateralTriangle2D.points i) (equilateralTriangle2D.points j) = 1 := by
  have hd01 : dist (equilateralTriangle2D.points 0) (equilateralTriangle2D.points 1) = 1 := by
    dsimp [equilateralTriangle2D]; rw [dist_toLp_fin2]; norm_num
  rw [equilateralTriangle2D_equilateral.dist_eq hij (by decide : (0 : Fin 3) ≠ 1), hd01]

/-- The circumcenter of `equilateralTriangle2D` is `(1 / 2, 1 / (2 * √3))`. -/
theorem equilateralTriangle2D_circumcenter :
    equilateralTriangle2D.circumcenter = WithLp.toLp 2 ![1 / 2, 1 / (2 * √3)] := by
  symm
  refine equilateralTriangle2D.eq_circumcenter_of_dist_eq
    (mem_affineSpan_triangle2D equilateralTriangle2D _) (r := 1 / √3) fun i ↦ ?_
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : (√3 : ℝ) ≠ 0 := by positivity
  fin_cases i <;>
    (dsimp [equilateralTriangle2D]; rw [dist_toLp_fin2]
     refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
     rw [Real.sq_sqrt (by positivity)]; field_simp [hne3]; nlinarith [hsq3])

/-- `equilateralTriangle2D` is an acute Euclidean triangle. -/
theorem equilateralTriangle2D_isAcuteTriangle :
    PaperLib.Affine.Simplex.IsAcuteTriangle equilateralTriangle2D :=
  (PaperLib.Affine.Simplex.isAcuteTriangle_iff_acuteAngled equilateralTriangle2D).mpr
    equilateralTriangle2D_equilateral.acuteAngled

/-- `equilateralTriangle2D` is strictly well-centered. -/
theorem equilateralTriangle2D_isStrictlyWellCentered :
    PaperLib.Affine.Simplex.IsStrictlyWellCentered equilateralTriangle2D :=
  equilateralTriangle2D_isAcuteTriangle.isStrictlyWellCentered

/-- `equilateralTriangle2D` is well-centered. -/
theorem equilateralTriangle2D_isWellCentered :
    PaperLib.Affine.Simplex.IsWellCentered equilateralTriangle2D :=
  equilateralTriangle2D_isStrictlyWellCentered.isWellCentered

/-- Every circumcentric dual half-edge of `equilateralTriangle2D` between distinct vertices has
length `1 / (2 * √3)`. -/
theorem equilateralTriangle2D_circumcentricDualHalfEdge {i j : Fin 3} (hij : i ≠ j) :
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge equilateralTriangle2D i j =
      1 / (2 * √3) := by
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact ⟨0, by decide, by decide⟩ |
        exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  rw [PaperLib.Affine.Simplex.circumcentricDualHalfEdge_eq_half_dist_mul_cot
    equilateralTriangle2D_isAcuteTriangle.isNonObtuseTriangle hij hik hjk,
    equilateralTriangle2D_dist hij,
    equilateralTriangle2D_equilateral.angle_eq_pi_div_three hik hij hjk.symm,
    Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsqrt3 : (√3 : ℝ) ≠ 0 := by positivity
  field_simp [hsqrt3]

/-- Every corner circumcentric kite area of `equilateralTriangle2D` equals `√3 / 12`. -/
theorem equilateralTriangle2D_circumcentricKiteArea (i : Fin 3) :
    PaperLib.Affine.Simplex.circumcentricKiteArea equilateralTriangle2D i = √3 / 12 := by
  have h1 : i ≠ i + 1 := by fin_cases i <;> decide
  have h2 : i ≠ i + 2 := by fin_cases i <;> decide
  rw [PaperLib.Affine.Simplex.circumcentricKiteArea_def, equilateralTriangle2D_dist h1,
    equilateralTriangle2D_dist h2, equilateralTriangle2D_circumcentricDualHalfEdge h1,
    equilateralTriangle2D_circumcentricDualHalfEdge h2]
  have hsqrt3 : (√3 : ℝ) ≠ 0 := by positivity
  field_simp [hsqrt3]
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- The axis-aligned right triangle in `EuclideanSpace ℝ (Fin 2)` with positive legs `a, b > 0`
and vertices `(0, 0)`, `(a, 0)`, `(0, b)`. -/
def rightTriangle2D (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![0, b]]
  independent := affineIndependent_fin3_2d (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (a - 0) * (b - 0) - (0 - 0) * (0 - 0) = a * b by ring]; positivity)

/-- Explicit vertex tuple of `rightTriangle2D a b ha hb`. -/
theorem rightTriangle2D_points (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (rightTriangle2D a b ha hb).points =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![0, b]] := by
  rfl

private lemma rightTriangle2D_angle_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∠ ((rightTriangle2D a b ha hb).points 1) ((rightTriangle2D a b ha hb).points 0)
      ((rightTriangle2D a b ha hb).points 2) = Real.pi / 2 := by
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  dsimp [rightTriangle2D]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- `rightTriangle2D a b ha hb` is a non-obtuse Euclidean triangle. -/
theorem rightTriangle2D_isNonObtuseTriangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.IsNonObtuseTriangle (rightTriangle2D a b ha hb) := by
  set t := rightTriangle2D a b ha hb
  have hsum : ∠ (t.points 1) (t.points 0) (t.points 2) +
      ∠ (t.points 0) (t.points 1) (t.points 2) +
      ∠ (t.points 0) (t.points 2) (t.points 1) = Real.pi := by
    have hp := angle_add_angle_add_angle_eq_pi (t.points 2)
      (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
    have hc1 : ∠ (t.points 1) (t.points 2) (t.points 0) =
        ∠ (t.points 0) (t.points 2) (t.points 1) := angle_comm _ _ _
    have hc2 : ∠ (t.points 2) (t.points 0) (t.points 1) =
        ∠ (t.points 1) (t.points 0) (t.points 2) := angle_comm _ _ _
    linarith
  have h0 : ∠ (t.points 1) (t.points 0) (t.points 2) = Real.pi / 2 :=
    rightTriangle2D_angle_zero ha hb
  have h0_le : ∠ (t.points 1) (t.points 0) (t.points 2) ≤ Real.pi / 2 := h0.le
  have h1_le : ∠ (t.points 0) (t.points 1) (t.points 2) ≤ Real.pi / 2 := by
    linarith [angle_nonneg (t.points 0) (t.points 2) (t.points 1)]
  have h2_le : ∠ (t.points 0) (t.points 2) (t.points 1) ≤ Real.pi / 2 := by
    linarith [angle_nonneg (t.points 0) (t.points 1) (t.points 2)]
  have h0' : ∠ (t.points 2) (t.points 0) (t.points 1) ≤ Real.pi / 2 :=
    angle_comm (t.points 1) (t.points 0) (t.points 2) ▸ h0_le
  have h1' : ∠ (t.points 2) (t.points 1) (t.points 0) ≤ Real.pi / 2 :=
    angle_comm (t.points 0) (t.points 1) (t.points 2) ▸ h1_le
  have h2' : ∠ (t.points 1) (t.points 2) (t.points 0) ≤ Real.pi / 2 :=
    angle_comm (t.points 0) (t.points 2) (t.points 1) ▸ h2_le
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [*] at *

/-- `rightTriangle2D a b ha hb` is well-centered. -/
theorem rightTriangle2D_isWellCentered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.IsWellCentered (rightTriangle2D a b ha hb) :=
  (rightTriangle2D_isNonObtuseTriangle ha hb).isWellCentered

/-- `rightTriangle2D a b ha hb` is not strictly well-centered because its circumcenter lies on the
hypotenuse boundary. -/
theorem rightTriangle2D_not_isStrictlyWellCentered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ PaperLib.Affine.Simplex.IsStrictlyWellCentered (rightTriangle2D a b ha hb) := by
  rw [PaperLib.Affine.Simplex.isStrictlyWellCentered_iff_isAcuteTriangle]
  intro hacute
  have hlt := hacute 1 2 0 (by decide) (by decide) (by decide)
  rw [rightTriangle2D_angle_zero ha hb] at hlt
  exact lt_irrefl _ hlt

/-- The circumcenter of `rightTriangle2D a b ha hb` is `(a / 2, b / 2)`. -/
theorem rightTriangle2D_circumcenter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rightTriangle2D a b ha hb).circumcenter = WithLp.toLp 2 ![a / 2, b / 2] := by
  rw [PaperLib.Affine.Simplex.circumcenter_eq_midpoint_of_angle_eq_pi_div_two
    (rightTriangle2D a b ha hb) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    (rightTriangle2D_angle_zero ha hb)]
  ext r; fin_cases r <;> (simp [rightTriangle2D, midpoint_eq_smul_add]; ring)

/-- The hypotenuse circumcentric dual half-edge of `rightTriangle2D a b ha hb` is `0`. -/
theorem rightTriangle2D_circumcentricDualHalfEdge_hypotenuse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge (rightTriangle2D a b ha hb) 1 2 = 0 :=
  PaperLib.Affine.Simplex.circumcentricDualHalfEdge_eq_zero_of_angle_eq_pi_div_two
    (rightTriangle2D a b ha hb) (k := 0) (by decide) (by decide) (by decide)
    (rightTriangle2D_angle_zero ha hb)

/-- The circumcentric dual half-edge across leg `(0, 1)` of `rightTriangle2D a b ha hb` equals
`b / 2`. -/
theorem rightTriangle2D_circumcentricDualHalfEdge_leg_zero_one {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge (rightTriangle2D a b ha hb) 0 1 = b / 2 := by
  rw [PaperLib.Affine.Simplex.circumcentricDualHalfEdge_def, rightTriangle2D_circumcenter ha hb]
  have hmid : midpoint ℝ ((rightTriangle2D a b ha hb).points 0)
      ((rightTriangle2D a b ha hb).points 1) = WithLp.toLp 2 ![a / 2, 0] := by
    ext r; fin_cases r <;> simp [rightTriangle2D, midpoint_eq_smul_add]; ring
  rw [hmid, dist_toLp_fin2, show (a / 2 - a / 2) ^ 2 + (b / 2 - 0) ^ 2 = (b / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The circumcentric dual half-edge across leg `(0, 2)` of `rightTriangle2D a b ha hb` equals
`a / 2`. -/
theorem rightTriangle2D_circumcentricDualHalfEdge_leg_zero_two {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge (rightTriangle2D a b ha hb) 0 2 = a / 2 := by
  rw [PaperLib.Affine.Simplex.circumcentricDualHalfEdge_def, rightTriangle2D_circumcenter ha hb]
  have hmid : midpoint ℝ ((rightTriangle2D a b ha hb).points 0)
      ((rightTriangle2D a b ha hb).points 2) = WithLp.toLp 2 ![0, b / 2] := by
    ext r; fin_cases r <;> simp [rightTriangle2D, midpoint_eq_smul_add]; ring
  rw [hmid, dist_toLp_fin2, show (a / 2 - 0) ^ 2 + (b / 2 - b / 2) ^ 2 = (a / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private lemma rightTriangle2D_dist_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist ((rightTriangle2D a b ha hb).points 0) ((rightTriangle2D a b ha hb).points 1) = a := by
  dsimp [rightTriangle2D]
  rw [dist_toLp_fin2, show (0 - a) ^ 2 + (0 - 0) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le]

private lemma rightTriangle2D_dist_zero_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist ((rightTriangle2D a b ha hb).points 0) ((rightTriangle2D a b ha hb).points 2) = b := by
  dsimp [rightTriangle2D]
  rw [dist_toLp_fin2, show (0 - 0) ^ 2 + (0 - b) ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb.le]

/-- At the right-angled corner `0`, `rightTriangle2D a b ha hb` has circumcentric kite area
`a * b / 4`. -/
theorem rightTriangle2D_circumcentricKiteArea_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.circumcentricKiteArea (rightTriangle2D a b ha hb) 0 = a * b / 4 := by
  rw [PaperLib.Affine.Simplex.circumcentricKiteArea_def, show (0 : Fin 3) + 1 = 1 by decide,
    show (0 : Fin 3) + 2 = 2 by decide, rightTriangle2D_dist_zero_one ha hb,
    rightTriangle2D_dist_zero_two ha hb,
    rightTriangle2D_circumcentricDualHalfEdge_leg_zero_one ha hb,
    rightTriangle2D_circumcentricDualHalfEdge_leg_zero_two ha hb]
  ring

/-- At acute corner `1`, `rightTriangle2D a b ha hb` has circumcentric kite area `a * b / 8`. -/
theorem rightTriangle2D_circumcentricKiteArea_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.circumcentricKiteArea (rightTriangle2D a b ha hb) 1 = a * b / 8 := by
  rw [PaperLib.Affine.Simplex.circumcentricKiteArea_def, show (1 : Fin 3) + 1 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide,
    rightTriangle2D_circumcentricDualHalfEdge_hypotenuse ha hb,
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge_comm (rightTriangle2D a b ha hb) 1 0,
    rightTriangle2D_circumcentricDualHalfEdge_leg_zero_one ha hb,
    dist_comm ((rightTriangle2D a b ha hb).points 1) ((rightTriangle2D a b ha hb).points 0),
    rightTriangle2D_dist_zero_one ha hb]
  ring

/-- At acute corner `2`, `rightTriangle2D a b ha hb` has circumcentric kite area `a * b / 8`. -/
theorem rightTriangle2D_circumcentricKiteArea_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PaperLib.Affine.Simplex.circumcentricKiteArea (rightTriangle2D a b ha hb) 2 = a * b / 8 := by
  rw [PaperLib.Affine.Simplex.circumcentricKiteArea_def, show (2 : Fin 3) + 1 = 0 by decide,
    show (2 : Fin 3) + 2 = 1 by decide,
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge_comm (rightTriangle2D a b ha hb) 2 1,
    rightTriangle2D_circumcentricDualHalfEdge_hypotenuse ha hb,
    PaperLib.Affine.Simplex.circumcentricDualHalfEdge_comm (rightTriangle2D a b ha hb) 2 0,
    rightTriangle2D_circumcentricDualHalfEdge_leg_zero_two ha hb,
    dist_comm ((rightTriangle2D a b ha hb).points 2) ((rightTriangle2D a b ha hb).points 0),
    rightTriangle2D_dist_zero_two ha hb]
  ring

/-- The obtuse isosceles triangle in `EuclideanSpace ℝ (Fin 2)` with vertices `(0, 0)`, `(2, 0)`,
and `(1, 1 / 3)`. -/
def obtuseTriangle2D : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 1 / 3]]
  independent := affineIndependent_fin3_2d (by norm_num)

/-- Explicit vertex tuple of `obtuseTriangle2D`. -/
theorem obtuseTriangle2D_points :
    obtuseTriangle2D.points =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 1 / 3]] := by
  rfl

/-- The circumcenter of `obtuseTriangle2D` is `(1, -4 / 3)` with negative vertical coordinate. -/
theorem obtuseTriangle2D_circumcenter :
    obtuseTriangle2D.circumcenter = WithLp.toLp 2 ![1, -4 / 3] := by
  symm
  refine obtuseTriangle2D.eq_circumcenter_of_dist_eq
    (mem_affineSpan_triangle2D obtuseTriangle2D _) (r := 5 / 3) fun i ↦ ?_
  fin_cases i
  · dsimp [obtuseTriangle2D]
    rw [dist_toLp_fin2, show (0 - 1 : ℝ) ^ 2 + (0 - -4 / 3) ^ 2 = (5 / 3) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  · dsimp [obtuseTriangle2D]
    rw [dist_toLp_fin2, show (2 - 1 : ℝ) ^ 2 + (0 - -4 / 3) ^ 2 = (5 / 3) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  · dsimp [obtuseTriangle2D]
    rw [dist_toLp_fin2, show (1 - 1 : ℝ) ^ 2 + (1 / 3 - -4 / 3) ^ 2 = (5 / 3) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]

/-- `obtuseTriangle2D` is not well-centered because its circumcenter `(1, -4 / 3)` has negative
`y`-coordinate whereas every point in the convex hull of its vertices has nonnegative
`y`-coordinate. -/
theorem obtuseTriangle2D_not_isWellCentered :
    ¬ PaperLib.Affine.Simplex.IsWellCentered obtuseTriangle2D := by
  rw [PaperLib.Affine.Simplex.isWellCentered_iff, obtuseTriangle2D_circumcenter]
  intro hmem
  have hsub : convexHull ℝ (Set.range obtuseTriangle2D.points) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [obtuseTriangle2D]
    · intro x hx y hy a b ha hb _
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      positivity
  have hy := hsub hmem
  simp at hy
  linarith

/-- `obtuseTriangle2D` is not non-obtuse. -/
theorem obtuseTriangle2D_not_isNonObtuseTriangle :
    ¬ PaperLib.Affine.Simplex.IsNonObtuseTriangle obtuseTriangle2D :=
  fun h ↦ obtuseTriangle2D_not_isWellCentered h.isWellCentered

end PaperLib.EuclideanGeometry
