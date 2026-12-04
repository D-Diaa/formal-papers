module

public import PaperLib.Geometry.Euclidean.SegmentCrossing
public import PaperLib.Geometry.Polygon.Regular.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rectilinear, Semi-Regular, and Regular Unit-Diameter Hexagons

Planar unit-diameter hexagon geometry in `EuclideanSpace ℝ (Fin 2)` for the hierarchy of
rectilinear, semi-regular, and regular unit-diameter hexagons:

* **Planar point helpers (`PaperLib.EuclideanGeometry.pt2`)**: injectivity, norm, distance,
  inner-product, and planar area-form evaluation lemmas for `PaperLib.EuclideanGeometry.pt2`
  on `EuclideanSpace ℝ (Fin 2)`.
* **Rectilinear unit-diameter hexagons (`PaperLib.Polygon.IsRectilinearHexParam`,
  `PaperLib.Polygon.rectilinearHexagon`)**: centrally symmetric unit-diameter hexagons inscribed
  in the origin-centered circle of radius `1 / 2` with vertical edges of length `y₀ = √(1 - x₀²)`
  and slanted edges meeting at `(±x₂ / 2, ±y₂ / 2)` (`y₂ = √(1 - x₂²)`) for `0 < x₀ < 1` and
  `|x₂| < x₀`. Opposite edges are parallel, equal in length, and span orthogonal rectangles; every
  vertex has norm `1 / 2`; the convex hull has metric diameter `1`, with `dist p q = 1` realized
  exclusively by antipodal vertex pairs; the polygon is strictly positively convex and simple with
  strictly obtuse interior angles (`> π / 2`); and its signed area and Lebesgue hull area equal
  `x₀ * (y₀ + y₂) / 2 ≤ 3 * √3 / 8` with equality iff `(x₀, x₂) = (√3 / 2, 0)`.
* **Semi-regular and regular unit-diameter hexagons (`PaperLib.Polygon.semiRegularHexagon`,
  `PaperLib.Polygon.regularUnitHexagon`)**: the one-parameter semi-regular subfamily
  `x₀ = √(1 - r²)`, `x₂ = 0` (`0 < r < 1`) having vertical edges of length `r` and four slanted
  edges of equal length `√((1 - r) / 2)`, specializing at `r = 1 / 2` to
  `Polygon.regular 6 0 (1 / 2) (-π / 6)`.
* **Concrete non-vacuity and separation witnesses**: `PaperLib.Polygon.regularUnitHexagon`, the
  non-regular semi-regular hexagon `PaperLib.Polygon.semiRegularHexagon (1 / 5)`, and the
  non-semi-regular rational-area rectilinear hexagon
  `PaperLib.Polygon.rectilinearHexagon (4 / 5) (3 / 5)`.

## Main declarations

* `PaperLib.EuclideanGeometry.pt2_inj`, `PaperLib.EuclideanGeometry.norm_pt2_sq`,
  `PaperLib.EuclideanGeometry.dist_pt2_sq`, `PaperLib.EuclideanGeometry.inner_pt2`,
  `PaperLib.EuclideanGeometry.stdPlaneOrientation_areaForm_pt2`.
* `PaperLib.Polygon.IsRectilinearHexParam`, `PaperLib.Polygon.rectilinearHexagon`,
  `PaperLib.Polygon.rectilinearHexagon_add_three`,
  `PaperLib.Polygon.rectilinearHexagon_edgeLength_add_three`,
  `PaperLib.Polygon.neg_mem_hull_rectilinearHexagon_iff`,
  `PaperLib.Polygon.inner_edgeVec_vsub_antipodal_rectilinearHexagon`.
* `PaperLib.Polygon.norm_rectilinearHexagon_apply`,
  `PaperLib.Polygon.isCospherical_rectilinearHexagon`,
  `PaperLib.Polygon.dist_rectilinearHexagon_add_three`,
  `PaperLib.Polygon.dist_rectilinearHexagon_le_one`,
  `PaperLib.Polygon.diam_hull_rectilinearHexagon`,
  `PaperLib.Polygon.IsRectilinearHexParam.isStrictlyPosConvex`,
  `PaperLib.Polygon.IsRectilinearHexParam.isSimple`,
  `PaperLib.Polygon.IsRectilinearHexParam.dist_eq_one_iff`,
  `PaperLib.Polygon.IsRectilinearHexParam.dist_eq_one_iff_of_mem_hull`,
  `PaperLib.Polygon.IsRectilinearHexParam.inner_neighbor_sub_neg`,
  `PaperLib.Polygon.IsRectilinearHexParam.pi_div_two_lt_angle_neighbor`,
  `PaperLib.Polygon.signedArea_rectilinearHexagon`,
  `PaperLib.Polygon.IsRectilinearHexParam.measureReal_hull_eq`,
  `PaperLib.Polygon.IsRectilinearHexParam.signedArea_le`,
  `PaperLib.Polygon.IsRectilinearHexParam.signedArea_eq_max_iff`.
* `PaperLib.Polygon.semiRegularHexagon`,
  `PaperLib.Polygon.isRectilinearHexParam_semiRegularHexagon`,
  `PaperLib.Polygon.semiRegularHexagon_edgeLength`,
  `PaperLib.Polygon.semiRegularHexagon_perimeter`,
  `PaperLib.Polygon.semiRegularHexagon_signedArea`,
  `PaperLib.Polygon.regularUnitHexagon`,
  `PaperLib.Polygon.semiRegularHexagon_half_eq_regularUnitHexagon`,
  `PaperLib.Polygon.regularUnitHexagon_edgeLength`,
  `PaperLib.Polygon.regularUnitHexagon_perimeter`,
  `PaperLib.Polygon.regularUnitHexagon_signedArea`,
  `PaperLib.Polygon.regularUnitHexagon_measureReal_hull`,
  `PaperLib.Polygon.regularUnitHexagon_diam_hull`.
-/

public section

open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

/-! ### Section 1: Planar Coordinate Point Helpers -/

section PlanarPoints

/-- Injectivity of `PaperLib.EuclideanGeometry.pt2` in its two real coordinates. -/
@[simp, grind =]
theorem pt2_inj {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa [pt2_apply_zero] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  · simpa [pt2_apply_one] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Squared Euclidean norm of `PaperLib.EuclideanGeometry.pt2 x y`. -/
theorem norm_pt2_sq (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one]

/-- Euclidean norm of `PaperLib.EuclideanGeometry.pt2 x y`. -/
theorem norm_pt2 (x y : ℝ) : ‖pt2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (pt2 x y)), norm_pt2_sq]

/-- Squared Euclidean distance between `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, sub_pt2, norm_pt2_sq]

/-- Euclidean distance between `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, sub_pt2, norm_pt2]

/-- Standard Euclidean inner product on `PaperLib.EuclideanGeometry.pt2`. -/
theorem inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪pt2 x₁ y₁, pt2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_zero,
    pt2_apply_one, pt2_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Standard planar orientation area form on `PaperLib.EuclideanGeometry.pt2`. -/
theorem stdPlaneOrientation_areaForm_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    stdPlaneOrientation.areaForm (pt2 x₁ y₁) (pt2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by simp

end PlanarPoints

end PaperLib.EuclideanGeometry

namespace PaperLib.Polygon

open PaperLib.EuclideanGeometry _root_.EuclideanGeometry _root_.Polygon

/-! ### Section 2: Rectilinear Hexagon Parameters and Vertices -/

section RectilinearDefs

/-- Parameter validity predicate for unit-diameter rectilinear hexagons: `0 < x₀ < 1` and
`|x₂| < x₀`. -/
def IsRectilinearHexParam (x₀ x₂ : ℝ) : Prop :=
  0 < x₀ ∧ x₀ < 1 ∧ |x₂| < x₀

/-- Definitional unfolding of `PaperLib.Polygon.IsRectilinearHexParam`. -/
theorem isRectilinearHexParam_def (x₀ x₂ : ℝ) :
    IsRectilinearHexParam x₀ x₂ = (0 < x₀ ∧ x₀ < 1 ∧ |x₂| < x₀) := by rfl

/-- Characterization of `PaperLib.Polygon.IsRectilinearHexParam`. -/
@[grind =]
theorem isRectilinearHexParam_iff {x₀ x₂ : ℝ} :
    IsRectilinearHexParam x₀ x₂ ↔ 0 < x₀ ∧ x₀ < 1 ∧ |x₂| < x₀ := Iff.rfl

namespace IsRectilinearHexParam

/-- Strict positivity of `x₀` for a valid rectilinear hexagon parameter pair. -/
theorem pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : 0 < x₀ := h.1

/-- Strict upper bound `x₀ < 1` for a valid rectilinear hexagon parameter pair. -/
theorem lt_one {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : x₀ < 1 := h.2.1

/-- Strict bound `|x₂| < x₀` for a valid rectilinear hexagon parameter pair. -/
theorem abs_lt {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : |x₂| < x₀ := h.2.2

/-- Strict bound `|x₂| < 1` for a valid rectilinear hexagon parameter pair. -/
theorem abs_lt_one {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : |x₂| < 1 :=
  h.abs_lt.trans h.lt_one

/-- Strict inequality `x₂ ^ 2 < x₀ ^ 2` for a valid rectilinear hexagon parameter pair. -/
theorem sq_lt_sq {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : x₂ ^ 2 < x₀ ^ 2 := by
  rw [← sq_abs x₂, ← sq_abs x₀, abs_of_pos h.pos]
  exact sq_lt_sq' (by linarith [abs_nonneg x₂, h.abs_lt]) h.abs_lt

/-- Strict positivity of `1 - x₀ ^ 2` for a valid rectilinear hexagon parameter pair. -/
theorem one_sub_sq_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : 0 < 1 - x₀ ^ 2 := by
  nlinarith [h.pos, h.lt_one]

/-- Strict positivity of `1 - x₂ ^ 2` for a valid rectilinear hexagon parameter pair. -/
theorem one_sub_sq_right_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) : 0 < 1 - x₂ ^ 2 := by
  linarith [h.one_sub_sq_pos, h.sq_lt_sq]

/-- Strict positivity of `√(1 - x₀ ^ 2)` for a valid rectilinear hexagon parameter pair. -/
theorem sqrt_one_sub_sq_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    0 < Real.sqrt (1 - x₀ ^ 2) := Real.sqrt_pos.mpr h.one_sub_sq_pos

/-- Strict positivity of `√(1 - x₂ ^ 2)` for a valid rectilinear hexagon parameter pair. -/
theorem sqrt_one_sub_sq_right_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    0 < Real.sqrt (1 - x₂ ^ 2) := Real.sqrt_pos.mpr h.one_sub_sq_right_pos

/-- Strict height ordering `√(1 - x₀ ^ 2) < √(1 - x₂ ^ 2)` for a valid parameter pair. -/
theorem sqrt_lt_sqrt {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    Real.sqrt (1 - x₀ ^ 2) < Real.sqrt (1 - x₂ ^ 2) :=
  Real.sqrt_lt_sqrt h.one_sub_sq_pos.le (by linarith [h.sq_lt_sq])

end IsRectilinearHexParam

/-- Unit-diameter rectilinear hexagon with vertical edges at `x = ±x₀ / 2` and top/bottom vertices
at `(±x₂ / 2, ±√(1 - x₂²) / 2)`, ordered counterclockwise from `(x₀ / 2, -√(1 - x₀²) / 2)`. -/
noncomputable def rectilinearHexagon (x₀ x₂ : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  let y₀ := Real.sqrt (1 - x₀ ^ 2); let y₂ := Real.sqrt (1 - x₂ ^ 2)
  ⟨![pt2 (x₀ / 2) (-y₀ / 2), pt2 (x₀ / 2) (y₀ / 2), pt2 (x₂ / 2) (y₂ / 2),
    pt2 (-x₀ / 2) (y₀ / 2), pt2 (-x₀ / 2) (-y₀ / 2), pt2 (-x₂ / 2) (-y₂ / 2)]⟩

/-- Definitional unfolding of `PaperLib.Polygon.rectilinearHexagon`. -/
theorem rectilinearHexagon_def (x₀ x₂ : ℝ) : rectilinearHexagon x₀ x₂ =
    ⟨![pt2 (x₀ / 2) (-Real.sqrt (1 - x₀ ^ 2) / 2), pt2 (x₀ / 2) (Real.sqrt (1 - x₀ ^ 2) / 2),
      pt2 (x₂ / 2) (Real.sqrt (1 - x₂ ^ 2) / 2), pt2 (-x₀ / 2) (Real.sqrt (1 - x₀ ^ 2) / 2),
      pt2 (-x₀ / 2) (-Real.sqrt (1 - x₀ ^ 2) / 2),
      pt2 (-x₂ / 2) (-Real.sqrt (1 - x₂ ^ 2) / 2)]⟩ := by rfl

/-- Vertex `0` of `PaperLib.Polygon.rectilinearHexagon x₀ x₂`. -/
@[simp, grind =] theorem rectilinearHexagon_zero (x₀ x₂ : ℝ) :
    rectilinearHexagon x₀ x₂ 0 = pt2 (x₀ / 2) (-Real.sqrt (1 - x₀ ^ 2) / 2) := by rfl

/-- Vertex `1` of `PaperLib.Polygon.rectilinearHexagon x₀ x₂`. -/
@[simp, grind =] theorem rectilinearHexagon_one (x₀ x₂ : ℝ) :
    rectilinearHexagon x₀ x₂ 1 = pt2 (x₀ / 2) (Real.sqrt (1 - x₀ ^ 2) / 2) := by rfl

/-- Vertex `2` of `PaperLib.Polygon.rectilinearHexagon x₀ x₂`. -/
@[simp, grind =] theorem rectilinearHexagon_two (x₀ x₂ : ℝ) :
    rectilinearHexagon x₀ x₂ 2 = pt2 (x₂ / 2) (Real.sqrt (1 - x₂ ^ 2) / 2) := by rfl

/-- Vertex `3` of `PaperLib.Polygon.rectilinearHexagon x₀ x₂`. -/
@[simp, grind =] theorem rectilinearHexagon_three (x₀ x₂ : ℝ) :
    rectilinearHexagon x₀ x₂ 3 = pt2 (-x₀ / 2) (Real.sqrt (1 - x₀ ^ 2) / 2) := by rfl

/-- Vertex `4` of `PaperLib.Polygon.rectilinearHexagon x₀ x₂`. -/
@[simp, grind =] theorem rectilinearHexagon_four (x₀ x₂ : ℝ) :
    rectilinearHexagon x₀ x₂ 4 = pt2 (-x₀ / 2) (-Real.sqrt (1 - x₀ ^ 2) / 2) := by rfl

/-- Vertex `5` of `PaperLib.Polygon.rectilinearHexagon x₀ x₂`. -/
@[simp, grind =] theorem rectilinearHexagon_five (x₀ x₂ : ℝ) :
    rectilinearHexagon x₀ x₂ 5 = pt2 (-x₂ / 2) (-Real.sqrt (1 - x₂ ^ 2) / 2) := by rfl

end RectilinearDefs

/-! ### Section 3: Geometric Properties of Rectilinear Hexagons -/

section RectilinearGeometry

private lemma fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private lemma fin6_lt_three {i : Fin 6} (hi : i.val < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp_all

private lemma sqrt_cross_lt {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    |x₂ * Real.sqrt (1 - x₀ ^ 2)| < x₀ * Real.sqrt (1 - x₂ ^ 2) := by
  have hy₂ : 0 < Real.sqrt (1 - x₂ ^ 2) := h.sqrt_one_sub_sq_right_pos
  have hsq : |x₂ * Real.sqrt (1 - x₀ ^ 2)| ^ 2 < (x₀ * Real.sqrt (1 - x₂ ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt h.one_sub_sq_pos.le,
      Real.sq_sqrt h.one_sub_sq_right_pos.le]
    nlinarith [h.sq_lt_sq]
  exact (sq_lt_sq₀ (abs_nonneg _) (mul_pos h.pos hy₂).le).mp hsq

private lemma mul_sqrt_sub_mul_sqrt_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    0 < x₀ * Real.sqrt (1 - x₂ ^ 2) - x₂ * Real.sqrt (1 - x₀ ^ 2) :=
  sub_pos.mpr (abs_lt.mp (sqrt_cross_lt h)).2

private lemma mul_sqrt_add_mul_sqrt_pos {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    0 < x₀ * Real.sqrt (1 - x₂ ^ 2) + x₂ * Real.sqrt (1 - x₀ ^ 2) := by
  linarith [(abs_lt.mp (sqrt_cross_lt h)).1]

/-- Central symmetry at vertices:
`rectilinearHexagon x₀ x₂ (i + 3) = -rectilinearHexagon x₀ x₂ i`. -/
@[simp, grind =]
theorem rectilinearHexagon_add_three (x₀ x₂ : ℝ) (i : Fin 6) :
    rectilinearHexagon x₀ x₂ (i + 3) = -rectilinearHexagon x₀ x₂ i := by
  fin_cases i <;> simp [Fin.add_def, neg_div]

/-- Opposite edges of `PaperLib.Polygon.rectilinearHexagon` have negated directed edge vectors. -/
theorem rectilinearHexagon_edgeVec_add_three (x₀ x₂ : ℝ) (i : Fin 6) :
    (rectilinearHexagon x₀ x₂).edgeVec (i + 3) = -(rectilinearHexagon x₀ x₂).edgeVec i := by
  have hrot : finRotate 6 (i + 3) = finRotate 6 i + 3 := by
    fin_cases i <;> decide
  rw [edgeVec_def, edgeVec_def, hrot, rectilinearHexagon_add_three, rectilinearHexagon_add_three]
  simp only [vsub_eq_sub]
  abel

/-- Opposite edges of `PaperLib.Polygon.rectilinearHexagon` have equal lengths. -/
theorem rectilinearHexagon_edgeLength_add_three (x₀ x₂ : ℝ) (i : Fin 6) :
    (rectilinearHexagon x₀ x₂).edgeLength (i + 3) = (rectilinearHexagon x₀ x₂).edgeLength i := by
  rw [edgeLength_eq_norm_edgeVec, rectilinearHexagon_edgeVec_add_three, norm_neg,
    ← edgeLength_eq_norm_edgeVec]

/-- Central symmetry of the polygonal convex hull of `PaperLib.Polygon.rectilinearHexagon`. -/
theorem neg_mem_hull_rectilinearHexagon {x₀ x₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (rectilinearHexagon x₀ x₂).hull ℝ) :
    -p ∈ (rectilinearHexagon x₀ x₂).hull ℝ := by
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-LinearMap.id).toAffineMap
  have himg : (rectilinearHexagon x₀ x₂).map f =
      ⟨fun i ↦ rectilinearHexagon x₀ x₂ (i + 3)⟩ := by
    ext i; simp [f, rectilinearHexagon_add_three]
  have hv : ((rectilinearHexagon x₀ x₂).map f).vertexSet =
      (rectilinearHexagon x₀ x₂).vertexSet := by
    ext x; simp only [himg, mem_vertexSet_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i + 3, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i + 3, ?_⟩⟩
    simpa [add_assoc, show (3 : Fin 6) + 3 = 0 by decide] using hi
  have hmem : f p ∈ ((rectilinearHexagon x₀ x₂).map f).hull ℝ := by
    rw [hull_map]; exact ⟨p, hp, rfl⟩
  rw [hull_def, hv, ← hull_def] at hmem
  simpa [f] using hmem

/-- Central symmetry equivalence for membership in `(rectilinearHexagon x₀ x₂).hull ℝ`. -/
@[simp, grind =]
theorem neg_mem_hull_rectilinearHexagon_iff {x₀ x₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ (rectilinearHexagon x₀ x₂).hull ℝ ↔ p ∈ (rectilinearHexagon x₀ x₂).hull ℝ :=
  ⟨fun h ↦ neg_neg p ▸ neg_mem_hull_rectilinearHexagon h, neg_mem_hull_rectilinearHexagon⟩

/-- Every vertex of `rectilinearHexagon x₀ x₂` lies at Euclidean distance `1 / 2` from the origin
when `x₀ ^ 2 ≤ 1` and `x₂ ^ 2 ≤ 1`. -/
theorem norm_rectilinearHexagon_apply {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1)
    (i : Fin 6) : ‖rectilinearHexagon x₀ x₂ i‖ = 1 / 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hy₀ : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rectilinearHexagon_zero, rectilinearHexagon_one, rectilinearHexagon_two,
      rectilinearHexagon_three, rectilinearHexagon_four, rectilinearHexagon_five, norm_pt2_sq] <;>
    nlinarith [hy₀, hy₂]

/-- `rectilinearHexagon x₀ x₂` is cospherical (inscribed in the origin-centered circle of radius
`1 / 2`) when `x₀ ^ 2 ≤ 1` and `x₂ ^ 2 ≤ 1`. -/
theorem isCospherical_rectilinearHexagon {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1) :
    (rectilinearHexagon x₀ x₂).IsCospherical := by
  rw [isCospherical_iff]; refine ⟨0, 1 / 2, ?_⟩
  rintro _ ⟨i, rfl⟩; rw [dist_zero_right, norm_rectilinearHexagon_apply hx₀ hx₂ i]

/-- Every pair of opposite edges of `rectilinearHexagon x₀ x₂` forms a rectangle (`x₀ ^ 2 ≤ 1`,
`x₂ ^ 2 ≤ 1`): `edgeVec i` is orthogonal to the connecting edge from `v (finRotate 6 i)` to the
opposite vertex `v (i + 3)`. -/
theorem inner_edgeVec_vsub_antipodal_rectilinearHexagon {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1)
    (hx₂ : x₂ ^ 2 ≤ 1) (i : Fin 6) :
    ⟪(rectilinearHexagon x₀ x₂).edgeVec i,
      rectilinearHexagon x₀ x₂ (i + 3) - rectilinearHexagon x₀ x₂ (finRotate 6 i)⟫ = 0 := by
  set v := rectilinearHexagon x₀ x₂
  have hni : ‖v i‖ ^ 2 = 1 / 4 := by rw [norm_rectilinearHexagon_apply hx₀ hx₂ i]; norm_num
  have hnr : ‖v (finRotate 6 i)‖ ^ 2 = 1 / 4 := by
    rw [norm_rectilinearHexagon_apply hx₀ hx₂ (finRotate 6 i)]; norm_num
  rw [edgeVec_def, vsub_eq_sub, rectilinearHexagon_add_three]
  have hneg : ⟪v (finRotate 6 i) - v i, -v i - v (finRotate 6 i)⟫ =
      -(⟪v (finRotate 6 i) - v i, v (finRotate 6 i) + v i⟫) := by
    rw [show -v i - v (finRotate 6 i) = -(v (finRotate 6 i) + v i) by abel, inner_neg_right]
  rw [hneg, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_comm (v i) (v (finRotate 6 i)), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hni, hnr]
  ring

/-- Distance between antipodal vertices of `rectilinearHexagon x₀ x₂` is `1` (`x₀ ^ 2 ≤ 1`,
`x₂ ^ 2 ≤ 1`). -/
theorem dist_rectilinearHexagon_add_three {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1)
    (i : Fin 6) :
    dist (rectilinearHexagon x₀ x₂ i) (rectilinearHexagon x₀ x₂ (i + 3)) = 1 := by
  rw [rectilinearHexagon_add_three, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg zero_le_two, norm_rectilinearHexagon_apply hx₀ hx₂ i]; norm_num

/-- Every pair of vertices of `rectilinearHexagon x₀ x₂` has distance at most `1` (`x₀ ^ 2 ≤ 1`,
`x₂ ^ 2 ≤ 1`). -/
theorem dist_rectilinearHexagon_le_one {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1)
    (i j : Fin 6) : dist (rectilinearHexagon x₀ x₂ i) (rectilinearHexagon x₀ x₂ j) ≤ 1 := by
  calc dist (rectilinearHexagon x₀ x₂ i) (rectilinearHexagon x₀ x₂ j)
      ≤ dist (rectilinearHexagon x₀ x₂ i) 0 + dist 0 (rectilinearHexagon x₀ x₂ j) :=
        dist_triangle _ 0 _
    _ = 1 := by
        rw [dist_zero_right, dist_zero_left, norm_rectilinearHexagon_apply hx₀ hx₂ i,
          norm_rectilinearHexagon_apply hx₀ hx₂ j]; norm_num

/-- The convex hull of `rectilinearHexagon x₀ x₂` lies inside the closed ball of radius `1 / 2`
around the origin (`x₀ ^ 2 ≤ 1`, `x₂ ^ 2 ≤ 1`). -/
theorem hull_rectilinearHexagon_subset_closedBall {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1)
    (hx₂ : x₂ ^ 2 ≤ 1) : (rectilinearHexagon x₀ x₂).hull ℝ ⊆ Metric.closedBall 0 (1 / 2) := by
  rw [hull_def]; refine convexHull_min ?_ (convex_closedBall 0 (1 / 2))
  rintro _ ⟨i, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_rectilinearHexagon_apply hx₀ hx₂ i]

/-- Every pair of points in the convex hull of `rectilinearHexagon x₀ x₂` has distance at most `1`
(`x₀ ^ 2 ≤ 1`, `x₂ ^ 2 ≤ 1`). -/
theorem dist_le_one_of_mem_hull_rectilinearHexagon {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1)
    (hx₂ : x₂ ^ 2 ≤ 1) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (rectilinearHexagon x₀ x₂).hull ℝ)
    (hq : q ∈ (rectilinearHexagon x₀ x₂).hull ℝ) : dist p q ≤ 1 := by
  have hpB : dist p 0 ≤ 1 / 2 :=
    Metric.mem_closedBall.mp (hull_rectilinearHexagon_subset_closedBall hx₀ hx₂ hp)
  have hqB : dist q 0 ≤ 1 / 2 :=
    Metric.mem_closedBall.mp (hull_rectilinearHexagon_subset_closedBall hx₀ hx₂ hq)
  calc dist p q ≤ dist p 0 + dist 0 q := dist_triangle p 0 q
    _ = dist p 0 + dist q 0 := by rw [dist_comm 0 q]
    _ ≤ 1 := by linarith

/-- The convex hull of `rectilinearHexagon x₀ x₂` has metric diameter `1` (`x₀ ^ 2 ≤ 1`,
`x₂ ^ 2 ≤ 1`). -/
theorem diam_hull_rectilinearHexagon {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1) :
    Metric.diam ((rectilinearHexagon x₀ x₂).hull ℝ) = 1 := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le zero_le_one fun _ hp _ hq ↦
      dist_le_one_of_mem_hull_rectilinearHexagon hx₀ hx₂ hp hq) ?_
  rw [← dist_rectilinearHexagon_add_three hx₀ hx₂ 0]
  exact Metric.dist_le_diam_of_mem (rectilinearHexagon x₀ x₂).isBounded_hull
    ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ 0)
    ((rectilinearHexagon x₀ x₂).apply_mem_hull ℝ (0 + 3))

private lemma areaForm_rectilinearHexagon_pos_of_lt_three {x₀ x₂ : ℝ}
    (h : IsRectilinearHexParam x₀ x₂) {i k : Fin 6} (hi : i.val < 3) (hki : k ≠ i)
    (hkr : k ≠ finRotate 6 i) :
    0 < stdPlaneOrientation.areaForm ((rectilinearHexagon x₀ x₂).edgeVec i)
      (rectilinearHexagon x₀ x₂ k - rectilinearHexagon x₀ x₂ i) := by
  have hx₀ := h.pos; have hy₀ := h.sqrt_one_sub_sq_pos; have hy_lt := h.sqrt_lt_sqrt
  have hx_sub : 0 < x₀ - x₂ := by linarith [(abs_lt.mp h.abs_lt).2]
  have hx_add : 0 < x₀ + x₂ := by linarith [(abs_lt.mp h.abs_lt).1]
  have hcross_sub := mul_sqrt_sub_mul_sqrt_pos h; have hcross_add := mul_sqrt_add_mul_sqrt_pos h
  rw [edgeVec_def, vsub_eq_sub]
  rcases fin6_lt_three hi with rfl | rfl | rfl <;>
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact (hki rfl).elim
  all_goals try exact (hkr (by decide)).elim
  all_goals
    simp only [finRotate_apply, Fin.reduceAdd, rectilinearHexagon_zero, rectilinearHexagon_one,
      rectilinearHexagon_two, rectilinearHexagon_three, rectilinearHexagon_four,
      rectilinearHexagon_five, sub_pt2, stdPlaneOrientation_areaForm_pt2]
    nlinarith

namespace IsRectilinearHexParam

/-- Every rectilinear hexagon with valid parameters is strictly positively convex under
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem isStrictlyPosConvex {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    (rectilinearHexagon x₀ x₂).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ mem_openEdgeHalfPlane_iff.mpr ?_⟩
  rw [vsub_eq_sub]
  by_cases hi : i.val < 3
  · exact areaForm_rectilinearHexagon_pos_of_lt_three h hi hki hkr
  · have hi' : (i + 3).val < 3 := by
      have : i.val < 6 := i.isLt
      simp only [Fin.val_add]; omega
    have hrot : finRotate 6 (i + 3) = finRotate 6 i + 3 := by fin_cases i <;> decide
    have hi_eq : (i + 3) + 3 = i := by fin_cases i <;> decide
    have hk_eq : (k + 3) + 3 = k := by fin_cases k <;> decide
    have hki' : k + 3 ≠ i + 3 := fun heq ↦ hki (add_right_cancel heq)
    have hkr' : k + 3 ≠ finRotate 6 (i + 3) := fun heq ↦ hkr (add_right_cancel (hrot ▸ heq))
    have hev := rectilinearHexagon_edgeVec_add_three x₀ x₂ (i + 3)
    rw [hi_eq] at hev
    have hk3 := rectilinearHexagon_add_three x₀ x₂ (k + 3)
    have hi3 := rectilinearHexagon_add_three x₀ x₂ (i + 3)
    rw [hk_eq] at hk3
    rw [hi_eq] at hi3
    have hdiff : rectilinearHexagon x₀ x₂ k - rectilinearHexagon x₀ x₂ i =
        -(rectilinearHexagon x₀ x₂ (k + 3) - rectilinearHexagon x₀ x₂ (i + 3)) := by
      rw [hk3, hi3]; abel
    simp only [hev, hdiff, map_neg, LinearMap.neg_apply, neg_neg]
    exact areaForm_rectilinearHexagon_pos_of_lt_three h hi' hki' hkr'

/-- Every rectilinear hexagon with valid parameters is weakly positively convex. -/
theorem isWeaklyPosConvex {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    (rectilinearHexagon x₀ x₂).IsWeaklyPosConvex stdPlaneOrientation :=
  h.isStrictlyPosConvex.isWeaklyPosConvex

/-- The six vertices of a valid rectilinear hexagon are pairwise distinct. -/
theorem injective {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    Function.Injective (rectilinearHexagon x₀ x₂) :=
  h.isStrictlyPosConvex.injective

/-- Every rectilinear hexagon with valid parameters is simple over `ℝ`. -/
theorem isSimple {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    (rectilinearHexagon x₀ x₂).IsSimple ℝ := h.isStrictlyPosConvex.isSimple

/-- Pairwise vertex distances equal `1` if and only if the vertices are antipodal (`j = i + 3`). -/
theorem dist_eq_one_iff {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) (i j : Fin 6) :
    dist (rectilinearHexagon x₀ x₂ i) (rectilinearHexagon x₀ x₂ j) = 1 ↔ j = i + 3 := by
  have hx₀ : x₀ ^ 2 ≤ 1 := by nlinarith [h.pos, h.lt_one]
  have hx₂ : x₂ ^ 2 ≤ 1 := by linarith [hx₀, h.sq_lt_sq]
  refine ⟨fun hd ↦ ?_, fun hj ↦ hj ▸ dist_rectilinearHexagon_add_three hx₀ hx₂ i⟩
  set v := rectilinearHexagon x₀ x₂
  have hnorm_sq : ∀ k : Fin 6, ‖v k‖ ^ 2 = 1 / 4 := fun k ↦ by
    rw [norm_rectilinearHexagon_apply hx₀ hx₂ k]; norm_num
  have hpar := parallelogram_law_with_norm ℝ (v i) (v j)
  rw [← dist_eq_norm, hd, one_pow, hnorm_sq i, hnorm_sq j] at hpar
  have hadd_zero : v i + v j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact h.injective
    (by rw [rectilinearHexagon_add_three]; exact eq_neg_of_add_eq_zero_right hadd_zero)

/-- Non-antipodal vertices of a valid rectilinear hexagon have distance strictly less than `1`. -/
theorem dist_lt_one_of_ne {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) {i j : Fin 6}
    (hij : j ≠ i + 3) : dist (rectilinearHexagon x₀ x₂ i) (rectilinearHexagon x₀ x₂ j) < 1 := by
  have hx₀ : x₀ ^ 2 ≤ 1 := by nlinarith [h.pos, h.lt_one]
  have hx₂ : x₂ ^ 2 ≤ 1 := by linarith [hx₀, h.sq_lt_sq]
  exact (dist_rectilinearHexagon_le_one hx₀ hx₂ i j).lt_of_ne (mt (h.dist_eq_one_iff i j).mp hij)

end IsRectilinearHexParam

private lemma convexHull_fin6_weights (v : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ v.hull ℝ) :
    ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = z := by
  rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hz
  refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, by simpa [Finset.sum_ite_mem] using hw1, ?_⟩
  · by_cases his : i ∈ s <;> simp [his, hw0]
  · rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    have hsum_ite : ∑ i : Fin 6, (if i ∈ s then w i else 0) • v i =
        ∑ i ∈ Finset.univ.filter (· ∈ s), w i • v i := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hsum_ite]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

namespace IsRectilinearHexParam

/-- Two points `p, q` in the convex hull of a valid rectilinear hexagon satisfy `dist p q = 1` if
and only if `(p, q)` is an antipodal vertex pair `(v i, v (i + 3))`. -/
theorem dist_eq_one_iff_of_mem_hull {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (rectilinearHexagon x₀ x₂).hull ℝ)
    (hq : q ∈ (rectilinearHexagon x₀ x₂).hull ℝ) :
    dist p q = 1 ↔
      ∃ i : Fin 6, p = rectilinearHexagon x₀ x₂ i ∧ q = rectilinearHexagon x₀ x₂ (i + 3) := by
  have hx₀ : x₀ ^ 2 ≤ 1 := by nlinarith [h.pos, h.lt_one]
  have hx₂ : x₂ ^ 2 ≤ 1 := by linarith [hx₀, h.sq_lt_sq]
  refine ⟨fun hd ↦ ?_, ?_⟩
  · set v := rectilinearHexagon x₀ x₂
    obtain ⟨a, ha0, ha1, hpa⟩ := convexHull_fin6_weights v hp
    obtain ⟨b, hb0, hb1, hqb⟩ := convexHull_fin6_weights v hq
    have hdiff : p - q = ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) • (v i - v j) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) • v i = p := by
        rw [← hpa]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_smul, ← Finset.mul_sum, hb1, mul_one]
      have h2 : ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) • v j = q := by
        rw [← hqb, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_smul, ← Finset.sum_mul, ha1, one_mul]
      rw [h1, h2]
    have hnorm_sum : 1 ≤ ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * dist (v i) (v j) := calc
      1 = ‖p - q‖ := by rw [← dist_eq_norm, hd]
      _ ≤ ∑ i : Fin 6, ‖∑ j : Fin 6, (a i * b j) • (v i - v j)‖ := by
          rw [hdiff]; exact norm_sum_le _ _
      _ ≤ ∑ i : Fin 6, ∑ j : Fin 6, ‖(a i * b j) • (v i - v j)‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * dist (v i) (v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ha0 i) (hb0 j)), dist_eq_norm]
    have hsum_one : ∑ i : Fin 6, ∑ j : Fin 6, a i * b j = 1 := by
      simp_rw [← Finset.mul_sum, hb1, mul_one, ha1]
    have hdefect : ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * (1 - dist (v i) (v j)) = 0 := by
      have hterm : ∀ i j : Fin 6, (a i * b j) * (1 - dist (v i) (v j)) =
          a i * b j - (a i * b j) * dist (v i) (v j) := fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, hsum_one]
      have hle : ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * dist (v i) (v j) ≤ 1 := calc
        ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * dist (v i) (v j)
          ≤ ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * 1 := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (dist_rectilinearHexagon_le_one hx₀ hx₂ i j) (mul_nonneg (ha0 i) (hb0 j))
        _ = 1 := by simpa using hsum_one
      linarith
    have hterm_zero : ∀ i j : Fin 6, (a i * b j) * (1 - dist (v i) (v j)) = 0 := by
      have hnn : ∀ i j : Fin 6, 0 ≤ (a i * b j) * (1 - dist (v i) (v j)) := fun i j ↦ mul_nonneg
        (mul_nonneg (ha0 i) (hb0 j)) (sub_nonneg.mpr (dist_rectilinearHexagon_le_one hx₀ hx₂ i j))
      have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ hnn i j).mp hdefect
      exact fun i j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i k).mp
        (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
    obtain ⟨i₀, _, hai₀⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 6)), a i ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [ha1]; exact one_ne_zero)
    have hb_supp : ∀ j : Fin 6, j ≠ i₀ + 3 → b j = 0 := fun j hj ↦ by
      have hlt : 1 - dist (v i₀) (v j) ≠ 0 := sub_ne_zero.mpr (h.dist_lt_one_of_ne hj).ne'
      exact (mul_eq_zero.mp
        ((mul_eq_zero.mp (hterm_zero i₀ j)).resolve_right hlt)).resolve_left hai₀
    have hbi₀ : b (i₀ + 3) = 1 := by
      rw [← hb1]; exact (Finset.sum_eq_single (i₀ + 3) (fun j _ hj ↦ hb_supp j hj)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)).symm
    have ha_supp : ∀ i : Fin 6, i ≠ i₀ → a i = 0 := fun i hi ↦ by
      have hjne : i₀ + 3 ≠ i + 3 := fun heq ↦ hi (add_right_cancel heq).symm
      have hlt : 1 - dist (v i) (v (i₀ + 3)) ≠ 0 := sub_ne_zero.mpr (h.dist_lt_one_of_ne hjne).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (hterm_zero i (i₀ + 3))).resolve_right
        hlt)).resolve_right (by rw [hbi₀]; exact one_ne_zero)
    have hai₀_one : a i₀ = 1 := by
      rw [← ha1]; exact (Finset.sum_eq_single i₀ (fun i _ hi ↦ ha_supp i hi)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)).symm
    refine ⟨i₀, ?_, ?_⟩
    · rw [← hpa, Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [ha_supp i hi, zero_smul])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim), hai₀_one, one_smul]
    · rw [← hqb, Finset.sum_eq_single (i₀ + 3) (fun j _ hj ↦ by rw [hb_supp j hj, zero_smul])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim), hbi₀, one_smul]
  · rintro ⟨i, rfl, rfl⟩; exact dist_rectilinearHexagon_add_three hx₀ hx₂ i

end IsRectilinearHexParam

/-- Exact inner product of the two outgoing neighbor edge vectors at every vertex of
`rectilinearHexagon x₀ x₂` (`x₀ ^ 2 ≤ 1`, `x₂ ^ 2 ≤ 1`):
`⟪v (i - 1) - v i, v (i + 1) - v i⟫ = -√(1 - x₀²) * (√(1 - x₂²) - √(1 - x₀²)) / 2`. -/
theorem inner_neighbor_sub_rectilinearHexagon {x₀ x₂ : ℝ} (hx₀ : x₀ ^ 2 ≤ 1) (hx₂ : x₂ ^ 2 ≤ 1)
    (i : Fin 6) :
    ⟪rectilinearHexagon x₀ x₂ (i - 1) - rectilinearHexagon x₀ x₂ i,
      rectilinearHexagon x₀ x₂ (i + 1) - rectilinearHexagon x₀ x₂ i⟫ =
      -(Real.sqrt (1 - x₀ ^ 2) * (Real.sqrt (1 - x₂ ^ 2) - Real.sqrt (1 - x₀ ^ 2)) / 2) := by
  have hy₀ : Real.sqrt (1 - x₀ ^ 2) ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₀)
  have hy₂ : Real.sqrt (1 - x₂ ^ 2) ^ 2 = 1 - x₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₂)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Fin.reduceSub, Fin.reduceAdd, rectilinearHexagon_zero, rectilinearHexagon_one,
        rectilinearHexagon_two, rectilinearHexagon_three, rectilinearHexagon_four,
        rectilinearHexagon_five, sub_pt2, inner_pt2]
      nlinarith [hy₀, hy₂]

namespace IsRectilinearHexParam

/-- At every vertex of a valid rectilinear hexagon, the two incident edge vectors have strictly
negative inner product. -/
theorem inner_neighbor_sub_neg {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) (i : Fin 6) :
    ⟪rectilinearHexagon x₀ x₂ (i - 1) - rectilinearHexagon x₀ x₂ i,
      rectilinearHexagon x₀ x₂ (i + 1) - rectilinearHexagon x₀ x₂ i⟫ < 0 := by
  have hx₀ : x₀ ^ 2 ≤ 1 := by nlinarith [h.pos, h.lt_one]
  have hx₂ : x₂ ^ 2 ≤ 1 := by linarith [hx₀, h.sq_lt_sq]
  rw [inner_neighbor_sub_rectilinearHexagon hx₀ hx₂ i]
  linarith [mul_pos h.sqrt_one_sub_sq_pos (sub_pos.mpr h.sqrt_lt_sqrt)]

/-- Every interior vertex angle of a valid rectilinear hexagon is strictly obtuse (`> π / 2`). -/
theorem pi_div_two_lt_angle_neighbor {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) (i : Fin 6) :
    Real.pi / 2 < InnerProductGeometry.angle
      (rectilinearHexagon x₀ x₂ (i - 1) - rectilinearHexagon x₀ x₂ i)
      (rectilinearHexagon x₀ x₂ (i + 1) - rectilinearHexagon x₀ x₂ i) :=
  InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp (h.inner_neighbor_sub_neg i)

end IsRectilinearHexParam

/-- Exact signed area of `PaperLib.Polygon.rectilinearHexagon x₀ x₂` under `stdPlaneOrientation`. -/
theorem signedArea_rectilinearHexagon (x₀ x₂ : ℝ) :
    (rectilinearHexagon x₀ x₂).signedArea stdPlaneOrientation =
      x₀ * (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)) / 2 := by
  rw [signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_six]
  simp only [finRotate_apply, Fin.reduceAdd, rectilinearHexagon_zero, rectilinearHexagon_one,
    rectilinearHexagon_two, rectilinearHexagon_three, rectilinearHexagon_four,
    rectilinearHexagon_five, pt2_apply_zero, pt2_apply_one]
  ring

namespace IsRectilinearHexParam

/-- Exact Lebesgue hull area of a valid rectilinear hexagon. -/
theorem measureReal_hull_eq {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    volume.real ((rectilinearHexagon x₀ x₂).hull ℝ) =
      x₀ * (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)) / 2 := by
  rw [h.isStrictlyPosConvex.measureReal_hull_eq_signedArea, signedArea_rectilinearHexagon]

private lemma area_half_add_one_identity {x₀ : ℝ} (hx₁ : x₀ ^ 2 ≤ 1) :
    27 - 16 * x₀ ^ 2 * (Real.sqrt (1 - x₀ ^ 2) + 1) ^ 2 =
      (2 * Real.sqrt (1 - x₀ ^ 2) - 1) ^ 2 * ((2 * Real.sqrt (1 - x₀ ^ 2) + 3) ^ 2 + 2) := by
  set y₀ := Real.sqrt (1 - x₀ ^ 2)
  have hy₀_sq : y₀ ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx₁)
  linear_combination -16 * (y₀ + 1) ^ 2 * hy₀_sq

private lemma area_half_add_one_le {x₀ : ℝ} (hx₁ : x₀ ^ 2 ≤ 1) :
    x₀ * (Real.sqrt (1 - x₀ ^ 2) + 1) / 2 ≤ 3 * Real.sqrt 3 / 8 := by
  set y₀ := Real.sqrt (1 - x₀ ^ 2)
  have hnonneg : 0 ≤ (2 * y₀ - 1) ^ 2 * ((2 * y₀ + 3) ^ 2 + 2) := by positivity
  have h16 : 16 * x₀ ^ 2 * (y₀ + 1) ^ 2 ≤ 27 := by linarith [area_half_add_one_identity hx₁]
  have hrhs : (3 * Real.sqrt 3 / 8) ^ 2 = 27 / 64 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : (x₀ * (y₀ + 1) / 2) ^ 2 ≤ (3 * Real.sqrt 3 / 8) ^ 2 := by
    rw [hrhs]; linarith [show (x₀ * (y₀ + 1) / 2) ^ 2 = (16 * x₀ ^ 2 * (y₀ + 1) ^ 2) / 64 by ring]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Sharp unit-diameter area upper bound `signedArea ≤ 3 * √3 / 8` for rectilinear hexagons. -/
theorem signedArea_le {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    (rectilinearHexagon x₀ x₂).signedArea stdPlaneOrientation ≤ 3 * Real.sqrt 3 / 8 := by
  rw [signedArea_rectilinearHexagon]
  have hy₂_le : Real.sqrt (1 - x₂ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg x₂])
  have hstep1 : x₀ * (Real.sqrt (1 - x₀ ^ 2) + Real.sqrt (1 - x₂ ^ 2)) / 2 ≤
      x₀ * (Real.sqrt (1 - x₀ ^ 2) + 1) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add_right hy₂_le (Real.sqrt (1 - x₀ ^ 2))) h.pos.le
    linarith
  exact hstep1.trans (area_half_add_one_le (x₀ := x₀) (by nlinarith [h.pos, h.lt_one]))

/-- Sharp unit-diameter Lebesgue hull area upper bound `volume.real hull ≤ 3 * √3 / 8`. -/
theorem measureReal_hull_le {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    volume.real ((rectilinearHexagon x₀ x₂).hull ℝ) ≤ 3 * Real.sqrt 3 / 8 := by
  rw [h.isStrictlyPosConvex.measureReal_hull_eq_signedArea]; exact h.signedArea_le

/-- Equality characterization in the sharp rectilinear unit-diameter area bound: area equals
`3 * √3 / 8` if and only if `(x₀, x₂) = (√3 / 2, 0)`. -/
theorem signedArea_eq_max_iff {x₀ x₂ : ℝ} (h : IsRectilinearHexParam x₀ x₂) :
    (rectilinearHexagon x₀ x₂).signedArea stdPlaneOrientation = 3 * Real.sqrt 3 / 8 ↔
      x₀ = Real.sqrt 3 / 2 ∧ x₂ = 0 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [signedArea_rectilinearHexagon] at heq
    set y₀ := Real.sqrt (1 - x₀ ^ 2); set y₂ := Real.sqrt (1 - x₂ ^ 2)
    have hy₂_le : y₂ ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg x₂])
    have hstep1 : x₀ * (y₀ + y₂) / 2 ≤ x₀ * (y₀ + 1) / 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hy₂_le y₀) h.pos.le; linarith
    have heq_mid : x₀ * (y₀ + 1) / 2 = 3 * Real.sqrt 3 / 8 :=
      le_antisymm (area_half_add_one_le (x₀ := x₀) (by nlinarith [h.pos, h.lt_one]))
        (heq ▸ hstep1)
    have hy₂_one : y₂ = 1 := by
      linarith [mul_left_cancel₀ h.pos.ne' (by linarith : x₀ * (y₀ + y₂) = x₀ * (y₀ + 1))]
    have hx₂_zero : x₂ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [Real.sq_sqrt h.one_sub_sq_right_pos.le, hy₂_one])
    have hsq_eq : (x₀ * (y₀ + 1) / 2) ^ 2 = 27 / 64 := by
      rw [heq_mid, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hprod0 : (2 * y₀ - 1) ^ 2 * ((2 * y₀ + 3) ^ 2 + 2) = 0 := by
      rw [← area_half_add_one_identity (by nlinarith [h.pos, h.lt_one])]
      linarith [show (x₀ * (y₀ + 1) / 2) ^ 2 = (16 * x₀ ^ 2 * (y₀ + 1) ^ 2) / 64 by ring]
    have hpos_fac : (2 * y₀ + 3) ^ 2 + 2 ≠ 0 := by positivity
    have hy₀_half : y₀ = 1 / 2 := by
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_right hpos_fac)]
    have hx₀_sq : x₀ ^ 2 = 3 / 4 := by
      nlinarith [Real.sq_sqrt h.one_sub_sq_pos.le, hy₀_half]
    refine ⟨(sq_eq_sq₀ h.pos.le (by positivity)).mp ?_, hx₂_zero⟩
    rw [hx₀_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rintro ⟨rfl, rfl⟩
    rw [signedArea_rectilinearHexagon,
      show 1 - (Real.sqrt 3 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by norm_num), show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one]
    ring

end IsRectilinearHexParam

end RectilinearGeometry

/-! ### Section 4: Semi-Regular and Regular Unit-Diameter Hexagons -/

section SemiRegularAndRegular

/-- Semi-regular unit-diameter hexagon parameterized by the vertical edge length `r`:
`rectilinearHexagon √(1 - r²) 0`. For `0 < r < 1`, the two vertical edges have length `r` and all
four slanted edges have equal length `√((1 - r) / 2)`. -/
noncomputable def semiRegularHexagon (r : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  rectilinearHexagon (Real.sqrt (1 - r ^ 2)) 0

/-- Definitional unfolding of `PaperLib.Polygon.semiRegularHexagon`. -/
theorem semiRegularHexagon_def (r : ℝ) :
    semiRegularHexagon r = rectilinearHexagon (Real.sqrt (1 - r ^ 2)) 0 := by rfl

private lemma sqrt_one_sub_sqrt_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.sqrt (1 - Real.sqrt (1 - r ^ 2) ^ 2) = r := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [Real.sq_sqrt h1r, show 1 - (1 - r ^ 2) = r ^ 2 by ring, Real.sqrt_sq hr0]

/-- For `0 < r < 1`, `(√(1 - r²), 0)` satisfies `PaperLib.Polygon.IsRectilinearHexParam`. -/
theorem isRectilinearHexParam_semiRegularHexagon {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsRectilinearHexParam (Real.sqrt (1 - r ^ 2)) 0 := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr h1r, (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith),
    by rw [abs_zero]; exact Real.sqrt_pos.mpr h1r⟩

/-- Vertex `0` of `semiRegularHexagon r` for `0 ≤ r ≤ 1`. -/
theorem semiRegularHexagon_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    semiRegularHexagon r 0 = pt2 (Real.sqrt (1 - r ^ 2) / 2) (-r / 2) := by
  rw [semiRegularHexagon_def, rectilinearHexagon_zero, sqrt_one_sub_sqrt_one_sub_sq hr0 hr1]

/-- Vertex `1` of `semiRegularHexagon r` for `0 ≤ r ≤ 1`. -/
theorem semiRegularHexagon_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    semiRegularHexagon r 1 = pt2 (Real.sqrt (1 - r ^ 2) / 2) (r / 2) := by
  rw [semiRegularHexagon_def, rectilinearHexagon_one, sqrt_one_sub_sqrt_one_sub_sq hr0 hr1]

/-- Vertex `2` of `semiRegularHexagon r`. -/
@[simp, grind =] theorem semiRegularHexagon_two (r : ℝ) :
    semiRegularHexagon r 2 = pt2 0 (1 / 2) := by
  rw [semiRegularHexagon_def, rectilinearHexagon_two]; norm_num

/-- Vertex `3` of `semiRegularHexagon r` for `0 ≤ r ≤ 1`. -/
theorem semiRegularHexagon_three {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    semiRegularHexagon r 3 = pt2 (-Real.sqrt (1 - r ^ 2) / 2) (r / 2) := by
  rw [semiRegularHexagon_def, rectilinearHexagon_three, sqrt_one_sub_sqrt_one_sub_sq hr0 hr1]

/-- Vertex `4` of `semiRegularHexagon r` for `0 ≤ r ≤ 1`. -/
theorem semiRegularHexagon_four {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    semiRegularHexagon r 4 = pt2 (-Real.sqrt (1 - r ^ 2) / 2) (-r / 2) := by
  rw [semiRegularHexagon_def, rectilinearHexagon_four, sqrt_one_sub_sqrt_one_sub_sq hr0 hr1]

/-- Vertex `5` of `semiRegularHexagon r`. -/
@[simp, grind =] theorem semiRegularHexagon_five (r : ℝ) :
    semiRegularHexagon r 5 = pt2 0 (-1 / 2) := by
  rw [semiRegularHexagon_def, rectilinearHexagon_five]; norm_num

private lemma norm_pt2_slanted {r a b : ℝ} (hr1 : r ≤ 1) (hsq : a ^ 2 + b ^ 2 = (1 - r) / 2) :
    ‖pt2 a b‖ = Real.sqrt ((1 - r) / 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [norm_pt2_sq, Real.sq_sqrt (by linarith), hsq]

/-- Exact edge lengths of `PaperLib.Polygon.semiRegularHexagon r` for `0 ≤ r ≤ 1`: vertical edges
`0, 3` have length `r`, and all four slanted edges `1, 2, 4, 5` have length `√((1 - r) / 2)`. -/
theorem semiRegularHexagon_edgeLength {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (i : Fin 6) :
    (semiRegularHexagon r).edgeLength i =
      if i = 0 ∨ i = 3 then r else Real.sqrt ((1 - r) / 2) := by
  have hsq_r : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have he0 : (semiRegularHexagon r).edgeLength 0 = r := by
    rw [edgeLength_def, dist_eq_norm, show finRotate 6 0 = 1 by decide,
      semiRegularHexagon_zero hr0 hr1, semiRegularHexagon_one hr0 hr1, sub_pt2]
    exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp (by rw [norm_pt2_sq]; ring)
  have he1 : (semiRegularHexagon r).edgeLength 1 = Real.sqrt ((1 - r) / 2) := by
    rw [edgeLength_def, dist_eq_norm, show finRotate 6 1 = 2 by decide,
      semiRegularHexagon_one hr0 hr1, semiRegularHexagon_two, sub_pt2]
    exact norm_pt2_slanted hr1 (by nlinarith [hsq_r])
  have he2 : (semiRegularHexagon r).edgeLength 2 = Real.sqrt ((1 - r) / 2) := by
    rw [edgeLength_def, dist_eq_norm, show finRotate 6 2 = 3 by decide,
      semiRegularHexagon_two, semiRegularHexagon_three hr0 hr1, sub_pt2]
    exact norm_pt2_slanted hr1 (by nlinarith [hsq_r])
  have hsym : ∀ j : Fin 6,
      (semiRegularHexagon r).edgeLength (j + 3) = (semiRegularHexagon r).edgeLength j := fun j ↦ by
    rw [semiRegularHexagon_def, rectilinearHexagon_edgeLength_add_three]
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs with h03
  all_goals first | exact False.elim (by revert h03; decide) | exact he0 | exact he1 | exact he2 |
    (rw [show (3 : Fin 6) = 0 + 3 by decide, hsym 0, he0]) |
    (rw [show (4 : Fin 6) = 1 + 3 by decide, hsym 1, he1]) |
    (rw [show (5 : Fin 6) = 2 + 3 by decide, hsym 2, he2])

/-- Perimeter of `PaperLib.Polygon.semiRegularHexagon r` for `0 ≤ r ≤ 1`:
`2 * r + 4 * √((1 - r) / 2)`. -/
theorem semiRegularHexagon_perimeter {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (semiRegularHexagon r).perimeter = 2 * r + 4 * Real.sqrt ((1 - r) / 2) := by
  rw [perimeter_def, Fin.sum_univ_six]
  simp only [semiRegularHexagon_edgeLength hr0 hr1]
  norm_num; ring

/-- Signed area of `PaperLib.Polygon.semiRegularHexagon r` for `0 ≤ r ≤ 1`:
`√(1 - r²) * (1 + r) / 2`. -/
theorem semiRegularHexagon_signedArea {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (semiRegularHexagon r).signedArea stdPlaneOrientation =
      Real.sqrt (1 - r ^ 2) * (1 + r) / 2 := by
  rw [semiRegularHexagon_def, signedArea_rectilinearHexagon,
    sqrt_one_sub_sqrt_one_sub_sq hr0 hr1, show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one]
  ring

/-- Canonical unit-diameter regular hexagon `Polygon.regular 6 0 (1 / 2) (-π / 6)`. -/
noncomputable def regularUnitHexagon : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  _root_.Polygon.regular 6 0 (1 / 2) (-Real.pi / 6)

/-- Definitional unfolding of `PaperLib.Polygon.regularUnitHexagon`. -/
theorem regularUnitHexagon_def :
    regularUnitHexagon = _root_.Polygon.regular 6 0 (1 / 2) (-Real.pi / 6) := by rfl

private lemma regularUnitHexagon_apply_eq {k : Fin 6} {x y : ℝ}
    (hx : 1 / 2 * Real.cos (-Real.pi / 6 + 2 * Real.pi * (k : ℕ) / 6) = x)
    (hy : 1 / 2 * Real.sin (-Real.pi / 6 + 2 * Real.pi * (k : ℕ) / 6) = y) :
    pt2 x y = regularUnitHexagon k := by
  ext i; rw [regularUnitHexagon_def, regular_apply]; fin_cases i <;> simp [hx.symm, hy.symm]

private lemma regularUnitHexagon_add_three {j : Fin 6} (hj : j.val < 3) :
    regularUnitHexagon (j + 3) = -regularUnitHexagon j := by
  ext i; rw [regularUnitHexagon_def, regular_apply, PiLp.neg_apply, regular_apply]
  have hval : ((j + 3 : Fin 6) : ℕ) = (j : ℕ) + 3 := by fin_cases j <;> simp_all
  have hθ : -Real.pi / 6 + 2 * Real.pi * ((j + 3 : Fin 6) : ℕ) / 6 =
      (-Real.pi / 6 + 2 * Real.pi * (j : ℕ) / 6) + Real.pi := by rw [hval]; push_cast; ring
  fin_cases i <;> simp [hθ, Real.cos_add_pi, Real.sin_add_pi]

/-- The semi-regular unit-diameter hexagon at `r = 1 / 2` coincides vertex-for-vertex with
`PaperLib.Polygon.regularUnitHexagon`. -/
theorem semiRegularHexagon_half_eq_regularUnitHexagon :
    semiRegularHexagon (1 / 2) = regularUnitHexagon := by
  have hr0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk0 : semiRegularHexagon (1 / 2) 0 = regularUnitHexagon 0 := by
    rw [semiRegularHexagon_zero hr0 hr1, hsqrt]; refine regularUnitHexagon_apply_eq ?_ ?_
    · rw [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero,
        show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]; ring
    · rw [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero,
        show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]; ring
  have hk1 : semiRegularHexagon (1 / 2) 1 = regularUnitHexagon 1 := by
    rw [semiRegularHexagon_one hr0 hr1, hsqrt]; refine regularUnitHexagon_apply_eq ?_ ?_
    · rw [Fin.val_one, Nat.cast_one, mul_one,
        show -Real.pi / 6 + 2 * Real.pi / 6 = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
    · rw [Fin.val_one, Nat.cast_one, mul_one,
        show -Real.pi / 6 + 2 * Real.pi / 6 = Real.pi / 6 by ring, Real.sin_pi_div_six]; ring
  have hk2 : semiRegularHexagon (1 / 2) 2 = regularUnitHexagon 2 := by
    rw [semiRegularHexagon_two]; refine regularUnitHexagon_apply_eq ?_ ?_
    · rw [Fin.val_two, Nat.cast_ofNat,
        show -Real.pi / 6 + 2 * Real.pi * 2 / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
    · rw [Fin.val_two, Nat.cast_ofNat,
        show -Real.pi / 6 + 2 * Real.pi * 2 / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  refine _root_.Polygon.ext fun k ↦ ?_
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hk0
  · exact hk1
  · exact hk2
  · rw [show (3 : Fin 6) = 0 + 3 by decide, semiRegularHexagon_def, rectilinearHexagon_add_three,
      regularUnitHexagon_add_three (by decide), ← semiRegularHexagon_def, hk0]
  · rw [show (4 : Fin 6) = 1 + 3 by decide, semiRegularHexagon_def, rectilinearHexagon_add_three,
      regularUnitHexagon_add_three (by decide), ← semiRegularHexagon_def, hk1]
  · rw [show (5 : Fin 6) = 2 + 3 by decide, semiRegularHexagon_def, rectilinearHexagon_add_three,
      regularUnitHexagon_add_three (by decide), ← semiRegularHexagon_def, hk2]

/-- Every edge of `PaperLib.Polygon.regularUnitHexagon` has length `1 / 2`. -/
theorem regularUnitHexagon_edgeLength (i : Fin 6) : regularUnitHexagon.edgeLength i = 1 / 2 := by
  rw [regularUnitHexagon_def, edgeLength_regular (by decide) 0 (by norm_num) (-Real.pi / 6) i,
    Nat.cast_ofNat, Real.sin_pi_div_six]; ring

/-- `PaperLib.Polygon.regularUnitHexagon` is equilateral. -/
theorem isEquilateral_regularUnitHexagon : regularUnitHexagon.IsEquilateral :=
  regularUnitHexagon_def ▸ isEquilateral_regular 6 0 (1 / 2) (-Real.pi / 6)

/-- `PaperLib.Polygon.regularUnitHexagon` has perimeter `3`. -/
theorem regularUnitHexagon_perimeter : regularUnitHexagon.perimeter = 3 := by
  rw [regularUnitHexagon_def, perimeter_regular (by decide) 0 (by norm_num) (-Real.pi / 6),
    Nat.cast_ofNat, Real.sin_pi_div_six]; ring

/-- `PaperLib.Polygon.regularUnitHexagon` has signed area `3 * √3 / 8`. -/
theorem regularUnitHexagon_signedArea :
    regularUnitHexagon.signedArea stdPlaneOrientation = 3 * Real.sqrt 3 / 8 := by
  rw [regularUnitHexagon_def, signedArea_regular, Nat.cast_ofNat,
    show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]; ring

/-- `PaperLib.Polygon.regularUnitHexagon` is strictly positively convex. -/
theorem isStrictlyPosConvex_regularUnitHexagon :
    regularUnitHexagon.IsStrictlyPosConvex stdPlaneOrientation :=
  regularUnitHexagon_def ▸ isStrictlyPosConvex_regular (by decide) 0 (by norm_num) (-Real.pi / 6)

/-- `PaperLib.Polygon.regularUnitHexagon` is simple over `ℝ`. -/
theorem isSimple_regularUnitHexagon : regularUnitHexagon.IsSimple ℝ :=
  isStrictlyPosConvex_regularUnitHexagon.isSimple

/-- `PaperLib.Polygon.regularUnitHexagon` is cospherical. -/
theorem isCospherical_regularUnitHexagon : regularUnitHexagon.IsCospherical :=
  regularUnitHexagon_def ▸ isCospherical_regular 6 0 (1 / 2) (-Real.pi / 6)

/-- `PaperLib.Polygon.regularUnitHexagon` is positively oriented regular. -/
theorem isPosRegular_regularUnitHexagon : regularUnitHexagon.IsPosRegular stdPlaneOrientation :=
  regularUnitHexagon_def ▸ isPosRegular_regular 6 0 (by norm_num) (-Real.pi / 6)

/-- `PaperLib.Polygon.regularUnitHexagon` is regular. -/
theorem isRegular_regularUnitHexagon : regularUnitHexagon.IsRegular stdPlaneOrientation :=
  isPosRegular_regularUnitHexagon.isRegular

/-- `PaperLib.Polygon.regularUnitHexagon` has Lebesgue hull area `3 * √3 / 8`. -/
theorem regularUnitHexagon_measureReal_hull :
    volume.real (regularUnitHexagon.hull ℝ) = 3 * Real.sqrt 3 / 8 := by
  rw [isStrictlyPosConvex_regularUnitHexagon.measureReal_hull_eq_signedArea,
    regularUnitHexagon_signedArea]

/-- `PaperLib.Polygon.regularUnitHexagon` has unit metric hull diameter `1`. -/
theorem regularUnitHexagon_diam_hull : Metric.diam (regularUnitHexagon.hull ℝ) = 1 := by
  have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [← semiRegularHexagon_half_eq_regularUnitHexagon, semiRegularHexagon_def]
  exact diam_hull_rectilinearHexagon hsq (by norm_num)

end SemiRegularAndRegular

/-! ### Section 5: Concrete Geometric Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-regular semi-regular hexagon geometry witness `semiRegularHexagon (1 / 5)`:
valid rectilinear parameters, distinct edge lengths `1 / 5` and `√(2 / 5)`, non-equilaterality,
non-regularity, and unit hull diameter. -/
private theorem semiRegularHexagon_one_fifth_geometry_witness :
    IsRectilinearHexParam (Real.sqrt (1 - (1 / 5) ^ 2)) 0 ∧
      (semiRegularHexagon (1 / 5)).edgeLength 0 = 1 / 5 ∧
      (semiRegularHexagon (1 / 5)).edgeLength 1 = Real.sqrt (2 / 5) ∧
      ¬ (semiRegularHexagon (1 / 5)).IsEquilateral ∧
      ¬ (semiRegularHexagon (1 / 5)).IsRegular stdPlaneOrientation ∧
      Metric.diam ((semiRegularHexagon (1 / 5)).hull ℝ) = 1 := by
  have hr0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hr1 : (1 / 5 : ℝ) < 1 := by norm_num
  have he0 : (semiRegularHexagon (1 / 5)).edgeLength 0 = 1 / 5 := by
    rw [semiRegularHexagon_edgeLength hr0.le hr1.le 0]; simp
  have he1 : (semiRegularHexagon (1 / 5)).edgeLength 1 = Real.sqrt (2 / 5) := by
    rw [semiRegularHexagon_edgeLength hr0.le hr1.le 1]; norm_num
  have hnot_eq : ¬ (semiRegularHexagon (1 / 5)).IsEquilateral := fun heq ↦ by
    have hsq := congrArg (· ^ 2) ((heq 0 1).trans he1)
    rw [he0, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hnot_reg : ¬ (semiRegularHexagon (1 / 5)).IsRegular stdPlaneOrientation := fun hreg ↦
    hnot_eq <| by
      rcases isRegular_iff_exists_regular.mp hreg with ⟨c, r, θ₀, _, he⟩ | ⟨c, r, θ₀, _, he⟩
      · exact he ▸ isEquilateral_regular 6 c r θ₀
      · rw [← isEquilateral_reverse_iff, he]; exact isEquilateral_regular 6 c r θ₀
  have hsq : Real.sqrt (1 - (1 / 5 : ℝ) ^ 2) ^ 2 ≤ 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨isRectilinearHexParam_semiRegularHexagon hr0 hr1, he0, he1, hnot_eq, hnot_reg,
    by rw [semiRegularHexagon_def]; exact diam_hull_rectilinearHexagon hsq (by norm_num)⟩

/-- Strictly non-semi-regular rectilinear hexagon geometry witness `(x₀, x₂) = (4 / 5, 3 / 5)`:
valid parameters, simplicity, unit hull diameter, rational signed/Lebesgue area `14 / 25`,
strictly distinct slanted edges `1` and `2`, and separation from every `semiRegularHexagon r`. -/
private theorem rectilinearHexagon_four_fifths_three_fifths_geometry_witness :
    IsRectilinearHexParam (4 / 5) (3 / 5) ∧
      (rectilinearHexagon (4 / 5) (3 / 5)).IsSimple ℝ ∧
      Metric.diam ((rectilinearHexagon (4 / 5) (3 / 5)).hull ℝ) = 1 ∧
      (rectilinearHexagon (4 / 5) (3 / 5)).signedArea stdPlaneOrientation = 14 / 25 ∧
      volume.real ((rectilinearHexagon (4 / 5) (3 / 5)).hull ℝ) = 14 / 25 ∧
      (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 1 ≠
        (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 2 ∧
      (∀ r : ℝ, rectilinearHexagon (4 / 5) (3 / 5) ≠ semiRegularHexagon r) := by
  have hparam : IsRectilinearHexParam (4 / 5) (3 / 5) := by rw [isRectilinearHexParam_iff]; norm_num
  have hy₀ : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 : ℝ) - (4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy₂ : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hed_ne : (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 1 ≠
      (rectilinearHexagon (4 / 5) (3 / 5)).edgeLength 2 := fun heq ↦ by
    have hsq := congrArg (· ^ 2) heq
    rw [edgeLength_def, edgeLength_def, dist_eq_norm, dist_eq_norm,
      show finRotate 6 1 = 2 by decide, show finRotate 6 2 = 3 by decide,
      rectilinearHexagon_one, rectilinearHexagon_two, rectilinearHexagon_three,
      hy₀, hy₂, sub_pt2, sub_pt2, norm_pt2_sq, norm_pt2_sq] at hsq
    norm_num at hsq
  have hnot_semi : ∀ r : ℝ, rectilinearHexagon (4 / 5) (3 / 5) ≠ semiRegularHexagon r :=
    fun r heq ↦ by
      have hv := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) 6 ↦ (p 2) 0) heq
      simp only [rectilinearHexagon_two, semiRegularHexagon_two, pt2_apply_zero] at hv
      norm_num at hv
  exact ⟨hparam, hparam.isSimple, diam_hull_rectilinearHexagon (by norm_num) (by norm_num),
    by rw [signedArea_rectilinearHexagon, hy₀, hy₂]; norm_num,
    by rw [hparam.measureReal_hull_eq, hy₀, hy₂]; norm_num, hed_ne, hnot_semi⟩

end Witnesses

end PaperLib.Polygon
