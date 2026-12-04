/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Geometry.Euclidean.ConeSurface.ConeSectorMonotonicity
import PaperLib.Geometry.Euclidean.ConeSurface.FlatBallChart
import PaperLib.Geometry.EuclideanConeSurface.ConeSectorConvexity
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Oriented Polygonal Jordan Curves on Convex Polyhedral Spheres

This module defines oriented polygonal Jordan curves
(`PaperLib.PolyhedralSurface.PolyhedralJordanCurve`), their canonical embedding of simple closed
quasigeodesics, polygon nodes and reducedness, sector-angle monotonicity and geodesic-convexity
angle bounds, and a constructive reduced $4$-sided curve witness on every intrinsic convex
polyhedral sphere, all under standard Lean axioms.

## Main definitions

- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve`: oriented polygonal Jordan curve on an
  intrinsic `ConvexPolyhedralSphere`, bundling its underlying `GeodesicPolygon`, Jordan-curve
  property, closed left and right regions covering `P` and meeting along `polygon.trace`, and
  positive left and right cone-sector angles along `polygon.trace`.
- `PaperLib.PolyhedralSurface.SimpleClosedQuasigeodesic.toPolyhedralJordanCurve`: canonical
  conversion of a `SimpleClosedQuasigeodesic` to a `PolyhedralJordanCurve`.
- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.IsPolygonNode`: predicate asserting that a
  boundary point does not lie in the open interior `(0, 1)` of any positive-length local geodesic
  subarc of `C.polygon.trace`.
- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.IsReduced`: reducedness of a
  `PolyhedralJordanCurve` (positive side count, injective corners, positive edge lengths,
  corner-free open edge interiors, and genuine node corners).

## Main results

- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.not_isPolygonNode_of_flat_pi`: any flat
  boundary point (`P.coneAngle p = 2π`) with left angle `π` fails to be a polygon node.
- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.leftAngle_le_of_leftRegion_subset` and
  `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.rightAngle_le_of_leftRegion_subset`: sector
  angle monotonicity under left-region inclusion.
- `PaperLib.PolyhedralSurface.PolyhedralJordanCurve.leftAngle_le_pi_of_isGeodesicallyConvex`,
  `PolyhedralJordanCurve.leftAngle_le_rightAngle_of_isGeodesicallyConvex`,
  `PolyhedralJordanCurve.leftAngle_lt_rightAngle_of_isGeodesicallyConvex_vertex`,
  `PolyhedralJordanCurve.leftAngle_le_pi_of_isGeodesicallyConvex_interior`, and
  `PolyhedralJordanCurve.leftAngle_le_rightAngle_of_isGeodesicallyConvex_interior`: Alexandrov
  cone-sector angle bounds for geodesically convex `C.leftRegion` and `interior C.leftRegion`.
- `PaperLib.PolyhedralSurface.exists_reduced_polyhedralJordanCurve`: constructive existence of a
  reduced $4$-sided `PolyhedralJordanCurve` in a vertex-free flat ball chart with exterior turn sum
  `2π` under standard Lean axioms.

## References

- A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, Translations of
  Mathematical Monographs, vol. 15, American Mathematical Society, Providence, RI, 1967/2002,
  Chapter II, DOI `10.1090/mmono/015`.
- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001, Chapters 2--3,
  DOI `10.1090/gsm/033`, ISBN `0-8218-2712-X`.
- R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications, vol. 151, Cambridge University Press, Cambridge, 2014,
  Chapters 1--2, DOI `10.1017/cbo9781139003858`, ISBN `978-1-107-60101-7`.
-/

public section

universe u

open Set Metric Topology BigOperators
open scoped EuclideanGeometry

namespace PaperLib.PolyhedralSurface

open _root_.PolyhedralSurface

/-! ### 1. Oriented Polygonal Jordan Curves, Nodes, and Reducedness -/

/-- An **oriented polygonal Jordan curve** on an intrinsic convex polyhedral sphere `P`, recording
the underlying `GeodesicPolygon`, the closed left and right Jordan regions partitioning `P`, and
the positive left and right cone-sector angles coupled to `P` along `polygon.trace`. -/
structure PolyhedralJordanCurve (P : ConvexPolyhedralSphere.{u}) where
  /-- Number of geodesic-arc edges. -/
  numSides : ℕ
  /-- Underlying geodesic polygon. -/
  polygon : GeodesicPolygon P numSides
  /-- Jordan curve property of `polygon.trace`. -/
  isJordan : TauCeti.IsJordanCurve polygon.trace
  /-- Closed region $R(C)$ enclosed to the left of $C$. -/
  leftRegion : Set P
  /-- Closed region to the right of $C$. -/
  rightRegion : Set P
  /-- Closedness of `leftRegion`. -/
  isClosed_leftRegion : IsClosed leftRegion
  /-- Closedness of `rightRegion`. -/
  isClosed_rightRegion : IsClosed rightRegion
  /-- Covering $P = R(C) \cup R_{\mathrm{right}}(C)$. -/
  union_eq_univ : leftRegion ∪ rightRegion = Set.univ
  /-- Boundary intersection $R(C) \cap R_{\mathrm{right}}(C) = C$. -/
  inter_eq_trace : leftRegion ∩ rightRegion = polygon.trace
  /-- Left surface sector angle $\alpha(p)$ along $C$. -/
  leftAngle : P → ℝ
  /-- Right surface sector angle $\beta(p)$ along $C$. -/
  rightAngle : P → ℝ
  /-- Positivity $\alpha(p) > 0$ along $C$. -/
  leftAngle_pos : ∀ p ∈ polygon.trace, 0 < leftAngle p
  /-- Positivity $\beta(p) > 0$ along $C$. -/
  rightAngle_pos : ∀ p ∈ polygon.trace, 0 < rightAngle p
  /-- Sector angle sum $\alpha(p) + \beta(p) = \theta(p)$ along $C$. -/
  angle_sum : ∀ p ∈ polygon.trace, leftAngle p + rightAngle p = P.coneAngle p
  /-- Intrinsic cone-sector chart coupling along `polygon.trace`. -/
  hasConeSectorAngles : ∀ p ∈ polygon.trace,
    P.HasConeSectorAngles leftRegion rightRegion p (leftAngle p) (rightAngle p)

/-- Canonical conversion from a `SimpleClosedQuasigeodesic P` to a `PolyhedralJordanCurve P`. -/
@[expose, simps numSides leftRegion rightRegion leftAngle rightAngle]
def SimpleClosedQuasigeodesic.toPolyhedralJordanCurve {P : ConvexPolyhedralSphere.{u}}
    (Q : SimpleClosedQuasigeodesic P) : PolyhedralJordanCurve P where
  numSides := Q.numSides
  polygon := Q.polygon
  isJordan := Q.isJordan
  leftRegion := Q.posHalf
  rightRegion := Q.negHalf
  isClosed_leftRegion := Q.isClosed_posHalf
  isClosed_rightRegion := Q.isClosed_negHalf
  union_eq_univ := Q.union_eq_univ
  inter_eq_trace := Q.inter_eq_trace
  leftAngle := Q.leftAngle
  rightAngle := Q.rightAngle
  leftAngle_pos := Q.leftAngle_pos
  rightAngle_pos := Q.rightAngle_pos
  angle_sum := Q.angle_sum
  hasConeSectorAngles := Q.hasConeSectorAngles

namespace PolyhedralJordanCurve

variable {P : ConvexPolyhedralSphere.{u}}

/-- A point `p ∈ C.polygon.trace` is a **polygon node** of `C` if `p` does not lie in the open
interior `(0, 1)` of any positive-length local geodesic subarc of `C.polygon.trace`. -/
@[expose] def IsPolygonNode (C : PolyhedralJordanCurve P) (p : P) : Prop :=
  p ∈ C.polygon.trace ∧
    ¬ ∃ (x y : P) (L : ℝ) (γ : ℝ → P),
      0 < L ∧ Metric.IsLocalGeodesicArc γ x y L ∧
        γ '' Icc 0 1 ⊆ C.polygon.trace ∧ p ∈ γ '' Ioo 0 1

/-- `C` is **reduced** if its side count is positive, its corners are pairwise distinct genuine
polygon nodes, and its edges have positive lengths with open interiors disjoint from the corner
set. -/
@[expose] def IsReduced (C : PolyhedralJordanCurve P) : Prop :=
  0 < C.numSides ∧
    Function.Injective C.polygon.corner ∧
    (∀ i : Fin C.numSides, 0 < C.polygon.edgeLen i) ∧
    (∀ i : Fin C.numSides,
      Disjoint (C.polygon.edgeArc i '' Ioo 0 1) (Set.range C.polygon.corner)) ∧
    (∀ i : Fin C.numSides, C.IsPolygonNode (C.polygon.corner i))

/-! ### 2. Flat-Point Non-Node Obstruction and Angle Bounds -/

/-- **Flat-point non-node obstruction**: a flat point `p` (`P.coneAngle p = 2π`) on
`C.polygon.trace` where `C.leftAngle p = π` lies in the open interior of a straight local geodesic
subarc of `C.polygon.trace`, so `p` cannot be a polygon node of `C`. -/
theorem not_isPolygonNode_of_flat_pi (C : PolyhedralJordanCurve P) {p : P}
    (hp : p ∈ C.polygon.trace) (hflat : P.coneAngle p = 2 * Real.pi)
    (hleft : C.leftAngle p = Real.pi) : ¬ C.IsPolygonNode p := by
  intro hnode
  have hθ_pos : 0 < P.coneAngle p := P.coneAngle_pos p
  have : Fact (0 < P.coneAngle p) := ⟨hθ_pos⟩
  obtain ⟨_, _, _, r, hr, φ, u₀, hφ, hvtx, _, hpreL, hpreR⟩ :=
    ConvexPolyhedralSphere.hasConeSectorAngles_iff.mp (C.hasConeSectorAngles p hp)
  let θ := P.coneAngle p
  let ψ : ∀ s ∈ Icc (0 : ℝ) 1,
      Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r := fun s hs ↦
    if hs1 : s < 1 / 2 then
      ⟨.ray ((u₀ + Real.pi : ℝ) : AddCircle θ) ((1 / 2 - s) * r) (by nlinarith), by
        rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]
        nlinarith [hs.left, hs1]⟩
    else if hs2 : 1 / 2 < s then
      ⟨.ray (u₀ : AddCircle θ) ((s - 1 / 2) * r) (by nlinarith), by
        rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]
        nlinarith [hs.right, hs2]⟩
    else ⟨.vertex, Metric.mem_closedBall_self hr.le⟩
  let γ' : ℝ → P := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then φ (ψ t ht) else p
  have hanti : Real.pi ≤ dist ((u₀ + Real.pi : ℝ) : AddCircle θ) (u₀ : AddCircle θ) := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, show u₀ + Real.pi - u₀ = Real.pi by ring,
      show Real.pi = θ / 2 by linarith, AddCircle.norm_half_period_eq, abs_of_pos hθ_pos]
  have hγ'_geo : Metric.IsLocalGeodesicArc γ' (γ' 0) (γ' 1) r := by
    rw [Metric.isLocalGeodesicArc_iff]
    refine ⟨hr.le, rfl, rfl, fun t _ ↦ ⟨1, zero_lt_one, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩⟩
    have hs1 : s₁ ∈ Icc (0 : ℝ) 1 := hs₁.left
    have hs2 : s₂ ∈ Icc (0 : ℝ) 1 := hs₂.left
    simp only [γ', dite_eq_left hs1, dite_eq_left hs2, hφ.dist_eq]
    change dist (ψ s₁ hs1).val (ψ s₂ hs2).val = r * |s₁ - s₂|
    dsimp only [ψ]
    split_ifs with h1 h2 h3 h4 h5 h6
    · rw [Metric.MetricCone.dist_ray_same_dir,
        show (1 / 2 - s₁) * r - (1 / 2 - s₂) * r = r * (s₂ - s₁) by ring,
        abs_mul, abs_of_pos hr, abs_sub_comm]
    · rw [Metric.dist_ray_ray_eq_add_of_pi_le_dist hanti,
        show |s₁ - s₂| = s₂ - s₁ by rw [abs_of_neg (by linarith)]; ring]
      ring
    · rw [Metric.MetricCone.dist_ray_vertex, show s₂ = 1 / 2 by linarith,
        show |s₁ - 1 / 2| = 1 / 2 - s₁ by rw [abs_of_neg (by linarith)]; ring]
      ring
    · rw [dist_comm, Metric.dist_ray_ray_eq_add_of_pi_le_dist hanti,
        show |s₁ - s₂| = s₁ - s₂ by rw [abs_of_pos (by linarith)]]
      ring
    · rw [Metric.MetricCone.dist_ray_same_dir,
        show (s₁ - 1 / 2) * r - (s₂ - 1 / 2) * r = r * (s₁ - s₂) by ring, abs_mul, abs_of_pos hr]
    · rw [Metric.MetricCone.dist_ray_vertex, show s₂ = 1 / 2 by linarith,
        show |s₁ - 1 / 2| = s₁ - 1 / 2 by rw [abs_of_pos (by linarith)]]
      ring
    · rw [dist_comm, Metric.MetricCone.dist_ray_vertex, show s₁ = 1 / 2 by linarith,
        show |1 / 2 - s₂| = 1 / 2 - s₂ by rw [abs_of_pos (by linarith)]]
      ring
    · rw [dist_comm, Metric.MetricCone.dist_ray_vertex, show s₁ = 1 / 2 by linarith,
        show |1 / 2 - s₂| = s₂ - 1 / 2 by rw [abs_of_neg (by linarith)]; ring]
      ring
    · simp only [show s₁ = 1 / 2 by linarith, show s₂ = 1 / 2 by linarith,
        dist_self, sub_self, abs_zero, mul_zero]
  have hγ'_sub : γ' '' Icc 0 1 ⊆ C.polygon.trace := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← C.inter_eq_trace]
    simp only [γ', dite_eq_left ht]
    change ψ t ht ∈ φ ⁻¹' C.leftRegion ∧ ψ t ht ∈ φ ⁻¹' C.rightRegion
    rw [hpreL, hpreR]
    dsimp only [ψ]
    split_ifs with h1 h2
    · simp only [Set.mem_ofPred_eq,
        ray_mem_coneSector_iff (show 0 < (1 / 2 - t) * r by nlinarith)]
      exact ⟨⟨u₀ + Real.pi, ⟨by linarith, by linarith⟩, rfl⟩,
        ⟨u₀ + Real.pi, ⟨by linarith, by linarith⟩, rfl⟩⟩
    · simp only [Set.mem_ofPred_eq,
        ray_mem_coneSector_iff (show 0 < (t - 1 / 2) * r by nlinarith)]
      refine ⟨⟨u₀, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩,
        ⟨u₀ + θ, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩⟩
      simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rfl
    · exact ⟨vertex_mem_coneSector _ _ _, vertex_mem_coneSector _ _ _⟩
  have hp_mem : p ∈ γ' '' Ioo (0 : ℝ) 1 := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
    simp only [γ', ψ, dite_eq_left hhalf, lt_irrefl]
    exact hvtx
  exact hnode.right ⟨γ' 0, γ' 1, r, γ', hr, hγ'_geo, hγ'_sub, hp_mem⟩

/-- Left-sector angle inclusion monotonicity for nested polygonal Jordan curves: if
`C₁.leftRegion ⊆ C₂.leftRegion`, then `C₁.leftAngle p ≤ C₂.leftAngle p` at every shared boundary
point `p ∈ C₁.polygon.trace ∩ C₂.polygon.trace`. -/
theorem leftAngle_le_of_leftRegion_subset {C₁ C₂ : PolyhedralJordanCurve P}
    (hsub : C₁.leftRegion ⊆ C₂.leftRegion) {p : P}
    (hp₁ : p ∈ C₁.polygon.trace) (hp₂ : p ∈ C₂.polygon.trace) :
    C₁.leftAngle p ≤ C₂.leftAngle p :=
  hasConeSectorAngles_leftAngle_le_of_subset
    (C₁.hasConeSectorAngles p hp₁) (C₂.hasConeSectorAngles p hp₂) hsub

/-- Right-sector angle inclusion monotonicity for nested polygonal Jordan curves: if
`C₁.leftRegion ⊆ C₂.leftRegion`, then `C₂.rightAngle p ≤ C₁.rightAngle p` at every shared boundary
point `p ∈ C₁.polygon.trace ∩ C₂.polygon.trace`. -/
theorem rightAngle_le_of_leftRegion_subset {C₁ C₂ : PolyhedralJordanCurve P}
    (hsub : C₁.leftRegion ⊆ C₂.leftRegion) {p : P}
    (hp₁ : p ∈ C₁.polygon.trace) (hp₂ : p ∈ C₂.polygon.trace) :
    C₂.rightAngle p ≤ C₁.rightAngle p :=
  hasConeSectorAngles_rightAngle_le_of_subset
    (C₁.hasConeSectorAngles p hp₁) (C₂.hasConeSectorAngles p hp₂) hsub

/-- If `C.leftRegion` is geodesically convex, then `C.leftAngle p ≤ π` along `C.polygon.trace`. -/
theorem leftAngle_le_pi_of_isGeodesicallyConvex (C : PolyhedralJordanCurve P)
    (hconv : Metric.IsGeodesicallyConvex C.leftRegion)
    {p : P} (hp : p ∈ C.polygon.trace) :
    C.leftAngle p ≤ Real.pi :=
  ((C.hasConeSectorAngles p hp).le_of_isGeodesicallyConvex hconv).left

/-- If `C.leftRegion` is geodesically convex, then `C.leftAngle p ≤ C.rightAngle p` along
`C.polygon.trace`. -/
theorem leftAngle_le_rightAngle_of_isGeodesicallyConvex (C : PolyhedralJordanCurve P)
    (hconv : Metric.IsGeodesicallyConvex C.leftRegion)
    {p : P} (hp : p ∈ C.polygon.trace) :
    C.leftAngle p ≤ C.rightAngle p :=
  ((C.hasConeSectorAngles p hp).le_of_isGeodesicallyConvex hconv).right.left

/-- If `C.leftRegion` is geodesically convex and `p ∈ C.polygon.trace ∩ P.vertices`, then strictly
`C.leftAngle p < C.rightAngle p`. -/
theorem leftAngle_lt_rightAngle_of_isGeodesicallyConvex_vertex (C : PolyhedralJordanCurve P)
    (hconv : Metric.IsGeodesicallyConvex C.leftRegion)
    {p : P} (hp : p ∈ C.polygon.trace) (hv : p ∈ P.vertices) :
    C.leftAngle p < C.rightAngle p :=
  ((C.hasConeSectorAngles p hp).le_of_isGeodesicallyConvex hconv).right.right hv

/-- If `interior C.leftRegion` is geodesically convex, then `C.leftAngle p ≤ π` along
`C.polygon.trace`. -/
theorem leftAngle_le_pi_of_isGeodesicallyConvex_interior (C : PolyhedralJordanCurve P)
    (hconv : Metric.IsGeodesicallyConvex (interior C.leftRegion))
    {p : P} (hp : p ∈ C.polygon.trace) :
    C.leftAngle p ≤ Real.pi :=
  ((C.hasConeSectorAngles p hp).le_of_isGeodesicallyConvex_interior hconv).left

/-- If `interior C.leftRegion` is geodesically convex, then `C.leftAngle p ≤ C.rightAngle p` along
`C.polygon.trace`. -/
theorem leftAngle_le_rightAngle_of_isGeodesicallyConvex_interior (C : PolyhedralJordanCurve P)
    (hconv : Metric.IsGeodesicallyConvex (interior C.leftRegion))
    {p : P} (hp : p ∈ C.polygon.trace) :
    C.leftAngle p ≤ C.rightAngle p :=
  ((C.hasConeSectorAngles p hp).le_of_isGeodesicallyConvex_interior hconv).right

end PolyhedralJordanCurve

/-! ### 3. Constructive Reduced Curve Witness -/

section ReducedCurveWitness

private lemma axisSquare_openEdge_disjoint_corners {P : ConvexPolyhedralSphere.{u}}
    {r : ℝ} {ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → P} (hψ : Isometry ψ)
    {s : ℝ} (hs : 0 < s)
    (hpoly_r : ∀ i : Fin 4,
      axisSquarePolygon s i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hseg_apply : ∀ (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      Metric.flatBallChartSegment ψ (hpoly_r i) (hpoly_r (finRotate 4 i)) t =
        ψ ⟨AffineMap.lineMap (axisSquarePolygon s i)
          (axisSquarePolygon s (finRotate 4 i)) t,
          Metric.lineMap_mem_closedBall_zero (hpoly_r i) (hpoly_r (finRotate 4 i)) ht⟩)
    (i : Fin 4) :
    Disjoint (Metric.flatBallChartSegment ψ (hpoly_r i) (hpoly_r (finRotate 4 i)) '' Ioo 0 1)
      (Set.range (fun j : Fin 4 ↦ ψ ⟨axisSquarePolygon s j, hpoly_r j⟩)) := by
  let poly := axisSquarePolygon s
  have hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_axisSquarePolygon hs
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨j, hj⟩
  have hpt_eq : AffineMap.lineMap (poly i) (poly (finRotate 4 i)) t = poly j := by
    change ψ ⟨poly j, hpoly_r j⟩ =
      Metric.flatBallChartSegment ψ (hpoly_r i) (hpoly_r (finRotate 4 i)) t at hj
    rw [hseg_apply i ⟨ht.left.le, ht.right.le⟩] at hj
    exact (congrArg Subtype.val (hψ.injective hj)).symm
  have hmem_ext : poly j ∈ (poly.hull ℝ).extremePoints ℝ := by
    rw [hconv.extremePoints_hull]
    exact ⟨j, rfl⟩
  have hopen : poly j ∈ openSegment ℝ (poly i) (poly (finRotate 4 i)) :=
    hpt_eq ▸ ⟨1 - t, t, sub_pos.mpr ht.right, ht.left, sub_add_cancel 1 t, by
      simp [AffineMap.lineMap_apply_module]⟩
  have h1 := hmem_ext.right (Polygon.apply_mem_hull ℝ poly i)
    (Polygon.apply_mem_hull ℝ poly (finRotate 4 i)) hopen
  have h2 := hmem_ext.right (Polygon.apply_mem_hull ℝ poly (finRotate 4 i))
    (Polygon.apply_mem_hull ℝ poly i)
    (openSegment_symm ℝ (poly i) (poly (finRotate 4 i)) ▸ hopen)
  exact hconv.isWeaklyPosConvex.hasNondegenerateEdges i (h1.trans h2.symm)

private lemma axisSquare_corner_no_geodesic_arc {P : ConvexPolyhedralSphere.{u}}
    {p : P} {r : ℝ} (hr : 0 < r)
    {ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → P}
    (hψ : Isometry ψ) (hψ0 : ψ ⟨0, Metric.mem_closedBall_self hr.le⟩ = p)
    (hψ_rng : Set.range ψ = Metric.closedBall p r)
    {s : ℝ} (hs : 0 < s)
    (hhull_quarter :
      (axisSquarePolygon s).hull ℝ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 4))
    (hpoly_r : ∀ i : Fin 4,
      axisSquarePolygon s i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
    {trace : Set P}
    (htrace_eq : trace =
      ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r |
        w.val ∈ (axisSquarePolygon s).boundary ℝ})
    (i : Fin 4) :
    ¬ ∃ (x y : P) (L : ℝ) (γ : ℝ → P),
      0 < L ∧ Metric.IsLocalGeodesicArc γ x y L ∧
        γ '' Icc 0 1 ⊆ trace ∧ ψ ⟨axisSquarePolygon s i, hpoly_r i⟩ ∈ γ '' Ioo 0 1 := by
  let poly := axisSquarePolygon s
  have hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_axisSquarePolygon hs
  have hhull_closed : IsClosed (poly.hull ℝ) := poly.isCompact_hull.isClosed
  rintro ⟨_, _, L, γ, hL, hγ, hγ_sub, t₀, ht₀, ht₀_eq⟩
  obtain ⟨δ, hδ_pos, hδ_iso⟩ :=
    (Metric.isLocalGeodesicArc_iff.mp hγ).right.right.right t₀ ⟨ht₀.left.le, ht₀.right.le⟩
  set ε : ℝ := min (δ / 2) (min t₀ (1 - t₀))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min ht₀.left (sub_pos.mpr ht₀.right))
  have hball_eps : ∀ u ∈ Icc (t₀ - ε) (t₀ + ε), u ∈ Icc (0 : ℝ) 1 ∩ Icc (t₀ - δ) (t₀ + δ) :=
    fun u hu ↦
      ⟨⟨by linarith [min_le_right (δ / 2) (min t₀ (1 - t₀)), min_le_left t₀ (1 - t₀), hu.left],
        by linarith [min_le_right (δ / 2) (min t₀ (1 - t₀)), min_le_right t₀ (1 - t₀), hu.right]⟩,
       ⟨by linarith [min_le_left (δ / 2) (min t₀ (1 - t₀)), hu.left],
        by linarith [min_le_left (δ / 2) (min t₀ (1 - t₀)), hu.right]⟩⟩
  let τ : ℝ → P := fun t ↦ γ ((t₀ - ε) + t * (2 * ε))
  have hτ_seg : TauCeti.IsGeodesicSegment τ (γ (t₀ - ε)) (γ (t₀ + ε)) :=
    ⟨by dsimp [τ]; ring_nf, by dsimp [τ]; ring_nf, fun s₁ hs₁ s₂ hs₂ ↦ by
      dsimp only [τ]
      rw [hδ_iso _ (hball_eps _ ⟨by nlinarith [hs₁.left], by nlinarith [hs₁.right]⟩)
          _ (hball_eps _ ⟨by nlinarith [hs₂.left], by nlinarith [hs₂.right]⟩),
        hδ_iso _ (hball_eps _ ⟨le_rfl, by linarith⟩) _ (hball_eps _ ⟨by linarith, le_rfl⟩),
        show (t₀ - ε) + s₁ * (2 * ε) - ((t₀ - ε) + s₂ * (2 * ε)) = (s₁ - s₂) * (2 * ε) by ring,
        show (t₀ - ε) - (t₀ + ε) = -(2 * ε) by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * ε)]
      ring⟩
  obtain ⟨wa, hwa_bd, hwa_eq⟩ :=
    htrace_eq ▸ hγ_sub ⟨t₀ - ε, (hball_eps _ ⟨le_rfl, by linarith⟩).left, rfl⟩
  obtain ⟨wb, hwb_bd, hwb_eq⟩ :=
    htrace_eq ▸ hγ_sub ⟨t₀ + ε, (hball_eps _ ⟨by linarith, le_rfl⟩).left, rfl⟩
  have hwa_h : wa.val ∈ poly.hull ℝ :=
    (hconv.frontier_hull_eq_boundary ▸ frontier_subset_iff_isClosed.mpr hhull_closed) hwa_bd
  have hwb_h : wb.val ∈ poly.hull ℝ :=
    (hconv.frontier_hull_eq_boundary ▸ frontier_subset_iff_isClosed.mpr hhull_closed) hwb_bd
  rw [← hwa_eq, ← hwb_eq] at hτ_seg
  have hmid := Metric.eq_lineMap_of_flatBallChart hr (by positivity : (0 : ℝ) ≤ r / 3) le_rfl
    hψ hψ0 hψ_rng (Metric.closedBall_subset_closedBall (by linarith) (hhull_quarter hwa_h))
    (Metric.closedBall_subset_closedBall (by linarith) (hhull_quarter hwb_h))
    wa.property wb.property hτ_seg (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid_val : τ (1 / 2) = ψ ⟨poly i, hpoly_r i⟩ := by
    dsimp only [τ]
    rw [show t₀ - ε + 1 / 2 * (2 * ε) = t₀ by ring]
    exact ht₀_eq
  have hpi_eq : poly i = AffineMap.lineMap wa.val wb.val (1 / 2 : ℝ) :=
    congrArg Subtype.val (hψ.injective (hmid_val ▸ hmid))
  have hwa_wb : wa.val = wb.val := by
    have hmem_ext : poly i ∈ (poly.hull ℝ).extremePoints ℝ := by
      rw [hconv.extremePoints_hull]
      exact ⟨i, rfl⟩
    have hopen : poly i ∈ openSegment ℝ wa.val wb.val :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [hpi_eq, AffineMap.lineMap_apply_module]; norm_num⟩
    exact (hmem_ext.right hwa_h hwb_h hopen).trans
      (hmem_ext.right hwb_h hwa_h (openSegment_symm ℝ wa.val wb.val ▸ hopen)).symm
  have hd0 : dist (γ (t₀ - ε)) (γ (t₀ + ε)) = 0 := by
    rw [← hwa_eq, ← hwb_eq, hψ.dist_eq, Subtype.dist_eq, hwa_wb, dist_self]
  have hdpos : 0 < dist (γ (t₀ - ε)) (γ (t₀ + ε)) := by
    rw [hδ_iso _ (hball_eps _ ⟨le_rfl, by linarith⟩) _ (hball_eps _ ⟨by linarith, le_rfl⟩),
      show (t₀ - ε) - (t₀ + ε) = -(2 * ε) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * ε)]
    positivity
  linarith

/-- **Constructive reduced polygonal Jordan curve witness**: every `P : ConvexPolyhedralSphere.{u}`
carries a reduced $4$-sided oriented polygonal Jordan curve `C` inside a vertex-free flat ball
chart, enclosing no polyhedron vertices (`Disjoint (P.vertices : Set P) C.leftRegion`) and having
corner exterior-turn sum $\sum_{i=0}^3 (\pi - \alpha_C(v_i)) = 2\pi$ (proved under standard Lean
axioms). -/
theorem exists_reduced_polyhedralJordanCurve (P : ConvexPolyhedralSphere.{u}) :
    ∃ C : PolyhedralJordanCurve P,
      C.IsReduced ∧
      C.numSides = 4 ∧
      Disjoint (P.vertices : Set P) C.leftRegion ∧
      (∑ i : Fin C.numSides, (Real.pi - C.leftAngle (C.polygon.corner i))) = 2 * Real.pi := by
  classical
  obtain ⟨p, r, hr, ψ, hψ, hψ0, hψ_rng, hdisj⟩ := exists_flatBallChart_disjoint_vertices P
  set s : ℝ := r / 8
  have hs : 0 < s := by positivity
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := axisSquarePolygon s
  have hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    isStrictlyPosConvex_axisSquarePolygon hs
  have hmem_hull_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ poly.hull ℝ ↔ 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s :=
    mem_hull_axisSquarePolygon_iff hs
  have hmem_int_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ interior (poly.hull ℝ) ↔ 0 < x 0 ∧ x 0 < s ∧ 0 < x 1 ∧ x 1 < s :=
    mem_interior_hull_axisSquarePolygon_iff hs
  have hpoly_quarter : ∀ i : Fin 4,
      poly i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 4) := fun i ↦ by
    obtain ⟨hx0, hx0s, hx1, hx1s⟩ := (hmem_hull_iff (poly i)).mp (Polygon.apply_mem_hull ℝ poly i)
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    dsimp only [s] at hx0s hx1s
    nlinarith
  have hhull_quarter : poly.hull ℝ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 4) := by
    rw [Polygon.hull_def]
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hpoly_quarter i) (convex_closedBall _ _)
  have hhull_r : poly.hull ℝ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
    hhull_quarter.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hhull_closed : IsClosed (poly.hull ℝ) := poly.isCompact_hull.isClosed
  have hpoly_r : ∀ i : Fin 4, poly i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
    fun i ↦ hhull_r (Polygon.apply_mem_hull ℝ poly i)
  have hseg_apply : ∀ (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      Metric.flatBallChartSegment ψ (hpoly_r i) (hpoly_r (finRotate 4 i)) t =
        ψ ⟨AffineMap.lineMap (poly i) (poly (finRotate 4 i)) t,
          Metric.lineMap_mem_closedBall_zero (hpoly_r i) (hpoly_r (finRotate 4 i)) ht⟩ :=
    fun i _ ht ↦ flatBallChartSegment_apply_of_le_third hr (by positivity : (0 : ℝ) ≤ r / 4)
      (by linarith) hψ hψ0 hψ_rng (hpoly_quarter i) (hpoly_quarter (finRotate 4 i))
      (hpoly_r i) (hpoly_r (finRotate 4 i)) ht
  let polyP : GeodesicPolygon P 4 :=
    { corner := fun i ↦ ψ ⟨poly i, hpoly_r i⟩
      edgeLen := fun i ↦ dist (poly i) (poly (finRotate 4 i))
      edgeArc := fun i ↦ Metric.flatBallChartSegment ψ (hpoly_r i) (hpoly_r (finRotate 4 i))
      isLocalGeodesicArc := fun i ↦ by
        have hseg := Metric.isGeodesicSegment_flatBallChartSegment hψ
          (hpoly_r i) (hpoly_r (finRotate 4 i))
        rw [Metric.isLocalGeodesicArc_iff]
        refine ⟨dist_nonneg, hseg.source, hseg.target, fun t _ ↦ ⟨1, zero_lt_one,
          fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩⟩
        rw [hseg.dist_eq s₁ hs₁.left s₂ hs₂.left, hψ.dist_eq, Subtype.dist_eq]
        ring }
  have htrace_eq : polyP.trace =
      ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | w.val ∈ poly.boundary ℝ} := by
    ext x
    rw [polyP.trace_def, Set.mem_iUnion]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨⟨AffineMap.lineMap (poly i) (poly (finRotate 4 i)) t,
        Metric.lineMap_mem_closedBall_zero (hpoly_r i) (hpoly_r (finRotate 4 i)) ht⟩,
        Polygon.mem_boundary_iff.mpr ⟨i, t, ht, rfl⟩,
        (hseg_apply i ht).symm⟩
    · rintro ⟨w, hw_bd, rfl⟩
      obtain ⟨i, t, ht, hwt⟩ := Polygon.mem_boundary_iff.mp hw_bd
      refine ⟨i, t, ht, ?_⟩
      change Metric.flatBallChartSegment ψ (hpoly_r i) (hpoly_r (finRotate 4 i)) t = ψ w
      rw [hseg_apply i ht]
      congr 1
      exact Subtype.ext hwt
  have hbd_sub_q : poly.boundary ℝ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 4) :=
    (hconv.frontier_hull_eq_boundary ▸ frontier_subset_iff_isClosed.mpr hhull_closed).trans
      hhull_quarter
  have hbd_sub : poly.boundary ℝ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
    hbd_sub_q.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hJordan : TauCeti.IsJordanCurve polyP.trace := by
    let emb : EuclideanSpace ℝ (Fin 2) → P := fun u ↦
      if hu : u ∈ Metric.closedBall 0 r then ψ ⟨u, hu⟩ else p
    have hemb_img : emb '' poly.boundary ℝ = polyP.trace := by
      rw [htrace_eq]
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hbd_sub hu⟩, hu, by dsimp only [emb]; rw [dite_eq_left (hbd_sub hu)]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.val, hw, by dsimp only [emb]; rw [dite_eq_left w.property]⟩
    have hemb_cont : ContinuousOn emb (poly.boundary ℝ) := fun u hu ↦
      ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨min ε (r / 2), lt_min hε (by positivity), fun y hy ↦ by
          have huq : ‖u‖ ≤ r / 4 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hbd_sub_q hu
          have hy_r : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hyu : ‖y - u‖ < r / 2 :=
              lt_of_lt_of_le (by simpa [dist_eq_norm] using hy) (min_le_right _ _)
            calc ‖y‖ = ‖(y - u) + u‖ := by rw [sub_add_cancel]
              _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
              _ ≤ r := by linarith
          dsimp only [emb]
          rw [dite_eq_left hy_r, dite_eq_left (hbd_sub hu), hψ.dist_eq, Subtype.dist_eq]
          exact lt_of_lt_of_le hy (min_le_left _ _)⟩)
    exact hemb_img ▸ hconv.isJordanCurve_boundary.image hemb_cont fun u₁ hu₁ u₂ hu₂ h ↦ by
      dsimp only [emb] at h
      rw [dite_eq_left (hbd_sub hu₁), dite_eq_left (hbd_sub hu₂)] at h
      exact congrArg Subtype.val (hψ.injective h)
  let leftReg : Set P :=
    ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | w.val ∈ poly.hull ℝ}
  let rightReg : Set P :=
    (ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r |
      w.val ∈ interior (poly.hull ℝ)})ᶜ
  have hClosedL : IsClosed leftReg := by
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
    exact ((hhull_closed.preimage continuous_subtype_val).isCompact.image hψ.continuous).isClosed
  have hClosedR : IsClosed rightReg := IsOpen.isClosed_compl <| Metric.isOpen_iff.mpr <| by
    rintro _ ⟨w, hw_int, rfl⟩
    obtain ⟨δ, hδ_pos, hball_δ⟩ := Metric.isOpen_iff.mp isOpen_interior w.val hw_int
    have hw_q : ‖w.val‖ ≤ r / 4 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hhull_quarter (interior_subset (s := poly.hull ℝ) hw_int)
    refine ⟨min δ (r / 2), lt_min hδ_pos (by positivity), fun y hy ↦ ?_⟩
    have hyp : dist y p ≤ r := by
      have hwp : dist (ψ w) p ≤ r / 4 := by
        rw [← hψ0, hψ.dist_eq, Subtype.dist_eq, dist_zero_right]
        exact hw_q
      linarith [lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _), dist_triangle y (ψ w) p]
    obtain ⟨w', rfl⟩ := hψ_rng ▸ Metric.mem_closedBall.mpr hyp
    have hw'w : dist w'.val w.val < δ := by
      have h := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
      rwa [hψ.dist_eq, Subtype.dist_eq] at h
    exact ⟨w', hball_δ (Metric.mem_ball.mpr hw'w), rfl⟩
  have hUnion : leftReg ∪ rightReg = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, leftReg, rightReg, Set.mem_compl_iff]
    by_cases hx : x ∈ ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r |
        w.val ∈ interior (poly.hull ℝ)}
    · left
      rcases hx with ⟨w, hw, rfl⟩
      exact ⟨w, interior_subset (s := poly.hull ℝ) hw, rfl⟩
    · exact Or.inr hx
  have hInter : leftReg ∩ rightReg = polyP.trace := by
    rw [htrace_eq]
    ext x
    simp only [Set.mem_inter_iff, leftReg, rightReg, Set.mem_compl_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w, hwH, rfl⟩, hnot⟩
      refine ⟨w, ?_, rfl⟩
      rw [← hconv.frontier_hull_eq_boundary, frontier, hhull_closed.closure_eq]
      exact ⟨hwH, fun hwI ↦ hnot ⟨w, hwI, rfl⟩⟩
    · rintro ⟨w, hwB, rfl⟩
      rw [← hconv.frontier_hull_eq_boundary, frontier, hhull_closed.closure_eq] at hwB
      exact ⟨⟨w, hwB.left, rfl⟩, fun ⟨w', hw'I, hw'eq⟩ ↦
        hwB.right (congrArg Subtype.val (hψ.injective hw'eq) ▸ hw'I)⟩
  let leftA : P → ℝ := fun q ↦ if q ∈ Set.range polyP.corner then Real.pi / 2 else Real.pi
  let rightA : P → ℝ := fun q ↦ 2 * Real.pi - leftA q
  have hcorner_inj : Function.Injective polyP.corner := fun i j h ↦
    hconv.injective (congrArg Subtype.val (hψ.injective h))
  have hsector : ∀ q ∈ polyP.trace,
      0 < leftA q ∧ 0 < rightA q ∧ leftA q + rightA q = P.coneAngle q ∧
        P.HasConeSectorAngles leftReg rightReg q (leftA q) (rightA q) := by
    intro q hq
    rw [htrace_eq] at hq
    rcases hq with ⟨w, hwB, rfl⟩
    have hw_fr : w.val ∈ frontier (poly.hull ℝ) := hconv.frontier_hull_eq_boundary.symm ▸ hwB
    have hw_hull : w.val ∈ poly.hull ℝ := (frontier_subset_iff_isClosed.mpr hhull_closed) hw_fr
    have hq_notV : ψ w ∉ P.vertices := fun hv ↦
      Set.disjoint_left.mp hdisj hv (hψ_rng ▸ ⟨w, rfl⟩)
    have hca : P.coneAngle (ψ w) = 2 * Real.pi :=
      le_antisymm (P.coneAngle_le_two_pi _)
        (not_lt.mp fun h ↦ hq_notV ((P.mem_vertices_iff _).mpr h))
    have : Fact (0 < P.coneAngle (ψ w)) := ⟨P.coneAngle_pos _⟩
    have hw_mem := (hmem_hull_iff w.val).mp hw_hull
    have hw_bd : w.val 0 = 0 ∨ w.val 0 = s ∨ w.val 1 = 0 ∨ w.val 1 = s := by
      by_contra h
      push Not at h
      exact hw_fr.right ((hmem_int_iff w.val).mpr ⟨lt_of_le_of_ne hw_mem.left (Ne.symm h.left),
        lt_of_le_of_ne hw_mem.right.left h.right.left,
        lt_of_le_of_ne hw_mem.right.right.left (Ne.symm h.right.right.left),
        lt_of_le_of_ne hw_mem.right.right.right h.right.right.right⟩)
    have hrng_iff : ψ w ∈ Set.range polyP.corner ↔ w.val ∈ Set.range poly :=
      ⟨fun ⟨j, hj⟩ ↦ ⟨j, congrArg Subtype.val (hψ.injective hj)⟩,
        fun ⟨j, hj⟩ ↦ ⟨j, by dsimp [polyP]; congr 1; exact Subtype.ext hj⟩⟩
    have hθ_eq : leftA (ψ w) = if w.val ∈ Set.range poly then Real.pi / 2 else Real.pi := by
      simp only [leftA, hrng_iff]
    have hθ_bounds : 0 < leftA (ψ w) ∧ leftA (ψ w) < 2 * Real.pi := by
      rw [hθ_eq]
      split_ifs <;> constructor <;> linarith [Real.pi_pos]
    obtain ⟨u₀, R, hR0, hRs, hray⟩ := axisSquarePolygon_local_sector hs hw_mem hw_bd
    rw [← hθ_eq] at hray
    refine ⟨hθ_bounds.left, by dsimp [rightA]; linarith, by dsimp [rightA]; linarith, ?_⟩
    rw [ConvexPolyhedralSphere.hasConeSectorAngles_iff]
    obtain ⟨φ, hφ, hφv, hφr, hpreL, hpreR⟩ :=
      hasConeSectorAngles_of_flatRayPred hr hca hψ hψ0 hψ_rng
        (hhull_quarter hw_hull) hw_hull hw_fr.right rfl hθ_bounds.left hθ_bounds.right hR0
        (hRs.trans (by dsimp [s]; linarith)) fun t ρ ht hρ hρR ↦ by
          rw [hmem_hull_iff, hmem_int_iff]
          exact hray t ρ ht hρ hρR
    refine ⟨hθ_bounds.left, by dsimp [rightA]; linarith, by dsimp [rightA]; linarith,
      R, hR0, φ, u₀, hφ, hφv, hφr, hpreL, ?_⟩
    simpa [rightReg, rightA, hca] using hpreR
  let C : PolyhedralJordanCurve P :=
    { numSides := 4
      polygon := polyP
      isJordan := hJordan
      leftRegion := leftReg
      rightRegion := rightReg
      isClosed_leftRegion := hClosedL
      isClosed_rightRegion := hClosedR
      union_eq_univ := hUnion
      inter_eq_trace := hInter
      leftAngle := leftA
      rightAngle := rightA
      leftAngle_pos := fun q hq ↦ (hsector q hq).left
      rightAngle_pos := fun q hq ↦ (hsector q hq).right.left
      angle_sum := fun q hq ↦ (hsector q hq).right.right.left
      hasConeSectorAngles := fun q hq ↦ (hsector q hq).right.right.right }
  refine ⟨C, ⟨by norm_num [C], hcorner_inj,
      fun i ↦ dist_pos.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges i),
      fun i ↦ axisSquare_openEdge_disjoint_corners hψ hs hpoly_r hseg_apply i,
      fun i ↦ ⟨?_, axisSquare_corner_no_geodesic_arc hr hψ hψ0 hψ_rng hs hhull_quarter hpoly_r
        htrace_eq i⟩⟩,
    rfl,
    Set.disjoint_left.mpr fun v hvV ⟨w, _, hw⟩ ↦ Set.disjoint_left.mp hdisj hvV (hψ_rng ▸ ⟨w, hw⟩),
    by
      change ∑ i : Fin 4, (Real.pi - leftA (polyP.corner i)) = 2 * Real.pi
      simp only [leftA, Set.mem_range_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  change polyP.corner i ∈ polyP.trace
  rw [polyP.trace_def]
  exact Set.mem_iUnion.mpr ⟨i, 0, left_mem_Icc.mpr zero_le_one,
    (Metric.isLocalGeodesicArc_iff.mp (polyP.isLocalGeodesicArc i)).right.left⟩

-- Unconditional reduced polygonal Jordan curve witness under standard Lean axioms.
example :
    ∃ (P : ConvexPolyhedralSphere.{0}) (C : PolyhedralJordanCurve P),
      C.IsReduced ∧
      C.numSides = 4 ∧
      Disjoint (P.vertices : Set P) C.leftRegion ∧
      (∑ i : Fin C.numSides, (Real.pi - C.leftAngle (C.polygon.corner i))) = 2 * Real.pi := by
  obtain ⟨P⟩ := nonempty_convexPolyhedralSphere
  obtain ⟨C, hRed, hSides, hDisj, hSum⟩ := exists_reduced_polyhedralJordanCurve P
  exact ⟨P, C, hRed, hSides, hDisj, hSum⟩

end ReducedCurveWitness

end PaperLib.PolyhedralSurface
