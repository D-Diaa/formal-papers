module

public import PaperLib.Geometry.EuclideanConeSurface.DoubleSectorChart
public import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleCurvature
public import PaperLib.Geometry.EuclideanConeSurface.PlanarPolytopePolygon

/-!
# Convex Polyhedral Sphere Structure on the Metric Double of a Planar Convex Polytope

This module packages the metric double `PolyhedralSurface.PlanarBodyDouble K₂` of a full-dimensional
planar convex polytope `K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))` as an intrinsic convex
polyhedral sphere (`PolyhedralSurface.ConvexPolyhedralSphere`), under standard Lean axioms:

1. **Intrinsic convex polyhedral sphere (`toConvexPolyhedralSphere`)**:
   - Given a strictly positively convex polygon `poly` with `poly.hull ℝ = K₂`, equips
     `PlanarBodyDouble K₂` with `ConvexPolyhedralSphere.{0}` using the metric, compactness,
     geodesic, `CBB(0)`, and spherical-topology theorems from `PlanarDoubleCurvature`, local
     interior/boundary cone charts from `DoubleSectorChart` and `PlanarPolytopePolygon`, and the
     double-angle Gauss--Bonnet identity `∑ i, (2π - 2θᵢ) = 4π`.
2. **Cone-angle transport (`toConvexPolyhedralSphere_carrier`, `coneAngle_of_isometryEquiv_vertex`,
   `coneAngle_of_isometryEquiv_nonvertex`)**:
   - Evaluates the intrinsic cone angle at vertices (`2θᵢ`) and non-vertices (`2π`) across any
     global isometry `f : PlanarBodyDouble K₂ ≃ᵢ P`.
3. **Existence for planar convex polytopes (`exists_convexPolyhedralSphere`)**:
   - Every planar convex polytope with nonempty interior admits an intrinsic convex polyhedral
     sphere isometric to `PlanarBodyDouble K₂` whose vertices correspond bijectively to the extreme
     points of `K₂`.

## Main declarations

- `PolyhedralSurface.PlanarBodyDouble.toConvexPolyhedralSphere`
- `PolyhedralSurface.PlanarBodyDouble.toConvexPolyhedralSphere_carrier`
- `PolyhedralSurface.PlanarBodyDouble.coneAngle_of_isometryEquiv_vertex`
- `PolyhedralSurface.PlanarBodyDouble.coneAngle_of_isometryEquiv_nonvertex`
- `PolyhedralSurface.PlanarBodyDouble.hasConeSectorAngles_map_isometryEquiv`
- `PolyhedralSurface.PlanarBodyDouble.exists_convexPolyhedralSphere`
-/

public section

universe u

open Set Metric Topology
open scoped EuclideanGeometry

namespace PolyhedralSurface.PlanarBodyDouble

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Seam Identification, Vertices, and Cone-Angle Helpers -/

private lemma inl_eq_inr_of_mem_frontier (K₂ : ConvexBody E2) {x : (K₂ : Set E2)}
    (hx : x.1 ∈ frontier (K₂ : Set E2)) :
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x =
      PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x := by
  let a : frontier (K₂ : Set E2) := ⟨x.1, hx⟩
  have ha : frontierToBody K₂ a = x := Subtype.ext (coe_frontierToBody K₂ a)
  rw [← ha]
  exact PaperLib.Metric.MetricGlue.inl_map_eq_inr_map
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) a

private noncomputable def vertexPt (K₂ : ConvexBody E2)
    {m : ℕ} {poly : Polygon E2 m}
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (i : Fin m) : PlanarBodyDouble K₂ :=
  PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
    ⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩

private lemma vertexPt_injective (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2)) :
    Function.Injective (vertexPt K₂ hhull) := by
  intro i j hij
  have hsub := (PaperLib.Metric.MetricGlue.isometry_inl
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)).injective hij
  exact hconv.injective (congrArg Subtype.val hsub)

private lemma openSegment_ne_vertex {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {i : Fin m} {p : E2} (hp : p ∈ openSegment ℝ (poly i) (poly (finRotate m i))) (j : Fin m) :
    p ≠ poly j := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  have hne : poly i ≠ poly (finRotate m i) := hconv.isWeaklyPosConvex.hasNondegenerateEdges i
  by_cases hji : j = i
  · subst hji
    intro heq
    have h1 : b • (poly (finRotate m j) - poly j) = 0 := by
      have ha1 : a = 1 - b := by linarith
      have h0 : (a • poly j + b • poly (finRotate m j)) - poly j = 0 := sub_eq_zero.mpr heq
      rw [ha1, sub_smul, one_smul] at h0
      rw [smul_sub]
      convert h0 using 1
      abel
    rcases smul_eq_zero.mp h1 with hb0 | hsub0
    · linarith
    · exact hne (sub_eq_zero.mp hsub0).symm
  · by_cases hjr : j = finRotate m i
    · subst hjr
      intro heq
      have h1 : a • (poly i - poly (finRotate m i)) = 0 := by
        have hb1 : b = 1 - a := by linarith
        have h0 : (a • poly i + b • poly (finRotate m i)) - poly (finRotate m i) = 0 :=
          sub_eq_zero.mpr heq
        rw [hb1, sub_smul, one_smul] at h0
        rw [smul_sub]
        convert h0 using 1
        abel
      rcases smul_eq_zero.mp h1 with ha0 | hsub0
      · linarith
      · exact hne (sub_eq_zero.mp hsub0)
    · intro heq
      have hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec i)
          (poly j -ᵥ poly i) := by
        have h := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 i j hji hjr
        rwa [Polygon.mem_openEdgeHalfPlane_iff] at h
      have hsub : a • poly i + b • poly (finRotate m i) -ᵥ poly i = b • poly.edgeVec i := by
        rw [Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
        have ha1 : a = 1 - b := by linarith
        rw [ha1, sub_smul, one_smul, smul_sub]
        abel
      rw [← heq, hsub, map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self,
        smul_zero] at hpos
      exact lt_irrefl 0 hpos

private lemma interior_inl_ne_vertexPt (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2))
    {x : (K₂ : Set E2)} (hx : x.1 ∈ interior (K₂ : Set E2)) (i : Fin m) :
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x ≠
      vertexPt K₂ hhull i := by
  intro heq
  have hval : x.1 = poly i := congrArg Subtype.val
    ((PaperLib.Metric.MetricGlue.isometry_inl
      (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)).injective heq)
  have hfr : poly i ∈ frontier (K₂ : Set E2) := by
    rw [← hhull]
    exact hconv.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inl ⟨i, rfl⟩)
  exact hfr.2 (hval ▸ hx)

private lemma interior_inr_ne_vertexPt (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hhull : poly.hull ℝ = (K₂ : Set E2))
    {x : (K₂ : Set E2)} (hx : x.1 ∈ interior (K₂ : Set E2)) (i : Fin m) :
    PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x ≠
      vertexPt K₂ hhull i := by
  have : CompleteSpace (frontier (K₂ : Set E2)) := isClosed_frontier.completeSpace_coe
  intro heq
  obtain ⟨a, _, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) _ x).mp heq.symm
  have hval : x.1 = a.1 := by
    have h := congrArg Subtype.val ha2
    simpa [coe_frontierToBody] using h.symm
  exact a.2.2 (hval ▸ hx)

private lemma openEdge_inl_ne_vertexPt (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2))
    {x : (K₂ : Set E2)} {i : Fin m}
    (hx : x.1 ∈ openSegment ℝ (poly i) (poly (finRotate m i))) (j : Fin m) :
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x ≠
      vertexPt K₂ hhull j := by
  intro heq
  have hval : x.1 = poly j := congrArg Subtype.val
    ((PaperLib.Metric.MetricGlue.isometry_inl
      (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)).injective heq)
  exact openSegment_ne_vertex hconv hx j hval

private noncomputable def polyConeAngle (K₂ : ConvexBody E2)
    {m : ℕ} {poly : Polygon E2 m}
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (z : PlanarBodyDouble K₂) : ℝ := by
  classical
  exact if h : ∃ i : Fin m, z = vertexPt K₂ hhull i then
    2 * (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle h.choose
  else
    2 * Real.pi

private lemma polyConeAngle_vertexPt (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (i : Fin m) :
    polyConeAngle K₂ hhull (vertexPt K₂ hhull i) =
      2 * (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i := by
  have hex : ∃ j : Fin m, vertexPt K₂ hhull i = vertexPt K₂ hhull j := ⟨i, rfl⟩
  unfold polyConeAngle
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hij : hex.choose = i := (vertexPt_injective K₂ hconv hhull hex.choose_spec).symm
  rw [hij]

private lemma polyConeAngle_of_not_vertex (K₂ : ConvexBody E2)
    {m : ℕ} {poly : Polygon E2 m}
    (hhull : poly.hull ℝ = (K₂ : Set E2)) {z : PlanarBodyDouble K₂}
    (hz : ∀ i : Fin m, z ≠ vertexPt K₂ hhull i) :
    polyConeAngle K₂ hhull z = 2 * Real.pi := by
  have hnot : ¬ ∃ i : Fin m, z = vertexPt K₂ hhull i := by
    rintro ⟨i, hi⟩
    exact hz i hi
  unfold polyConeAngle
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

private lemma polyConeAngle_pos (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (z : PlanarBodyDouble K₂) :
    0 < polyConeAngle K₂ hhull z := by
  classical
  by_cases h : ∃ i : Fin m, z = vertexPt K₂ hhull i
  · rcases h with ⟨i, rfl⟩
    rw [polyConeAngle_vertexPt K₂ hconv hhull i]
    linarith [(hconv.interiorAngle_mem_Ioo_pi i).1]
  · push Not at h
    rw [polyConeAngle_of_not_vertex K₂ hhull h]
    positivity

private lemma polyConeAngle_le_two_pi (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (z : PlanarBodyDouble K₂) :
    polyConeAngle K₂ hhull z ≤ 2 * Real.pi := by
  classical
  by_cases h : ∃ i : Fin m, z = vertexPt K₂ hhull i
  · rcases h with ⟨i, rfl⟩
    rw [polyConeAngle_vertexPt K₂ hconv hhull i]
    linarith [(hconv.interiorAngle_mem_Ioo_pi i).2]
  · push Not at h
    rw [polyConeAngle_of_not_vertex K₂ hhull h]

private lemma hasConeNeighborhood_transport {X : Type*} [MetricSpace X] {p : X} {θ₁ θ₂ : ℝ}
    (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (heq : θ₁ = θ₂)
    (h : have : Fact (0 < θ₂) := ⟨h₂⟩
      ∃ (r : ℝ) (hr : 0 < r)
        (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₂)) r → X),
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = p ∧
        Set.range φ = Metric.closedBall p r) :
    have : Fact (0 < θ₁) := ⟨h₁⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₁)) r → X),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = p ∧
      Set.range φ = Metric.closedBall p r := by
  subst heq
  exact h

private lemma hasConeNeighborhood_inl (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {m : ℕ} {poly : Polygon E2 m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set E2)) (x : (K₂ : Set E2)) :
    let p := PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x
    have : Fact (0 < polyConeAngle K₂ hhull p) := ⟨polyConeAngle_pos K₂ hconv hhull p⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (polyConeAngle K₂ hhull p))) r →
          PlanarBodyDouble K₂),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = p ∧
      Set.range φ = Metric.closedBall p r := by
  intro p
  by_cases hx_int : x.1 ∈ interior (K₂ : Set E2)
  · have hθ : polyConeAngle K₂ hhull p = 2 * Real.pi :=
      polyConeAngle_of_not_vertex K₂ hhull (interior_inl_ne_vertexPt K₂ hconv hhull hx_int)
    refine hasConeNeighborhood_transport (polyConeAngle_pos K₂ hconv hhull p) (by positivity) hθ ?_
    obtain ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng, _⟩ := exists_interior_coneChart_left K₂ x hx_int
    exact ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng⟩
  · have hx_fr : x.1 ∈ frontier (K₂ : Set E2) := ⟨subset_closure x.2, hx_int⟩
    have hx_fr_hull : x.1 ∈ frontier (poly.hull ℝ) := hhull.symm ▸ hx_fr
    rcases hconv.mem_frontier_hull_iff_vertex_or_openEdge.mp hx_fr_hull with
      ⟨i, hxi⟩ | ⟨i, hx_edge⟩
    · have hx_eq : x = ⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩ := Subtype.ext hxi
      have hp_eq : p = vertexPt K₂ hhull i := by
        dsimp [p, vertexPt]
        rw [hx_eq]
      set θ : ℝ := (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i
      have hθ_Ioo : 0 < θ ∧ θ < Real.pi := hconv.interiorAngle_mem_Ioo_pi i
      have hθ : polyConeAngle K₂ hhull p = 2 * θ := by
        rw [hp_eq]
        exact polyConeAngle_vertexPt K₂ hconv hhull i
      refine hasConeNeighborhood_transport (polyConeAngle_pos K₂ hconv hhull p)
        (by linarith [hθ_Ioo.1]) hθ ?_
      obtain ⟨R, hR, hW⟩ := hconv.exists_vertex_local_wedge i
      have hW' : (K₂ : Set E2) ∩ Metric.closedBall x.1 R =
          {y ∈ Metric.closedBall x.1 R |
            y = x.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧
              y = x.1 + ρ • WithLp.toLp 2
                ![Real.cos ((EuclideanGeometry.planeToComplexL2
                    (poly (finRotate m i) - poly i)).arg + φ),
                  Real.sin ((EuclideanGeometry.planeToComplexL2
                    (poly (finRotate m i) - poly i)).arg + φ)]} := by
        simpa [hhull, hxi] using hW
      obtain ⟨r, hr, φ, _, hφ_iso, hφ_vert, hφ_rng, _, _⟩ :=
        exists_boundary_wedge_coneChart K₂ x hx_fr hθ_Ioo.1 hθ_Ioo.2.le hR hW'
      exact ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng⟩
    · have hθ : polyConeAngle K₂ hhull p = 2 * Real.pi :=
        polyConeAngle_of_not_vertex K₂ hhull (openEdge_inl_ne_vertexPt K₂ hconv hhull hx_edge)
      refine hasConeNeighborhood_transport (polyConeAngle_pos K₂ hconv hhull p) (by positivity)
        hθ ?_
      obtain ⟨R, hR, hW⟩ := hconv.exists_openEdge_local_halfDisk i hx_edge
      have hW' : (K₂ : Set E2) ∩ Metric.closedBall x.1 R =
          {y ∈ Metric.closedBall x.1 R |
            y = x.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 Real.pi ∧
              y = x.1 + ρ • WithLp.toLp 2
                ![Real.cos ((EuclideanGeometry.planeToComplexL2
                    (poly (finRotate m i) - poly i)).arg + φ),
                  Real.sin ((EuclideanGeometry.planeToComplexL2
                    (poly (finRotate m i) - poly i)).arg + φ)]} := by
        simpa [hhull] using hW
      obtain ⟨r, hr, φ, _, hφ_iso, hφ_vert, hφ_rng, _, _⟩ :=
        exists_boundary_wedge_coneChart K₂ x hx_fr Real.pi_pos le_rfl hR hW'
      exact ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng⟩

/-! ### 2. Intrinsic Convex Polyhedral Sphere Construction -/

/-- Equip the metric double `PlanarBodyDouble K₂` of a planar convex polygon `K₂ = poly.hull ℝ`
(where `poly` is strictly positively convex) with the canonical intrinsic
`ConvexPolyhedralSphere.{0}` structure. -/
noncomputable def toConvexPolyhedralSphere
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {m : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    ConvexPolyhedralSphere.{0} where
  Carrier := PlanarBodyDouble K₂
  metricSpace := instMetricSpace K₂
  measurableSpace := borel (PlanarBodyDouble K₂)
  borelSpace := @BorelSpace.mk (PlanarBodyDouble K₂) _ (borel _) rfl
  compactSpace := compactSpace K₂
  isGeodesicSpace := isGeodesicSpace K₂
  isAlexandrovZero := isAlexandrovZero K₂
  isTopologicalSphere := homeomorphSphere K₂ ⟨_, hhull ▸ hconv.centroid_mem_interior_hull⟩
  coneAngle := polyConeAngle K₂ hhull
  coneAngle_pos := polyConeAngle_pos K₂ hconv hhull
  coneAngle_le_two_pi := polyConeAngle_le_two_pi K₂ hconv hhull
  hasConeNeighborhood z := by
    induction z using PaperLib.Metric.MetricGlue.ind with
    | hl x => exact hasConeNeighborhood_inl K₂ hconv hhull x
    | hr x =>
      by_cases hx_int : x.1 ∈ interior (K₂ : Set E2)
      · have hθ : polyConeAngle K₂ hhull
            (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) x) = 2 * Real.pi :=
          polyConeAngle_of_not_vertex K₂ hhull (interior_inr_ne_vertexPt K₂ hhull hx_int)
        refine hasConeNeighborhood_transport (polyConeAngle_pos K₂ hconv hhull _)
          (by positivity) hθ ?_
        obtain ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng, _⟩ :=
          exists_interior_coneChart_right K₂ x hx_int
        exact ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng⟩
      · have hx_fr : x.1 ∈ frontier (K₂ : Set E2) := ⟨subset_closure x.2, hx_int⟩
        rw [← inl_eq_inr_of_mem_frontier K₂ hx_fr]
        exact hasConeNeighborhood_inl K₂ hconv hhull x
  vertices := Finset.univ.map ⟨vertexPt K₂ hhull, vertexPt_injective K₂ hconv hhull⟩
  mem_vertices_iff z := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rw [polyConeAngle_vertexPt K₂ hconv hhull i]
      linarith [(hconv.interiorAngle_mem_Ioo_pi i).2]
    · intro hlt
      by_contra hnot
      have hne : ∀ i : Fin m, z ≠ vertexPt K₂ hhull i := fun i hi ↦ hnot ⟨i, hi.symm⟩
      rw [polyConeAngle_of_not_vertex K₂ hhull hne] at hlt
      exact lt_irrefl _ hlt
  gauss_bonnet := by
    rw [Finset.sum_map]
    simp_rw [Function.Embedding.coeFn_mk, polyConeAngle_vertexPt K₂ hconv hhull]
    exact hconv.sum_double_curvature_eq_four_pi

/-! ### 3. Accessor and Cone-Angle Transport Theorems -/

/-- The underlying carrier of `toConvexPolyhedralSphere K₂ hconv hhull` is `PlanarBodyDouble K₂`. -/
@[simp]
theorem toConvexPolyhedralSphere_carrier
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {m : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    (toConvexPolyhedralSphere K₂ hconv hhull).Carrier = PlanarBodyDouble K₂ := by
  rfl

/-- Under any global isometry `f : PlanarBodyDouble K₂ ≃ᵢ P` to a convex polyhedral sphere `P`,
the cone angle at the image of each polygon vertex `poly i` equals twice its interior angle. -/
theorem coneAngle_of_isometryEquiv_vertex
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {m : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P) (i : Fin m) :
    P.coneAngle (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) ⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩)) =
      2 * (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle i := by
  let Q : ConvexPolyhedralSphere.{0} := toConvexPolyhedralSphere K₂ hconv hhull
  have h1 := ConvexPolyhedralSphere.isometryEquiv_coneAngle_eq (P₁ := Q) (P₂ := P) f
    (vertexPt K₂ hhull i)
  exact h1.trans (polyConeAngle_vertexPt K₂ hconv hhull i)

/-- Under any global isometry `f : PlanarBodyDouble K₂ ≃ᵢ P` to a convex polyhedral sphere `P`,
the cone angle at the image of any point `z : PlanarBodyDouble K₂` distinct from all polygon
vertices equals `2π`. -/
theorem coneAngle_of_isometryEquiv_nonvertex
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {m : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hhull : poly.hull ℝ = (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P)
    (z : PlanarBodyDouble K₂)
    (hz : ∀ i : Fin m, z ≠ PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) ⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩) :
    P.coneAngle (f z) = 2 * Real.pi := by
  let Q : ConvexPolyhedralSphere.{0} := toConvexPolyhedralSphere K₂ hconv hhull
  have h1 := ConvexPolyhedralSphere.isometryEquiv_coneAngle_eq (P₁ := Q) (P₂ := P) f z
  exact h1.trans (polyConeAngle_of_not_vertex K₂ hhull hz)

/-- Transport of local cone-sector angles along any global isometry `f : PlanarBodyDouble K₂ ≃ᵢ P`
from an apex-fixing isometric cone chart `φ` on `PlanarBodyDouble K₂`. -/
theorem hasConeSectorAngles_map_isometryEquiv
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P)
    {Mpos Mneg : Set (PlanarBodyDouble K₂)} {z : PlanarBodyDouble K₂}
    {θ α β r u₀ : ℝ} (hθ : θ = P.coneAngle (f z))
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = θ) (hr : 0 < r)
    (hchart :
      have : Fact (0 < θ) := ⟨hθ ▸ P.coneAngle_pos (f z)⟩
      ∃ φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → PlanarBodyDouble K₂,
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = z ∧
        Set.range φ = Metric.closedBall z r ∧
        φ ⁻¹' Mpos = {x | x.1 ∈ coneSector θ u₀ (u₀ + α)} ∧
        φ ⁻¹' Mneg = {x | x.1 ∈ coneSector θ (u₀ + α) (u₀ + θ)}) :
    P.HasConeSectorAngles (f '' Mpos) (f '' Mneg) (f z) α β := by
  subst hθ
  rw [ConvexPolyhedralSphere.hasConeSectorAngles_iff]
  have : Fact (0 < P.coneAngle (f z)) := ⟨P.coneAngle_pos (f z)⟩
  rcases hchart with ⟨φ, hφ_iso, hφ_v, hφ_rng, hpre_pos, hpre_neg⟩
  refine ⟨hα, hβ, hsum, r, hr, f ∘ φ, u₀, f.isometry.comp hφ_iso, by simp [hφ_v], ?_, ?_, ?_⟩
  · rw [Set.range_comp, hφ_rng]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall] at hw ⊢
      rwa [f.isometry.dist_eq]
    · intro hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      rw [Metric.mem_closedBall] at hy ⊢
      have h1 : dist (f (f.symm y)) (f z) ≤ r := by rwa [f.apply_symm_apply]
      rwa [f.isometry.dist_eq] at h1
  · rw [Set.preimage_comp, Set.preimage_image_eq _ f.injective, hpre_pos]
  · rw [Set.preimage_comp, Set.preimage_image_eq _ f.injective, hpre_neg]

/-! ### 4. Existence of a Convex Polyhedral Sphere for Planar Convex Polytopes -/

/-- Every full-dimensional planar convex polytope `K₂` with nonempty interior admits an intrinsic
convex polyhedral sphere `P` isometric to `PlanarBodyDouble K₂` whose vertex set corresponds
bijectively to the extreme points of `K₂`. -/
theorem exists_convexPolyhedralSphere
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hpoly : Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ (P : ConvexPolyhedralSphere.{0}) (f : PlanarBodyDouble K₂ ≃ᵢ P),
      (P.vertices : Set P) =
        {z : P | ∃ x : (K₂ : Set (EuclideanSpace ℝ (Fin 2))),
          x.1 ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
          f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) x) = z} ∧
      P.vertices.card = Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) := by
  obtain ⟨m, poly, hconv, hhull, hrange, hm_card⟩ :=
    K₂.exists_strictlyPosConvex_polygon_of_isPolytope hpoly hint
  refine ⟨toConvexPolyhedralSphere K₂ hconv hhull, IsometryEquiv.refl (PlanarBodyDouble K₂),
    ?_, ?_⟩
  · change (Finset.univ.map ⟨vertexPt K₂ hhull, vertexPt_injective K₂ hconv hhull⟩ :
        Set (PlanarBodyDouble K₂)) =
      {z : PlanarBodyDouble K₂ | ∃ x : (K₂ : Set (EuclideanSpace ℝ (Fin 2))),
        x.1 ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
        PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x =
          z}
    ext z
    simp only [Finset.coe_map, Finset.coe_univ, Function.Embedding.coeFn_mk, Set.image_univ,
      Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨poly i, hhull ▸ Polygon.apply_mem_hull ℝ poly i⟩, ?_, rfl⟩
      rw [← hrange]
      exact ⟨i, rfl⟩
    · rintro ⟨x, hx_ext, rfl⟩
      rw [← hrange] at hx_ext
      rcases hx_ext with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      dsimp [vertexPt]
      congr 1
      exact Subtype.ext hi
  · change (Finset.univ.map ⟨vertexPt K₂ hhull, vertexPt_injective K₂ hconv hhull⟩).card =
      Set.ncard ((K₂ : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ)
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hm_card]

end PolyhedralSurface.PlanarBodyDouble
