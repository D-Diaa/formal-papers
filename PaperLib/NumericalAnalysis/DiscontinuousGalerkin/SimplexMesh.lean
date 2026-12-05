module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Simplicial Discontinuous Galerkin Mesh Geometry, Outward Normals, and Interface Scales

Reusable mathematical infrastructure on `Vec2 = EuclideanSpace ℝ (Fin 2)` for planar
simplicial discontinuous Galerkin (DG) discretizations over `Affine.Triangle ℝ Vec2`, built
directly on `FiniteElement.simplexFace`, `FiniteElement.simplexOutwardNormal`,
`FiniteElement.simplexInradius`, `FiniteElement.IsShapeRegularSimplex`,
`FiniteElement.IsConformingMesh`, and `FiniteElement.thinTriangle2D`:

1. **Planar triangle geometry & bridges**: `triArea2D`, closed edges `triangleEdge K i :=
   FiniteElement.simplexFace K i` (`triangleEdge_eq_segment`), edge lengths, perimeter, and
   inscribed-circle diameter `inscribedDiam2D K := 2 * FiniteElement.simplexInradius K` (`= 4 *
   triArea2D K / triPerimeter2D K`).
2. **Outward normals & boundary decomposition**: `outwardNormal2D K i :=
   FiniteElement.simplexOutwardNormal K i`, shared-edge normal reversal via
   `FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq`, and 1D Euclidean Hausdorff
   (`μHE[1]`) boundary and segment integration.
3. **Mesh partitions, `edgeScale`, & orientation**: `IsTriangularPartition2D` (bridged from
   `FiniteElement.IsConformingMesh`), `IsShapeRegularMesh2D` (bridged to
   `FiniteElement.IsShapeRegularSimplex K (2 * σ_reg)`), `edgeScale`, and conforming orientation.
4. **Concrete witnesses**: `uniformTriMesh N hN` realizations via `isConformingMesh_uniformTriMesh`,
   and skinny-triangle shape-regularity counterexamples via `FiniteElement.thinTriangle2D`.

## Main declarations

* Triangle geometry & bridges: `triArea2D`, `triArea2D_def`, `triArea2D_pos`,
  `isCompact_closedInterior`, `isClosed_closedInterior`, `measurableSet_closedInterior`,
  `interior_closedInterior_nonempty`, `volume_closedInterior_ne_top`,
  `volume_real_closedInterior_eq_triArea2D`, `volume_frontier_closedInterior_eq_zero`,
  `volume_interior_closedInterior_eq`, `triangleEdge`, `triangleEdge_eq_simplexFace`,
  `triangleEdge_eq_segment`, `triangleEdge_def`, `edgeLength2D`, `edgeLength2D_def`,
  `edgeLength2D_pos`, `edgeLength2D_le_diam_closedInterior`, `triPerimeter2D`, `triPerimeter2D_def`,
  `triPerimeter2D_pos`, `edgeLength2D_mul_simplexAltitude_eq_two_mul_triArea2D`,
  `inscribedDiam2D`, `inscribedDiam2D_eq_two_mul_simplexInradius`,
  `inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D`, `inscribedDiam2D_def`,
  `inscribedDiam2D_pos`, `inscribedDiam2D_le_edgeLength2D`,
  `inscribedDiam2D_le_diam_closedInterior`.
* Outward normals & boundary: `outwardNormal2D`, `outwardNormal2D_eq_simplexOutwardNormal`,
  `outwardNormal2D_def`, `norm_outwardNormal2D`, `inner_outwardNormal2D_pos`,
  `inner_outwardNormal2D_edge_sub`, `inner_outwardNormal2D_le_zero_of_mem_closedInterior`,
  `inner_outwardNormal2D_lt_zero_of_mem_interior_closedInterior`,
  `frontier_closedInterior_eq_iUnion_triangleEdge`, `triangleEdge_inter_eq_singleton`,
  `subsingleton_triangleEdge_inter`, `triangleEdge_injective`, `triangleEdge_eq_iff`,
  `outwardNormal2D_eq_neg_of_shared_edge`.
* 1D Hausdorff (`μHE[1]`) integrals: `measure_segment_euclideanHausdorff1_ne_top`,
  `measureReal_segment_euclideanHausdorff1`, `setIntegral_segment_euclideanHausdorff1`,
  `integrableOn_segment_euclideanHausdorff1_of_continuousOn`,
  `setIntegral_frontier_closedInterior_eq_sum_triangleEdge`.
* Mesh partitions, `edgeScale`, & orientation: `IsTriangularPartition2D`,
  `isTriangularPartition2D_def`, `isTriangularPartition2D_iff`,
  `isTriangularPartition2D_of_isConformingMesh`,
  `volume_closure_diff_eq_zero_of_isTriangularPartition2D`,
  `volume_ne_top_of_isTriangularPartition2D`, `volume_pos_of_isTriangularPartition2D`,
  `integrableOn_iff_forall_closedInterior_of_isTriangularPartition2D`,
  `setIntegral_eq_sum_closedInterior_of_isTriangularPartition2D`, `IsShapeRegularMesh2D`,
  `isShapeRegularMesh2D_iff_isShapeRegularSimplex`, `isShapeRegularMesh2D_def`,
  `isShapeRegularMesh2D_iff`, `isShapeRegularMesh2D_of_isConformingMesh`,
  `one_le_of_isShapeRegularMesh2D`, `meshEdges`, `mem_meshEdges_iff`,
  `triangleEdge_mem_meshEdges`, `incidentTriangles`, `mem_incidentTriangles_iff`,
  `incidentTriangles_subset`, `incidentTriangles_nonempty_of_mem_meshEdges`,
  `card_incidentTriangles_eq_one_or_two`, `edgeScale`, `edgeScale_def`, `edgeScale_pos`,
  `edgeScale_eq_of_card_one`, `edgeScale_eq_of_card_two`, `edgeScale_eq_of_const_inscribedDiam2D`,
  `inscribedDiam2D_div_two_le_edgeScale`, `edgeScale_le_of_isShapeRegularMesh2D`, `edgeMinusTri`,
  `edgeMinusTri_mem`, `edgeMinusIdx`, `triangleEdge_edgeMinusTri_edgeMinusIdx`,
  `edgeMinusIdx_eq_iff`, `edgeNormal`, `edgeNormal_def`, `norm_edgeNormal`, `edgePlusTri?`,
  `edgeOrientation_of_isConformingTriangulation2D`.
* Concrete witnesses: `isTriangularPartition2D_uniformTriMesh`, `triArea2D_lowerTri`,
  `triArea2D_upperTri`, `triPerimeter2D_lowerTri`, `triPerimeter2D_upperTri`,
  `inscribedDiam2D_lowerTri`, `inscribedDiam2D_upperTri`, `inscribedDiam2D_of_mem_uniformTriMesh`,
  `edgeScale_uniformTriMesh`, `isShapeRegularMesh2D_uniformTriMesh`,
  `not_isShapeRegularMesh2D_thinTriangle2D`, `exists_thinTriangle2D_not_isShapeRegularMesh2D`.
-/

@[expose] public section

namespace NumericalAnalysis.DiscontinuousGalerkin

open FiniteElement.TaylorHood MeasureTheory
open PaperLib.FiniteElement.TaylorHood
open scoped InnerProductSpace EuclideanGeometry

/-! ### 1. Planar Affine Triangle Area, Edges, Altitudes, and Inscribed Bounds -/

section TriangleGeometry

/-- Unsigned Euclidean area `|triSignedArea2D K|` of a planar affine triangle `K`. -/
noncomputable def triArea2D (K : Affine.Triangle ℝ Vec2) : ℝ := |triSignedArea2D K|

theorem triArea2D_def (K : Affine.Triangle ℝ Vec2) : triArea2D K = |triSignedArea2D K| := rfl

private lemma triSignedArea2D_ne_zero (K : Affine.Triangle ℝ Vec2) : triSignedArea2D K ≠ 0 := by
  intro hzero
  have hli : LinearIndependent ℝ ![K.points 1 - K.points 0, K.points 2 - K.points 0] := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ K.points (0 : Fin 3)).mp
      K.independent
    rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at h
    convert h using 1; ext k; fin_cases k <;> rfl
  have hdet : (K.points 1 0 - K.points 0 0) * (K.points 2 1 - K.points 0 1) -
      (K.points 2 0 - K.points 0 0) * (K.points 1 1 - K.points 0 1) = 0 := by
    rw [triSignedArea2D_def] at hzero; linarith
  have hrel1 : ∑ k : Fin 2, (![K.points 2 1 - K.points 0 1, -(K.points 1 1 - K.points 0 1)] k) •
      (![K.points 1 - K.points 0, K.points 2 - K.points 0] k) = 0 := by
    rw [Fin.sum_univ_two]; ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] <;> linarith
  have hu1 : K.points 1 1 - K.points 0 1 = 0 := by
    have h := Fintype.linearIndependent_iff.mp hli _ hrel1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h; linarith
  have hrel0 : ∑ k : Fin 2, (![-(K.points 2 0 - K.points 0 0), K.points 1 0 - K.points 0 0] k) •
      (![K.points 1 - K.points 0, K.points 2 - K.points 0] k) = 0 := by
    rw [Fin.sum_univ_two]; ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] <;> linarith
  have hu0 : K.points 1 0 - K.points 0 0 = 0 := by
    have h := Fintype.linearIndependent_iff.mp hli _ hrel0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h; linarith
  exact (by decide : (1 : Fin 3) ≠ 0) <| K.independent.injective <| by
    ext m; fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- Every planar affine triangle `K : Affine.Triangle ℝ Vec2` has strictly positive area. -/
theorem triArea2D_pos (K : Affine.Triangle ℝ Vec2) : 0 < triArea2D K :=
  abs_pos.mpr (triSignedArea2D_ne_zero K)

/-- The closed interior of a planar affine triangle is compact. -/
theorem isCompact_closedInterior (K : Affine.Triangle ℝ Vec2) : IsCompact K.closedInterior :=
  FiniteElement.isCompact_closedInterior K

/-- The closed interior of a planar affine triangle is closed. -/
theorem isClosed_closedInterior (K : Affine.Triangle ℝ Vec2) : IsClosed K.closedInterior :=
  FiniteElement.isClosed_closedInterior K

/-- The closed interior of a planar affine triangle is Borel measurable. -/
theorem measurableSet_closedInterior (K : Affine.Triangle ℝ Vec2) :
    MeasurableSet K.closedInterior := (isClosed_closedInterior K).measurableSet

/-- The topological interior of `K.closedInterior` is nonempty for every planar affine triangle. -/
theorem interior_closedInterior_nonempty (K : Affine.Triangle ℝ Vec2) :
    (interior K.closedInterior).Nonempty :=
  FiniteElement.nonempty_interior_closedInterior K

private lemma isCompact_segment2D (p q : Vec2) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

/-- Closed edge opposite vertex `i` of `K`, defined directly as `FiniteElement.simplexFace K i`
(the segment from `K.points (i + 1)` to `K.points (i + 2)`). -/
noncomputable def triangleEdge (K : Affine.Triangle ℝ Vec2) (i : Fin 3) : Set Vec2 :=
  FiniteElement.simplexFace K i

theorem triangleEdge_eq_simplexFace (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge K i = FiniteElement.simplexFace K i := rfl

private lemma affineCombination_fin3_eq_sum {K : Affine.Triangle ℝ Vec2} (x : Vec2) :
    FiniteElement.barycentricCoord K 0 x • K.points 0 +
      FiniteElement.barycentricCoord K 1 x • K.points 1 +
      FiniteElement.barycentricCoord K 2 x • K.points 2 = x := by
  have hc := (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    ((FiniteElement.simplexAffineBasis K).sum_coord_apply_eq_one x), Fin.sum_univ_three] at hc
  simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply] using hc

/-- Each simplicial face `triangleEdge K i = FiniteElement.simplexFace K i` equals the closed line
segment `segment ℝ (K.points (i + 1)) (K.points (i + 2))`. -/
theorem triangleEdge_eq_segment (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge K i = segment ℝ (K.points (i + 1)) (K.points (i + 2)) := by
  rw [triangleEdge_eq_simplexFace]
  ext x; rw [FiniteElement.mem_simplexFace_iff, segment_eq_image]
  constructor
  · rintro ⟨hx_cl, hbi⟩
    have hnn := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx_cl
    have hsum := FiniteElement.sum_barycentricCoord K x
    rw [Fin.sum_univ_three] at hsum
    have hcomb := affineCombination_fin3_eq_sum (K := K) x
    refine ⟨FiniteElement.barycentricCoord K (i + 2) x, ⟨hnn (i + 2), ?_⟩, ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
        Fin.isValue] at hbi ⊢ <;> linarith [hnn 0, hnn 1, hnn 2]
    · dsimp only; conv_rhs => rw [← hcomb]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
        Fin.isValue] at hbi ⊢
      · rw [show 1 - FiniteElement.barycentricCoord K 2 x =
          FiniteElement.barycentricCoord K 1 x by linarith, hbi, zero_smul, zero_add]
      · rw [show 1 - FiniteElement.barycentricCoord K 0 x =
          FiniteElement.barycentricCoord K 2 x by linarith, hbi, zero_smul]; abel
      · rw [show 1 - FiniteElement.barycentricCoord K 1 x =
          FiniteElement.barycentricCoord K 0 x by linarith, hbi, zero_smul, add_zero]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hconv : Convex ℝ K.closedInterior :=
      K.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (Set.range K.points)
    refine ⟨hconv (K.point_mem_closedInterior _) (K.point_mem_closedInterior _)
        (by linarith) ht0 (by ring), ?_⟩
    dsimp only
    rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
      FiniteElement.barycentricCoord_apply_vertex, FiniteElement.barycentricCoord_apply_vertex]
    fin_cases i <;> simp

theorem triangleEdge_def (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge K i = FiniteElement.simplexFace K i := rfl

private lemma triangleEdge_subset_closedInterior (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge K i ⊆ K.closedInterior := fun _ hx ↦ hx.1

/-- Euclidean length of the edge opposite vertex `i` of `K`. -/
noncomputable def edgeLength2D (K : Affine.Triangle ℝ Vec2) (i : Fin 3) : ℝ :=
  dist (K.points (i + 1)) (K.points (i + 2))

theorem edgeLength2D_def (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    edgeLength2D K i = dist (K.points (i + 1)) (K.points (i + 2)) := rfl

/-- Every edge of a planar affine triangle has strictly positive Euclidean length. -/
theorem edgeLength2D_pos (K : Affine.Triangle ℝ Vec2) (i : Fin 3) : 0 < edgeLength2D K i :=
  dist_pos.mpr (K.independent.injective.ne (by fin_cases i <;> decide))

/-- Every edge length of `K` is bounded above by `Metric.diam K.closedInterior`. -/
theorem edgeLength2D_le_diam_closedInterior (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    edgeLength2D K i ≤ Metric.diam K.closedInterior :=
  Metric.dist_le_diam_of_mem (FiniteElement.isBounded_closedInterior K)
    (K.point_mem_closedInterior (i + 1)) (K.point_mem_closedInterior (i + 2))

/-- Euclidean perimeter `∑ i : Fin 3, edgeLength2D K i` of a planar triangle `K`. -/
noncomputable def triPerimeter2D (K : Affine.Triangle ℝ Vec2) : ℝ := ∑ i : Fin 3, edgeLength2D K i

theorem triPerimeter2D_def (K : Affine.Triangle ℝ Vec2) :
    triPerimeter2D K = ∑ i : Fin 3, edgeLength2D K i := rfl

/-- The perimeter of a planar affine triangle is strictly positive. -/
theorem triPerimeter2D_pos (K : Affine.Triangle ℝ Vec2) : 0 < triPerimeter2D K := by
  rw [triPerimeter2D_def, Fin.sum_univ_three]
  linarith [edgeLength2D_pos K 0, edgeLength2D_pos K 1, edgeLength2D_pos K 2]

/-- Inscribed-circle diameter `2 * FiniteElement.simplexInradius K` (`= 4 * triArea2D K /
triPerimeter2D K`) of a planar triangle `K`. -/
noncomputable def inscribedDiam2D (K : Affine.Triangle ℝ Vec2) : ℝ :=
  2 * FiniteElement.simplexInradius K

theorem inscribedDiam2D_eq_two_mul_simplexInradius (K : Affine.Triangle ℝ Vec2) :
    inscribedDiam2D K = 2 * FiniteElement.simplexInradius K := rfl

theorem inscribedDiam2D_def (K : Affine.Triangle ℝ Vec2) :
    inscribedDiam2D K = 2 * FiniteElement.simplexInradius K := rfl

/-- The inscribed-circle diameter of a planar affine triangle is strictly positive. -/
theorem inscribedDiam2D_pos (K : Affine.Triangle ℝ Vec2) : 0 < inscribedDiam2D K :=
  mul_pos two_pos (FiniteElement.simplexInradius_pos K)

/-- The inscribed-circle diameter of `K` is bounded above by `Metric.diam K.closedInterior`. -/
theorem inscribedDiam2D_le_diam_closedInterior (K : Affine.Triangle ℝ Vec2) :
    inscribedDiam2D K ≤ Metric.diam K.closedInterior :=
  FiniteElement.two_mul_simplexInradius_le_diam K

/-! ### 2. Outward Unit Normals and Triangle Boundary Decomposition -/

/-- Outward unit normal vector on `triangleEdge K i`, defined directly as
`FiniteElement.simplexOutwardNormal K i`. -/
noncomputable def outwardNormal2D (K : Affine.Triangle ℝ Vec2) (i : Fin 3) : Vec2 :=
  FiniteElement.simplexOutwardNormal K i

theorem outwardNormal2D_eq_simplexOutwardNormal (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    outwardNormal2D K i = FiniteElement.simplexOutwardNormal K i := rfl

theorem outwardNormal2D_def (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    outwardNormal2D K i = FiniteElement.simplexOutwardNormal K i := rfl

@[simp] theorem norm_outwardNormal2D (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    ‖outwardNormal2D K i‖ = 1 :=
  FiniteElement.norm_simplexOutwardNormal K i

private lemma inner_outwardNormal2D_sub_point_eq (K : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (x : Vec2) : ⟪outwardNormal2D K i, x - K.points (i + 1)⟫_ℝ =
      -(FiniteElement.simplexAltitude K i) * FiniteElement.barycentricCoord K i x := by
  have hne : ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero K i)
  have hthr : ⟪K.points (i + 1), FiniteElement.simplexOutwardNormal K i⟫_ℝ =
      FiniteElement.simplexFacetThreshold K i :=
    FiniteElement.inner_vertex_simplexOutwardNormal_of_ne K (by fin_cases i <;> decide)
  have hb := FiniteElement.barycentricCoord_apply_eq_norm_mul_sub K i x
  rw [outwardNormal2D_eq_simplexOutwardNormal,
    real_inner_comm (x - K.points (i + 1)) (FiniteElement.simplexOutwardNormal K i),
    inner_sub_left, hthr]
  calc ⟪x, FiniteElement.simplexOutwardNormal K i⟫_ℝ - FiniteElement.simplexFacetThreshold K i
      = -(FiniteElement.simplexFacetThreshold K i -
          ⟪x, FiniteElement.simplexOutwardNormal K i⟫_ℝ) := by ring
    _ = -(FiniteElement.simplexAltitude K i *
          (‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ *
            (FiniteElement.simplexFacetThreshold K i -
              ⟪x, FiniteElement.simplexOutwardNormal K i⟫_ℝ))) := by
        rw [FiniteElement.simplexAltitude_def, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = -(FiniteElement.simplexAltitude K i) * FiniteElement.barycentricCoord K i x := by
        rw [← hb]; ring

/-- `outwardNormal2D K i` has strictly positive inner product with `K.points (i + 1) - K.points i`.
-/
theorem inner_outwardNormal2D_pos (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    0 < ⟪outwardNormal2D K i, K.points (i + 1) - K.points i⟫_ℝ := by
  rw [show K.points (i + 1) - K.points i = -(K.points i - K.points (i + 1)) by abel,
    inner_neg_right, inner_outwardNormal2D_sub_point_eq,
    FiniteElement.barycentricCoord_apply_vertex]
  simp only [↓reduceIte, mul_one, neg_neg]
  exact FiniteElement.simplexAltitude_pos K i

/-- `outwardNormal2D K i` is orthogonal to the difference of any two points on `triangleEdge K i`.
-/
theorem inner_outwardNormal2D_edge_sub {K : Affine.Triangle ℝ Vec2} {i : Fin 3} {x y : Vec2}
    (hx : x ∈ triangleEdge K i) (hy : y ∈ triangleEdge K i) :
    ⟪outwardNormal2D K i, x - y⟫_ℝ = 0 := by
  rw [show x - y = (x - K.points (i + 1)) - (y - K.points (i + 1)) by abel, inner_sub_right,
    inner_outwardNormal2D_sub_point_eq, inner_outwardNormal2D_sub_point_eq,
    (FiniteElement.mem_simplexFace_iff.mp hx).2,
    (FiniteElement.mem_simplexFace_iff.mp hy).2, mul_zero, sub_self]

/-- For `x ∈ K.closedInterior` and `y ∈ triangleEdge K i`, `⟪outwardNormal2D K i, x - y⟫_ℝ ≤ 0`. -/
theorem inner_outwardNormal2D_le_zero_of_mem_closedInterior {K : Affine.Triangle ℝ Vec2}
    {i : Fin 3} {x y : Vec2} (hx : x ∈ K.closedInterior) (hy : y ∈ triangleEdge K i) :
    ⟪outwardNormal2D K i, x - y⟫_ℝ ≤ 0 := by
  rw [show x - y = (x - K.points (i + 1)) - (y - K.points (i + 1)) by abel, inner_sub_right,
    inner_outwardNormal2D_sub_point_eq, inner_outwardNormal2D_sub_point_eq,
    (FiniteElement.mem_simplexFace_iff.mp hy).2, mul_zero, sub_zero]
  have hbx : 0 ≤ FiniteElement.barycentricCoord K i x :=
    (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx i
  have halt : 0 < FiniteElement.simplexAltitude K i := FiniteElement.simplexAltitude_pos K i
  nlinarith

/-- For `x ∈ interior K.closedInterior` and `y ∈ triangleEdge K i`,
`⟪outwardNormal2D K i, x - y⟫_ℝ < 0`. -/
theorem inner_outwardNormal2D_lt_zero_of_mem_interior_closedInterior {K : Affine.Triangle ℝ Vec2}
    {i : Fin 3} {x y : Vec2} (hx : x ∈ interior K.closedInterior) (hy : y ∈ triangleEdge K i) :
    ⟪outwardNormal2D K i, x - y⟫_ℝ < 0 := by
  have hx_poly : x ∈ TauCeti.openPolyhedron (FiniteElement.simplexOutwardNormal K)
      (FiniteElement.simplexFacetThreshold K) :=
    FiniteElement.interior_closedInterior_eq_openPolyhedron K ▸ hx
  have hlt : ⟪x, FiniteElement.simplexOutwardNormal K i⟫_ℝ <
      FiniteElement.simplexFacetThreshold K i :=
    (TauCeti.mem_openPolyhedron_iff.mp hx_poly) i
  have hbx : 0 < FiniteElement.barycentricCoord K i x := by
    rw [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub]
    exact mul_pos (norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero K i))
      (sub_pos.mpr hlt)
  rw [show x - y = (x - K.points (i + 1)) - (y - K.points (i + 1)) by abel, inner_sub_right,
    inner_outwardNormal2D_sub_point_eq, inner_outwardNormal2D_sub_point_eq,
    (FiniteElement.mem_simplexFace_iff.mp hy).2, mul_zero, sub_zero]
  have halt : 0 < FiniteElement.simplexAltitude K i := FiniteElement.simplexAltitude_pos K i
  nlinarith

/-- The topological boundary of `K.closedInterior` equals the union of its three closed edges. -/
theorem frontier_closedInterior_eq_iUnion_triangleEdge (K : Affine.Triangle ℝ Vec2) :
    frontier K.closedInterior = ⋃ i : Fin 3, triangleEdge K i :=
  FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace K

/-- Distinct edges `triangleEdge K i` and `triangleEdge K j` (`i ≠ j`) intersect in the shared
vertex `{K.points (-(i + j))}`. -/
theorem triangleEdge_inter_eq_singleton {K : Affine.Triangle ℝ Vec2} {i j : Fin 3} (hij : i ≠ j) :
    triangleEdge K i ∩ triangleEdge K j = {K.points (-(i + j))} := by
  ext x
  simp only [triangleEdge_eq_simplexFace, Set.mem_inter_iff, FiniteElement.mem_simplexFace_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hbi⟩, ⟨_, hbj⟩⟩
    have hsum := FiniteElement.sum_barycentricCoord K x
    rw [Fin.sum_univ_three] at hsum
    rw [← affineCombination_fin3_eq_sum (K := K) x]
    fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hbi hbj ⊢
    · rw [hbi, hbj, show FiniteElement.barycentricCoord K 2 x = 1 by linarith,
        show (-(0 + 1 : Fin 3)) = 2 by decide]; simp
    · rw [hbi, hbj, show FiniteElement.barycentricCoord K 1 x = 1 by linarith,
        show (-(0 + 2 : Fin 3)) = 1 by decide]; simp
    · rw [hbi, hbj, show FiniteElement.barycentricCoord K 2 x = 1 by linarith,
        show (-(1 + 0 : Fin 3)) = 2 by decide]; simp
    · rw [hbi, hbj, show FiniteElement.barycentricCoord K 0 x = 1 by linarith,
        show (-(1 + 2 : Fin 3)) = 0 by decide]; simp
    · rw [hbi, hbj, show FiniteElement.barycentricCoord K 1 x = 1 by linarith,
        show (-(2 + 0 : Fin 3)) = 1 by decide]; simp
    · rw [hbi, hbj, show FiniteElement.barycentricCoord K 0 x = 1 by linarith,
        show (-(2 + 1 : Fin 3)) = 0 by decide]; simp
  · rintro rfl
    refine ⟨⟨K.point_mem_closedInterior _, ?_⟩, ⟨K.point_mem_closedInterior _, ?_⟩⟩
    · rw [FiniteElement.barycentricCoord_apply_vertex]
      split_ifs with h1; · exact absurd h1 (by decide +revert)
      · rfl
    · rw [FiniteElement.barycentricCoord_apply_vertex]
      split_ifs with h2; · exact absurd h2 (by decide +revert)
      · rfl

/-- Two distinct edges of a planar affine triangle intersect in a subsingleton. -/
theorem subsingleton_triangleEdge_inter {K : Affine.Triangle ℝ Vec2} {i j : Fin 3} (hij : i ≠ j) :
    (triangleEdge K i ∩ triangleEdge K j).Subsingleton := by
  rw [triangleEdge_inter_eq_singleton hij]; exact Set.subsingleton_singleton

/-- The three edges of a planar affine triangle are pairwise distinct sets. -/
theorem triangleEdge_injective (K : Affine.Triangle ℝ Vec2) :
    Function.Injective (triangleEdge K) := by
  intro i j heq; by_contra hij
  let m : Vec2 := (1 - 1 / 2 : ℝ) • K.points (i + 1) + (1 / 2 : ℝ) • K.points (i + 2)
  have hm_i : m ∈ triangleEdge K i := by
    rw [triangleEdge_eq_segment, segment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbj := (FiniteElement.mem_simplexFace_iff.mp (heq ▸ hm_i)).2
  dsimp only [m] at hbj
  rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
    FiniteElement.barycentricCoord_apply_vertex, FiniteElement.barycentricCoord_apply_vertex] at hbj
  fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
    simp [AffineMap.lineMap_apply_module] at hbj <;> norm_num at hbj

@[simp, grind =] theorem triangleEdge_eq_iff {K : Affine.Triangle ℝ Vec2} {i j : Fin 3} :
    triangleEdge K i = triangleEdge K j ↔ i = j := (triangleEdge_injective K).eq_iff

/-- **Shared-edge outward normal reversal**: if two planar triangles `K₁` and `K₂` have disjoint
topological interiors and share `triangleEdge K₁ i₁ = triangleEdge K₂ i₂`, their outward unit
normals on that edge are negatives of one another. -/
theorem outwardNormal2D_eq_neg_of_shared_edge {K₁ K₂ : Affine.Triangle ℝ Vec2} {i₁ i₂ : Fin 3}
    (hdisj : Disjoint (interior K₁.closedInterior) (interior K₂.closedInterior))
    (hedge : triangleEdge K₁ i₁ = triangleEdge K₂ i₂) :
    outwardNormal2D K₂ i₂ = -outwardNormal2D K₁ i₁ :=
  FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq hdisj.symm hedge.symm

/-! #### Lebesgue measure of triangle boundaries, interiors, and inscribed-diameter identity -/

/-- The topological boundary `frontier K.closedInterior` has zero 2D Lebesgue measure. -/
theorem volume_frontier_closedInterior_eq_zero (K : Affine.Triangle ℝ Vec2) :
    (volume : Measure Vec2) (frontier K.closedInterior) = 0 :=
  FiniteElement.volume_frontier_closedInterior_eq_zero K

/-- `interior K.closedInterior` and `K.closedInterior` have equal 2D Lebesgue measure. -/
theorem volume_interior_closedInterior_eq (K : Affine.Triangle ℝ Vec2) :
    volume (interior K.closedInterior) = volume K.closedInterior :=
  measure_congr (FiniteElement.ae_eq_volume_interior_closedInterior K)

private lemma volume_inter_closedInterior_eq_zero {K₁ K₂ : Affine.Triangle ℝ Vec2}
    (hdisj : Disjoint (interior K₁.closedInterior) (interior K₂.closedInterior)) :
    volume (K₁.closedInterior ∩ K₂.closedInterior) = 0 := by
  refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_)
    (measure_union_null (volume_frontier_closedInterior_eq_zero K₁)
      (volume_frontier_closedInterior_eq_zero K₂))
  by_cases hxi1 : x ∈ interior K₁.closedInterior
  · right; rw [frontier, (isClosed_closedInterior K₂).closure_eq]
    exact ⟨hx2, Set.disjoint_left.mp hdisj hxi1⟩
  · left; rw [frontier, (isClosed_closedInterior K₁).closure_eq]; exact ⟨hx1, hxi1⟩

/-- The closed interior of any planar affine triangle has finite 2D Lebesgue measure. -/
theorem volume_closedInterior_ne_top (K : Affine.Triangle ℝ Vec2) :
    volume K.closedInterior ≠ ⊤ :=
  (isCompact_closedInterior K).measure_lt_top.ne

/-- The 2D Lebesgue measure `volume.real K.closedInterior` equals `triArea2D K`. -/
theorem volume_real_closedInterior_eq_triArea2D (K : Affine.Triangle ℝ Vec2) :
    volume.real K.closedInterior = triArea2D K := by
  have heq := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K (fun _ ↦ (1 : ℝ))
  have href : ∫ _x in (FiniteElement.refSimplex 2).closedInterior, (1 : ℝ) = 1 / 2 := by
    rw [FiniteElement.refSimplex_two_eq_refTriangle2D,
      ← FiniteElement.thinTriangle2D_one_eq_refTriangle2D]
    simpa only [one_pow] using FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one
      zero_lt_one
  have hdet : |LinearMap.det (FiniteElement.simplexChart K).linear.toLinearMap| =
      2 * triArea2D K := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let A := FiniteElement.simplexChart K
    have hv0 : A 0 = K.points 0 := by
      simpa only [FiniteElement.refSimplex_points_zero] using
        FiniteElement.simplexChart_apply_vertex K 0
    have hv1 : A (EuclideanSpace.single 0 (1 : ℝ)) = K.points 1 := by
      have h := FiniteElement.simplexChart_apply_vertex K (0 : Fin 2).succ
      rwa [FiniteElement.refSimplex_points_succ, Fin.succ_zero_eq_one] at h
    have hv2 : A (EuclideanSpace.single 1 (1 : ℝ)) = K.points 2 := by
      have h := FiniteElement.simplexChart_apply_vertex K (1 : Fin 2).succ
      rwa [FiniteElement.refSimplex_points_succ, Fin.succ_one_eq_two] at h
    have hL0 : A.linear (EuclideanSpace.single 0 (1 : ℝ)) = K.points 1 - K.points 0 := by
      have hv := A.map_vadd (0 : Vec2) (EuclideanSpace.single 0 (1 : ℝ))
      rw [vadd_eq_add, add_zero, vadd_eq_add, hv0, hv1] at hv
      exact eq_sub_of_add_eq hv.symm
    have hL1 : A.linear (EuclideanSpace.single 1 (1 : ℝ)) = K.points 2 - K.points 0 := by
      have hv := A.map_vadd (0 : Vec2) (EuclideanSpace.single 1 (1 : ℝ))
      rw [vadd_eq_add, add_zero, vadd_eq_add, hv0, hv2] at hv
      exact eq_sub_of_add_eq hv.symm
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b A.linear.toLinearMap 0 0 = K.points 1 0 - K.points 0 0 := by
      simp [LinearMap.toMatrix_apply, b, hL0]
    have h01 : LinearMap.toMatrix b b A.linear.toLinearMap 0 1 = K.points 2 0 - K.points 0 0 := by
      simp [LinearMap.toMatrix_apply, b, hL1]
    have h10 : LinearMap.toMatrix b b A.linear.toLinearMap 1 0 = K.points 1 1 - K.points 0 1 := by
      simp [LinearMap.toMatrix_apply, b, hL0]
    have h11 : LinearMap.toMatrix b b A.linear.toLinearMap 1 1 = K.points 2 1 - K.points 0 1 := by
      simp [LinearMap.toMatrix_apply, b, hL1]
    rw [h00, h01, h10, h11, triArea2D_def, triSignedArea2D_def, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [setIntegral_const, smul_eq_mul, mul_one] at heq
  rw [heq, href, hdet]; ring

end TriangleGeometry

/-! ### 3. 1D Euclidean Hausdorff Measure (`μHE[1]`) Segment and Boundary Integrals -/

section HausdorffBoundary

private lemma euclideanHausdorff1_singleton (p : Vec2) :
    (μHE[1] : Measure Vec2) {p} = 0 := by
  have := Measure.nullSingletonClass_hausdorff Vec2 (show (0 : ℝ) < (1 : ℕ) by norm_num)
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]

private noncomputable def segArcMap (p q : Vec2) (s : ℝ) : Vec2 :=
  p + s • ((dist p q)⁻¹ • (q - p))

private lemma segArcMap_spec {p q : Vec2} (hpq : p ≠ q) :
    Isometry (segArcMap p q) ∧
    (volume : Measure ℝ).map (segArcMap p q) =
      (μHE[1] : Measure Vec2).restrict (Set.range (segArcMap p q)) ∧
    segment ℝ p q = segArcMap p q '' Set.Icc 0 (dist p q) ∧
    ∀ t : ℝ, segArcMap p q (dist p q * t) = (1 - t) • p + t • q := by
  let L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hu_norm : ‖L⁻¹ • (q - p)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hL.ne']
  have hiso : Isometry (segArcMap p q) := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show segArcMap p q s₁ - segArcMap p q s₂ =
      (s₁ - s₂) • (L⁻¹ • (q - p)) by simp [segArcMap, L, sub_smul],
      norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have hvolR : (μHE[1] : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  have hparam : ∀ t : ℝ, segArcMap p q (L * t) = (1 - t) • p + t • q := fun t ↦ by
    have hc : L * t * L⁻¹ = t := by field_simp [hL.ne']
    simp only [segArcMap, L, smul_smul, hc]; rw [sub_smul, one_smul, smul_sub]; abel
  refine ⟨hiso, hvolR ▸ hiso.map_euclideanHausdorffMeasure, ?_, hparam⟩
  rw [segment_eq_image]; ext x; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦
      ⟨L * t, ⟨mul_nonneg hL.le ht0, mul_le_of_le_one_right hL.le ht1⟩, (hparam t).trans htx⟩,
    fun ⟨s, ⟨hs0, hsL⟩, hsx⟩ ↦ ⟨s / L, ⟨div_nonneg hs0 hL.le, (div_le_one hL).mpr hsL⟩,
      (hparam (s / L)).symm.trans
        ((congrArg (segArcMap p q) (mul_div_cancel₀ s hL.ne')).trans hsx)⟩⟩

private lemma measure_segment_euclideanHausdorff1_eq (p q : Vec2) :
    (μHE[1] : Measure Vec2) (segment ℝ p q) = ENNReal.ofReal (dist p q) := by
  by_cases hpq : p = q
  · subst hpq; rw [segment_same, euclideanHausdorff1_singleton, dist_self, ENNReal.ofReal_zero]
  · obtain ⟨hiso, hmap, hseg, -⟩ := segArcMap_spec hpq
    have hemb := hiso.isClosedEmbedding.measurableEmbedding
    have hsub : segment ℝ p q ⊆ Set.range (segArcMap p q) := hseg ▸ Set.image_subset_range _ _
    rw [show (μHE[1] : Measure Vec2) (segment ℝ p q) =
        ((μHE[1] : Measure Vec2).restrict (Set.range (segArcMap p q))) (segment ℝ p q) by
        rw [Measure.restrict_apply (isCompact_segment2D p q).isClosed.measurableSet,
          Set.inter_eq_left.mpr hsub], ← hmap, hseg,
      Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr measurableSet_Icc),
      Set.preimage_image_eq _ hiso.injective, Real.volume_Icc, sub_zero]

/-- Every closed line segment in `Vec2` has finite 1D Euclidean Hausdorff measure. -/
theorem measure_segment_euclideanHausdorff1_ne_top (p q : Vec2) :
    (μHE[1] : Measure Vec2) (segment ℝ p q) ≠ ⊤ := by
  rw [measure_segment_euclideanHausdorff1_eq]; exact ENNReal.ofReal_ne_top

/-- The 1D Euclidean Hausdorff measure `μHE[1].real (segment ℝ p q)` equals `dist p q`. -/
theorem measureReal_segment_euclideanHausdorff1 (p q : Vec2) :
    (μHE[1] : Measure Vec2).real (segment ℝ p q) = dist p q := by
  rw [measureReal_def, measure_segment_euclideanHausdorff1_eq, ENNReal.toReal_ofReal dist_nonneg]

/-- **1D Euclidean Hausdorff arc-length parameterization of a segment integral**:
`∫ x in segment ℝ p q, g x ∂μHE[1] = dist p q * ∫ t in Set.Icc 0 1, g ((1 - t) • p + t • q)`. -/
theorem setIntegral_segment_euclideanHausdorff1 (p q : Vec2) (g : Vec2 → ℝ) :
    ∫ x in segment ℝ p q, g x ∂μHE[1] =
      dist p q * ∫ t in Set.Icc (0 : ℝ) 1, g ((1 - t) • p + t • q) := by
  by_cases hpq : p = q
  · subst hpq
    rw [show (μHE[1] : Measure Vec2).restrict (segment ℝ p p) = 0 by
      rw [Measure.restrict_eq_zero, segment_same, euclideanHausdorff1_singleton],
      integral_zero_measure, dist_self, zero_mul]
  · obtain ⟨hiso, hmap, hseg, hparam⟩ := segArcMap_spec hpq
    let L := dist p q
    have hL : 0 < L := dist_pos.mpr hpq
    have hemb := hiso.isClosedEmbedding.measurableEmbedding
    have hsub : segment ℝ p q ⊆ Set.range (segArcMap p q) := hseg ▸ Set.image_subset_range _ _
    have hstep1 : ∫ x in segment ℝ p q, g x ∂μHE[1] =
        ∫ s in Set.Icc 0 L, g (segArcMap p q s) ∂volume := by
      rw [← Measure.restrict_restrict_of_subset hsub, ← hmap, hseg,
        hemb.setIntegral_map g (segArcMap p q '' Set.Icc 0 L),
        Set.preimage_image_eq _ hiso.injective]
    let φ : ℝ → ℝ := fun t ↦ L * t
    have hφ_emb : MeasurableEmbedding φ := (Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding
    have hφ_map : (volume : Measure ℝ).map φ = ENNReal.ofReal L⁻¹ • (volume : Measure ℝ) := by
      simpa [φ, abs_of_pos (inv_pos.mpr hL)] using
        Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hL.ne'
    have hφ_pre : φ ⁻¹' Set.Icc 0 L = Set.Icc (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc, φ]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨nonneg_of_mul_nonneg_right h0 hL,
          le_of_mul_le_mul_left (by simpa using h1) hL⟩,
        fun ⟨h0, h1⟩ ↦ ⟨mul_nonneg hL.le h0, mul_le_of_le_one_right hL.le h1⟩⟩
    have hstep2 := hφ_emb.setIntegral_map (fun s ↦ g (segArcMap p q s)) (Set.Icc 0 L) (μ := volume)
    rw [hφ_map, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le), smul_eq_mul, hφ_pre] at hstep2
    simp_rw [show ∀ t : ℝ, g (segArcMap p q (φ t)) = g ((1 - t) • p + t • q) from
      fun t ↦ congrArg g (hparam t)] at hstep2
    rw [hstep1]; change _ = L * _
    rw [← hstep2, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- Any function continuous on `segment ℝ p q` is integrable on `segment ℝ p q` under `μHE[1]`. -/
theorem integrableOn_segment_euclideanHausdorff1_of_continuousOn {p q : Vec2} {g : Vec2 → ℝ}
    (hg : ContinuousOn g (segment ℝ p q)) : IntegrableOn g (segment ℝ p q) μHE[1] := by
  have hs_comp := isCompact_segment2D p q
  have hs_meas := hs_comp.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hs_comp.exists_bound_of_continuousOn hg
  exact (integrableOn_const (C := C) (hs := measure_segment_euclideanHausdorff1_ne_top p q)
      (hC := eNorm_ne_top)).mono'
    (hg.aestronglyMeasurable_of_isCompact hs_comp hs_meas) (ae_restrict_of_forall_mem hs_meas hC)

/-- Integrating over `frontier K.closedInterior` under `μHE[1]` decomposes into the sum over the
three edges of `K`. -/
theorem setIntegral_frontier_closedInterior_eq_sum_triangleEdge (K : Affine.Triangle ℝ Vec2)
    {g : Vec2 → ℝ} (hg : ∀ i : Fin 3, IntegrableOn g (triangleEdge K i) μHE[1]) :
    ∫ x in frontier K.closedInterior, g x ∂μHE[1] =
      ∑ i : Fin 3, ∫ x in triangleEdge K i, g x ∂μHE[1] := by
  have hfr_int : IntegrableOn g (frontier K.closedInterior) μHE[1] := by
    rw [frontier_closedInterior_eq_iUnion_triangleEdge]
    exact integrableOn_finite_iUnion.mpr hg
  exact FiniteElement.setIntegral_frontier_closedInterior_eq_sum K hfr_int

end HausdorffBoundary

/-! ### 4. Inscribed Diameter, Altitude-Length Formula, and Edge-Length Bounds -/

section InscribedDiamBridges

/-- **Altitude-edge area identity**: `edgeLength2D K i * FiniteElement.simplexAltitude K i =
2 * triArea2D K`. -/
theorem edgeLength2D_mul_simplexAltitude_eq_two_mul_triArea2D (K : Affine.Triangle ℝ Vec2)
    (i : Fin 3) : edgeLength2D K i * FiniteElement.simplexAltitude K i = 2 * triArea2D K := by
  have hrad := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq K i
    (contDiff_const (c := (1 : ℝ)))
  have hfd : ∀ x : Vec2, fderiv ℝ (fun _ : Vec2 ↦ (1 : ℝ)) x = 0 := fun _ ↦ fderiv_const_apply 1
  simp_rw [hfd] at hrad
  simp only [Nat.cast_ofNat, one_pow, mul_one, zero_apply, mul_zero, add_zero,
    setIntegral_const, smul_eq_mul, Nat.add_one_sub_one] at hrad
  rw [← triangleEdge_eq_simplexFace, triangleEdge_eq_segment,
    measureReal_segment_euclideanHausdorff1, ← edgeLength2D_def,
    volume_real_closedInterior_eq_triArea2D] at hrad
  linarith

/-- **Planar inradius formula**: `FiniteElement.simplexInradius K = 2 * triArea2D K /
triPerimeter2D K`. -/
theorem simplexInradius_eq_two_mul_triArea2D_div_triPerimeter2D (K : Affine.Triangle ℝ Vec2) :
    FiniteElement.simplexInradius K = 2 * triArea2D K / triPerimeter2D K := by
  have h2area_pos : 0 < 2 * triArea2D K := by linarith [triArea2D_pos K]
  have hterm : ∀ i : Fin 3,
      ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ =
        edgeLength2D K i / (2 * triArea2D K) := fun i ↦ by
    have hmul := edgeLength2D_mul_simplexAltitude_eq_two_mul_triArea2D K i
    rw [FiniteElement.simplexAltitude_def] at hmul
    have hnorm_pos : 0 < ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ :=
      norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero K i)
    calc ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖
        = ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ *
            (edgeLength2D K i *
              ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖⁻¹) /
            (2 * triArea2D K) := by rw [hmul, mul_div_cancel_right₀ _ h2area_pos.ne']
      _ = edgeLength2D K i / (2 * triArea2D K) := by
            rw [mul_left_comm, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  rw [FiniteElement.simplexInradius_def]
  have hsum : ∑ i : Fin 3, ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ =
      triPerimeter2D K / (2 * triArea2D K) := by
    simp_rw [hterm, ← Finset.sum_div, triPerimeter2D_def]
  rw [hsum, inv_div]

/-- **Planar inscribed-diameter formula**: `inscribedDiam2D K = 4 * triArea2D K / triPerimeter2D K`.
-/
theorem inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D (K : Affine.Triangle ℝ Vec2) :
    inscribedDiam2D K = 4 * triArea2D K / triPerimeter2D K := by
  rw [inscribedDiam2D_eq_two_mul_simplexInradius,
    simplexInradius_eq_two_mul_triArea2D_div_triPerimeter2D]
  ring

/-- The inscribed-circle diameter of `K` is bounded above by each of its three edge lengths. -/
theorem inscribedDiam2D_le_edgeLength2D (K : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    inscribedDiam2D K ≤ edgeLength2D K i := by
  rw [inscribedDiam2D_eq_two_mul_simplexInradius]
  have hperim_pos := triPerimeter2D_pos K
  have hedge_pos := edgeLength2D_pos K i
  have h2a := edgeLength2D_mul_simplexAltitude_eq_two_mul_triArea2D K i
  have halt_le_adj : ∀ j : Fin 3, j ≠ i →
      FiniteElement.simplexAltitude K i ≤ edgeLength2D K j := fun j hj ↦ by
    have hnorm1 : ‖outwardNormal2D K i‖ = 1 := norm_outwardNormal2D K i
    have hcs1 : FiniteElement.simplexAltitude K i ≤ dist (K.points i) (K.points (i + 1)) := by
      have h1 : FiniteElement.simplexAltitude K i =
          |⟪outwardNormal2D K i, K.points i - K.points (i + 1)⟫_ℝ| := by
        rw [inner_outwardNormal2D_sub_point_eq, FiniteElement.barycentricCoord_apply_vertex]
        simp only [↓reduceIte, mul_one, abs_neg, abs_of_pos (FiniteElement.simplexAltitude_pos K i)]
      rw [h1, dist_eq_norm]
      simpa only [hnorm1, one_mul] using abs_real_inner_le_norm (outwardNormal2D K i)
        (K.points i - K.points (i + 1))
    have hcs2 : FiniteElement.simplexAltitude K i ≤ dist (K.points i) (K.points (i + 2)) := by
      have h2 : FiniteElement.simplexAltitude K i =
          |⟪outwardNormal2D K i, K.points i - K.points (i + 2)⟫_ℝ| := by
        have horth : ⟪outwardNormal2D K i, K.points (i + 1) - K.points (i + 2)⟫_ℝ = 0 :=
          inner_outwardNormal2D_edge_sub
            (triangleEdge_eq_segment K i ▸ left_mem_segment ℝ _ _)
            (triangleEdge_eq_segment K i ▸ right_mem_segment ℝ _ _)
        rw [show K.points i - K.points (i + 2) =
            (K.points i - K.points (i + 1)) + (K.points (i + 1) - K.points (i + 2)) by abel,
          inner_add_right, horth, add_zero, inner_outwardNormal2D_sub_point_eq,
          FiniteElement.barycentricCoord_apply_vertex]
        simp only [↓reduceIte, mul_one, abs_neg, abs_of_pos (FiniteElement.simplexAltitude_pos K i)]
      rw [h2, dist_eq_norm]
      simpa only [hnorm1, one_mul] using abs_real_inner_le_norm (outwardNormal2D K i)
        (K.points i - K.points (i + 2))
    rw [edgeLength2D_def]
    fin_cases i <;> fin_cases j <;> (try exact (hj rfl).elim) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
        Fin.isValue] at hcs1 hcs2 ⊢
    · rw [dist_comm]; exact hcs2
    · exact hcs1
    · exact hcs1
    · rw [dist_comm]; exact hcs2
    · rw [dist_comm]; exact hcs2
    · exact hcs1
  have hsum : 2 * triArea2D K ≤ edgeLength2D K i * edgeLength2D K (i + 1) ∧
      2 * triArea2D K ≤ edgeLength2D K i * edgeLength2D K (i + 2) := by
    rw [← h2a]
    refine ⟨mul_le_mul_of_nonneg_left (halt_le_adj (i + 1) (by fin_cases i <;> decide))
        hedge_pos.le,
      mul_le_mul_of_nonneg_left (halt_le_adj (i + 2) (by fin_cases i <;> decide)) hedge_pos.le⟩
  rw [simplexInradius_eq_two_mul_triArea2D_div_triPerimeter2D,
    show 2 * (2 * triArea2D K / triPerimeter2D K) = 4 * triArea2D K / triPerimeter2D K by ring,
    div_le_iff₀ hperim_pos]
  have hperim : triPerimeter2D K =
      edgeLength2D K i + edgeLength2D K (i + 1) + edgeLength2D K (i + 2) := by
    rw [triPerimeter2D_def, Fin.sum_univ_three]; fin_cases i <;> simp <;> ring
  rw [hperim]; nlinarith [hedge_pos]

end InscribedDiamBridges

/-! ### 5. Triangular Partitions, Shape Regularity, Mesh Edges, `edgeScale`, and Orientation -/

section MeshInfrastructure

/-- Nonempty conforming planar triangulation of `D ⊆ Vec2` whose open element interiors lie in `D`.
-/
def IsTriangularPartition2D (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) : Prop :=
  mesh.Nonempty ∧ IsConformingTriangulation2D D mesh ∧
    ∀ K ∈ mesh, interior K.closedInterior ⊆ D

theorem isTriangularPartition2D_def (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) :
    IsTriangularPartition2D D mesh = (mesh.Nonempty ∧ IsConformingTriangulation2D D mesh ∧
      ∀ K ∈ mesh, interior K.closedInterior ⊆ D) := rfl

@[simp, grind =]
theorem isTriangularPartition2D_iff (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) :
    IsTriangularPartition2D D mesh ↔ mesh.Nonempty ∧ IsConformingTriangulation2D D mesh ∧
      ∀ K ∈ mesh, interior K.closedInterior ⊆ D := Iff.rfl

/-- Any conforming planar `FiniteElement.IsConformingMesh` that satisfies the vertex-intersection
triangulation condition induces an `IsTriangularPartition2D`. -/
theorem isTriangularPartition2D_of_isConformingMesh {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh D mesh σ Q)
    (hconf : IsConformingTriangulation2D D mesh) :
    IsTriangularPartition2D D mesh :=
  ⟨hmesh.nonempty, hconf, fun _ hK ↦ hmesh.interior_subset hK⟩

/-- Under `IsTriangularPartition2D D mesh`, `closure D \ D` has zero 2D Lebesgue measure. -/
theorem volume_closure_diff_eq_zero_of_isTriangularPartition2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh) :
    volume (closure D \ D) = 0 := by
  obtain ⟨_, ⟨hcov, _, _⟩, hint_sub⟩ := hpart
  refine measure_mono_null (fun x ⟨hx_cl, hx_notD⟩ ↦ ?_)
    ((measure_biUnion_null_iff mesh.countable_toSet).mpr fun K _ ↦
      volume_frontier_closedInterior_eq_zero K)
  rw [← hcov, Set.mem_iUnion₂] at hx_cl; obtain ⟨K, hK, hxK⟩ := hx_cl
  exact Set.mem_iUnion₂.mpr ⟨K, hK, (isClosed_closedInterior K).closure_eq.symm ▸ hxK,
    fun hxi ↦ hx_notD (hint_sub K hK hxi)⟩

private lemma ae_eq_closure_of_isTriangularPartition2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh) :
    (D : Set Vec2) =ᵐ[volume] closure D :=
  ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure],
    volume_closure_diff_eq_zero_of_isTriangularPartition2D hpart⟩

/-- Any domain `D` admitting `IsTriangularPartition2D D mesh` has finite 2D Lebesgue measure. -/
theorem volume_ne_top_of_isTriangularPartition2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh) :
    volume D ≠ ⊤ :=
  (((measure_mono subset_closure).trans (hpart.2.1.1 ▸ measure_biUnion_finset_le mesh _)).trans_lt
    (ENNReal.sum_lt_top.mpr fun K _ ↦ (volume_closedInterior_ne_top K).lt_top)).ne

/-- Any domain `D` admitting `IsTriangularPartition2D D mesh` has `0 < volume.real D`. -/
theorem volume_pos_of_isTriangularPartition2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh) :
    0 < volume.real D := by
  have hfin := volume_ne_top_of_isTriangularPartition2D hpart
  obtain ⟨⟨K₀, hK₀⟩, _, hint_sub⟩ := hpart
  have hle := measureReal_mono (hint_sub K₀ hK₀) hfin
  rw [measureReal_def, volume_interior_closedInterior_eq, ← measureReal_def,
    volume_real_closedInterior_eq_triArea2D] at hle
  linarith [triArea2D_pos K₀]

/-- Under `IsTriangularPartition2D D mesh`, `f` is integrable on `D` iff it is integrable on
`K.closedInterior` for every `K ∈ mesh`. -/
theorem integrableOn_iff_forall_closedInterior_of_isTriangularPartition2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh)
    (f : Vec2 → ℝ) :
    IntegrableOn f D volume ↔ ∀ K ∈ mesh, IntegrableOn f K.closedInterior volume := by
  rw [integrableOn_congr_set_ae (ae_eq_closure_of_isTriangularPartition2D hpart),
    ← hpart.2.1.1, integrableOn_finset_iUnion]

private lemma setIntegral_biUnion_finset_ae {α : Type*} (t : Finset α) {s : α → Set Vec2}
    {μ : Measure Vec2} {g : Vec2 → ℝ} (hs : ∀ a ∈ t, MeasurableSet (s a))
    (hd : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → μ (s a ∩ s b) = 0)
    (hg : ∀ a ∈ t, IntegrableOn g (s a) μ) :
    ∫ x in ⋃ a ∈ t, s a, g x ∂μ = ∑ a ∈ t, ∫ x in s a, g x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hst : ∀ b ∈ t, MeasurableSet (s b) := fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    have hgt : ∀ b ∈ t, IntegrableOn g (s b) μ := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hdisj : AEDisjoint μ (s a) (⋃ b ∈ t, s b) := by
      change μ (s a ∩ ⋃ b ∈ t, s b) = 0; rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun b hb ↦
        hd a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb)
          (ne_of_mem_of_not_mem hb hat).symm
    rw [Finset.set_biUnion_insert,
      setIntegral_union₀ hdisj (Finset.measurableSet_biUnion _ hst).nullMeasurableSet
        (hg a (Finset.mem_insert_self a t)) (integrableOn_finset_iUnion.mpr hgt),
      Finset.sum_insert hat, ih hst (fun b hb c hc hbc ↦
        hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc) hgt]

/-- **Elementwise domain integral decomposition**: under `IsTriangularPartition2D D mesh`, for `f`
integrable on `D`, `∫ x in D, f x = ∑ K ∈ mesh, ∫ x in K.closedInterior, f x`. -/
theorem setIntegral_eq_sum_closedInterior_of_isTriangularPartition2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh)
    {f : Vec2 → ℝ} (hf : IntegrableOn f D volume) :
    ∫ x in D, f x = ∑ K ∈ mesh, ∫ x in K.closedInterior, f x := by
  rw [setIntegral_congr_set (ae_eq_closure_of_isTriangularPartition2D hpart), ← hpart.2.1.1]
  exact setIntegral_biUnion_finset_ae mesh (fun K _ ↦ measurableSet_closedInterior K)
    (fun K₁ h₁ K₂ h₂ hne ↦ volume_inter_closedInterior_eq_zero (hpart.2.1.2.1 K₁ h₁ K₂ h₂ hne))
    ((integrableOn_iff_forall_closedInterior_of_isTriangularPartition2D hpart f).mp hf)

/-- Shape regularity of a planar triangular mesh, defined via Ciarlet shape regularity
`FiniteElement.IsShapeRegularSimplex K (2 * σ_reg)` (`diam(K) ≤ σ_reg * inscribedDiam2D K` for
every `K ∈ mesh`, with `0 < σ_reg`). -/
def IsShapeRegularMesh2D (mesh : Finset (Affine.Triangle ℝ Vec2)) (σ_reg : ℝ) : Prop :=
  0 < σ_reg ∧ ∀ K ∈ mesh, FiniteElement.IsShapeRegularSimplex K (2 * σ_reg)

theorem isShapeRegularMesh2D_iff_isShapeRegularSimplex
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (σ_reg : ℝ) :
    IsShapeRegularMesh2D mesh σ_reg ↔
      0 < σ_reg ∧ ∀ K ∈ mesh, FiniteElement.IsShapeRegularSimplex K (2 * σ_reg) :=
  Iff.rfl

theorem isShapeRegularMesh2D_def (mesh : Finset (Affine.Triangle ℝ Vec2)) (σ_reg : ℝ) :
    IsShapeRegularMesh2D mesh σ_reg =
      (0 < σ_reg ∧ ∀ K ∈ mesh, Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K) := by
  have h : (∀ K ∈ mesh, FiniteElement.IsShapeRegularSimplex K (2 * σ_reg)) =
      (∀ K ∈ mesh, Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K) := by
    simp only [FiniteElement.isShapeRegularSimplex_iff, inscribedDiam2D_eq_two_mul_simplexInradius]
    exact propext (forall₂_congr fun K _ ↦ by
      rw [show 2 * σ_reg * FiniteElement.simplexInradius K =
        σ_reg * (2 * FiniteElement.simplexInradius K) by ring])
  rw [IsShapeRegularMesh2D, h]

@[simp, grind =]
theorem isShapeRegularMesh2D_iff (mesh : Finset (Affine.Triangle ℝ Vec2)) (σ_reg : ℝ) :
    IsShapeRegularMesh2D mesh σ_reg ↔
      0 < σ_reg ∧ ∀ K ∈ mesh, Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K := by
  rw [← isShapeRegularMesh2D_def]

/-- Every `FiniteElement.IsConformingMesh D mesh σ Q` is `IsShapeRegularMesh2D mesh (σ / 2)`. -/
theorem isShapeRegularMesh2D_of_isConformingMesh {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh D mesh σ Q) :
    IsShapeRegularMesh2D mesh (σ / 2) := by
  refine ⟨by linarith [hmesh.two_le_σ], fun K hK ↦ ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact hmesh.isShapeRegularSimplex hK

/-- On any nonempty mesh, the shape-regularity parameter satisfies `1 ≤ σ_reg`. -/
theorem one_le_of_isShapeRegularMesh2D {mesh : Finset (Affine.Triangle ℝ Vec2)} {σ_reg : ℝ}
    (hne : mesh.Nonempty) (hreg : IsShapeRegularMesh2D mesh σ_reg) : 1 ≤ σ_reg := by
  obtain ⟨K, hK⟩ := hne
  linarith [FiniteElement.two_le_of_isShapeRegularSimplex (hreg.2 K hK)]

/-- Finite set of all closed edges `triangleEdge K i` of elements `K ∈ mesh`. -/
noncomputable def meshEdges (mesh : Finset (Affine.Triangle ℝ Vec2)) : Finset (Set Vec2) := by
  classical
  exact (mesh ×ˢ Finset.univ).image fun p : Affine.Triangle ℝ Vec2 × Fin 3 ↦ triangleEdge p.1 p.2

@[simp, grind =] theorem mem_meshEdges_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2} :
    e ∈ meshEdges mesh ↔ ∃ K ∈ mesh, ∃ i : Fin 3, triangleEdge K i = e := by
  classical simp [meshEdges]

/-- Every edge `triangleEdge K i` of `K ∈ mesh` belongs to `meshEdges mesh`. -/
theorem triangleEdge_mem_meshEdges {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {K : Affine.Triangle ℝ Vec2} (hK : K ∈ mesh) (i : Fin 3) :
    triangleEdge K i ∈ meshEdges mesh := mem_meshEdges_iff.mpr ⟨K, hK, i, rfl⟩

/-- Finite set of triangles in `mesh` having `e` among their three edges. -/
noncomputable def incidentTriangles (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    Finset (Affine.Triangle ℝ Vec2) := by
  classical exact mesh.filter fun K ↦ ∃ i : Fin 3, triangleEdge K i = e

@[simp, grind =]
theorem mem_incidentTriangles_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {K : Affine.Triangle ℝ Vec2} :
    K ∈ incidentTriangles mesh e ↔ K ∈ mesh ∧ ∃ i : Fin 3, triangleEdge K i = e := by
  classical simp [incidentTriangles]

/-- Every incident triangle of `e` belongs to `mesh`. -/
theorem incidentTriangles_subset {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2} :
    incidentTriangles mesh e ⊆ mesh := fun _ h ↦ (mem_incidentTriangles_iff.mp h).1

/-- For every `e ∈ meshEdges mesh`, `incidentTriangles mesh e` is nonempty. -/
theorem incidentTriangles_nonempty_of_mem_meshEdges {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {e : Set Vec2} (he : e ∈ meshEdges mesh) : (incidentTriangles mesh e).Nonempty := by
  obtain ⟨K, hK, i, hi⟩ := mem_meshEdges_iff.mp he
  exact ⟨K, mem_incidentTriangles_iff.mpr ⟨hK, i, hi⟩⟩

/-- **Conforming edge multiplicity**: in any conforming planar triangulation, every edge
`e ∈ meshEdges mesh` belongs to either `1` (boundary) or `2` (interior) mesh triangles. -/
theorem card_incidentTriangles_eq_one_or_two {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {e : Set Vec2} (he : e ∈ meshEdges mesh) :
    (incidentTriangles mesh e).card = 1 ∨ (incidentTriangles mesh e).card = 2 := by
  classical
  have hpos := Finset.one_le_card.mpr (incidentTriangles_nonempty_of_mem_meshEdges he)
  have hle : (incidentTriangles mesh e).card ≤ 2 := by
    by_contra! hgt
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Finset.exists_subset_card_eq (by omega : 3 ≤ (incidentTriangles mesh e).card)
    obtain ⟨K₁, t, hK₁_not_t, hst, ht_card⟩ := Finset.card_eq_succ.mp hs_card
    obtain ⟨K₂, K₃, hK₂₃, htw⟩ := Finset.card_eq_two.mp ht_card
    rw [htw] at hK₁_not_t hst; rw [← hst] at hs_sub
    obtain ⟨hK₁m, i₁, hi₁⟩ := mem_incidentTriangles_iff.mp (hs_sub (by simp : K₁ ∈ {K₁, K₂, K₃}))
    obtain ⟨hK₂m, i₂, hi₂⟩ := mem_incidentTriangles_iff.mp (hs_sub (by simp : K₂ ∈ {K₁, K₂, K₃}))
    obtain ⟨hK₃m, i₃, hi₃⟩ := mem_incidentTriangles_iff.mp (hs_sub (by simp : K₃ ∈ {K₁, K₂, K₃}))
    have hn₂₁ := outwardNormal2D_eq_neg_of_shared_edge
      (hconf.2.1 K₁ hK₁m K₂ hK₂m (fun h ↦ hK₁_not_t (by simp [h]))) (hi₁.trans hi₂.symm)
    have hn₃₁ := outwardNormal2D_eq_neg_of_shared_edge
      (hconf.2.1 K₁ hK₁m K₃ hK₃m (fun h ↦ hK₁_not_t (by simp [h]))) (hi₁.trans hi₃.symm)
    have hn₃₂ := outwardNormal2D_eq_neg_of_shared_edge
      (hconf.2.1 K₂ hK₂m K₃ hK₃m hK₂₃) (hi₂.trans hi₃.symm)
    rw [hn₃₁, hn₂₁, neg_neg] at hn₃₂
    have hzero : outwardNormal2D K₁ i₁ = 0 := by
      ext m; have hm := congrArg (fun v : Vec2 ↦ v m) hn₃₂
      simp only [PiLp.neg_apply] at hm; simp only [PiLp.zero_apply]; linarith
    have hnorm := norm_outwardNormal2D K₁ i₁; rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  omega

/-- Arithmetic-mean inscribed-circle diameter `(|T_e|)⁻¹ ∑_{K ∈ T_e} inscribedDiam2D K` on `e`. -/
noncomputable def edgeScale (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) : ℝ :=
  (∑ K ∈ incidentTriangles mesh e, inscribedDiam2D K) / ((incidentTriangles mesh e).card : ℝ)

theorem edgeScale_def (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    edgeScale mesh e = (∑ K ∈ incidentTriangles mesh e, inscribedDiam2D K) /
      ((incidentTriangles mesh e).card : ℝ) := rfl

/-- For every edge `e ∈ meshEdges mesh`, `0 < edgeScale mesh e`. -/
theorem edgeScale_pos {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    (he : e ∈ meshEdges mesh) : 0 < edgeScale mesh e := by
  have hne := incidentTriangles_nonempty_of_mem_meshEdges he
  exact div_pos (Finset.sum_pos (fun K _ ↦ inscribedDiam2D_pos K) hne)
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))

/-- On a boundary edge (`card = 1`), `edgeScale mesh e = inscribedDiam2D K`. -/
theorem edgeScale_eq_of_card_one {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {K : Affine.Triangle ℝ Vec2} (hcard : (incidentTriangles mesh e).card = 1)
    (hK : K ∈ incidentTriangles mesh e) : edgeScale mesh e = inscribedDiam2D K := by
  obtain ⟨K', hK'_eq⟩ := Finset.card_eq_one.mp hcard
  have hKK' : K = K' := Finset.mem_singleton.mp (hK'_eq ▸ hK)
  rw [edgeScale_def, hK'_eq, hKK']; simp

/-- On an interior edge (`card = 2`) shared by distinct `K₁, K₂`,
`edgeScale mesh e = (inscribedDiam2D K₁ + inscribedDiam2D K₂) / 2`. -/
theorem edgeScale_eq_of_card_two {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {K₁ K₂ : Affine.Triangle ℝ Vec2} (hcard : (incidentTriangles mesh e).card = 2)
    (h₁ : K₁ ∈ incidentTriangles mesh e) (h₂ : K₂ ∈ incidentTriangles mesh e) (hne : K₁ ≠ K₂) :
    edgeScale mesh e = (inscribedDiam2D K₁ + inscribedDiam2D K₂) / 2 := by
  classical
  have hsub : ({K₁, K₂} : Finset _) ⊆ incidentTriangles mesh e := fun K hK ↦ by
    rcases Finset.mem_insert.mp hK with rfl | hK2; · exact h₁
    · exact Finset.mem_singleton.mp hK2 ▸ h₂
  rw [edgeScale_def, hcard,
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm,
    Finset.sum_pair hne]; norm_num

/-- When every incident triangle of `e ∈ meshEdges mesh` has `inscribedDiam2D K = c`,
`edgeScale mesh e = c`. -/
theorem edgeScale_eq_of_const_inscribedDiam2D {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {e : Set Vec2} {c : ℝ} (he : e ∈ meshEdges mesh)
    (hc : ∀ K ∈ incidentTriangles mesh e, inscribedDiam2D K = c) : edgeScale mesh e = c := by
  have hpos : (0 : ℝ) < (incidentTriangles mesh e).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (incidentTriangles_nonempty_of_mem_meshEdges he))
  rw [edgeScale_def, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ c hpos.ne']

/-- **Adjacent scale lower bound**: `inscribedDiam2D K / 2 ≤ edgeScale mesh e`. -/
theorem inscribedDiam2D_div_two_le_edgeScale {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {e : Set Vec2} (he : e ∈ meshEdges mesh) {K : Affine.Triangle ℝ Vec2}
    (hK : K ∈ incidentTriangles mesh e) : inscribedDiam2D K / 2 ≤ edgeScale mesh e := by
  classical
  rcases card_incidentTriangles_eq_one_or_two hconf he with h1 | h2
  · rw [edgeScale_eq_of_card_one h1 hK]; linarith [inscribedDiam2D_pos K]
  · obtain ⟨K₁, K₂, hne, heq⟩ := Finset.card_eq_two.mp h2
    rcases (by simpa [heq] using hK : K = K₁ ∨ K = K₂) with rfl | rfl
    · rw [edgeScale_eq_of_card_two h2 (by simp [heq]) (by simp [heq]) hne]
      linarith [inscribedDiam2D_pos K₂]
    · rw [edgeScale_eq_of_card_two h2 (by simp [heq]) (by simp [heq]) hne]
      linarith [inscribedDiam2D_pos K₁]

/-- **Shape-regularity adjacent scale upper bound**:
`edgeScale mesh e ≤ (1 + σ_reg) / 2 * inscribedDiam2D K`. -/
theorem edgeScale_le_of_isShapeRegularMesh2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {σ_reg : ℝ}
    (hconf : IsConformingTriangulation2D D mesh) (hreg : IsShapeRegularMesh2D mesh σ_reg)
    {e : Set Vec2} (he : e ∈ meshEdges mesh) {K : Affine.Triangle ℝ Vec2}
    (hK : K ∈ incidentTriangles mesh e) :
    edgeScale mesh e ≤ (1 + σ_reg) / 2 * inscribedDiam2D K := by
  classical
  obtain ⟨hKm, i, hi⟩ := mem_incidentTriangles_iff.mp hK
  have h1_le := one_le_of_isShapeRegularMesh2D ⟨K, hKm⟩ hreg
  have hreg_diam := (isShapeRegularMesh2D_iff mesh σ_reg).mp hreg |>.2
  have hnb : ∀ K' ∈ incidentTriangles mesh e, inscribedDiam2D K' ≤ σ_reg * inscribedDiam2D K := by
    intro K' hK'; obtain ⟨_, i', hi'⟩ := mem_incidentTriangles_iff.mp hK'
    have hs1 : K'.points (i' + 1) ∈ K.closedInterior :=
      (triangleEdge_subset_closedInterior K i)
        (hi.symm ▸ hi' ▸ triangleEdge_eq_segment K' i' ▸ left_mem_segment ℝ _ _)
    have hs2 : K'.points (i' + 2) ∈ K.closedInterior :=
      (triangleEdge_subset_closedInterior K i)
        (hi.symm ▸ hi' ▸ triangleEdge_eq_segment K' i' ▸ right_mem_segment ℝ _ _)
    exact (inscribedDiam2D_le_edgeLength2D K' i').trans <|
      (Metric.dist_le_diam_of_mem (FiniteElement.isBounded_closedInterior K) hs1 hs2).trans
        (hreg_diam K hKm)
  rcases card_incidentTriangles_eq_one_or_two hconf he with h1 | h2
  · rw [edgeScale_eq_of_card_one h1 hK]; nlinarith [inscribedDiam2D_pos K]
  · obtain ⟨K₁, K₂, hne, heq⟩ := Finset.card_eq_two.mp h2
    have h1m : K₁ ∈ incidentTriangles mesh e := by simp [heq]
    have h2m : K₂ ∈ incidentTriangles mesh e := by simp [heq]
    rcases (by simpa [heq] using hK : K = K₁ ∨ K = K₂) with rfl | rfl
    · rw [edgeScale_eq_of_card_two h2 h1m h2m hne]; linarith [hnb K₂ h2m]
    · rw [edgeScale_eq_of_card_two h2 h1m h2m hne]; linarith [hnb K₁ h1m]

/-- Canonical `K⁻` element incident to `e` on `mesh` when `(incidentTriangles mesh e).Nonempty`. -/
noncomputable def edgeMinusTri (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    Affine.Triangle ℝ Vec2 := by
  classical exact if h : (incidentTriangles mesh e).Nonempty then h.choose else
    lowerTri 1 Nat.one_pos ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩

/-- When `incidentTriangles mesh e` is nonempty, `edgeMinusTri mesh e ∈ incidentTriangles mesh e`.
-/
theorem edgeMinusTri_mem {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    (h : (incidentTriangles mesh e).Nonempty) : edgeMinusTri mesh e ∈ incidentTriangles mesh e := by
  classical simp only [edgeMinusTri, h, ↓reduceDIte]; exact h.choose_spec

/-- Canonical local edge index `i⁻ : Fin 3` on `edgeMinusTri mesh e` indexing `e`. -/
noncomputable def edgeMinusIdx (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) : Fin 3 := by
  classical exact if h : ∃ i : Fin 3, triangleEdge (edgeMinusTri mesh e) i = e then h.choose else 0

/-- For `(incidentTriangles mesh e).Nonempty`, `edgeMinusIdx mesh e` indexes `e` on
`edgeMinusTri mesh e`. -/
theorem triangleEdge_edgeMinusTri_edgeMinusIdx {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {e : Set Vec2} (h : (incidentTriangles mesh e).Nonempty) :
    triangleEdge (edgeMinusTri mesh e) (edgeMinusIdx mesh e) = e := by
  classical
  have hex := (mem_incidentTriangles_iff.mp (edgeMinusTri_mem h)).2
  simp only [edgeMinusIdx, hex, ↓reduceDIte]; exact hex.choose_spec

/-- Uniqueness characterization of `edgeMinusIdx mesh e` when `(incidentTriangles mesh e).Nonempty`.
-/
theorem edgeMinusIdx_eq_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    (h : (incidentTriangles mesh e).Nonempty) (i : Fin 3) :
    edgeMinusIdx mesh e = i ↔ triangleEdge (edgeMinusTri mesh e) i = e :=
  ⟨fun hi ↦ hi ▸ triangleEdge_edgeMinusTri_edgeMinusIdx h, fun hi ↦
    triangleEdge_injective _ ((triangleEdge_edgeMinusTri_edgeMinusIdx h).trans hi.symm)⟩

/-- Canonical unit normal `n_e = outwardNormal2D (edgeMinusTri mesh e) (edgeMinusIdx mesh e)`. -/
noncomputable def edgeNormal (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) : Vec2 :=
  outwardNormal2D (edgeMinusTri mesh e) (edgeMinusIdx mesh e)

theorem edgeNormal_def (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    edgeNormal mesh e = outwardNormal2D (edgeMinusTri mesh e) (edgeMinusIdx mesh e) := rfl

@[simp] theorem norm_edgeNormal (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    ‖edgeNormal mesh e‖ = 1 := norm_outwardNormal2D _ _

/-- Optional opposite triangle `K⁺` sharing `e` across `edgeMinusTri mesh e` (`none` on boundary
edges, `some K⁺` on interior edges). -/
noncomputable def edgePlusTri? (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    Option (Affine.Triangle ℝ Vec2) := by
  classical exact if h : ((incidentTriangles mesh e).erase (edgeMinusTri mesh e)).Nonempty
    then some h.choose else none

/-- **Canonical conforming edge orientation decomposition**: every `e ∈ meshEdges mesh` is either a
boundary edge (`card = 1`, `edgePlusTri? = none`) or an interior interface (`card = 2`,
`edgePlusTri? = some K⁺` with `outwardNormal2D K⁺ i⁺ = -edgeNormal mesh e`). -/
theorem edgeOrientation_of_isConformingTriangulation2D {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {e : Set Vec2} (he : e ∈ meshEdges mesh) :
    ((incidentTriangles mesh e).card = 1 ∧
      incidentTriangles mesh e = {edgeMinusTri mesh e} ∧ edgePlusTri? mesh e = none) ∨
    ((incidentTriangles mesh e).card = 2 ∧
      ∃ K_plus : Affine.Triangle ℝ Vec2,
        edgePlusTri? mesh e = some K_plus ∧ K_plus ≠ edgeMinusTri mesh e ∧
        (incidentTriangles mesh e : Set (Affine.Triangle ℝ Vec2)) =
          {edgeMinusTri mesh e, K_plus} ∧
        (∃! i_plus : Fin 3, triangleEdge K_plus i_plus = e) ∧
        ∀ i_plus : Fin 3, triangleEdge K_plus i_plus = e →
          outwardNormal2D K_plus i_plus = -edgeNormal mesh e) := by
  classical
  have hne := incidentTriangles_nonempty_of_mem_meshEdges he
  have hKm := edgeMinusTri_mem hne
  rcases card_incidentTriangles_eq_one_or_two hconf he with h1 | h2
  · left
    obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp h1
    have hm_eq : edgeMinusTri mesh e = K₀ := Finset.mem_singleton.mp (hK₀ ▸ hKm)
    have hK₀_eq : incidentTriangles mesh e = {edgeMinusTri mesh e} := by rw [hK₀, hm_eq]
    have herase : (incidentTriangles mesh e).erase (edgeMinusTri mesh e) = ∅ := by rw [hK₀_eq]; simp
    exact ⟨h1, hK₀_eq, by simp [edgePlusTri?, herase]⟩
  · right
    have herase_ne : ((incidentTriangles mesh e).erase (edgeMinusTri mesh e)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hKm, h2]; omega)
    let K_plus := herase_ne.choose
    have hKp_ne := (Finset.mem_erase.mp herase_ne.choose_spec).1
    have hKp_inc := (Finset.mem_erase.mp herase_ne.choose_spec).2
    have hsub : ({edgeMinusTri mesh e, K_plus} : Finset _) ⊆ incidentTriangles mesh e :=
      fun K hK ↦ by
        rcases Finset.mem_insert.mp hK with rfl | hK2; · exact hKm
        · exact Finset.mem_singleton.mp hK2 ▸ hKp_inc
    have hpair_eq : incidentTriangles mesh e = {edgeMinusTri mesh e, K_plus} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hKp_ne.symm])).symm
    obtain ⟨hKp_mesh, i₀, hi₀⟩ := mem_incidentTriangles_iff.mp hKp_inc
    refine ⟨h2, K_plus, by simp [edgePlusTri?, herase_ne, K_plus], hKp_ne,
      by rw [hpair_eq]; simp,
      ⟨i₀, hi₀, fun j hj ↦ triangleEdge_injective K_plus (hj.trans hi₀.symm)⟩,
      fun i_plus hi_plus ↦ ?_⟩
    rw [edgeNormal_def]
    exact outwardNormal2D_eq_neg_of_shared_edge
      (hconf.2.1 _ (mem_incidentTriangles_iff.mp hKm).1 K_plus hKp_mesh hKp_ne.symm)
      ((triangleEdge_edgeMinusTri_edgeMinusIdx hne).trans hi_plus.symm)

end MeshInfrastructure

/-! ### 6. Concrete `uniformTriMesh` Realizations and `FiniteElement.thinTriangle2D` Witness -/

section UniformMeshAndWitnesses

/-- For every `N ≥ 1`, `uniformTriMesh N hN` forms an `IsTriangularPartition2D` of `(0, 1)²`,
obtained from `FiniteElement.isConformingMesh_uniformTriMesh`. -/
theorem isTriangularPartition2D_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsTriangularPartition2D unitSquareOpen (uniformTriMesh N hN) :=
  isTriangularPartition2D_of_isConformingMesh (FiniteElement.isConformingMesh_uniformTriMesh N hN)
    (isConformingTriangulation2D_uniformTriMesh N hN)

/-- Exact unsigned area `1 / (2 N²)` of `lowerTri N hN i j`. -/
@[simp] theorem triArea2D_lowerTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triArea2D (lowerTri N hN i j) = 1 / (2 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [triArea2D_def, triSignedArea2D_lowerTri, abs_of_pos (by positivity)]

/-- Exact unsigned area `1 / (2 N²)` of `upperTri N hN i j`. -/
@[simp] theorem triArea2D_upperTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triArea2D (upperTri N hN i j) = 1 / (2 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [triArea2D_def, triSignedArea2D_upperTri, abs_of_pos (by positivity)]

private lemma dist_gridPoint_step (N : ℕ) (hN : 0 < N) (i j : ℕ) :
    dist (gridPoint N i j) (gridPoint N (i + 1) j) = 1 / N ∧
    dist (gridPoint N i j) (gridPoint N i (j + 1)) = 1 / N ∧
    dist (gridPoint N i j) (gridPoint N (i + 1) (j + 1)) = Real.sqrt 2 / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq1 : dist (gridPoint N i j) (gridPoint N (i + 1) j) ^ 2 = (1 / (N : ℝ)) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_coord_sum]; simp only [PiLp.sub_apply, gridPoint_zero,
      gridPoint_one, Nat.cast_add, Nat.cast_one]; field_simp [hNpos.ne']; ring
  have hsq2 : dist (gridPoint N i j) (gridPoint N i (j + 1)) ^ 2 = (1 / (N : ℝ)) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_coord_sum]; simp only [PiLp.sub_apply, gridPoint_zero,
      gridPoint_one, Nat.cast_add, Nat.cast_one]; field_simp [hNpos.ne']; ring
  have hsq3 : dist (gridPoint N i j) (gridPoint N (i + 1) (j + 1)) ^ 2 =
      (Real.sqrt 2 / N) ^ 2 := by
    rw [dist_eq_norm, norm_sq_eq_coord_sum, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [PiLp.sub_apply, gridPoint_zero, gridPoint_one, Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']; ring
  exact ⟨by nlinarith [dist_nonneg (x := gridPoint N i j) (y := gridPoint N (i + 1) j),
      div_nonneg zero_le_one hNpos.le],
    by nlinarith [dist_nonneg (x := gridPoint N i j) (y := gridPoint N i (j + 1)),
      div_nonneg zero_le_one hNpos.le],
    by nlinarith [dist_nonneg (x := gridPoint N i j) (y := gridPoint N (i + 1) (j + 1)),
      div_nonneg (Real.sqrt_nonneg 2) hNpos.le]⟩

/-- Exact perimeter `(2 + √2) / N` of `lowerTri N hN i j`. -/
@[simp] theorem triPerimeter2D_lowerTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triPerimeter2D (lowerTri N hN i j) = (2 + Real.sqrt 2) / N := by
  rw [triPerimeter2D_def, Fin.sum_univ_three, edgeLength2D_def, edgeLength2D_def, edgeLength2D_def]
  simp only [Fin.reduceAdd, Fin.isValue, lowerTri_points_zero, lowerTri_points_one,
    lowerTri_points_two]
  rw [(dist_gridPoint_step N hN (i + 1) j).2.1, dist_comm (gridPoint N (i + 1) (j + 1)),
    (dist_gridPoint_step N hN i j).2.2, (dist_gridPoint_step N hN i j).1]; ring

/-- Exact perimeter `(2 + √2) / N` of `upperTri N hN i j`. -/
@[simp] theorem triPerimeter2D_upperTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    triPerimeter2D (upperTri N hN i j) = (2 + Real.sqrt 2) / N := by
  rw [triPerimeter2D_def, Fin.sum_univ_three, edgeLength2D_def, edgeLength2D_def, edgeLength2D_def]
  simp only [Fin.reduceAdd, Fin.isValue, upperTri_points_zero, upperTri_points_one,
    upperTri_points_two]
  rw [dist_comm (gridPoint N (i + 1) (j + 1)), (dist_gridPoint_step N hN i (j + 1)).1,
    dist_comm (gridPoint N i (j + 1)), (dist_gridPoint_step N hN i j).2.1,
    (dist_gridPoint_step N hN i j).2.2]; ring

/-- Exact inscribed-circle diameter `2 / ((2 + √2) N)` of `lowerTri N hN i j`. -/
@[simp] theorem inscribedDiam2D_lowerTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    inscribedDiam2D (lowerTri N hN i j) = 2 / ((2 + Real.sqrt 2) * N) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D, triArea2D_lowerTri,
    triPerimeter2D_lowerTri]
  field_simp [hNne, show (2 : ℝ) + Real.sqrt 2 ≠ 0 by positivity]; ring

/-- Exact inscribed-circle diameter `2 / ((2 + √2) N)` of `upperTri N hN i j`. -/
@[simp] theorem inscribedDiam2D_upperTri (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    inscribedDiam2D (upperTri N hN i j) = 2 / ((2 + Real.sqrt 2) * N) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D, triArea2D_upperTri,
    triPerimeter2D_upperTri]
  field_simp [hNne, show (2 : ℝ) + Real.sqrt 2 ≠ 0 by positivity]; ring

/-- Every element `K ∈ uniformTriMesh N hN` has `inscribedDiam2D K = 2 / ((2 + √2) N)`. -/
theorem inscribedDiam2D_of_mem_uniformTriMesh {N : ℕ} (hN : 0 < N) {K : Affine.Triangle ℝ Vec2}
    (hK : K ∈ uniformTriMesh N hN) : inscribedDiam2D K = 2 / ((2 + Real.sqrt 2) * N) := by
  obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hK
  · exact inscribedDiam2D_lowerTri N hN i j
  · exact inscribedDiam2D_upperTri N hN i j

/-- Every edge `e ∈ meshEdges (uniformTriMesh N hN)` has `edgeScale = 2 / ((2 + √2) N)`. -/
theorem edgeScale_uniformTriMesh {N : ℕ} (hN : 0 < N) {e : Set Vec2}
    (he : e ∈ meshEdges (uniformTriMesh N hN)) :
    edgeScale (uniformTriMesh N hN) e = 2 / ((2 + Real.sqrt 2) * N) :=
  edgeScale_eq_of_const_inscribedDiam2D he fun _ hK ↦
    inscribedDiam2D_of_mem_uniformTriMesh hN (incidentTriangles_subset hK)

/-- **Uniform shape regularity of `uniformTriMesh N hN`** with exact ratio `(2 + √2) / √2`,
derived directly from `FiniteElement.isConformingMesh_uniformTriMesh`. -/
theorem isShapeRegularMesh2D_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (uniformTriMesh N hN) ((2 + Real.sqrt 2) / Real.sqrt 2) := by
  have hreg := isShapeRegularMesh2D_of_isConformingMesh
    (FiniteElement.isConformingMesh_uniformTriMesh N hN)
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (2 + 2 * Real.sqrt 2) / 2 = (2 + Real.sqrt 2) / Real.sqrt 2 := by
    field_simp [hsqrt2.ne']
    rw [mul_add, mul_one, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), add_comm]
  rwa [heq] at hreg

/-- Whenever `0 < ε` and `2 * σ_reg * ε < 1`, `{FiniteElement.thinTriangle2D hε}` violates
`IsShapeRegularMesh2D · σ_reg`. -/
theorem not_isShapeRegularMesh2D_thinTriangle2D {σ_reg ε : ℝ} (hε : 0 < ε)
    (hsmall : 2 * σ_reg * ε < 1) :
    ¬ IsShapeRegularMesh2D {FiniteElement.thinTriangle2D hε} σ_reg := by
  rintro ⟨hσ_pos, hbound⟩
  have hsr := hbound _ (Finset.mem_singleton_self _)
  have hdiam := FiniteElement.diam_closedInterior_thinTriangle2D hε
  have h1_lt : 1 < Metric.diam (FiniteElement.thinTriangle2D hε).closedInterior := by
    rw [hdiam]; exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hε])
  have hrho : FiniteElement.simplexInradius (FiniteElement.thinTriangle2D hε) ≤ ε :=
    (FiniteElement.simplexInradius_le_simplexAltitude (FiniteElement.thinTriangle2D hε) 2).trans_eq
      (FiniteElement.simplexAltitude_thinTriangle2D_two hε)
  have hle := hsr.trans (mul_le_mul_of_nonneg_left hrho (by positivity))
  nlinarith

/-- **Non-tautology witness for shape regularity**: for every `σ_reg : ℝ`, there exists `ε > 0`
such that `{FiniteElement.thinTriangle2D hε}` fails `IsShapeRegularMesh2D · σ_reg`. -/
theorem exists_thinTriangle2D_not_isShapeRegularMesh2D (σ_reg : ℝ) :
    ∃ (ε : ℝ) (hε : 0 < ε), ¬ IsShapeRegularMesh2D {FiniteElement.thinTriangle2D hε} σ_reg := by
  let M := max σ_reg 1
  have hM : 1 ≤ M := le_max_right σ_reg 1
  let ε : ℝ := 1 / (4 * M)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, not_isShapeRegularMesh2D_thinTriangle2D hε ?_⟩
  rcases le_or_gt σ_reg 0 with hnonpos | hpos
  · nlinarith
  · have h1 : 2 * M * ε = 1 / 2 := by
      dsimp only [ε]; field_simp [show (M : ℝ) ≠ 0 by positivity]; ring
    nlinarith [le_max_left σ_reg 1]

end UniformMeshAndWitnesses

end NumericalAnalysis.DiscontinuousGalerkin

