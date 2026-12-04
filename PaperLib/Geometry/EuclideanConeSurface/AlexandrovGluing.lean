module

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cut-Locus Trees, Star-Unfolding Invariants, and Polyhedral Realization Invariance

This module provides definitions and unconditional geometric theorems for intrinsic convex
polyhedral spheres (`PolyhedralSurface.ConvexPolyhedralSphere`) and their realizations in
$\mathbb{R}^3$, including cut-locus tree decompositions, Aronov--O'Rourke star-unfolding
invariants, the $n = 3$ Gal'perin base case, concrete tetrahedron moduli witnesses, and realization
invariance under standard Lean axioms.

## Main definitions

- `PolyhedralSurface.CutLocusTreeStructure`: embedded finite geodesic-segment tree decomposition of
  `Metric.intrinsicCutLocus x`.
- `PolyhedralSurface.IsGenericStarBasepoint`: non-vertex basepoints joined to every vertex by a
  unique shortest geodesic segment.
- `PolyhedralSurface.StarUnfolding`, `PolyhedralSurface.StarUnfolding.sourceImg`,
  `PolyhedralSurface.StarUnfolding.vertexImg`, `PolyhedralSurface.StarUnfolding.sites`:
  Aronov--O'Rourke star-unfolding data and its source and vertex images.
- `PolyhedralSurface.orthogonalCornerTetrahedronBody`,
  `PolyhedralSurface.orthogonalCornerTetrahedronModuli`: concrete $3$-dimensional tetrahedron
  witness in `PolyhedronModuliSpace 4`.

## Main results

- **Unconditional base cases, invariants, and sharpness (under standard Lean axioms)**:
  - `PolyhedralSurface.isCongruentSet_convexHull_of_dist_eq`: finite point configurations in
    $\mathbb{R}^d$ with identical pairwise Euclidean distances span congruent convex hulls.
  - `PolyhedralSurface.not_forall_coneAngle_eq_two_pi`: no `ConvexPolyhedralSphere` is flat
    everywhere ($\theta_p = 2\pi$ for all $p$).
  - `PolyhedralSurface.StarUnfolding.injective_sourceImg`,
    `PolyhedralSurface.StarUnfolding.card_sites`,
    `PolyhedralSurface.StarUnfolding.image_openEnclosedRegion`,
    `PolyhedralSurface.StarUnfolding.exists_sourceImg_voronoiCell_and_dist_eq`, and
    `PolyhedralSurface.StarUnfolding.exists_reflex_vertex_of_five_le`: open-slit surjectivity,
    source-image cardinality, Voronoi distance attainment, and unavoidable reflex corners
    ($> \pi$) when `5 ≤ P.vertices.card`.
  - `PolyhedralSurface.galperin_closed_geodesic_empty_interior_three`: unconditional $n = 3$ base
    case of Gal'perin's theorem.
  - `PolyhedralSurface.coe_orthogonalCornerTetrahedronBody`,
    `PolyhedralSurface.mem_orthogonalCornerTetrahedronBody_iff`,
    `PolyhedralSurface.nonempty_interior_orthogonalCornerTetrahedronBody`,
    `PolyhedralSurface.isExtrinsicConvexPolyhedron_orthogonalCornerTetrahedronBody`,
    `PolyhedralSurface.extremePoints_orthogonalCornerTetrahedronBody`,
    `PolyhedralSurface.coe_orthogonalCornerTetrahedronModuli`, and
    `PolyhedralSurface.frontierArea_orthogonalCornerTetrahedronBody_pos`: tetrahedron witness with
    nonempty $3$-dimensional interior and strictly positive finite frontier area.
  - `PolyhedralSurface.RealizesPolyhedralSphere.of_isometryEquiv` and
    `PolyhedralSurface.RealizesPolyhedralSphere.of_affineIsometryEquiv`: intrinsic isometry and
    extrinsic congruence invariance of realization.

## References

- P. K. Agarwal, B. Aronov, J. O'Rourke, and C. A. Schevon, *Star unfolding of a polytope with
  applications*, SIAM J. Comput. 26 (1997), 1689--1713.
- A. D. Alexandrov, *Convex Polyhedra*, Springer-Verlag, Berlin, 2005 [Russian original 1950].
- B. Aronov and J. O'Rourke, *Nonoverlap of the star unfolding*, Discrete Comput. Geom. 8 (1992),
  219--250.
- G. A. Gal'perin, *Convex polyhedra without simple closed geodesics*, Regul. Chaotic Dyn. 8(1)
  (2003), 45--58.
-/

public section

universe u v

open Set Metric Topology BigOperators

namespace PolyhedralSurface

/-! ### 1. Unconditional Base Cases and Sharpness Under Standard Lean Axioms -/

/-- **Unconditional isometric-vertex congruence base case**: any two nonempty point families
`p, q : ι → EuclideanSpace ℝ (Fin d)` with equal pairwise distances span congruent convex hulls in
$\mathbb{R}^d$. -/
theorem isCongruentSet_convexHull_of_dist_eq {d : ℕ} {ι : Type*} [Nonempty ι]
    (p q : ι → EuclideanSpace ℝ (Fin d)) (hdist : ∀ i j : ι, dist (p i) (p j) = dist (q i) (q j)) :
    IsCongruentSet (convexHull ℝ (Set.range p)) (convexHull ℝ (Set.range q)) := by
  obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq p q hdist
  refine isCongruentSet_iff.mpr ⟨f, ?_⟩
  have hrange : f '' Set.range p = Set.range q := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hf i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, hf i⟩
  simpa [hrange] using f.toAffineMap.image_convexHull (Set.range p)

/-- **Sharpness of Gauss--Bonnet positive defect**: no `ConvexPolyhedralSphere` has everywhere-flat
cone angles $\theta_p = 2\pi$ (in contrast to flat Euclidean tori, which have zero total defect and
cannot bound a convex polyhedron in $\mathbb{R}^3$). -/
theorem not_forall_coneAngle_eq_two_pi (P : ConvexPolyhedralSphere.{u}) :
    ¬ ∀ p : P, P.coneAngle p = 2 * Real.pi := by
  intro hflat
  have hemp : P.vertices = ∅ := by
    ext p
    simp [P.mem_vertices_iff, hflat p]
  have hgb := P.sum_curvature_vertices
  rw [hemp, Finset.sum_empty] at hgb
  linarith [Real.pi_pos]

/-! ### 2. Auxiliary Structures for Cut-Locus Trees and Star-Unfoldings -/

/-- Embedded geodesic-segment tree decomposition of `Metric.intrinsicCutLocus x` on a
`ConvexPolyhedralSphere`: a finite subset `nodes : Finset P` equipped with an acyclic connected
graph `graph : SimpleGraph nodes` whose undirected edges are realized by pairwise interior-disjoint
shortest geodesic segments on `P` avoiding `nodes` in their open interiors and covering
`Metric.intrinsicCutLocus x`, containing `P.vertices \ {x}` with all degree-`≤ 1` leaves in
`P.vertices`. -/
structure CutLocusTreeStructure (P : ConvexPolyhedralSphere.{u}) (x : P) where
  /-- Finite node set (leaves and ramification points) of $C(x)$. -/
  nodes : Finset P
  /-- Tree adjacency graph on `nodes`. -/
  graph : SimpleGraph nodes
  /-- `graph` is a combinatorial tree. -/
  isTree : graph.IsTree
  /-- Every vertex of `P` other than `x` is a node of $C(x)$. -/
  vertices_diff_subset : (P.vertices : Set P) \ {x} ⊆ (nodes : Set P)
  /-- Every node with at most one neighbor in `graph` is a vertex of `P`. -/
  leaves_mem_vertices : ∀ u : nodes, {v : nodes | graph.Adj u v}.ncard ≤ 1 → u.1 ∈ P.vertices
  /-- Symmetric, interior-disjoint geodesic segment realization of every tree edge covering
  `Metric.intrinsicCutLocus x`. -/
  edgeSegments_cover : ∃ seg : ∀ u v : nodes, graph.Adj u v → (ℝ → P),
    (∀ (u v : nodes) (h : graph.Adj u v), TauCeti.IsGeodesicSegment (seg u v h) u.1 v.1) ∧
    (∀ (u v : nodes) (h : graph.Adj u v) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      seg v u h.symm t = seg u v h (1 - t)) ∧
    (∀ (u v : nodes) (h : graph.Adj u v), Disjoint (seg u v h '' Ioo 0 1) (nodes : Set P)) ∧
    (∀ (u₁ v₁ u₂ v₂ : nodes) (h₁ : graph.Adj u₁ v₁) (h₂ : graph.Adj u₂ v₂),
      ¬ Disjoint (seg u₁ v₁ h₁ '' Ioo 0 1) (seg u₂ v₂ h₂ '' Ioo 0 1) →
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) ∧
    Metric.intrinsicCutLocus x =
      (nodes : Set P) ∪ ⋃ (u : nodes) (v : nodes) (h : graph.Adj u v), seg u v h '' Icc 0 1

/-- A basepoint $x \in P$ is **star-unfolding generic** if $x \notin P.\mathrm{vertices}$ and every
vertex $v \in P.\mathrm{vertices}$ is joined to $x$ by a unique shortest geodesic segment. -/
def IsGenericStarBasepoint (P : ConvexPolyhedralSphere.{u}) (x : P) : Prop :=
  x ∉ P.vertices ∧ ∀ v ∈ P.vertices, ¬ Metric.HasMultipleGeodesics x v

theorem isGenericStarBasepoint_def (P : ConvexPolyhedralSphere.{u}) (x : P) :
    IsGenericStarBasepoint P x =
      (x ∉ P.vertices ∧ ∀ v ∈ P.vertices, ¬ Metric.HasMultipleGeodesics x v) := by
  rfl

@[grind =]
theorem isGenericStarBasepoint_iff {P : ConvexPolyhedralSphere.{u}} {x : P} :
    IsGenericStarBasepoint P x ↔
      x ∉ P.vertices ∧ ∀ v ∈ P.vertices, ¬ Metric.HasMultipleGeodesics x v := by
  rfl

/-- Complete Aronov--O'Rourke star-unfolding data of an intrinsic convex polyhedral sphere `P`
from a generic basepoint `x : P`: a positively oriented simple (not necessarily convex) planar
`2n`-gon `poly` (`n = P.vertices.card`) whose `2n` vertices alternate between `n` source images of
`x` and `n` vertex images of `P.vertices`, together with a continuous surjective developing map
`dev : poly.enclosedRegion → P` that restricts to an injective local isometry from the open Jordan
polygonal interior `poly.openEnclosedRegion` onto the slit complement
`(⋃ i, shortestArc i '' Icc 0 1)ᶜ`, glues each adjacent edge pair along `shortestArc i`, satisfies
the Voronoi intrinsic-distance law `dist (dev z) x = ⨅ i, dist z.1 (sourceImg i)`, and identifies
`Metric.intrinsicCutLocus x` inside `poly.openEnclosedRegion` with the planar Voronoi diagram of
the source images. -/
structure StarUnfolding (P : ConvexPolyhedralSphere.{u}) (x : P) where
  /-- Cyclic ordering of `P.vertices` around `x`. -/
  vertexOrder : Fin P.vertices.card ≃ P.vertices
  /-- Unique shortest geodesic segments on `P` from `x` to each vertex `(vertexOrder i).1`. -/
  shortestArc : Fin P.vertices.card → ℝ → P
  /-- Each `shortestArc i` is a global shortest geodesic segment from `x` to `(vertexOrder i).1`. -/
  isShortestArc : ∀ i : Fin P.vertices.card,
    TauCeti.IsGeodesicSegment (shortestArc i) x (vertexOrder i).1
  /-- Planar `2n`-gon bounding the unfolded star polygon $S_P(x) \subseteq \mathbb{R}^2$. -/
  poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * P.vertices.card)
  /-- `poly` is a simple (non-self-intersecting, possibly non-convex) planar polygon. -/
  isSimple : poly.IsSimple ℝ
  /-- Counterclockwise positive orientation of `poly` in `ℂ`. -/
  isPositivelyOriented : (poly.map EuclideanGeometry.planeToComplexL2).IsPositivelyOriented
  /-- Interior angle of `poly` at odd vertex `2i + 1` equals `P.coneAngle (vertexOrder i).1`. -/
  interiorAngle_vertex : ∀ i : Fin P.vertices.card,
    (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle
      ⟨2 * i.1 + 1, by omega⟩ = P.coneAngle (vertexOrder i).1
  /-- Interior angles of `poly` at the `n` even source vertices `2i` sum to `P.coneAngle x`. -/
  sum_interiorAngle_source :
    (∑ i : Fin P.vertices.card,
      (poly.map EuclideanGeometry.planeToComplexL2).interiorAngle
        ⟨2 * i.1, by omega⟩) = P.coneAngle x
  /-- Continuous developing map from the closed Jordan polygon `poly.enclosedRegion` onto `P`. -/
  dev : poly.enclosedRegion → P
  /-- Continuity of `dev` on the closed Jordan polygonal domain `poly.enclosedRegion`. -/
  continuous_dev : Continuous dev
  /-- Surjectivity of `dev` onto `P`. -/
  surjective_dev : Function.Surjective dev
  /-- `dev z` avoids the star cut locus `⋃ i, shortestArc i '' Icc 0 1` iff `z` lies in the open
  Jordan interior `poly.openEnclosedRegion`. -/
  preimage_compl_cuts :
    dev ⁻¹' (⋃ i : Fin P.vertices.card, shortestArc i '' Icc 0 1)ᶜ =
      {z : poly.enclosedRegion | z.1 ∈ poly.openEnclosedRegion}
  /-- Injectivity of `dev` on `poly.openEnclosedRegion`. -/
  injOn_openEnclosedRegion :
    Set.InjOn dev {z : poly.enclosedRegion | z.1 ∈ poly.openEnclosedRegion}
  /-- Local isometric property of `dev` on `poly.openEnclosedRegion`. -/
  locallyIsometric_openEnclosedRegion :
    ∀ z : poly.enclosedRegion, z.1 ∈ poly.openEnclosedRegion →
      ∃ r > 0, ∀ w₁ w₂ : poly.enclosedRegion,
        w₁.1 ∈ poly.openEnclosedRegion → w₂.1 ∈ poly.openEnclosedRegion →
        dist w₁.1 z.1 < r → dist w₂.1 z.1 < r →
        dist (dev w₁) (dev w₂) = dist w₁.1 w₂.1
  /-- Boundary gluing along even edge `2i` (`sourceImg i → vertexImg i`) via `shortestArc i t`. -/
  dev_evenEdge : ∀ (i : Fin P.vertices.card) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
    dev ⟨poly.edgePath ℝ ⟨2 * i.1, by omega⟩ t,
      Or.inr (Set.mem_iUnion.mpr ⟨⟨2 * i.1, by omega⟩, poly.edgePath_mem_edgeSet _ ht⟩)⟩ =
      shortestArc i t
  /-- Boundary gluing along odd edge `2i + 1` (`vertexImg i → sourceImg (finRotate n i)`) via
  `shortestArc i (1 - t)`. -/
  dev_oddEdge : ∀ (i : Fin P.vertices.card) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
    dev ⟨poly.edgePath ℝ ⟨2 * i.1 + 1, by omega⟩ t,
      Or.inr (Set.mem_iUnion.mpr ⟨⟨2 * i.1 + 1, by omega⟩, poly.edgePath_mem_edgeSet _ ht⟩)⟩ =
      shortestArc i (1 - t)
  /-- Intrinsic-to-planar Voronoi distance identity on `poly.enclosedRegion`. -/
  dist_dev_eq_ciInf : ∀ z : poly.enclosedRegion,
    dist (dev z) x = ⨅ i : Fin P.vertices.card, dist z.1 (poly ⟨2 * i.1, by omega⟩)
  /-- Voronoi characterization of `Metric.intrinsicCutLocus x` inside `poly.openEnclosedRegion`:
  `dev z ∈ Metric.intrinsicCutLocus x` iff `z` has at least two minimizing source images. -/
  cutLocus_preimage_openEnclosedRegion :
    {z : poly.enclosedRegion |
      z.1 ∈ poly.openEnclosedRegion ∧ dev z ∈ Metric.intrinsicCutLocus x} =
    {z : poly.enclosedRegion |
      z.1 ∈ poly.openEnclosedRegion ∧
      ∃ i₁ i₂ : Fin P.vertices.card, i₁ ≠ i₂ ∧
        z.1 ∈ Metric.voronoiCell
            (Set.range fun j : Fin P.vertices.card ↦ poly ⟨2 * j.1, by omega⟩)
            (poly ⟨2 * i₁.1, by omega⟩) ∩
          Metric.voronoiCell
            (Set.range fun j : Fin P.vertices.card ↦ poly ⟨2 * j.1, by omega⟩)
            (poly ⟨2 * i₂.1, by omega⟩)}

namespace StarUnfolding

variable {P : ConvexPolyhedralSphere.{u}} {x : P} (S : StarUnfolding P x)

/-- The `i`-th planar source image `poly ⟨2 * i.1, _⟩` of the basepoint `x`. -/
def sourceImg (i : Fin P.vertices.card) : EuclideanSpace ℝ (Fin 2) :=
  S.poly ⟨2 * i.1, by omega⟩

/-- The `i`-th planar vertex image `poly ⟨2 * i.1 + 1, _⟩` of `(S.vertexOrder i).1`. -/
def vertexImg (i : Fin P.vertices.card) : EuclideanSpace ℝ (Fin 2) :=
  S.poly ⟨2 * i.1 + 1, by omega⟩

/-- The `n` planar source images `S.sourceImg` are pairwise distinct. -/
theorem injective_sourceImg : Function.Injective S.sourceImg := by
  intro i j hij
  have hmap : (S.poly.map EuclideanGeometry.planeToComplexL2) ⟨2 * i.1, by omega⟩ =
      (S.poly.map EuclideanGeometry.planeToComplexL2) ⟨2 * j.1, by omega⟩ := by
    simpa [sourceImg] using congrArg EuclideanGeometry.planeToComplexL2 hij
  have hidx := S.isPositivelyOriented.isSimple.injective hmap
  have hval : 2 * i.1 = 2 * j.1 := congrArg Fin.val hidx
  exact Fin.ext (by omega)

/-- Finite set of the `P.vertices.card` planar source images of `x` on `S.poly.boundary ℝ`. -/
def sites : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.map ⟨S.sourceImg, S.injective_sourceImg⟩

/-- `S.sites` contains exactly `P.vertices.card` distinct planar source images on
`S.poly.boundary ℝ`. -/
theorem card_sites : S.sites.card = P.vertices.card ∧
    (S.sites : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S.poly.boundary ℝ := by
  refine ⟨by simp [sites], ?_⟩
  rintro _ hmem
  rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩
  exact S.poly.vertexSet_subset_boundary ℝ (S.poly.apply_mem_vertexSet _)

/-- **Exact slit-complement image**: `S.dev` maps the open Jordan polygonal interior
`S.poly.openEnclosedRegion` bijectively onto `(⋃ i, S.shortestArc i '' Icc 0 1)ᶜ`. -/
theorem image_openEnclosedRegion :
    S.dev '' {z : S.poly.enclosedRegion | z.1 ∈ S.poly.openEnclosedRegion} =
      (⋃ i : Fin P.vertices.card, S.shortestArc i '' Icc 0 1)ᶜ := by
  rw [← S.preimage_compl_cuts]
  exact S.surjective_dev.image_preimage _

/-- **Voronoi minimizer attainment**: every `z ∈ S.poly.enclosedRegion` belongs to the closed
planar Voronoi cell of at least one source image `S.sourceImg i₀` realizing
`dist (S.dev z) x = dist z.1 (S.sourceImg i₀)`. -/
theorem exists_sourceImg_voronoiCell_and_dist_eq (z : S.poly.enclosedRegion) :
    ∃ i₀ : Fin P.vertices.card,
      z.1 ∈ Metric.voronoiCell (Set.range S.sourceImg) (S.sourceImg i₀) ∧
      dist (S.dev z) x = dist z.1 (S.sourceImg i₀) := by
  have h3 := P.three_le_card_vertices
  have hne : (Finset.univ : Finset (Fin P.vertices.card)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.univ.exists_min_image (fun i : Fin P.vertices.card ↦ dist z.1 (S.sourceImg i)) hne
  refine ⟨i₀, ?_, ?_⟩
  · refine Metric.mem_voronoiCell_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hmin j (Finset.mem_univ j)
  · rw [S.dist_dev_eq_ciInf]
    change (⨅ i : Fin P.vertices.card, dist z.1 (S.sourceImg i)) = dist z.1 (S.sourceImg i₀)
    have : Nonempty (Fin P.vertices.card) := ⟨i₀⟩
    have hbdd : BddBelow (Set.range fun i : Fin P.vertices.card ↦ dist z.1 (S.sourceImg i)) :=
      ⟨0, by rintro _ ⟨j, rfl⟩; exact dist_nonneg⟩
    exact le_antisymm (ciInf_le hbdd i₀) (le_ciInf fun j ↦ hmin j (Finset.mem_univ j))

/-- **Non-convexity (reflex corner existence) for $n \ge 5$ vertices**: whenever
`5 ≤ P.vertices.card`, at least one vertex image `S.vertexImg i` of the star-unfolding `S.poly` has
strictly reflex interior angle `> π` (witnessing that star unfoldings are non-convex simple
polygons in general). -/
theorem exists_reflex_vertex_of_five_le (h5 : 5 ≤ P.vertices.card) :
    ∃ i : Fin P.vertices.card,
      Real.pi < (S.poly.map EuclideanGeometry.planeToComplexL2).interiorAngle
        ⟨2 * i.1 + 1, by omega⟩ := by
  by_contra hno
  push Not at hno
  have hcurv_ge : ∀ i : Fin P.vertices.card, Real.pi ≤ P.curvature (S.vertexOrder i).1 := by
    intro i
    have hi := hno i
    rw [S.interiorAngle_vertex i] at hi
    rw [ConvexPolyhedralSphere.curvature_def]
    linarith
  have hsum_ge : (P.vertices.card : ℝ) * Real.pi ≤
      ∑ i : Fin P.vertices.card, P.curvature (S.vertexOrder i).1 := by
    calc (P.vertices.card : ℝ) * Real.pi
      _ = ∑ _i : Fin P.vertices.card, Real.pi := by simp
      _ ≤ ∑ i : Fin P.vertices.card, P.curvature (S.vertexOrder i).1 :=
          Finset.sum_le_sum fun i _ ↦ hcurv_ge i
  have hsum_eq : (∑ i : Fin P.vertices.card, P.curvature (S.vertexOrder i).1) = 4 * Real.pi := by
    calc ∑ i : Fin P.vertices.card, P.curvature (S.vertexOrder i).1
      _ = ∑ v : P.vertices, P.curvature v.1 :=
          Equiv.sum_comp S.vertexOrder fun v : P.vertices ↦ P.curvature v.1
      _ = ∑ v ∈ P.vertices.attach, P.curvature v.1 := by rw [Finset.univ_eq_attach]
      _ = ∑ v ∈ P.vertices, P.curvature v := Finset.sum_attach P.vertices P.curvature
      _ = 4 * Real.pi := P.sum_curvature_vertices
  have h5_r : (5 : ℝ) ≤ P.vertices.card := by exact_mod_cast h5
  nlinarith [Real.pi_pos]

end StarUnfolding

/-! ### 3. Unconditional $n = 3$ Gal'perin Base Case and $3$-Dimensional Moduli Witness -/

/-- **Unconditional $n = 3$ base case of Gal'perin's theorem**: no $3$-vertex extrinsic convex
polyhedron realizes a convex polyhedral sphere carrying a vertex-free simple closed quasigeodesic,
so the locus in `PolyhedronModuliSpace 3` is empty (hence has empty interior under standard Lean
axioms alone). -/
theorem galperin_closed_geodesic_empty_interior_three :
    {K : PolyhedronModuliSpace 3 |
      ∃ (P : ConvexPolyhedralSphere.{0}) (Q : SimpleClosedQuasigeodesic P),
        RealizesPolyhedralSphere K.1 P ∧ Q.verticesOn = ∅} = ∅ := by
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro P Q hR hemp
  have hcard : P.vertices.card = 3 := by
    rw [realizesPolyhedralSphere_def] at hR
    rcases hR with ⟨_, e, himg, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hcard, _⟩
    · have hnc : Set.ncard ((K.1 : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ) =
          P.vertices.card := by
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
      exact hnc.symm.trans K.2.2
    · exact hcard.symm.trans K.2.2
  exact Q.not_verticesOn_empty_of_card_three hcard hemp

/-- The standard $3$-dimensional orthogonal corner tetrahedron
$\mathrm{conv}\{(0,0,0), (1,0,0), (0,1,0), (0,0,1)\}$ as a `ConvexBody` in $\mathbb{R}^3$. -/
noncomputable def orthogonalCornerTetrahedronBody : ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := convexHull ℝ (Set.range EuclideanGeometry.orthogonalCornerTetrahedronVertices)
  convex' := convex_convexHull ℝ _
  isCompact' := (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  nonempty' := (Set.range_nonempty _).convexHull

/-- Carrier set of `orthogonalCornerTetrahedronBody`. -/
theorem coe_orthogonalCornerTetrahedronBody :
    (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))) =
      convexHull ℝ (Set.range EuclideanGeometry.orthogonalCornerTetrahedronVertices) := by
  rfl

/-- Exact half-space characterization of `orthogonalCornerTetrahedronBody`:
$x \in \mathrm{conv}\{0, e_0, e_1, e_2\} \iff x_0, x_1, x_2 \ge 0 \land x_0 + x_1 + x_2 \le 1$. -/
theorem mem_orthogonalCornerTetrahedronBody_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 := by
  change x ∈ convexHull ℝ (Set.range EuclideanGeometry.orthogonalCornerTetrahedronVertices) ↔ _
  constructor
  · intro hx
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) |
        0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ 1} := by
      rintro y ⟨hy0, hy1, hy2, hys⟩ z ⟨hz0, hz1, hz2, hzs⟩ a b ha hb hab
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro ⟨hx0, hx1, hx2, hxs⟩
    let w : Fin 4 → ℝ := ![1 - x 0 - x 1 - x 2, x 0, x 1, x 2]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> linarith
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
      rw [Fin.sum_univ_four]
      simp [w]
      ring
    have hcomb : (Finset.univ : Finset (Fin 4)).centerMass w
        EuclideanGeometry.orthogonalCornerTetrahedronVertices = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fin.sum_univ_four]
      ext k
      fin_cases k <;> simp [w]
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull _ hw_nonneg (by linarith) fun i _ ↦ Set.mem_range_self i

/-- `orthogonalCornerTetrahedronBody` is a genuine $3$-dimensional convex body with nonempty
interior in $\mathbb{R}^3$ (witnessed by $(1/4, 1/4, 1/4)$). -/
theorem nonempty_interior_orthogonalCornerTetrahedronBody :
    (interior (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    ({y | (0 : ℝ) < y 0} ∩ {y | (0 : ℝ) < y 1}) ∩
      ({y | (0 : ℝ) < y 2} ∩ {y | y 0 + y 1 + y 2 < 1})
  have hc : ∀ k : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y k :=
    fun k ↦ (EuclideanSpace.proj k).continuous
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt continuous_const (hc 1))).inter
      ((isOpen_lt continuous_const (hc 2)).inter
        (isOpen_lt (((hc 0).add (hc 1)).add (hc 2)) continuous_const))
  have hU_sub : U ⊆ (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro y ⟨⟨h0, h1⟩, ⟨h2, hs⟩⟩
    exact mem_orthogonalCornerTetrahedronBody_iff.mpr ⟨h0.le, h1.le, h2.le, hs.le⟩
  refine ⟨!₂[1 / 4, 1 / 4, 1 / 4], mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩⟩
  simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- `orthogonalCornerTetrahedronBody` is an extrinsic convex polyhedron in $\mathbb{R}^3$. -/
theorem isExtrinsicConvexPolyhedron_orthogonalCornerTetrahedronBody :
    IsExtrinsicConvexPolyhedron orthogonalCornerTetrahedronBody := by
  refine isExtrinsicConvexPolyhedron_iff.mpr ⟨?_, ?_⟩
  · refine Convex.isPolytope_iff.mpr
      ⟨Finset.univ.image EuclideanGeometry.orthogonalCornerTetrahedronVertices, ?_⟩
    change convexHull ℝ _ =
      convexHull ℝ (Set.range EuclideanGeometry.orthogonalCornerTetrahedronVertices)
    simp [Finset.coe_image]
  · intro hcol
    have hv0_mem : EuclideanGeometry.orthogonalCornerTetrahedronVertices 0 ∈
        (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))) :=
      subset_convexHull ℝ _ (Set.mem_range_self 0)
    rcases (collinear_iff_of_mem hv0_mem).mp hcol with ⟨v, hv⟩
    rcases hv _ (subset_convexHull ℝ _ (Set.mem_range_self (1 : Fin 4))) with ⟨r1, hr1⟩
    rcases hv _ (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 4))) with ⟨r2, hr2⟩
    have h10 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) hr1
    have h11 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) hr1
    have h20 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) hr2
    have h21 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) hr2
    simp only [EuclideanGeometry.orthogonalCornerTetrahedronVertices_zero,
      EuclideanGeometry.orthogonalCornerTetrahedronVertices_one,
      EuclideanGeometry.orthogonalCornerTetrahedronVertices_two,
      vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21
    nlinarith

/-- The extreme points of `orthogonalCornerTetrahedronBody` are precisely its four vertices. -/
theorem extremePoints_orthogonalCornerTetrahedronBody :
    (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ =
      Set.range EuclideanGeometry.orthogonalCornerTetrahedronVertices := by
  refine subset_antisymm (extremePoints_convexHull_subset (𝕜 := ℝ)) ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), ?_⟩
  intro x hx y hy hmem
  rcases mem_orthogonalCornerTetrahedronBody_iff.mp hx with ⟨hx0, hx1, hx2, hxs⟩
  rcases mem_orthogonalCornerTetrahedronBody_iff.mp hy with ⟨hy0, hy1, hy2, hys⟩
  rcases hmem with ⟨a, b, ha, hb, hab, heq⟩
  have hc : ∀ k : Fin 3, a * x k + b * y k =
      EuclideanGeometry.orthogonalCornerTetrahedronVertices i k := fun k ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) heq
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  fin_cases i
  · simp only [Fin.zero_eta, EuclideanGeometry.orthogonalCornerTetrahedronVertices_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    ext k; fin_cases k <;> simp <;> nlinarith
  · simp only [Fin.mk_one, EuclideanGeometry.orthogonalCornerTetrahedronVertices_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    ext k; fin_cases k <;> simp <;> nlinarith
  · simp only [Fin.reduceFinMk, EuclideanGeometry.orthogonalCornerTetrahedronVertices_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    ext k; fin_cases k <;> simp <;> nlinarith
  · simp only [Fin.reduceFinMk, EuclideanGeometry.orthogonalCornerTetrahedronVertices_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    ext k; fin_cases k <;> simp <;> nlinarith

/-- Concrete $3$-dimensional tetrahedron witness in `PolyhedronModuliSpace 4`. -/
noncomputable def orthogonalCornerTetrahedronModuli : PolyhedronModuliSpace 4 :=
  ⟨orthogonalCornerTetrahedronBody,
    ⟨isExtrinsicConvexPolyhedron_orthogonalCornerTetrahedronBody, by
      rw [extremePoints_orthogonalCornerTetrahedronBody,
        Set.ncard_range_of_injective
          EuclideanGeometry.affineIndependent_orthogonalCornerTetrahedronVertices.injective,
        Nat.card_eq_fintype_card, Fintype.card_fin]⟩⟩

/-- Underlying convex body of `orthogonalCornerTetrahedronModuli`. -/
@[simp]
theorem coe_orthogonalCornerTetrahedronModuli :
    orthogonalCornerTetrahedronModuli.1 = orthogonalCornerTetrahedronBody := by
  rfl

/-- The frontier of `orthogonalCornerTetrahedronBody` has strictly positive finite
Euclidean-normalized $2$-dimensional Hausdorff surface area. -/
theorem frontierArea_orthogonalCornerTetrahedronBody_pos :
    0 < (MeasureTheory.Measure.euclideanHausdorffMeasure 2
      (frontier (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))))).toReal := by
  let xyEmbed : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun p ↦ !₂[p 0, p 1, 0]
  have hxy_iso : Isometry xyEmbed := Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist (xyEmbed p) (xyEmbed q) ^ 2 = dist p q ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [xyEmbed, Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (!₂[1 / 4, 1 / 4]) (1 / 8)
  have hB_sub : xyEmbed '' B ⊆
      frontier (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨p, hp, rfl⟩
    have hdist : dist p (!₂[1 / 4, 1 / 4]) < 1 / 8 := Metric.mem_ball.mp hp
    have hsq_lt : (p 0 - 1 / 4) ^ 2 + (p 1 - 1 / 4) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      have h1 : dist p (!₂[1 / 4, 1 / 4]) ^ 2 < (1 / 8 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := p) (y := (!₂[1 / 4, 1 / 4]))]) hdist
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.dist_eq, sq_abs] using h1
    have h0_lt : -(1 / 8 : ℝ) < p 0 - 1 / 4 ∧ p 0 - 1 / 4 < 1 / 8 := by
      constructor <;> nlinarith [sq_nonneg (p 1 - 1 / 4)]
    have h1_lt : -(1 / 8 : ℝ) < p 1 - 1 / 4 ∧ p 1 - 1 / 4 < 1 / 8 := by
      constructor <;> nlinarith [sq_nonneg (p 0 - 1 / 4)]
    refine ⟨subset_closure (mem_orthogonalCornerTetrahedronBody_iff.mpr ?_), ?_⟩
    · simp only [xyEmbed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
    · intro hint
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (xyEmbed p) hint
      let z : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, -(ε / 2)]
      have hz_ball : z ∈ Metric.ball (xyEmbed p) ε := by
        rw [Metric.mem_ball]
        have hsq : dist z (xyEmbed p) ^ 2 = (ε / 2) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
          simp [z, xyEmbed, abs_of_pos hε]
        have hd : dist z (xyEmbed p) = ε / 2 :=
          (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
        linarith
      have hz_mem := mem_orthogonalCornerTetrahedronBody_iff.mp (interior_subset (hball hz_ball))
      simp only [z, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz_mem
      linarith
  have hpos : 0 < MeasureTheory.Measure.euclideanHausdorffMeasure 2
      (frontier (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3)))) := by
    have hvol_pos : (0 : ENNReal) < MeasureTheory.volume B :=
      Metric.measure_ball_pos MeasureTheory.volume _ (by norm_num)
    calc (0 : ENNReal) < MeasureTheory.volume B := hvol_pos
      _ = MeasureTheory.Measure.euclideanHausdorffMeasure 2 B := by
            rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
      _ = MeasureTheory.Measure.euclideanHausdorffMeasure 2 (xyEmbed '' B) :=
            (hxy_iso.euclideanHausdorffMeasure_image B).symm
      _ ≤ MeasureTheory.Measure.euclideanHausdorffMeasure 2
            (frontier (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3)))) :=
            MeasureTheory.measure_mono hB_sub
  have hlt_top : MeasureTheory.Measure.euclideanHausdorffMeasure 2
      (frontier (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3)))) < ⊤ := by
    have hK_sub_ball : (orthogonalCornerTetrahedronBody : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
      intro x hx
      rw [Metric.mem_ball]
      rcases mem_orthogonalCornerTetrahedronBody_iff.mp hx with ⟨h0, h1, h2, hs⟩
      have hsq : dist x 0 ^ 2 < (3 : ℝ) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.zero_apply, Real.dist_eq, sub_zero, sq_abs]
        nlinarith
      nlinarith [dist_nonneg (x := x) (y := (0 : EuclideanSpace ℝ (Fin 3)))]
    have hmono := frontierArea_le_of_subset orthogonalCornerTetrahedronBody.convex
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 3)
      nonempty_interior_orthogonalCornerTetrahedronBody Metric.isBounded_ball hK_sub_ball
    have hfr_sub : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) ⊆
        frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 4 := by
      intro x hx
      refine ⟨hx, Metric.mem_ball.mpr ?_⟩
      have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 :=
        (closure_ball_subset_closedBall : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) ⊆
          Metric.closedBall 0 3) hx.1
      linarith [Metric.mem_closedBall.mp hcl]
    have hfin := Convex.euclideanHausdorffMeasure_frontier_inter_ball_lt_top
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 3) Metric.isOpen_ball
      (0 : EuclideanSpace ℝ (Fin 3)) (4 : ℝ)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hfin
    exact lt_of_le_of_lt (hmono.trans (MeasureTheory.measure_mono hfr_sub)) hfin
  exact ENNReal.toReal_pos hpos.ne' hlt_top.ne

/-- **Intrinsic isometry invariance of `RealizesPolyhedralSphere` (standard Lean axioms)**: if an
extrinsic convex polyhedron `K` realizes `P₁` and `f : P₁ ≃ᵢ P₂` is a global isometry, then `K`
also realizes `P₂` (in both the $3$-dimensional and doubly-covered planar regimes). -/
theorem RealizesPolyhedralSphere.of_isometryEquiv
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    {P₁ : ConvexPolyhedralSphere.{u}} {P₂ : ConvexPolyhedralSphere.{v}}
    (hR : RealizesPolyhedralSphere K P₁) (f : P₁ ≃ᵢ P₂) :
    RealizesPolyhedralSphere K P₂ := by
  have hverts : f.symm '' (P₂.vertices : Set P₂) = (P₁.vertices : Set P₁) := by
    ext p
    simp only [Set.mem_image, Finset.mem_coe, P₁.mem_vertices_iff, P₂.mem_vertices_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [P₂.isometryEquiv_coneAngle_eq f.symm q]
    · intro hp
      exact ⟨f p, by rwa [P₁.isometryEquiv_coneAngle_eq f p], f.symm_apply_apply p⟩
  rw [realizesPolyhedralSphere_def] at hR ⊢
  rcases hR with ⟨hint, e, hext, hlip, hgeo, hvar, harea⟩ |
      ⟨hdim, ι, K₂, hfr, hpoly, hint, himg, hcard, ⟨g⟩⟩
  · left
    refine ⟨hint, f.symm.toHomeomorph.trans e, ?_, ?_, ?_, ?_, ?_⟩
    · have him : (f.symm.toHomeomorph.trans e) '' (P₂.vertices : Set P₂) =
          e '' (P₁.vertices : Set P₁) := by
        change (e ∘ f.symm) '' (P₂.vertices : Set P₂) = e '' (P₁.vertices : Set P₁)
        rw [Set.image_comp, hverts]
      rw [him, hext]
    · intro x y
      simpa [f.symm.isometry.dist_eq] using hlip (f.symm x) (f.symm y)
    · intro x y γ hγ
      simpa [Function.comp, f.symm.isometry.dist_eq] using
        hgeo (f.symm x) (f.symm y) (f.symm ∘ γ) (hγ.comp_isometry f.symm.isometry)
    · intro x y σ hσ h0 h1
      simpa [f.symm.isometry.dist_eq] using hvar (f.symm x) (f.symm y) σ hσ h0 h1
    · rw [← P₁.surfaceArea_eq_of_isometryEquiv f, harea]
  · right
    have hcard_eq : P₂.vertices.card = P₁.vertices.card := by
      have hnc := congrArg Set.ncard hverts
      simpa [Set.ncard_image_of_injective _ f.symm.injective, Set.ncard_coe_finset] using hnc
    exact ⟨hdim, ι, K₂, hfr, hpoly, hint, himg, hcard.trans hcard_eq.symm, ⟨f.symm.trans g⟩⟩

/-- **Extrinsic congruence invariance of `RealizesPolyhedralSphere` (standard Lean axioms)**: if
`K₁` realizes `P` and `g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³` carries `K₁` onto `K₂`, then `K₂` also realizes `P`
(proving the converse direction of Cauchy--Alexandrov rigidity across both regimes). -/
theorem RealizesPolyhedralSphere.of_affineIsometryEquiv
    {K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hR : RealizesPolyhedralSphere K₁ P)
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hK : g '' (K₁ : Set (EuclideanSpace ℝ (Fin 3))) = (K₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    RealizesPolyhedralSphere K₂ P := by
  have hmap_combo : ∀ (a b : ℝ), a + b = 1 → ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 3),
      g (a • x₁ + b • x₂) = a • g x₁ + b • g x₂ := by
    intro a b hab x₁ x₂
    have ha : a = 1 - b := by linarith
    subst ha
    simpa [AffineMap.lineMap_apply_module] using g.toAffineMap.apply_lineMap x₁ x₂ b
  have hext_img : g '' ((K₁ : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ) =
      (K₂ : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ := by
    rw [← hK]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hmem
      have hmem' : x ∈ openSegment ℝ x₁ x₂ := by
        rcases hmem with ⟨a, b, ha, hb, hab, hcomb⟩
        exact ⟨a, b, ha, hb, hab, g.injective ((hmap_combo a b hab x₁ x₂).trans hcomb)⟩
      exact congrArg g (hx.2 hx₁ hx₂ hmem')
    · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      intro x₁ hx₁ x₂ hx₂ hmem
      have hmem' : g x ∈ openSegment ℝ (g x₁) (g x₂) := by
        rcases hmem with ⟨a, b, ha, hb, hab, rfl⟩
        exact ⟨a, b, ha, hb, hab, (hmap_combo a b hab x₁ x₂).symm⟩
      exact g.injective (hmin ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hmem')
  rw [realizesPolyhedralSphere_def] at hR ⊢
  rcases hR with ⟨hint, e, hext, hlip, hgeo, hvar, harea⟩ |
      ⟨hdim, ι, K_pl, hfr, hpoly, hint, himg, hcard, hiso⟩
  · left
    have hfr_img : g '' frontier (K₁ : Set (EuclideanSpace ℝ (Fin 3))) =
        frontier (K₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← hK]
      exact g.toHomeomorph.image_frontier (K₁ : Set (EuclideanSpace ℝ (Fin 3)))
    have hint₂ : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
      have himg_int : g '' interior (K₁ : Set (EuclideanSpace ℝ (Fin 3))) =
          interior (K₂ : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [← hK]
        exact g.toHomeomorph.image_interior (K₁ : Set (EuclideanSpace ℝ (Fin 3)))
      rw [← himg_int]
      exact hint.image g
    let gfr : frontier (K₁ : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ
        frontier (K₂ : Set (EuclideanSpace ℝ (Fin 3))) :=
      { toFun := fun z ↦ ⟨g z.1, hfr_img ▸ ⟨z.1, z.2, rfl⟩⟩
        invFun := fun z ↦ ⟨g.symm z.1, by
          have hz : z.1 ∈ g '' frontier (K₁ : Set (EuclideanSpace ℝ (Fin 3))) := hfr_img.symm ▸ z.2
          rcases hz with ⟨w, hw, hwz⟩
          simpa [← hwz] using hw⟩
        left_inv := fun z ↦ Subtype.ext (g.symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext (g.apply_symm_apply z.1)
        continuous_toFun := continuous_induced_rng.mpr (g.continuous.comp continuous_subtype_val)
        continuous_invFun :=
          continuous_induced_rng.mpr (g.symm.continuous.comp continuous_subtype_val) }
    refine ⟨hint₂, e.trans gfr, ?_, ?_, ?_, ?_, ?_⟩
    · have hval : Subtype.val '' ((e.trans gfr) '' (P.vertices : Set P)) =
          g '' (Subtype.val '' (e '' (P.vertices : Set P))) := by
        ext y
        simp only [Set.mem_image, Homeomorph.trans_apply, Subtype.exists, exists_and_right,
          exists_eq_right, gfr]
        constructor
        · rintro ⟨hy, p, hp, hpe⟩
          exact ⟨(e p).1, ⟨(e p).2, p, hp, rfl⟩, by simpa using congrArg Subtype.val hpe⟩
        · rintro ⟨w, ⟨hw, p, hp, hpe⟩, rfl⟩
          exact ⟨hfr_img ▸ ⟨w, hw, rfl⟩, p, hp, Subtype.ext (by simp [hpe])⟩
      rw [hval, hext, hext_img]
    · intro x y
      change dist (g (e x).1) (g (e y).1) ≤ dist x y
      rw [g.isometry.dist_eq]
      exact hlip x y
    · intro x y γ hγ
      have hev : eVariationOn (fun t ↦ g (e (γ t)).1) (Icc 0 1) =
          eVariationOn (fun t ↦ (e (γ t) : EuclideanSpace ℝ (Fin 3))) (Icc 0 1) := by
        simp only [eVariationOn, g.isometry.edist_eq]
      simpa [gfr] using hev.trans (hgeo x y γ hγ)
    · intro x y σ hσ h0 h1
      let σ₁ : ℝ → frontier (K₁ : Set (EuclideanSpace ℝ (Fin 3))) := fun t ↦ gfr.symm (σ t)
      have hσ₁_cont : ContinuousOn σ₁ (Icc 0 1) := gfr.symm.continuous.comp_continuousOn hσ
      have hσ₁_0 : σ₁ 0 = e x := by simp [σ₁, h0]
      have hσ₁_1 : σ₁ 1 = e y := by simp [σ₁, h1]
      have hev : eVariationOn (fun t ↦ (σ₁ t : EuclideanSpace ℝ (Fin 3))) (Icc 0 1) =
          eVariationOn (fun t ↦ (σ t : EuclideanSpace ℝ (Fin 3))) (Icc 0 1) := by
        change eVariationOn (fun t ↦ g.symm (σ t).1) (Icc 0 1) = _
        simp only [eVariationOn, g.symm.isometry.edist_eq]
      rw [← hev]
      exact hvar x y σ₁ hσ₁_cont hσ₁_0 hσ₁_1
    · rw [← hfr_img, g.isometry.euclideanHausdorffMeasure_image]
      exact harea
  · right
    have hdim₂ : Module.finrank ℝ
        (affineSpan ℝ (K₂ : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 := by
      rw [← hK]
      have hmap : (affineSpan ℝ (g '' (K₁ : Set (EuclideanSpace ℝ (Fin 3))))).direction =
          Submodule.map g.linearIsometryEquiv.toLinearMap
            (affineSpan ℝ (K₁ : Set (EuclideanSpace ℝ (Fin 3)))).direction := by
        change (affineSpan ℝ (g.toAffineMap '' (K₁ : Set (EuclideanSpace ℝ (Fin 3))))).direction = _
        rw [← AffineSubspace.map_span g.toAffineMap, AffineSubspace.map_direction]
        rfl
      rw [hmap, LinearEquiv.finrank_map_eq g.linearIsometryEquiv.toLinearEquiv, hdim]
    refine ⟨hdim₂, g.toAffineIsometry.comp ι, K_pl, hfr, hpoly, hint, ?_, ?_, hiso⟩
    · change (g ∘ ι) '' (K_pl : Set (EuclideanSpace ℝ (Fin 2))) = _
      rw [Set.image_comp, himg, hK]
    · rw [← hext_img, Set.ncard_image_of_injective _ g.injective, hcard]

end PolyhedralSurface
