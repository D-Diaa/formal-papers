/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Weak Galerkin Polytopal Partitions and Shape Regularity

Formalizes $d$-dimensional Weak Galerkin polytopal partitions (`WeakGalerkin.PolytopalPartition`)
on an open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) following Wang--Ye (2014), allowing
non-convex polygons/polyhedra, $180^\circ$ internal angles, hanging nodes, and arbitrarily short
edges via cellwise convex-polyhedral sub-decompositions; establishes derived mesh geometry,
integral additivity, Wang--Ye shape regularity (`IsShapeRegular`), and `ofConvexCells`; and
constructs the 2D uniform $N \times N$ anti-diagonal right-triangle partition
(`uniformDiagTriPartition`) of $(0, 1)^2$ with mesh size $\sqrt{2}/N$ and uniform shape regularity.

## Main declarations

* `WeakGalerkin.PolytopalPartition`, `PolytopalPartition.subPoly`,
  `PolytopalPartition.subPolyOpens`, `PolytopalPartition.subFacet`,
  `PolytopalPartition.cellDiam`, `PolytopalPartition.cellDiam_pos`,
  `PolytopalPartition.cellDiam_le_diam`, `PolytopalPartition.meshSize`,
  `PolytopalPartition.meshSize_pos`, `PolytopalPartition.cellDiam_le_meshSize`,
  `PolytopalPartition.meshSize_le_diam`, `PolytopalPartition.outNormal_int_neg`,
  `PolytopalPartition.sum_setIntegral_cell_eq`, `PolytopalPartition.sum_setIntegral_subPoly_eq`,
  `PolytopalPartition.face_hausdorff_lt_top`, `PolytopalPartition.IsShapeRegular`,
  `PolytopalPartition.ofConvexCells`
* `WeakGalerkin.unitSquareOpens`, `WeakGalerkin.DiagTriFace`,
  `WeakGalerkin.uniformDiagTriPartition`, `WeakGalerkin.cellDiam_uniformDiagTriPartition`,
  `WeakGalerkin.meshSize_uniformDiagTriPartition`,
  `WeakGalerkin.isShapeRegular_uniformDiagTriPartition`,
  `WeakGalerkin.exists_isShapeRegular_uniformDiagTriPartition`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace WeakGalerkin

/-! ### 1. Weak Galerkin Polytopal Partition -/

/-- A $d$-dimensional Weak Galerkin polytopal partition of $\Omega \subseteq \mathbb{R}^d$
($d \ge 1$), supporting general non-convex polygonal/polyhedral elements, $180^\circ$ internal
angles, hanging nodes, and arbitrarily short faces via a convex-polyhedral sub-decomposition. -/
structure PolytopalPartition (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Finite index type of mesh elements (cells). -/
  Cell : Type*
  /-- Finite index type of mesh faces (edges in 2D, facets in 3D). -/
  Face : Type*
  /-- Fintype instance on cells. -/
  [cellFintype : Fintype Cell]
  /-- Fintype instance on faces. -/
  [faceFintype : Fintype Face]
  /-- Nonemptiness of the cell index type. -/
  [cellNonempty : Nonempty Cell]
  /-- Positive ambient spatial dimension `d ≥ 1`. -/
  dim_pos : 0 < d
  /-- Open element domain `cell K ⊆ Ω`. -/
  cell : Cell → Opens (EuclideanSpace ℝ (Fin d))
  /-- Every cell is nonempty. -/
  cell_nonempty : ∀ K, (cell K : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  /-- Every cell is bounded. -/
  cell_isBounded : ∀ K, Bornology.IsBounded (cell K : Set (EuclideanSpace ℝ (Fin d)))
  /-- Every cell is an open subset of `Ω`. -/
  cell_le : ∀ K, cell K ≤ Ω
  /-- Distinct cells are pairwise disjoint. -/
  cell_pairwise_disjoint : Pairwise fun K L ↦
    Disjoint (cell K : Set (EuclideanSpace ℝ (Fin d))) (cell L : Set (EuclideanSpace ℝ (Fin d)))
  /-- The union of open cells has full Lebesgue measure in `Ω`. -/
  volume_sdiff_iUnion_cell :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ K, (cell K : Set (EuclideanSpace ℝ (Fin d)))) = 0
  /-- Finite index type of convex sub-polyhedra decomposing cell `K`. -/
  SubCell : Cell → Type*
  /-- Fintype instance on sub-cells of `K`. -/
  [subCellFintype : ∀ K, Fintype (SubCell K)]
  /-- Nonemptiness of sub-cells of `K`. -/
  [subCellNonempty : ∀ K, Nonempty (SubCell K)]
  /-- Finite index type of bounding half-spaces of sub-cell `(K, j)`. -/
  SubFacetIdx : ∀ K, SubCell K → Type*
  /-- Fintype instance on half-space indices of sub-cell `(K, j)`. -/
  [subFacetFintype : ∀ K j, Fintype (SubFacetIdx K j)]
  /-- Outward unit normal vector of the `i`-th half-space of sub-cell `(K, j)`. -/
  subNormal : ∀ K (j : SubCell K), SubFacetIdx K j → EuclideanSpace ℝ (Fin d)
  /-- Scalar threshold of the `i`-th half-space of sub-cell `(K, j)`. -/
  subOffset : ∀ K (j : SubCell K), SubFacetIdx K j → ℝ
  /-- Every sub-cell half-space normal has unit Euclidean norm. -/
  subNormal_norm : ∀ K j i, ‖subNormal K j i‖ = 1
  /-- Within each sub-cell `(K, j)`, the half-space unit normals are pairwise distinct. -/
  subNormal_pairwise_ne : ∀ K j, Pairwise fun i₁ i₂ ↦ subNormal K j i₁ ≠ subNormal K j i₂
  /-- Every open convex sub-polyhedron of `K` is nonempty. -/
  subPoly_nonempty : ∀ K j, (TauCeti.openPolyhedron (subNormal K j) (subOffset K j)).Nonempty
  /-- Every open convex sub-polyhedron of `K` is contained in `cell K`. -/
  subPoly_subset : ∀ K j,
    TauCeti.openPolyhedron (subNormal K j) (subOffset K j) ⊆ (cell K : Set _)
  /-- Distinct open convex sub-polyhedra of `K` are pairwise disjoint. -/
  subPoly_pairwise_disjoint : ∀ K, Pairwise fun j₁ j₂ ↦
    Disjoint (TauCeti.openPolyhedron (subNormal K j₁) (subOffset K j₁))
      (TauCeti.openPolyhedron (subNormal K j₂) (subOffset K j₂))
  /-- The open convex sub-polyhedra of `K` cover `cell K` up to Lebesgue measure zero. -/
  volume_cell_sdiff_subPoly : ∀ K,
    volume ((cell K : Set _) \ ⋃ j, TauCeti.openPolyhedron (subNormal K j) (subOffset K j)) = 0
  /-- Finite subset of internal sub-facets of cell `K` separating two sub-polyhedra inside `K`. -/
  internalSubFacets : ∀ K, Finset (Σ j : SubCell K, SubFacetIdx K j)
  /-- Partner involution pairing each internal sub-facet of `K` with its opposite side. -/
  internalPartner : ∀ K p, p ∈ internalSubFacets K → Σ j : SubCell K, SubFacetIdx K j
  /-- The partner of an internal sub-facet of `K` is again an internal sub-facet of `K`. -/
  internalPartner_mem : ∀ K p (hp : p ∈ internalSubFacets K),
    internalPartner K p hp ∈ internalSubFacets K
  /-- The internal sub-facet partner map is involutive. -/
  internalPartner_invol : ∀ K p (hp : p ∈ internalSubFacets K),
    internalPartner K (internalPartner K p hp) (internalPartner_mem K p hp) = p
  /-- Paired internal sub-facets belong to distinct sub-cells of `K`. -/
  internalPartner_subCell_ne : ∀ K p (hp : p ∈ internalSubFacets K),
    (internalPartner K p hp).1 ≠ p.1
  /-- Paired internal sub-facets have opposite outward unit normals. -/
  internalPartner_normal : ∀ K p (hp : p ∈ internalSubFacets K),
    subNormal K (internalPartner K p hp).1 (internalPartner K p hp).2 = -subNormal K p.1 p.2
  /-- Paired internal sub-facets coincide as subsets of `ℝ^d`. -/
  internalPartner_facet_eq : ∀ K p (hp : p ∈ internalSubFacets K),
    TauCeti.polyhedronFacet (subNormal K (internalPartner K p hp).1)
      (subOffset K (internalPartner K p hp).1) (internalPartner K p hp).2 =
    TauCeti.polyhedronFacet (subNormal K p.1) (subOffset K p.1) p.2
  /-- At `μHE[d - 1]`-a.e. point of an internal sub-facet of `K`, a ball in `cell K` has its two
  open half-balls inside `subPoly K p.1` and its partner sub-cell. -/
  internalSubFacet_ae_ball : ∀ K p (hp : p ∈ internalSubFacets K),
    ∀ᵐ x ∂(μHE[d - 1].restrict (TauCeti.polyhedronFacet (subNormal K p.1) (subOffset K p.1) p.2)),
      ∃ r > 0, Metric.ball x r ⊆ (cell K : Set _) ∧
        Metric.ball x r ∩ {y | ⟪y, subNormal K p.1 p.2⟫ < ⟪x, subNormal K p.1 p.2⟫} ⊆
          TauCeti.openPolyhedron (subNormal K p.1) (subOffset K p.1) ∧
        Metric.ball x r ∩ {y | ⟪y, subNormal K p.1 p.2⟫ > ⟪x, subNormal K p.1 p.2⟫} ⊆
          TauCeti.openPolyhedron (subNormal K (internalPartner K p hp).1)
            (subOffset K (internalPartner K p hp).1)
  /-- Closed bounded convex mesh face `face e ⊆ ℝ^d`. -/
  face : Face → Set (EuclideanSpace ℝ (Fin d))
  /-- Chosen unit normal vector to the affine hyperplane supporting `face e`. -/
  faceNormal : Face → EuclideanSpace ℝ (Fin d)
  /-- Scalar offset of the affine hyperplane supporting `face e`. -/
  faceOffset : Face → ℝ
  /-- Every `faceNormal e` has unit Euclidean norm. -/
  faceNormal_norm : ∀ e, ‖faceNormal e‖ = 1
  /-- Every `face e` lies inside `{x | ⟪x, faceNormal e⟫ = faceOffset e}`. -/
  face_subset_hyperplane : ∀ e, face e ⊆ {x | ⟪x, faceNormal e⟫ = faceOffset e}
  /-- Every mesh face is closed. -/
  face_isClosed : ∀ e, IsClosed (face e)
  /-- Every mesh face is bounded. -/
  face_isBounded : ∀ e, Bornology.IsBounded (face e)
  /-- Every mesh face is convex. -/
  face_convex : ∀ e, Convex ℝ (face e)
  /-- Every mesh face has strictly positive `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
  face_hausdorff_pos : ∀ e, 0 < μHE[d - 1] (face e)
  /-- Distinct mesh faces intersect in a `μHE[d - 1]`-null set. -/
  face_pairwise_null : Pairwise fun e₁ e₂ ↦ μHE[d - 1] (face e₁ ∩ face e₂) = 0
  /-- Finite set of mesh faces incident to cell `K`. -/
  cellFaces : Cell → Finset Face
  /-- Outward unit normal to `face e` with respect to cell `K`. -/
  outNormal : Cell → Face → EuclideanSpace ℝ (Fin d)
  /-- `outNormal K e` has unit Euclidean norm for every `e ∈ cellFaces K`. -/
  outNormal_norm : ∀ K, ∀ e ∈ cellFaces K, ‖outNormal K e‖ = 1
  /-- `outNormal K e` is parallel to `faceNormal e` for every `e ∈ cellFaces K`. -/
  outNormal_parallel : ∀ K, ∀ e ∈ cellFaces K,
    outNormal K e = faceNormal e ∨ outNormal K e = -faceNormal e
  /-- Distinct external sub-facets of cell `K` intersect in a `μHE[d - 1]`-null set. -/
  externalSubFacet_pairwise_null : ∀ K (p₁ p₂ : Σ j : SubCell K, SubFacetIdx K j),
    p₁ ∉ internalSubFacets K → p₂ ∉ internalSubFacets K → p₁ ≠ p₂ →
    μHE[d - 1] (TauCeti.polyhedronFacet (subNormal K p₁.1) (subOffset K p₁.1) p₁.2 ∩
      TauCeti.polyhedronFacet (subNormal K p₂.1) (subOffset K p₂.1) p₂.2) = 0
  /-- Every external sub-facet of `K` decomposes `μHE[d - 1]`-a.e. along incident mesh faces of `K`
  sharing its outward normal. -/
  externalSubFacet_ae_eq_biUnion : ∀ K (p : Σ j : SubCell K, SubFacetIdx K j),
    p ∉ internalSubFacets K →
    TauCeti.polyhedronFacet (subNormal K p.1) (subOffset K p.1) p.2 =ᵐ[μHE[d - 1]]
      ⋃ e ∈ {e : Face | e ∈ cellFaces K ∧ outNormal K e = subNormal K p.1 p.2},
        (face e ∩ TauCeti.polyhedronFacet (subNormal K p.1) (subOffset K p.1) p.2)
  /-- Every `e ∈ cellFaces K` decomposes `μHE[d - 1]`-a.e. along external sub-facets of `K` sharing
  its outward normal. -/
  face_ae_eq_biUnion_externalSubFacet : ∀ K, ∀ e ∈ cellFaces K,
    face e =ᵐ[μHE[d - 1]]
      ⋃ p ∈ {p : Σ j : SubCell K, SubFacetIdx K j |
          p ∉ internalSubFacets K ∧ subNormal K p.1 p.2 = outNormal K e},
        (face e ∩ TauCeti.polyhedronFacet (subNormal K p.1) (subOffset K p.1) p.2)
  /-- Finite set of interior mesh faces. -/
  intFaces : Finset Face
  /-- Finite set of domain-boundary mesh faces. -/
  bdryFaces : Finset Face
  /-- Interior and boundary faces are disjoint. -/
  disjoint_int_bdry : Disjoint intFaces bdryFaces
  /-- Interior and boundary faces partition `Face`. -/
  int_union_bdry : (intFaces : Set Face) ∪ (bdryFaces : Set Face) = Set.univ
  /-- Each interior face `e ∈ intFaces` is shared by two distinct cells `K ≠ L` with opposite
  outward normals and a `μHE[d - 1]`-a.e. two-sided half-ball neighborhood in `Ω`. -/
  intFaces_spec : ∀ e ∈ intFaces, ∃ K L : Cell, K ≠ L ∧
    (∀ M, e ∈ cellFaces M ↔ M = K ∨ M = L) ∧ outNormal L e = -outNormal K e ∧
    ∀ᵐ x ∂(μHE[d - 1].restrict (face e)),
      ∃ (jK : SubCell K) (jL : SubCell L) (r : ℝ), 0 < r ∧ Metric.ball x r ⊆ (Ω : Set _) ∧
        Metric.ball x r ∩ {y | ⟪y, outNormal K e⟫ < ⟪x, outNormal K e⟫} ⊆
          TauCeti.openPolyhedron (subNormal K jK) (subOffset K jK) ∧
        Metric.ball x r ∩ {y | ⟪y, outNormal K e⟫ > ⟪x, outNormal K e⟫} ⊆
          TauCeti.openPolyhedron (subNormal L jL) (subOffset L jL)
  /-- Each boundary face `e ∈ bdryFaces` belongs to `cellFaces K` for a unique cell `K`. -/
  bdryFaces_spec : ∀ e ∈ bdryFaces, ∃! K : Cell, e ∈ cellFaces K
  /-- Every boundary face lies inside `frontier Ω`. -/
  face_bdry_subset_frontier : ∀ e ∈ bdryFaces, face e ⊆ frontier (Ω : Set _)
  /-- `frontier Ω` agrees `μHE[d - 1]`-almost everywhere with the union of boundary faces. -/
  frontier_domain_ae_eq_biUnion_bdryFaces :
    frontier (Ω : Set _) =ᵐ[μHE[d - 1]] ⋃ e ∈ bdryFaces, face e

namespace PolytopalPartition

/-! ### 2. Derived Mesh Geometry, Integral Additivity, and Shape Regularity -/

section BasicAPI

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω)

attribute [instance] cellFintype faceFintype cellNonempty subCellFintype subCellNonempty
  subFacetFintype

/-- The `j`-th open convex sub-polyhedron of cell `K`. -/
def subPoly (K : T.Cell) (j : T.SubCell K) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.openPolyhedron (T.subNormal K j) (T.subOffset K j)

theorem subPoly_def (K : T.Cell) (j : T.SubCell K) :
    T.subPoly K j = TauCeti.openPolyhedron (T.subNormal K j) (T.subOffset K j) := rfl

@[simp, grind =] theorem mem_subPoly_iff {K : T.Cell} {j : T.SubCell K}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ T.subPoly K j ↔ ∀ i, ⟪x, T.subNormal K j i⟫ < T.subOffset K j i := Iff.rfl

/-- Every sub-polyhedron `T.subPoly K j` is open. -/
theorem isOpen_subPoly (K : T.Cell) (j : T.SubCell K) : IsOpen (T.subPoly K j) :=
  TauCeti.isOpen_openPolyhedron (T.subNormal K j) (T.subOffset K j)

/-- Every sub-polyhedron `T.subPoly K j` is convex. -/
theorem convex_subPoly (K : T.Cell) (j : T.SubCell K) : Convex ℝ (T.subPoly K j) :=
  TauCeti.convex_openPolyhedron (T.subNormal K j) (T.subOffset K j)

/-- Every sub-polyhedron `T.subPoly K j` is bounded. -/
theorem isBounded_subPoly (K : T.Cell) (j : T.SubCell K) : Bornology.IsBounded (T.subPoly K j) :=
  (T.cell_isBounded K).subset (T.subPoly_subset K j)

/-- Bundled `Opens` wrapper for `T.subPoly K j`. -/
def subPolyOpens (K : T.Cell) (j : T.SubCell K) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨T.subPoly K j, T.isOpen_subPoly K j⟩

@[simp, grind =] theorem coe_subPolyOpens (K : T.Cell) (j : T.SubCell K) :
    (T.subPolyOpens K j : Set (EuclideanSpace ℝ (Fin d))) = T.subPoly K j := rfl

/-- The `i`-th closed facet of sub-cell `(K, j)`. -/
def subFacet (K : T.Cell) (j : T.SubCell K) (i : T.SubFacetIdx K j) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.polyhedronFacet (T.subNormal K j) (T.subOffset K j) i

theorem subFacet_def (K : T.Cell) (j : T.SubCell K) (i : T.SubFacetIdx K j) :
    T.subFacet K j i = TauCeti.polyhedronFacet (T.subNormal K j) (T.subOffset K j) i := rfl

@[simp, grind =] theorem mem_subFacet_iff {K : T.Cell} {j : T.SubCell K}
    {i : T.SubFacetIdx K j} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ T.subFacet K j i ↔
      x ∈ frontier (T.subPoly K j) ∧ ⟪x, T.subNormal K j i⟫ = T.subOffset K j i := Iff.rfl

/-- Every sub-facet `T.subFacet K j i` has finite `(d - 1)`-dimensional Hausdorff measure. -/
theorem subFacet_hausdorff_lt_top (K : T.Cell) (j : T.SubCell K) (i : T.SubFacetIdx K j) :
    μHE[d - 1] (T.subFacet K j i) < ⊤ := by
  simpa [subFacet_def] using TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top
    (T.subNormal_norm K j) (T.subOffset K j) (T.isBounded_subPoly K j) i

/-- Every mesh face `T.face e` is compact. -/
theorem isCompact_face (e : T.Face) : IsCompact (T.face e) :=
  Metric.isCompact_of_isClosed_isBounded (T.face_isClosed e) (T.face_isBounded e)

/-- Every mesh face `T.face e` is Borel measurable. -/
theorem measurableSet_face (e : T.Face) : MeasurableSet (T.face e) :=
  (T.face_isClosed e).measurableSet

/-- Every mesh face has finite `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem face_hausdorff_lt_top (e : T.Face) : μHE[d - 1] (T.face e) < ⊤ := by
  obtain ⟨R, hR⟩ := (T.face_isBounded e).subset_closedBall 0
  refine (measure_mono (subset_inter hR (T.face_subset_hyperplane e))).trans_lt ?_
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, T.faceNormal e⟫ = T.faceOffset e} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [show d - 1 = finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 by simp,
    ← Measure.restrict_apply' hmeas,
    TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (T.faceNormal_norm e),
    Measure.map_apply (TauCeti.isometry_smul_add_coe (T.faceOffset e)).continuous.measurable
      measurableSet_closedBall]
  exact ((TauCeti.isometry_smul_add_coe (ν := T.faceNormal e) (T.faceOffset e)).isClosedEmbedding
    |>.isCompact_preimage (isCompact_closedBall 0 R)).measure_lt_top

/-- Every face belongs to either `T.intFaces` or `T.bdryFaces`. -/
theorem mem_intFaces_or_bdryFaces (e : T.Face) : e ∈ T.intFaces ∨ e ∈ T.bdryFaces := by
  have hmem : e ∈ (T.intFaces : Set T.Face) ∪ (T.bdryFaces : Set T.Face) := by
    rw [T.int_union_bdry]; trivial
  exact hmem

@[simp, grind =] theorem not_mem_intFaces_iff_mem_bdryFaces {e : T.Face} :
    e ∉ T.intFaces ↔ e ∈ T.bdryFaces :=
  ⟨fun h ↦ (T.mem_intFaces_or_bdryFaces e).resolve_left h,
   fun h hi ↦ Finset.disjoint_left.1 T.disjoint_int_bdry hi h⟩

@[simp, grind =] theorem not_mem_bdryFaces_iff_mem_intFaces {e : T.Face} :
    e ∉ T.bdryFaces ↔ e ∈ T.intFaces :=
  ⟨fun h ↦ (T.mem_intFaces_or_bdryFaces e).resolve_right h,
   fun h hb ↦ Finset.disjoint_left.1 T.disjoint_int_bdry h hb⟩

/-- On any face `e` shared by two distinct cells `K ≠ L`, the outward unit normals are opposite:
`T.outNormal L e = -T.outNormal K e`. -/
theorem outNormal_int_neg {e : T.Face} {K L : T.Cell} (hKL : K ≠ L)
    (hK : e ∈ T.cellFaces K) (hL : e ∈ T.cellFaces L) :
    T.outNormal L e = -T.outNormal K e := by
  have hor : e ∈ (T.intFaces : Set T.Face) ∪ (T.bdryFaces : Set T.Face) := by
    rw [T.int_union_bdry]; trivial
  have hi : e ∈ T.intFaces := hor.resolve_right fun hb ↦ by
    obtain ⟨_, -, huniq⟩ := T.bdryFaces_spec e hb
    exact hKL ((huniq K hK).trans (huniq L hL).symm)
  obtain ⟨_, _, _, hiff, hneg, -⟩ := T.intFaces_spec e hi
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    first | exact absurd rfl hKL | exact hneg | rw [hneg, neg_neg]

/-- Euclidean diameter `h_K = diam(cell K)` of mesh element `K`. -/
def cellDiam (K : T.Cell) : ℝ := Metric.diam (T.cell K : Set (EuclideanSpace ℝ (Fin d)))

theorem cellDiam_def (K : T.Cell) :
    T.cellDiam K = Metric.diam (T.cell K : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Every mesh cell has strictly positive diameter `0 < T.cellDiam K`. -/
theorem cellDiam_pos (K : T.Cell) : 0 < T.cellDiam K := by
  obtain ⟨x₀, hx₀⟩ := T.cell_nonempty K
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (T.cell K).isOpen x₀ hx₀
  let y₀ := x₀ + (r / 2) • (EuclideanSpace.single ⟨0, T.dim_pos⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d))
  have hdist : dist x₀ y₀ = r / 2 := by
    rw [dist_comm, dist_eq_norm, show y₀ - x₀ = (r / 2) • EuclideanSpace.single ⟨0, T.dim_pos⟩ 1
      by simp [y₀], norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hy₀ := hball (by rw [mem_ball, dist_comm, hdist]; exact half_lt_self hr)
  exact (half_pos hr).trans_le (hdist ▸ Metric.dist_le_diam_of_mem (T.cell_isBounded K) hx₀ hy₀)

/-- Every cell diameter is bounded by `Metric.diam Ω` when `Ω` is bounded. -/
theorem cellDiam_le_diam (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (K : T.Cell) : T.cellDiam K ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Metric.diam_mono (T.cell_le K) hΩ

/-- Global mesh size `h = max_{K ∈ Cell} cellDiam K`. -/
def meshSize : ℝ := Finset.univ.sup' Finset.univ_nonempty T.cellDiam

theorem meshSize_def : T.meshSize = Finset.univ.sup' Finset.univ_nonempty T.cellDiam := rfl

/-- Every cell diameter is bounded above by `T.meshSize`. -/
theorem cellDiam_le_meshSize (K : T.Cell) : T.cellDiam K ≤ T.meshSize :=
  Finset.le_sup' T.cellDiam (Finset.mem_univ K)

/-- The global mesh size is strictly positive: `0 < T.meshSize`. -/
theorem meshSize_pos : 0 < T.meshSize :=
  let ⟨K⟩ := T.cellNonempty; (T.cellDiam_pos K).trans_le (T.cellDiam_le_meshSize K)

/-- When `Ω` is bounded, `T.meshSize ≤ Metric.diam Ω`. -/
theorem meshSize_le_diam (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    T.meshSize ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  Finset.sup'_le _ _ fun K _ ↦ T.cellDiam_le_diam hΩ K

private lemma setIntegral_biUnion_finset_disjoint {α ι : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι)
    {f : ι → Set α} (hmeas : ∀ i ∈ s, MeasurableSet (f i)) (hdisj : (s : Set ι).PairwiseDisjoint f)
    {g : α → E} (hg : ∀ i ∈ s, IntegrableOn g (f i) μ) :
    ∫ x in ⋃ i ∈ s, f i, g x ∂μ = ∑ i ∈ s, ∫ x in f i, g x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hds : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.2 fun i hi ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union hds (s.measurableSet_biUnion fun i hi ↦
        hmeas i (Finset.mem_insert_of_mem hi)) (hg a (Finset.mem_insert_self a s))
        (integrableOn_finset_iUnion.2 fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.subset_insert a s))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- Cellwise additivity of Bochner integrals over `Ω`: for any `g` integrable on `Ω`,
`∫ x in Ω, g x = ∑ K, ∫ x in T.cell K, g x`. -/
theorem sum_setIntegral_cell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : IntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x =
      ∑ K : T.Cell, ∫ x in (T.cell K : Set (EuclideanSpace ℝ (Fin d))), g x := by
  have hae : (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      ⋃ K ∈ (Finset.univ : Finset T.Cell), (T.cell K : Set (EuclideanSpace ℝ (Fin d))) := by
    simp only [Finset.mem_univ, iUnion_true]
    exact ae_eq_set.2 ⟨T.volume_sdiff_iUnion_cell,
      by rw [sdiff_eq_empty.2 (iUnion_subset fun K ↦ T.cell_le K), measure_empty]⟩
  rw [setIntegral_congr_set hae,
    setIntegral_biUnion_finset_disjoint Finset.univ (fun K _ ↦ (T.cell K).isOpen.measurableSet)
      (fun _ _ _ _ hKL ↦ T.cell_pairwise_disjoint hKL) (fun K _ ↦ hg.mono_set (T.cell_le K))]

/-- Sub-polyhedron additivity of Bochner integrals over `T.cell K`: for any `g` integrable on
`T.cell K`, `∫ x in T.cell K, g x = ∑ j, ∫ x in T.subPoly K j, g x`. -/
theorem sum_setIntegral_subPoly_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : T.Cell) {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : IntegrableOn g (T.cell K : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (T.cell K : Set (EuclideanSpace ℝ (Fin d))), g x =
      ∑ j : T.SubCell K, ∫ x in T.subPoly K j, g x := by
  have hae : (T.cell K : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      ⋃ j ∈ (Finset.univ : Finset (T.SubCell K)), T.subPoly K j := by
    simp only [Finset.mem_univ, iUnion_true, subPoly_def]
    exact ae_eq_set.2 ⟨T.volume_cell_sdiff_subPoly K,
      by rw [sdiff_eq_empty.2 (iUnion_subset fun j ↦ T.subPoly_subset K j), measure_empty]⟩
  rw [setIntegral_congr_set hae,
    setIntegral_biUnion_finset_disjoint Finset.univ
      (fun j _ ↦ (T.isOpen_subPoly K j).measurableSet)
      (fun _ _ _ _ hj ↦ T.subPoly_pairwise_disjoint K hj)
      (fun j _ ↦ hg.mono_set (T.subPoly_subset K j))]

/-- Wang--Ye shape-regularity condition with combinatorial bound `N_sub` and inscribed-ball /
internal-interface ratio `ρ₀ ∈ (0, 1]`. -/
def IsShapeRegular (N_sub : ℕ) (ρ₀ : ℝ) : Prop :=
  0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ (∀ K, Fintype.card (T.SubCell K) ≤ N_sub) ∧
    (∀ K, (T.cellFaces K).card ≤ N_sub) ∧ (∀ K j, Fintype.card (T.SubFacetIdx K j) ≤ N_sub) ∧
    (∀ K j, ∃ x₀, Metric.ball x₀ (ρ₀ * T.cellDiam K) ⊆ T.subPoly K j) ∧
    (∀ K (j₁ j₂ : T.SubCell K), Relation.ReflTransGen
      (fun a b ↦ ∃ p, ∃ hp : p ∈ T.internalSubFacets K, p.1 = a ∧
        (T.internalPartner K p hp).1 = b ∧
        (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K p.1 p.2)) j₁ j₂)

theorem isShapeRegular_def (N_sub : ℕ) (ρ₀ : ℝ) :
    T.IsShapeRegular N_sub ρ₀ =
      (0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ (∀ K, Fintype.card (T.SubCell K) ≤ N_sub) ∧
        (∀ K, (T.cellFaces K).card ≤ N_sub) ∧ (∀ K j, Fintype.card (T.SubFacetIdx K j) ≤ N_sub) ∧
        (∀ K j, ∃ x₀, Metric.ball x₀ (ρ₀ * T.cellDiam K) ⊆ T.subPoly K j) ∧
        (∀ K (j₁ j₂ : T.SubCell K), Relation.ReflTransGen
          (fun a b ↦ ∃ p, ∃ hp : p ∈ T.internalSubFacets K, p.1 = a ∧
            (T.internalPartner K p hp).1 = b ∧
            (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K p.1 p.2)) j₁ j₂)) :=
  rfl

@[simp, grind =] theorem isShapeRegular_iff {N_sub : ℕ} {ρ₀ : ℝ} :
    T.IsShapeRegular N_sub ρ₀ ↔
      0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ (∀ K, Fintype.card (T.SubCell K) ≤ N_sub) ∧
        (∀ K, (T.cellFaces K).card ≤ N_sub) ∧ (∀ K j, Fintype.card (T.SubFacetIdx K j) ≤ N_sub) ∧
        (∀ K j, ∃ x₀, Metric.ball x₀ (ρ₀ * T.cellDiam K) ⊆ T.subPoly K j) ∧
        (∀ K (j₁ j₂ : T.SubCell K), Relation.ReflTransGen
          (fun a b ↦ ∃ p, ∃ hp : p ∈ T.internalSubFacets K, p.1 = a ∧
            (T.internalPartner K p hp).1 = b ∧
            (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K p.1 p.2)) j₁ j₂) :=
  Iff.rfl

end BasicAPI

/-! ### 3. Ergonomic Constructor for Partitions into Single Convex Polyhedra -/

section OfConvexCells

private lemma openPolyhedronFacet_of_notMem_ridgeLocus {d : ℕ} {ι : Type*}
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {i : ι} {y : EuclideanSpace ℝ (Fin d)}
    (hf : y ∈ TauCeti.polyhedronFacet ν c i) (hnr : y ∉ TauCeti.polyhedronRidgeLocus ν c) :
    y ∈ TauCeti.openPolyhedronFacet ν c i :=
  ⟨hf.1, hf.2, fun l hli ↦ lt_of_le_of_ne
    (TauCeti.closure_openPolyhedron_subset_closedPolyhedron ν c (frontier_subset_closure hf.1) l)
    fun heq ↦ hnr (TauCeti.mem_polyhedronRidgeLocus_iff.2 ⟨i, l, hli, hf, heq⟩)⟩

private lemma int_spec_of_disjoint_openPolyhedra {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ιK ιL : Type*} [Finite ιK] [Finite ιL]
    {νK : ιK → EuclideanSpace ℝ (Fin d)} {cK : ιK → ℝ}
    {νL : ιL → EuclideanSpace ℝ (Fin d)} {cL : ιL → ℝ}
    (hνK : ∀ i, ‖νK i‖ = 1) (hdistK : Pairwise fun i₁ i₂ ↦ νK i₁ ≠ νK i₂)
    (hνL : ∀ i, ‖νL i‖ = 1) (hdistL : Pairwise fun i₁ i₂ ↦ νL i₁ ≠ νL i₂)
    (hdisj : Disjoint (TauCeti.openPolyhedron νK cK) (TauCeti.openPolyhedron νL cL))
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF_meas : MeasurableSet F) (hF_pos : 0 < μHE[d - 1] F)
    (hF_sdiff : μHE[d - 1] (F \ (Ω : Set _)) = 0) {nF nK nL : EuclideanSpace ℝ (Fin d)}
    (hparK : nK = nF ∨ nK = -nF) (hparL : nL = nF ∨ nL = -nF)
    {iK : ιK} (hnK : nK = νK iK) (hsubK : F ⊆ TauCeti.polyhedronFacet νK cK iK)
    {iL : ιL} (hnL : nL = νL iL) (hsubL : F ⊆ TauCeti.polyhedronFacet νL cL iL) :
    nL = -nK ∧ ∀ᵐ x ∂(μHE[d - 1].restrict F), ∃ r > 0, Metric.ball x r ⊆ (Ω : Set _) ∧
      Metric.ball x r ∩ {y | ⟪y, nK⟫ < ⟪x, nK⟫} ⊆ TauCeti.openPolyhedron νK cK ∧
      Metric.ball x r ∩ {y | ⟪y, nK⟫ > ⟪x, nK⟫} ⊆ TauCeti.openPolyhedron νL cL := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  have hRnull : μHE[d - 1] (TauCeti.polyhedronRidgeLocus νK cK ∪
      TauCeti.polyhedronRidgeLocus νL cL) = 0 := measure_union_null
    (hdim ▸ TauCeti.euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hνK hdistK cK)
    (hdim ▸ TauCeti.euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hνL hdistL cL)
  have hneg : nL = -nK := by
    have hne : nL ≠ nK := fun hEq ↦ by
      obtain ⟨y, hyF, hy_nr⟩ := not_subset.1 fun hsub ↦
        hF_pos.ne' (measure_mono_null hsub hRnull)
      obtain ⟨δ₁, hδ₁, hballK, -⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace hνK cK
        (openPolyhedronFacet_of_notMem_ridgeLocus (hsubK hyF) fun h ↦ hy_nr (Or.inl h))
      obtain ⟨δ₂, hδ₂, hballL, -⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace hνL cL
        (openPolyhedronFacet_of_notMem_ridgeLocus (hsubL hyF) fun h ↦ hy_nr (Or.inr h))
      have hνEq : νL iL = νK iK := hnL.symm.trans (hEq.trans hnK)
      let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
      let z := y - (δ / 2) • νK iK
      have hz_lt : ⟪z, νK iK⟫ < ⟪y, νK iK⟫ := by
        simp only [z, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνK iK]
        linarith
      have hz_ball {δ' : ℝ} (hle : δ ≤ δ') : z ∈ ball y δ' := by
        rw [mem_ball, dist_eq_norm, show z - y = -((δ / 2) • νK iK) by simp [z],
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hνK iK, mul_one]
        exact (half_lt_self hδ).trans_le hle
      have hcK : ⟪y, νK iK⟫ = cK iK := (hsubK hyF).2
      have hcL : ⟪y, νL iL⟫ = cL iL := (hsubL hyF).2
      exact hdisj.le_bot
        ⟨(hballK.symm.subset ⟨hcK ▸ hz_lt, hz_ball (min_le_left _ _)⟩).1,
         (hballL.symm.subset ⟨by change ⟪z, νL iL⟫ < cL iL; rwa [← hcL, hνEq],
           hz_ball (min_le_right _ _)⟩).1⟩
    rcases hparK with hKp | hKn <;> rcases hparL with hLp | hLn <;>
      first | exact absurd (hLp.trans hKp.symm) hne | rw [hLn, hKp] |
        rw [hLp, hKn, neg_neg] | exact absurd (hLn.trans hKn.symm) hne
  refine ⟨hneg, ?_⟩
  set Bad := (F \ (Ω : Set _)) ∪ (TauCeti.polyhedronRidgeLocus νK cK ∪
    TauCeti.polyhedronRidgeLocus νL cL)
  have hBad_null : (μHE[d - 1].restrict F) Bad = 0 :=
    le_antisymm ((Measure.restrict_apply_le F Bad).trans_eq (measure_union_null hF_sdiff hRnull))
      zero_le
  filter_upwards [ae_restrict_mem hF_meas, measure_eq_zero_iff_ae_notMem.1 hBad_null]
    with x hxF hx_not
  have hxΩ : x ∈ (Ω : Set _) := by_contra fun hnot ↦ hx_not (Or.inl ⟨hxF, hnot⟩)
  obtain ⟨δ₀, hδ₀, hballΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
  obtain ⟨δ₁, hδ₁, hballK, -⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace hνK cK
    (openPolyhedronFacet_of_notMem_ridgeLocus (hsubK hxF) fun h ↦ hx_not (Or.inr (Or.inl h)))
  obtain ⟨δ₂, hδ₂, hballL, -⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace hνL cL
    (openPolyhedronFacet_of_notMem_ridgeLocus (hsubL hxF) fun h ↦ hx_not (Or.inr (Or.inr h)))
  have hcK : ⟪x, νK iK⟫ = cK iK := (hsubK hxF).2
  have hcL : ⟪x, νL iL⟫ = cL iL := (hsubL hxF).2
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂),
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballΩ,
    fun y ⟨hy_b, hy_lt⟩ ↦ (hballK.symm.subset ⟨by
      change ⟪y, νK iK⟫ < cK iK; change ⟪y, nK⟫ < ⟪x, nK⟫ at hy_lt; rwa [← hcK, ← hnK],
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy_b⟩).1,
    fun y ⟨hy_b, hy_gt⟩ ↦ (hballL.symm.subset ⟨by
      change ⟪y, νL iL⟫ < cL iL; change ⟪x, nK⟫ < ⟪y, nK⟫ at hy_gt
      rw [← hcL, hnL.symm.trans hneg, inner_neg_right, inner_neg_right, neg_lt_neg_iff]
      exact hy_gt,
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy_b⟩).1⟩

/-- Construct a `PolytopalPartition d Ω` directly from single convex polyhedral cells
`openPolyhedron (ν K) (c K)` (`SubCell K = PUnit`, `internalSubFacets K = ∅`), automatically
discharging all sub-cell, ridge-nullity, external sub-facet, opposite-normal, and two-sided
interior half-ball obligations. -/
def ofConvexCells {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Cell Face : Type*) [Fintype Cell] [Fintype Face] [Nonempty Cell]
    (dim_pos : 0 < d) (FacetIdx : Cell → Type*) [∀ K, Fintype (FacetIdx K)]
    (ν : ∀ K, FacetIdx K → EuclideanSpace ℝ (Fin d)) (c : ∀ K, FacetIdx K → ℝ)
    (hν_norm : ∀ K i, ‖ν K i‖ = 1) (hν_ne : ∀ K, Pairwise fun i₁ i₂ ↦ ν K i₁ ≠ ν K i₂)
    (hcell_nonempty : ∀ K, (TauCeti.openPolyhedron (ν K) (c K)).Nonempty)
    (hcell_isBounded : ∀ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν K) (c K)))
    (hcell_subset : ∀ K, TauCeti.openPolyhedron (ν K) (c K) ⊆ (Ω : Set _))
    (hcell_disjoint : Pairwise fun K L ↦
      Disjoint (TauCeti.openPolyhedron (ν K) (c K)) (TauCeti.openPolyhedron (ν L) (c L)))
    (hvol_sdiff : volume ((Ω : Set _) \ ⋃ K, TauCeti.openPolyhedron (ν K) (c K)) = 0)
    (face : Face → Set (EuclideanSpace ℝ (Fin d)))
    (faceNormal : Face → EuclideanSpace ℝ (Fin d)) (faceOffset : Face → ℝ)
    (hfaceNormal_norm : ∀ e, ‖faceNormal e‖ = 1)
    (hface_hyperplane : ∀ e, face e ⊆ {x | ⟪x, faceNormal e⟫ = faceOffset e})
    (hface_isClosed : ∀ e, IsClosed (face e)) (hface_isBounded : ∀ e, Bornology.IsBounded (face e))
    (hface_convex : ∀ e, Convex ℝ (face e)) (hface_pos : ∀ e, 0 < μHE[d - 1] (face e))
    (hface_pairwise_null : Pairwise fun e₁ e₂ ↦ μHE[d - 1] (face e₁ ∩ face e₂) = 0)
    (cellFaces : Cell → Finset Face) (outNormal : Cell → Face → EuclideanSpace ℝ (Fin d))
    (houtNormal_parallel : ∀ K, ∀ e ∈ cellFaces K,
      outNormal K e = faceNormal e ∨ outNormal K e = -faceNormal e)
    (hface_sub_facet : ∀ K, ∀ e ∈ cellFaces K,
      ∃ i : FacetIdx K, outNormal K e = ν K i ∧ face e ⊆ TauCeti.polyhedronFacet (ν K) (c K) i)
    (hfacet_cover : ∀ K (i : FacetIdx K),
      μHE[d - 1] (TauCeti.polyhedronFacet (ν K) (c K) i \ ⋃ e ∈ cellFaces K, face e) = 0)
    (intFaces bdryFaces : Finset Face) (hdisjoint_int_bdry : Disjoint intFaces bdryFaces)
    (hint_union_bdry : (intFaces : Set Face) ∪ (bdryFaces : Set Face) = Set.univ)
    (hintFaces_cells : ∀ e ∈ intFaces, ∃ K L : Cell, K ≠ L ∧
      ∀ M, e ∈ cellFaces M ↔ M = K ∨ M = L)
    (hintFaces_ae_mem : ∀ e ∈ intFaces, μHE[d - 1] (face e \ (Ω : Set _)) = 0)
    (hbdryFaces_cells : ∀ e ∈ bdryFaces, ∃! K : Cell, e ∈ cellFaces K)
    (hbdryFaces_sub_frontier : ∀ e ∈ bdryFaces, face e ⊆ frontier (Ω : Set _))
    (hfrontier_ae_eq : frontier (Ω : Set _) =ᵐ[μHE[d - 1]] ⋃ e ∈ bdryFaces, face e) :
    PolytopalPartition d Ω where
  Cell := Cell; Face := Face; dim_pos := dim_pos
  cell K := ⟨TauCeti.openPolyhedron (ν K) (c K), TauCeti.isOpen_openPolyhedron (ν K) (c K)⟩
  cell_nonempty := hcell_nonempty; cell_isBounded := hcell_isBounded
  cell_le := hcell_subset; cell_pairwise_disjoint := hcell_disjoint
  volume_sdiff_iUnion_cell := hvol_sdiff; SubCell _ := (PUnit : Type); SubFacetIdx K _ := FacetIdx K
  subNormal K _ := ν K; subOffset K _ := c K
  subNormal_norm K _ := hν_norm K; subNormal_pairwise_ne K _ := hν_ne K
  subPoly_nonempty K _ := hcell_nonempty K; subPoly_subset _ _ := subset_rfl
  subPoly_pairwise_disjoint _ j₁ j₂ hj := (hj (Subsingleton.elim j₁ j₂)).elim
  volume_cell_sdiff_subPoly K := by
    change volume (TauCeti.openPolyhedron (ν K) (c K) \ _) = 0
    rw [iUnion_const, sdiff_self, measure_empty]
  internalSubFacets _ := ∅; internalPartner _ p hp := (Finset.notMem_empty p hp).elim
  internalPartner_mem _ p hp := (Finset.notMem_empty p hp).elim
  internalPartner_invol _ p hp := (Finset.notMem_empty p hp).elim
  internalPartner_subCell_ne _ p hp := (Finset.notMem_empty p hp).elim
  internalPartner_normal _ p hp := (Finset.notMem_empty p hp).elim
  internalPartner_facet_eq _ p hp := (Finset.notMem_empty p hp).elim
  internalSubFacet_ae_ball _ p hp := (Finset.notMem_empty p hp).elim
  face := face; faceNormal := faceNormal; faceOffset := faceOffset
  faceNormal_norm := hfaceNormal_norm; face_subset_hyperplane := hface_hyperplane
  face_isClosed := hface_isClosed; face_isBounded := hface_isBounded
  face_convex := hface_convex; face_hausdorff_pos := hface_pos
  face_pairwise_null := hface_pairwise_null; cellFaces := cellFaces; outNormal := outNormal
  outNormal_norm K e he := by
    rcases houtNormal_parallel K e he with h | h <;> simp [h, hfaceNormal_norm e]
  outNormal_parallel := houtNormal_parallel
  externalSubFacet_pairwise_null K p₁ p₂ _ _ hp := by
    have hi : p₁.2 ≠ p₂.2 := fun h ↦ hp (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h))
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
    refine measure_mono_null (t := TauCeti.polyhedronRidge (ν K) (c K) p₁.2 p₂.2)
      (fun x ⟨hx₁, hx₂⟩ ↦ TauCeti.mem_polyhedronRidge_iff.2 ⟨hx₁, hx₂.2⟩) ?_
    exact hdim ▸ TauCeti.euclideanHausdorffMeasure_polyhedronRidge_eq_zero
      (hν_norm K) (hν_ne K) (c K) hi
  externalSubFacet_ae_eq_biUnion K p _ := by
    set F_i := TauCeti.polyhedronFacet (ν K) (c K) p.2
    set S := {e : Face | e ∈ cellFaces K ∧ outNormal K e = ν K p.2}
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
    refine ae_eq_set.2 ⟨?_, by
      rw [sdiff_eq_empty.2 (iUnion₂_subset fun _ _ ↦ inter_subset_right), measure_empty]⟩
    refine measure_mono_null
      (t := (F_i \ ⋃ e ∈ cellFaces K, face e) ∪ TauCeti.polyhedronRidgeLocus (ν K) (c K))
      (fun x ⟨hxF, hxnot⟩ ↦ ?_)
      (measure_union_null (hfacet_cover K p.2)
        (hdim ▸ TauCeti.euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero
          (hν_norm K) (hν_ne K) (c K)))
    by_cases hcov : x ∈ ⋃ e ∈ cellFaces K, face e
    · obtain ⟨e, heK, hxe⟩ := mem_iUnion₂.1 hcov
      obtain ⟨i', hni', hsub'⟩ := hface_sub_facet K e heK
      have hne_i : i' ≠ p.2 := fun heq ↦ hxnot <|
        mem_biUnion (show e ∈ S from ⟨heK, heq ▸ hni'⟩) ⟨hxe, hxF⟩
      exact Or.inr (TauCeti.mem_polyhedronRidgeLocus_iff.2 ⟨p.2, i', hne_i, hxF, (hsub' hxe).2⟩)
    · exact Or.inl ⟨hxF, hcov⟩
  face_ae_eq_biUnion_externalSubFacet K e he := by
    obtain ⟨i, hni, hsub⟩ := hface_sub_facet K e he
    have heq : face e = ⋃ p ∈ {p : Σ _ : PUnit, FacetIdx K |
          p ∉ (∅ : Finset _) ∧ ν K p.2 = outNormal K e},
        (face e ∩ TauCeti.polyhedronFacet (ν K) (c K) p.2) :=
      Subset.antisymm (fun x hx ↦ mem_biUnion (x := (⟨PUnit.unit, i⟩ : Σ _ : PUnit, FacetIdx K))
        ⟨Finset.notMem_empty _, hni.symm⟩ ⟨hx, hsub hx⟩)
        (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    rw [← heq]
  intFaces := intFaces; bdryFaces := bdryFaces
  disjoint_int_bdry := hdisjoint_int_bdry; int_union_bdry := hint_union_bdry
  intFaces_spec e he := by
    obtain ⟨K, L, hKL, hiff⟩ := hintFaces_cells e he
    have hK : e ∈ cellFaces K := (hiff K).2 (Or.inl rfl)
    have hL : e ∈ cellFaces L := (hiff L).2 (Or.inr rfl)
    obtain ⟨iK, hnK, hsubK⟩ := hface_sub_facet K e hK
    obtain ⟨iL, hnL, hsubL⟩ := hface_sub_facet L e hL
    obtain ⟨hneg, hae⟩ := int_spec_of_disjoint_openPolyhedra (hν_norm K) (hν_ne K) (hν_norm L)
      (hν_ne L) (hcell_disjoint hKL) (hface_isClosed e).measurableSet (hface_pos e)
      (hintFaces_ae_mem e he) (houtNormal_parallel K e hK) (houtNormal_parallel L e hL)
      hnK hsubK hnL hsubL
    refine ⟨K, L, hKL, hiff, hneg, ?_⟩
    filter_upwards [hae] with x ⟨r, hr, hball⟩; exact ⟨PUnit.unit, PUnit.unit, r, hr, hball⟩
  bdryFaces_spec := hbdryFaces_cells; face_bdry_subset_frontier := hbdryFaces_sub_frontier
  frontier_domain_ae_eq_biUnion_bdryFaces := hfrontier_ae_eq

end OfConvexCells

end PolytopalPartition

/-! ### 4. Concrete 2D Uniform Anti-Diagonal Right-Triangle Partition on `(0, 1)^2` -/

section UniformDiagTri

/-- The open unit square `(0, 1)^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)

theorem unitSquareOpens_def :
    unitSquareOpens = FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := rfl

@[simp, grind =] theorem mem_unitSquareOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareOpens ↔ (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) := by
  rw [unitSquareOpens_def, FiniteElement.mem_openBox_iff, Fin.forall_fin_two]; rfl

/-- Construct `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
def diagTriVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then a else b

@[simp] private lemma diagTriVec2_zero (a b : ℝ) : diagTriVec2 a b 0 = a := rfl

@[simp] private lemma diagTriVec2_one (a b : ℝ) : diagTriVec2 a b 1 = b := rfl

private lemma fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by omega

/-- Opposite coordinate index `0 ↔ 1` in `Fin 2`. -/
def diagTriOpp (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

private lemma ext_vec2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext k; rcases fin2_eq k with rfl | rfl <;> assumption

@[simp] private lemma neg_diagTriVec2 (a b : ℝ) : -diagTriVec2 a b = diagTriVec2 (-a) (-b) :=
  ext_vec2 (by simp) (by simp)

private lemma inner_diagTriVec2 (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪x, diagTriVec2 a b⟫ = a * x 0 + b * x 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma norm_sq_eq_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_diagTriVec2_eq_one (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖diagTriVec2 a b‖ = 1 := by
  have hsq : ‖diagTriVec2 a b‖ ^ 2 = 1 := by rw [norm_sq_eq_two]; simpa using h
  nlinarith [norm_nonneg (diagTriVec2 a b)]

private lemma inv_sqrt_two_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)

private lemma inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

private def seg2D (p v : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ ↦ p + t • v) '' Icc 0 L

private lemma hausdorff_seg2D (p : EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (L : ℝ) : μHE[1] (seg2D p v L) = ENNReal.ofReal L := by
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun y ↦ p + (y 0) • v
  have hiso : Isometry φ := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show φ y₁ - φ y₂ = (y₁ 0 - y₂ 0) • v by ext k; simp [φ]; ring,
      norm_smul, hv, mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs]; simp
  have himg : seg2D p v L = φ '' {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc 0 L} := by
    ext x; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨WithLp.toLp 2 (fun _ ↦ t), ht, h⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨y 0, hy, h⟩⟩
  have hpi : {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc 0 L} =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹' (Set.univ.pi fun _ ↦ Icc 0 L) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, Fin.forall_fin_one]
  rw [himg, hiso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hpi,
    (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

private lemma hausdorff_subsingleton_2D {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Subsingleton) : μHE[1] S = 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact measure_empty
  · have heq : ({p} : Set (EuclideanSpace ℝ (Fin 2))) = seg2D p (diagTriVec2 1 0) 0 := by
      ext x; simp [seg2D, eq_comm]
    rw [heq, hausdorff_seg2D p (norm_diagTriVec2_eq_one 1 0 (by norm_num)) 0, ENNReal.ofReal_zero]

private lemma volume_hyperplane_2D {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = c} = 0 := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = c} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν hm.nullMeasurableSet]
  refine (lintegral_congr_ae <| (by
    rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton] :
      ∀ᵐ t : ℝ ∂volume, t ≠ c).mono fun t ht ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ ν)ᗮ | (y : EuclideanSpace ℝ (Fin 2)) + t • ν ∈ {x | ⟪x, ν⟫ = c}} = ∅ := by
    ext y; simp [inner_add_left, real_inner_smul_left, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2, ht]
  change volume _ = 0; rw [h0, measure_empty]

/-- Edge index type `(Fin 2 × Fin (N + 1) × Fin N) ⊕ (Fin N × Fin N)` for the `N × N` uniform
anti-diagonal right-triangle partition (`Sum.inl (0, p, j)` = vertical,
`Sum.inl (1, q, i)` = horizontal, `Sum.inr (i, j)` = anti-diagonal). -/
abbrev DiagTriFace (N : ℕ) : Type := (Fin 2 × Fin (N + 1) × Fin N) ⊕ (Fin N × Fin N)

/-- Coordinate `k` of cell `K = (i, j, isUpper)`. -/
def diagTriCoord {N : ℕ} (K : Fin N × Fin N × Bool) (k : Fin 2) : Fin N :=
  if k = 0 then K.1 else K.2.1

/-- Axis unit vector `(1, 0)` (`k = 0`) or `(0, 1)` (`k = 1`). -/
def diagTriAxisVec (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then diagTriVec2 1 0 else diagTriVec2 0 1

/-- Outward unit normal of facet `m : Option (Fin 2)` of triangle `K`. -/
def diagTriNormal {N : ℕ} (K : Fin N × Fin N × Bool) : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | some k => if K.2.2 then diagTriAxisVec k else -diagTriAxisVec k
  | none => if K.2.2 then diagTriVec2 (-(Real.sqrt 2)⁻¹) (-(Real.sqrt 2)⁻¹)
      else diagTriVec2 (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹

/-- Half-space threshold of facet `m : Option (Fin 2)` of triangle `K`. -/
def diagTriOffset (N : ℕ) (K : Fin N × Fin N × Bool) : Option (Fin 2) → ℝ
  | some k => if K.2.2 then ((diagTriCoord K k : ℝ) + 1) / N else -((diagTriCoord K k : ℝ) / N)
  | none => let s := ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N
      if K.2.2 then -((Real.sqrt 2)⁻¹ * s) else (Real.sqrt 2)⁻¹ * s

/-- Closed segment subset of `ℝ^2` corresponding to `e : DiagTriFace N`. -/
def diagTriFaceSet (N : ℕ) : DiagTriFace N → Set (EuclideanSpace ℝ (Fin 2))
  | .inl ⟨k, p, j⟩ =>
      {x | x k = (p : ℝ) / N ∧ x (diagTriOpp k) ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)}
  | .inr ⟨i, j⟩ => {x | x 0 ∈ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∧
      x 0 + x 1 = ((i : ℝ) + (j : ℝ) + 1) / N}

/-- Chosen unit normal vector to `diagTriFaceSet N e`. -/
def diagTriFaceNormal {N : ℕ} : DiagTriFace N → EuclideanSpace ℝ (Fin 2)
  | .inl ⟨k, _, _⟩ => diagTriAxisVec k | .inr _ => diagTriVec2 (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹

/-- Hyperplane offset of `diagTriFaceSet N e`. -/
def diagTriFaceOffset {N : ℕ} : DiagTriFace N → ℝ
  | .inl ⟨_, p, _⟩ => (p : ℝ) / N | .inr ⟨i, j⟩ => (Real.sqrt 2)⁻¹ * (((i : ℝ) + (j : ℝ) + 1) / N)

/-- Edge of triangle `K` corresponding to facet `m : Option (Fin 2)`. -/
def diagTriEdgeOfFacet {N : ℕ} (K : Fin N × Fin N × Bool) : Option (Fin 2) → DiagTriFace N
  | some k => .inl ⟨k, if K.2.2 then (diagTriCoord K k).succ else (diagTriCoord K k).castSucc,
      diagTriCoord K (diagTriOpp k)⟩
  | none => .inr ⟨K.1, K.2.1⟩

/-- Finite set of three edges bounding triangle `K`. -/
def diagTriCellFaces {N : ℕ} (K : Fin N × Fin N × Bool) : Finset (DiagTriFace N) :=
  Finset.univ.image (diagTriEdgeOfFacet K)

/-- Outward unit normal to edge `e` with respect to triangle `K`. -/
def diagTriOutNormal {N : ℕ} (K : Fin N × Fin N × Bool) :
    DiagTriFace N → EuclideanSpace ℝ (Fin 2)
  | .inl ⟨k, _, _⟩ => if K.2.2 then diagTriAxisVec k else -diagTriAxisVec k
  | .inr _ => if K.2.2 then diagTriVec2 (-(Real.sqrt 2)⁻¹) (-(Real.sqrt 2)⁻¹)
      else diagTriVec2 (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹

/-- Boolean predicate identifying interior edges of the `N × N` diagonal-triangle mesh. -/
def isDiagTriIntFace {N : ℕ} : DiagTriFace N → Bool
  | .inl ⟨_, p, _⟩ => decide (0 < p.1 ∧ p.1 < N) | .inr _ => true

/-- Interior edges of `uniformDiagTriPartition N hN`. -/
def diagTriIntFaces (N : ℕ) : Finset (DiagTriFace N) :=
  Finset.univ.filter fun e ↦ isDiagTriIntFace e = true

/-- Boundary edges of `uniformDiagTriPartition N hN`. -/
def diagTriBdryFaces (N : ℕ) : Finset (DiagTriFace N) :=
  Finset.univ.filter fun e ↦ isDiagTriIntFace e = false

private lemma norm_diagTriAxisVec (k : Fin 2) : ‖diagTriAxisVec k‖ = 1 := by
  rcases fin2_eq k with rfl | rfl <;> exact norm_diagTriVec2_eq_one _ _ (by norm_num)

private lemma inner_diagTriAxisVec (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    ⟪x, diagTriAxisVec k⟫ = x k := by
  rcases fin2_eq k with rfl | rfl <;> simp [diagTriAxisVec, inner_diagTriVec2]

private lemma diagTriNormal_norm {N : ℕ} (K : Fin N × Fin N × Bool) (m : Option (Fin 2)) :
    ‖diagTriNormal K m‖ = 1 := by
  cases m with
  | some k => cases hb : K.2.2 <;> simp [diagTriNormal, hb, norm_diagTriAxisVec]
  | none => cases hb : K.2.2 <;> simp only [diagTriNormal, hb, Bool.false_eq_true, ↓reduceIte] <;>
      exact norm_diagTriVec2_eq_one _ _ (by nlinarith [inv_sqrt_two_sq])

private lemma diagTriNormal_pairwise_ne {N : ℕ} (K : Fin N × Fin N × Bool) :
    Pairwise fun m₁ m₂ ↦ diagTriNormal K m₁ ≠ diagTriNormal K m₂ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  rintro (_ | k₁) (_ | k₂) hne heq
  · exact hne rfl
  · have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (diagTriOpp k₂)) heq
    rcases fin2_eq k₂ with rfl | rfl <;> cases hb : K.2.2 <;>
      simp [diagTriNormal, diagTriAxisVec, diagTriOpp, hb, hs2.ne'] at hval
  · have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (diagTriOpp k₁)) heq
    rcases fin2_eq k₁ with rfl | rfl <;> cases hb : K.2.2 <;>
      simp [diagTriNormal, diagTriAxisVec, diagTriOpp, hb, hs2.ne] at hval
  · have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg some h)
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k₁) heq
    rcases fin2_eq k₁ with rfl | rfl <;> rcases fin2_eq k₂ with rfl | rfl <;>
      first | exact absurd rfl hk |
        (cases hb : K.2.2 <;> simp [diagTriNormal, diagTriAxisVec, hb] at hval)

private lemma mem_diagTri_open_iff {N : ℕ} (K : Fin N × Fin N × Bool)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K) ↔
      if K.2.2 then x 0 < ((K.1 : ℝ) + 1) / N ∧ x 1 < ((K.2.1 : ℝ) + 1) / N ∧
          ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N < x 0 + x 1
      else (K.1 : ℝ) / N < x 0 ∧ (K.2.1 : ℝ) / N < x 1 ∧
          x 0 + x 1 < ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N := by
  rw [TauCeti.mem_openPolyhedron_iff, Option.forall, Fin.forall_fin_two]
  cases hb : K.2.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, diagTriNormal,
    diagTriOffset, diagTriCoord, Fin.isValue, one_ne_zero, inner_diagTriAxisVec, inner_neg_right,
    inner_diagTriVec2, neg_lt_neg_iff]
  · rw [show (Real.sqrt 2)⁻¹ * x 0 + (Real.sqrt 2)⁻¹ * x 1 = (Real.sqrt 2)⁻¹ * (x 0 + x 1) by ring,
      mul_lt_mul_iff_right₀ inv_sqrt_two_pos]; tauto
  · rw [show -(Real.sqrt 2)⁻¹ * x 0 + -(Real.sqrt 2)⁻¹ * x 1 =
      -((Real.sqrt 2)⁻¹ * (x 0 + x 1)) by ring, neg_lt_neg_iff,
      mul_lt_mul_iff_right₀ inv_sqrt_two_pos]; tauto

private lemma mem_diagTri_closed_iff {N : ℕ} (K : Fin N × Fin N × Bool)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ TauCeti.closedPolyhedron (diagTriNormal K) (diagTriOffset N K) ↔
      if K.2.2 then x 0 ≤ ((K.1 : ℝ) + 1) / N ∧ x 1 ≤ ((K.2.1 : ℝ) + 1) / N ∧
          ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N ≤ x 0 + x 1
      else (K.1 : ℝ) / N ≤ x 0 ∧ (K.2.1 : ℝ) / N ≤ x 1 ∧
          x 0 + x 1 ≤ ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N := by
  rw [TauCeti.mem_closedPolyhedron_iff, Option.forall, Fin.forall_fin_two]
  cases hb : K.2.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, diagTriNormal,
    diagTriOffset, diagTriCoord, Fin.isValue, one_ne_zero, inner_diagTriAxisVec, inner_neg_right,
    inner_diagTriVec2, neg_le_neg_iff]
  · rw [show (Real.sqrt 2)⁻¹ * x 0 + (Real.sqrt 2)⁻¹ * x 1 = (Real.sqrt 2)⁻¹ * (x 0 + x 1) by ring,
      mul_le_mul_iff_right₀ inv_sqrt_two_pos]; tauto
  · rw [show -(Real.sqrt 2)⁻¹ * x 0 + -(Real.sqrt 2)⁻¹ * x 1 =
      -((Real.sqrt 2)⁻¹ * (x 0 + x 1)) by ring, neg_le_neg_iff,
      mul_le_mul_iff_right₀ inv_sqrt_two_pos]; tauto

private lemma diagTri_open_box_bounds {N : ℕ} (K : Fin N × Fin N × Bool)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K)) :
    (K.1 : ℝ) / N < x 0 ∧ x 0 < ((K.1 : ℝ) + 1) / N ∧
      (K.2.1 : ℝ) / N < x 1 ∧ x 1 < ((K.2.1 : ℝ) + 1) / N := by
  rw [mem_diagTri_open_iff] at hx
  have hs1 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = (K.1 : ℝ) / N + ((K.2.1 : ℝ) + 1) / N := by ring
  have hs2 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = ((K.1 : ℝ) + 1) / N + (K.2.1 : ℝ) / N := by ring
  cases hb : K.2.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma diagTri_closed_box_bounds {N : ℕ} (K : Fin N × Fin N × Bool)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ TauCeti.closedPolyhedron (diagTriNormal K) (diagTriOffset N K)) :
    (K.1 : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((K.1 : ℝ) + 1) / N ∧
      (K.2.1 : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((K.2.1 : ℝ) + 1) / N := by
  rw [mem_diagTri_closed_iff] at hx
  have hs1 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = (K.1 : ℝ) / N + ((K.2.1 : ℝ) + 1) / N := by ring
  have hs2 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = ((K.1 : ℝ) + 1) / N + (K.2.1 : ℝ) / N := by ring
  cases hb : K.2.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def diagTriCenter (N : ℕ) (K : Fin N × Fin N × Bool) : EuclideanSpace ℝ (Fin 2) :=
  if K.2.2 then
    diagTriVec2 (((K.1 : ℝ) + 1) / N - 1 / (4 * (N : ℝ)))
      (((K.2.1 : ℝ) + 1) / N - 1 / (4 * (N : ℝ)))
  else
    diagTriVec2 ((K.1 : ℝ) / N + 1 / (4 * (N : ℝ))) ((K.2.1 : ℝ) / N + 1 / (4 * (N : ℝ)))

private lemma ball_diagTriCenter_subset {N : ℕ} (hN : 0 < N) (K : Fin N × Fin N × Bool) :
    Metric.ball (diagTriCenter N K) ((1 / 8 : ℝ) * (Real.sqrt 2 / N)) ⊆
      TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let c : ℝ := 1 / (4 * (N : ℝ)); have hc : 0 < c := by positivity
  intro y hy; rw [mem_ball, dist_eq_norm] at hy
  let x₀ := diagTriCenter N K
  have hsq : (y 0 - x₀ 0) ^ 2 + (y 1 - x₀ 1) ^ 2 < c ^ 2 / 2 := by
    have h1 := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
    rw [norm_sq_eq_two, mul_pow, div_pow, div_pow, Real.sq_sqrt zero_le_two] at h1
    simp only [PiLp.sub_apply] at h1
    linarith [show (1 : ℝ) ^ 2 / 8 ^ 2 * (2 / (N : ℝ) ^ 2) = c ^ 2 / 2 by dsimp [c]; ring]
  have hbnd {u : ℝ} (hu : u ^ 2 < c ^ 2) : -c < u ∧ u < c := ⟨by nlinarith, by nlinarith⟩
  have hd0 := hbnd (u := y 0 - x₀ 0) (by nlinarith [sq_nonneg (y 1 - x₀ 1), sq_pos_of_pos hc])
  have hd1 := hbnd (u := y 1 - x₀ 1) (by nlinarith [sq_nonneg (y 0 - x₀ 0), sq_pos_of_pos hc])
  have hds := hbnd (u := (y 0 - x₀ 0) + (y 1 - x₀ 1))
    (by nlinarith [sq_nonneg ((y 0 - x₀ 0) - (y 1 - x₀ 1))])
  rw [mem_diagTri_open_iff]
  have hs1 : ((K.1 : ℝ) + 1) / N = (K.1 : ℝ) / N + 4 * c := by dsimp [c]; ring
  have hs2 : ((K.2.1 : ℝ) + 1) / N = (K.2.1 : ℝ) / N + 4 * c := by dsimp [c]; ring
  have hs3 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = (K.1 : ℝ) / N + (K.2.1 : ℝ) / N + 4 * c := by
    dsimp [c]; ring
  cases hb : K.2.2 <;>
    simp only [x₀, diagTriCenter, hb, Bool.false_eq_true, ↓reduceIte,
      diagTriVec2_zero, diagTriVec2_one]
      at hd0 hd1 hds ⊢ <;> exact ⟨by dsimp [c] at *; linarith, by dsimp [c] at *; linarith,
        by dsimp [c] at *; linarith⟩

private lemma diagTri_nonempty {N : ℕ} (hN : 0 < N) (K : Fin N × Fin N × Bool) :
    (TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K)).Nonempty :=
  ⟨diagTriCenter N K, ball_diagTriCenter_subset hN K
    (mem_ball_self (by have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity))⟩

private lemma diagTri_subset_unitSquare {N : ℕ} (hN : 0 < N) (K : Fin N × Fin N × Bool) :
    TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K) ⊆
      (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  intro x hx; obtain ⟨a, b, c, d⟩ := diagTri_open_box_bounds K hx
  rw [SetLike.mem_coe, mem_unitSquareOpens_iff]
  exact ⟨⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans_lt a,
      b.trans_le ((div_le_one hNpos).2 (by exact_mod_cast K.1.isLt))⟩,
    ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans_lt c,
      d.trans_le ((div_le_one hNpos).2 (by exact_mod_cast K.2.1.isLt))⟩⟩

private lemma diagTri_pairwise_disjoint {N : ℕ} (hN : 0 < N) :
    Pairwise fun K L : Fin N × Fin N × Bool ↦
      Disjoint (TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K))
        (TauCeti.openPolyhedron (diagTriNormal L) (diagTriOffset N L)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hfin {a b : Fin N} {t : ℝ} (ha0 : (a : ℝ) / N < t) (ha1 : t < ((a : ℝ) + 1) / N)
      (hb0 : (b : ℝ) / N < t) (hb1 : t < ((b : ℝ) + 1) / N) : a = b := by
    have h1 : a.1 < b.1 + 1 :=
      by exact_mod_cast (div_lt_div_iff_of_pos_right hNpos).1 (ha0.trans hb1)
    have h2 : b.1 < a.1 + 1 :=
      by exact_mod_cast (div_lt_div_iff_of_pos_right hNpos).1 (hb0.trans ha1)
    exact Fin.ext (by omega)
  rintro ⟨i₁, j₁, b₁⟩ ⟨i₂, j₂, b₂⟩ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨a0, b0, c0, d0⟩ := diagTri_open_box_bounds _ hx₁
  obtain ⟨a1, b1, c1, d1⟩ := diagTri_open_box_bounds _ hx₂
  obtain rfl := hfin a0 b0 a1 b1; obtain rfl := hfin c0 d0 c1 d1
  rw [mem_diagTri_open_iff] at hx₁ hx₂
  cases b₁ <;> cases b₂ <;> simp at hne hx₁ hx₂ <;> linarith

private lemma exists_fin_Icc_of_mem_Icc {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin N, (i : ℝ) / N ≤ t ∧ t ≤ ((i : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  by_cases h1 : t = 1
  · refine ⟨⟨N - 1, Nat.sub_lt hN one_pos⟩,
      by rw [h1, div_le_one hNpos]; exact_mod_cast Nat.sub_le N 1, ?_⟩
    have hval : (((⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N) : ℕ) : ℝ) + 1 = N := by
      change ((N - 1 : ℕ) : ℝ) + 1 = N; rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    rw [h1, hval, div_self hNpos.ne']
  · have hmul_nn : 0 ≤ t * N := mul_nonneg ht.1 hNpos.le
    have hmul_lt : t * N < N := by nlinarith [lt_of_le_of_ne ht.2 h1]
    exact ⟨⟨Nat.floor (t * N), by exact_mod_cast (Nat.floor_le hmul_nn).trans_lt hmul_lt⟩,
      (div_le_iff₀ hNpos).2 (Nat.floor_le hmul_nn),
      (le_div_iff₀ hNpos).2 (Nat.lt_floor_add_one (t * N)).le⟩

private lemma volume_sdiff_diagTri {N : ℕ} (hN : 0 < N) :
    volume ((unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) \
      ⋃ K : Fin N × Fin N × Bool,
        TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K)) = 0 := by
  let HA : Fin 2 × Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun ⟨k, p⟩ ↦ {x | ⟪x, diagTriAxisVec k⟫ = (p : ℝ) / N}
  let HD : Fin N × Fin N → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun c ↦ {x | ⟪x, diagTriVec2 (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹⟫ =
      (Real.sqrt 2)⁻¹ * (((c.1 : ℝ) + (c.2 : ℝ) + 1) / N)}
  refine measure_mono_null (t := (⋃ q, HA q) ∪ (⋃ c, HD c)) (fun x ⟨hxΩ, hxnot⟩ ↦ ?_)
    (measure_union_null
      (measure_iUnion_null fun ⟨k, _⟩ ↦ volume_hyperplane_2D (norm_diagTriAxisVec k) _)
      (measure_iUnion_null fun _ ↦ volume_hyperplane_2D
        (norm_diagTriVec2_eq_one _ _ (by nlinarith [inv_sqrt_two_sq])) _))
  rw [SetLike.mem_coe, mem_unitSquareOpens_iff] at hxΩ
  obtain ⟨i, hi0, hi1⟩ := exists_fin_Icc_of_mem_Icc hN ⟨hxΩ.1.1.le, hxΩ.1.2.le⟩
  obtain ⟨j, hj0, hj1⟩ := exists_fin_Icc_of_mem_Icc hN ⟨hxΩ.2.1.le, hxΩ.2.2.le⟩
  rcases hi0.eq_or_lt with h | hi0'
  · exact Or.inl (mem_iUnion.2 ⟨(0, i.castSucc), by simp [HA, inner_diagTriAxisVec, h.symm]⟩)
  rcases hi1.eq_or_lt with h | hi1'
  · exact Or.inl (mem_iUnion.2 ⟨(0, i.succ), by simp [HA, inner_diagTriAxisVec, h]⟩)
  rcases hj0.eq_or_lt with h | hj0'
  · exact Or.inl (mem_iUnion.2 ⟨(1, j.castSucc), by simp [HA, inner_diagTriAxisVec, h.symm]⟩)
  rcases hj1.eq_or_lt with h | hj1'
  · exact Or.inl (mem_iUnion.2 ⟨(1, j.succ), by simp [HA, inner_diagTriAxisVec, h]⟩)
  rcases lt_trichotomy (x 0 + x 1) (((i : ℝ) + (j : ℝ) + 1) / N) with hlt | heq | hgt
  · exact absurd (mem_iUnion.2 ⟨(i, j, false),
      (mem_diagTri_open_iff (i, j, false) x).2 ⟨hi0', hj0', hlt⟩⟩) hxnot
  · exact Or.inr (mem_iUnion.2 ⟨(i, j), by
      simp only [HD, mem_ofPred_eq, inner_diagTriVec2]; rw [← mul_add, heq]⟩)
  · exact absurd (mem_iUnion.2 ⟨(i, j, true),
      (mem_diagTri_open_iff (i, j, true) x).2 ⟨hi1', hj1', hgt⟩⟩) hxnot

private lemma closure_unitSquareOpens :
    closure (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ k : Fin 2, x k ∈ Icc (0 : ℝ) 1} := by
  have heq : (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      TauCeti.openPolyhedron (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2) := by
    rw [TauCeti.openPolyhedron_unitCube 2]; ext x
    simp [mem_unitSquareOpens_iff, Fin.forall_fin_two]
  rw [heq, TauCeti.closure_openPolyhedron_eq_closedPolyhedron
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).1,
    TauCeti.closedPolyhedron_unitCube 2]; rfl

private lemma diagTriFaceSet_subset_closedUnitSquare {N : ℕ} (hN : 0 < N) (e : DiagTriFace N) :
    diagTriFaceSet N e ⊆ closure (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [closure_unitSquareOpens]; intro x hx m
  rcases e with ⟨k, p, j⟩ | ⟨i, j⟩
  · have hp0 : 0 ≤ (p : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hp1 : (p : ℝ) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt_succ p.isLt)
    have hj0 : 0 ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hj1 : ((j : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast j.isLt)
    rcases fin2_eq k with rfl | rfl <;> rcases fin2_eq m with rfl | rfl <;>
      simp only [diagTriFaceSet, diagTriOpp, Fin.isValue, one_ne_zero, ↓reduceIte, mem_ofPred_eq,
        mem_Icc] at hx ⊢
    · exact ⟨hx.1 ▸ hp0, hx.1 ▸ hp1⟩
    · exact ⟨hj0.trans hx.2.1, hx.2.2.trans hj1⟩
    · exact ⟨hj0.trans hx.2.1, hx.2.2.trans hj1⟩
    · exact ⟨hx.1 ▸ hp0, hx.1 ▸ hp1⟩
  · have hi0 : 0 ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hi1 : ((i : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast i.isLt)
    have hj0 : 0 ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hj1 : ((j : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast j.isLt)
    have hs1 : ((i : ℝ) + (j : ℝ) + 1) / N = (i : ℝ) / N + ((j : ℝ) + 1) / N := by ring
    have hs2 : ((i : ℝ) + (j : ℝ) + 1) / N = ((i : ℝ) + 1) / N + (j : ℝ) / N := by ring
    rcases fin2_eq m with rfl | rfl
    · exact ⟨hi0.trans hx.1.1, hx.1.2.trans hi1⟩
    · exact ⟨by linarith [hx.1.2, hx.2], by linarith [hx.1.1, hx.2]⟩

private lemma diagTriFaceSet_props {N : ℕ} (hN : 0 < N) (e : DiagTriFace N) :
    IsClosed (diagTriFaceSet N e) ∧ Bornology.IsBounded (diagTriFaceSet N e) ∧
      Convex ℝ (diagTriFaceSet N e) ∧ 0 < μHE[1] (diagTriFaceSet N e) ∧
      diagTriFaceSet N e ⊆ closure (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have cp (m : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x m :=
    PiLp.continuous_apply 2 _ m
  have hsub := diagTriFaceSet_subset_closedUnitSquare hN e
  refine ⟨?_, (FiniteElement.isBounded_openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)).closure.subset hsub,
    ?_, ?_, hsub⟩
  · rcases e with ⟨k, _, _⟩ | _
    · exact (isClosed_eq (cp k) continuous_const).inter (isClosed_Icc.preimage (cp _))
    · exact (isClosed_Icc.preimage (cp 0)).inter (isClosed_eq ((cp 0).add (cp 1)) continuous_const)
  · intro x hx y hy a b ha hb hab
    rcases e with ⟨k, p, _⟩ | ⟨i, j⟩
    · refine ⟨?_, convex_Icc _ _ hx.2 hy.2 ha hb hab⟩
      change a * x k + b * y k = (p : ℝ) / N; rw [hx.1, hy.1, ← add_mul, hab, one_mul]
    · refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, ?_⟩
      change (a * x 0 + b * y 0) + (a * x 1 + b * y 1) = _
      calc (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
          = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
        _ = ((i : ℝ) + (j : ℝ) + 1) / N := by rw [hx.2, hy.2, ← add_mul, hab, one_mul]
  · rcases e with ⟨k, p, j⟩ | ⟨i, j⟩
    · refine (ENNReal.ofReal_pos.2 (show (0 : ℝ) < 1 / N by positivity)).trans_le ?_
      let p₀ := if k = 0 then diagTriVec2 ((p : ℝ) / N) ((j : ℝ) / N)
        else diagTriVec2 ((j : ℝ) / N) ((p : ℝ) / N)
      rw [← hausdorff_seg2D p₀ (norm_diagTriAxisVec (diagTriOpp k)) (1 / N)]
      refine measure_mono ?_; rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases fin2_eq k with rfl | rfl <;>
        exact ⟨by simp [p₀, diagTriAxisVec, diagTriOpp],
          by simp [p₀, diagTriAxisVec, diagTriOpp]; linarith,
          by simp [p₀, diagTriAxisVec, diagTriOpp]; linarith [add_div (j : ℝ) 1 N]⟩
    · refine (ENNReal.ofReal_pos.2 (show (0 : ℝ) < Real.sqrt 2 / N by positivity)).trans_le ?_
      have hv : ‖diagTriVec2 (Real.sqrt 2)⁻¹ (-(Real.sqrt 2)⁻¹)‖ = 1 :=
        norm_diagTriVec2_eq_one _ _ (by nlinarith [inv_sqrt_two_sq])
      rw [← hausdorff_seg2D (diagTriVec2 ((i : ℝ) / N) (((j : ℝ) + 1) / N)) hv (Real.sqrt 2 / N)]
      refine measure_mono ?_; rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hmul_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.2 zero_lt_two).ne'
      have ht_le : t * (Real.sqrt 2)⁻¹ ≤ 1 / N :=
        calc t * (Real.sqrt 2)⁻¹ ≤ (Real.sqrt 2 / N) * (Real.sqrt 2)⁻¹ :=
              mul_le_mul_of_nonneg_right ht1 inv_sqrt_two_pos.le
          _ = 1 / N := by rw [div_mul_eq_mul_div, hmul_inv]
      simp only [diagTriFaceSet, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        diagTriVec2_zero, diagTriVec2_one, smul_eq_mul]
      exact ⟨⟨by nlinarith [inv_sqrt_two_pos], by linarith [add_div (i : ℝ) 1 N]⟩, by ring⟩

private lemma diagTriFace_pairwise_null {N : ℕ} (hN : 0 < N) :
    Pairwise fun e₁ e₂ : DiagTriFace N ↦
      μHE[1] (diagTriFaceSet N e₁ ∩ diagTriFaceSet N e₂) = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hIcc_sub {a b : Fin N} (hab : a ≠ b) {r s : ℝ}
      (hra : r ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N))
      (hrb : r ∈ Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N))
      (hsa : s ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N))
      (hsb : s ∈ Icc ((b : ℝ) / N) (((b : ℝ) + 1) / N)) : r = s := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hle : ((a : ℝ) + 1) / N ≤ (b : ℝ) / N :=
        (div_le_div_iff_of_pos_right hNpos).2 (by exact_mod_cast Nat.succ_le_of_lt hlt)
      linarith [hra.2, hrb.1, hsa.2, hsb.1]
    · have hle : ((b : ℝ) + 1) / N ≤ (a : ℝ) / N :=
        (div_le_div_iff_of_pos_right hNpos).2 (by exact_mod_cast Nat.succ_le_of_lt hgt)
      linarith [hrb.2, hra.1, hsb.2, hsa.1]
  intro e₁ e₂ hne; refine hausdorff_subsingleton_2D fun x hx y hy ↦ ?_
  rcases e₁ with ⟨k₁, p₁, j₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨k₂, p₂, j₂⟩ | ⟨i₂, j₂⟩
  · simp only [diagTriFaceSet, mem_inter_iff, mem_ofPred_eq] at hx hy
    by_cases hk : k₁ = k₂
    · subst hk; by_cases hp : p₁ = p₂
      · subst hp
        have hrev := hIcc_sub (fun h ↦ hne (by simp [h])) hx.1.2 hx.2.2 hy.1.2 hy.2.2
        have heqk := hx.1.1.trans hy.1.1.symm
        rcases fin2_eq k₁ with rfl | rfl <;> exact ext_vec2 (by assumption) (by assumption)
      · exact absurd (Fin.ext (Nat.cast_injective
          ((div_left_inj₀ hNpos.ne').1 (hx.1.1.symm.trans hx.2.1)))) hp
    · rcases fin2_eq k₁ with rfl | rfl <;> rcases fin2_eq k₂ with rfl | rfl
      · exact absurd rfl hk
      · exact ext_vec2 (hx.1.1.trans hy.1.1.symm) (hx.2.1.trans hy.2.1.symm)
      · exact ext_vec2 (hx.2.1.trans hy.2.1.symm) (hx.1.1.trans hy.1.1.symm)
      · exact absurd rfl hk
  · rcases fin2_eq k₁ with rfl | rfl <;>
      simp only [diagTriFaceSet, diagTriOpp, mem_inter_iff, mem_ofPred_eq] at hx hy <;>
      exact ext_vec2 (by linarith [hx.1.1, hy.1.1, hx.2.2, hy.2.2])
        (by linarith [hx.1.1, hy.1.1, hx.2.2, hy.2.2])
  · rcases fin2_eq k₂ with rfl | rfl <;>
      simp only [diagTriFaceSet, diagTriOpp, mem_inter_iff, mem_ofPred_eq] at hx hy <;>
      exact ext_vec2 (by linarith [hx.2.1, hy.2.1, hx.1.2, hy.1.2])
        (by linarith [hx.2.1, hy.2.1, hx.1.2, hy.1.2])
  · simp only [diagTriFaceSet, mem_inter_iff, mem_ofPred_eq] at hx hy
    have hnat : i₁.1 + j₁.1 = i₂.1 + j₂.1 := by
      have := (div_left_inj₀ hNpos.ne').1 (hx.1.2.symm.trans hx.2.2)
      exact_mod_cast (by linarith : (i₁ : ℝ) + (j₁ : ℝ) = (i₂ : ℝ) + (j₂ : ℝ))
    have hi : i₁ ≠ i₂ := fun h ↦ by
      subst h; exact hne (congrArg Sum.inr (Prod.ext rfl (Fin.ext (Nat.add_left_cancel hnat))))
    have hx0 := hIcc_sub hi hx.1.1 hx.2.1 hy.1.1 hy.2.1
    exact ext_vec2 hx0 (by linarith [hx.1.2, hy.1.2, hx0])

private lemma polyhedronFacet_diagTri_eq {N : ℕ} (hN : 0 < N) (K : Fin N × Fin N × Bool)
    (m : Option (Fin 2)) :
    TauCeti.polyhedronFacet (diagTriNormal K) (diagTriOffset N K) m =
      diagTriFaceSet N (diagTriEdgeOfFacet K m) := by
  have hp := inv_sqrt_two_pos
  have hs1 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = (K.1 : ℝ) / N + ((K.2.1 : ℝ) + 1) / N := by ring
  have hs2 : ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N = ((K.1 : ℝ) + 1) / N + (K.2.1 : ℝ) / N := by ring
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter (diagTri_nonempty hN K)]
  ext x; rw [mem_inter_iff, mem_diagTri_closed_iff, TauCeti.mem_polyhedronHyperplane_iff]
  cases m with
  | some k =>
    rcases fin2_eq k with rfl | rfl <;> cases hb : K.2.2 <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, diagTriNormal, diagTriOffset, diagTriCoord,
        diagTriEdgeOfFacet, diagTriFaceSet, diagTriOpp, Fin.isValue, one_ne_zero, inner_neg_right,
        inner_diagTriAxisVec, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        mem_ofPred_eq, mem_Icc] <;>
      exact ⟨fun ⟨⟨_, _, _⟩, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨_, _, _⟩ ↦ ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩⟩
  | none =>
    cases hb : K.2.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, diagTriNormal,
      diagTriOffset, diagTriEdgeOfFacet, diagTriFaceSet, inner_diagTriVec2, mem_ofPred_eq, mem_Icc]
    · rw [show (Real.sqrt 2)⁻¹ * x 0 + (Real.sqrt 2)⁻¹ * x 1 =
        (Real.sqrt 2)⁻¹ * (x 0 + x 1) by ring, mul_right_inj' hp.ne']
      exact ⟨fun ⟨⟨h0, _, _⟩, heq⟩ ↦ ⟨⟨h0, by linarith⟩, heq⟩,
        fun ⟨⟨h0l, h0u⟩, heq⟩ ↦ ⟨⟨h0l, by linarith, heq.le⟩, heq⟩⟩
    · rw [show -(Real.sqrt 2)⁻¹ * x 0 + -(Real.sqrt 2)⁻¹ * x 1 =
        -((Real.sqrt 2)⁻¹ * (x 0 + x 1)) by ring, neg_inj, mul_right_inj' hp.ne']
      exact ⟨fun ⟨⟨h0, _, _⟩, heq⟩ ↦ ⟨⟨by linarith, h0⟩, heq⟩,
        fun ⟨⟨h0l, h0u⟩, heq⟩ ↦ ⟨⟨h0u, by linarith, heq.ge⟩, heq⟩⟩

private def adj1D {N : ℕ} (p : Fin (N + 1)) (i : Fin N) (b : Bool) : Prop :=
  if b then p = i.succ else p = i.castSucc

private lemma adj1D_int {N : ℕ} {p : Fin (N + 1)} (hp0 : 0 < p.1) (hpN : p.1 < N)
    (i : Fin N) (b : Bool) :
    adj1D p i b ↔ (i = ⟨p.1 - 1, by omega⟩ ∧ b = true) ∨ (i = ⟨p.1, hpN⟩ ∧ b = false) := by
  have hi := i.isLt; cases b
  · simp only [adj1D, Bool.false_eq_true, ↓reduceIte, and_false, and_true, false_or,
      Fin.ext_iff, Fin.val_castSucc]; omega
  · simp only [adj1D, ↓reduceIte, and_true, Bool.true_eq_false, and_false, or_false,
      Fin.ext_iff, Fin.val_succ]; omega

private lemma adj1D_bdry {N : ℕ} (hN : 0 < N) {p : Fin (N + 1)} (hp : ¬(0 < p.1 ∧ p.1 < N)) :
    ∃! ib : Fin N × Bool, adj1D p ib.1 ib.2 := by
  have hp_lt := p.isLt; rcases (by omega : p.1 = 0 ∨ p.1 = N) with hp0 | hpN
  · refine ⟨(⟨0, hN⟩, false), Fin.ext hp0, fun ⟨i, b⟩ h ↦ ?_⟩
    cases b <;> simp only [adj1D, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, hp0] at h
    · exact Prod.ext (Fin.ext h.symm) rfl
    · omega
  · refine ⟨(⟨N - 1, Nat.sub_lt hN one_pos⟩, true), Fin.ext (by simp [hpN]; omega),
      fun ⟨i, b⟩ h ↦ ?_⟩
    have hi := i.isLt; cases b <;> simp only [adj1D, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, hpN] at h
    · omega
    · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private lemma mem_diagTriCellFaces_iff {N : ℕ} {K : Fin N × Fin N × Bool} {e : DiagTriFace N} :
    e ∈ diagTriCellFaces K ↔
      match e with
      | .inl ⟨k, p, j⟩ => diagTriCoord K (diagTriOpp k) = j ∧ adj1D p (diagTriCoord K k) K.2.2
      | .inr ⟨i, j⟩ => K.1 = i ∧ K.2.1 = j := by
  simp only [diagTriCellFaces, Finset.mem_image, Finset.mem_univ, true_and, Option.exists,
    Fin.exists_fin_two]
  rcases e with ⟨k, p, j⟩ | ⟨i, j⟩
  · rcases fin2_eq k with rfl | rfl <;> cases hb : K.2.2 <;>
      simp only [diagTriEdgeOfFacet, diagTriCoord, adj1D, diagTriOpp, hb, Bool.false_eq_true,
        ↓reduceIte, Fin.isValue, one_ne_zero, Sum.inl.injEq, Prod.mk.injEq, true_and, false_and,
        or_false, false_or, reduceCtorEq] <;> tauto
  · simp only [diagTriEdgeOfFacet, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, or_false, eq_comm]

private def mkCellByAxis {N : ℕ} (k : Fin 2) (a b_idx : Fin N) (s : Bool) :
    Fin N × Fin N × Bool := if k = 0 then (a, b_idx, s) else (b_idx, a, s)

private lemma diagTriIntFaces_cells {N : ℕ} (e : DiagTriFace N) (he : e ∈ diagTriIntFaces N) :
    ∃ K L : Fin N × Fin N × Bool, K ≠ L ∧ ∀ M, e ∈ diagTriCellFaces M ↔ M = K ∨ M = L := by
  rw [diagTriIntFaces, Finset.mem_filter] at he
  rcases e with ⟨k, p, j⟩ | ⟨i, j⟩
  · obtain ⟨hp0, hpN⟩ := of_decide_eq_true he.2
    refine ⟨mkCellByAxis k ⟨p.1 - 1, by omega⟩ j true, mkCellByAxis k ⟨p.1, hpN⟩ j false,
      by rcases fin2_eq k with rfl | rfl <;> simp [mkCellByAxis], fun ⟨i, j', b⟩ ↦ ?_⟩
    rw [mem_diagTriCellFaces_iff]; dsimp only; rw [adj1D_int hp0 hpN]
    rcases fin2_eq k with rfl | rfl <;>
      simp [diagTriCoord, mkCellByAxis, diagTriOpp, Prod.ext_iff] <;> tauto
  · refine ⟨(i, j, false), (i, j, true), by simp, fun ⟨i', j', b⟩ ↦ ?_⟩
    rw [mem_diagTriCellFaces_iff]; dsimp only; cases b <;> simp [Prod.ext_iff]

private lemma diagTriBdryFaces_cells {N : ℕ} (hN : 0 < N) (e : DiagTriFace N)
    (he : e ∈ diagTriBdryFaces N) : ∃! K : Fin N × Fin N × Bool, e ∈ diagTriCellFaces K := by
  rw [diagTriBdryFaces, Finset.mem_filter] at he
  rcases e with ⟨k, p, j⟩ | _
  · obtain ⟨⟨a₀, b₀⟩, hab, huniq⟩ := adj1D_bdry hN (of_decide_eq_false he.2)
    refine ⟨mkCellByAxis k a₀ j b₀, ?_, fun ⟨i, j', b⟩ hM ↦ ?_⟩
    · dsimp only; rw [mem_diagTriCellFaces_iff]
      rcases fin2_eq k with rfl | rfl <;> exact ⟨rfl, hab⟩
    · dsimp only at hM; rw [mem_diagTriCellFaces_iff] at hM; dsimp only at hM
      have hpair := huniq (diagTriCoord (i, j', b) k, b) hM.2
      rcases fin2_eq k with rfl | rfl <;>
        simp [diagTriCoord, mkCellByAxis, diagTriOpp, Prod.ext_iff] at hM hpair ⊢ <;> tauto
  · simp [isDiagTriIntFace] at he

private lemma frontier_unitSquareOpens_eq_biUnion {N : ℕ} (hN : 0 < N) :
    frontier (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ e ∈ diagTriBdryFaces N, diagTriFaceSet N e := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hfr : frontier (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | (∀ k : Fin 2, x k ∈ Icc (0 : ℝ) 1) ∧ ∃ k : Fin 2, x k = 0 ∨ x k = 1} := by
    rw [unitSquareOpens.isOpen.frontier_eq, closure_unitSquareOpens]
    ext x; rw [Set.mem_sdiff, SetLike.mem_coe, unitSquareOpens_def, FiniteElement.mem_openBox_iff]
    simp only [mem_ofPred_eq, mem_Icc, Pi.zero_apply, Pi.one_apply, not_forall]
    constructor
    · rintro ⟨hcc, k, hk⟩; refine ⟨hcc, k, ?_⟩
      rcases (hcc k).1.eq_or_lt with h0 | h0; · exact Or.inl h0.symm
      rcases (hcc k).2.eq_or_lt with h1 | h1; · exact Or.inr h1
      exact absurd ⟨h0, h1⟩ hk
    · rintro ⟨hcc, k, h0 | h1⟩ <;> exact ⟨hcc, k, fun h ↦ by linarith [h.1, h.2]⟩
  rw [hfr]
  refine Subset.antisymm (fun x ⟨hcc, k, hside⟩ ↦ ?_) (iUnion₂_subset fun e he x hx ↦ ?_)
  · obtain ⟨j, hj0, hj1⟩ := exists_fin_Icc_of_mem_Icc hN (hcc (diagTriOpp k))
    rcases hside with h0 | h1
    · exact mem_biUnion (x := Sum.inl (k, 0, j))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [isDiagTriIntFace]⟩)
        ⟨by simpa using h0, hj0, hj1⟩
    · exact mem_biUnion (x := Sum.inl (k, Fin.last N, j))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [isDiagTriIntFace]⟩)
        ⟨by simpa [div_self hNpos.ne'] using h1, hj0, hj1⟩
  · have hcc : ∀ m : Fin 2, x m ∈ Icc (0 : ℝ) 1 := by
      simpa [closure_unitSquareOpens] using (diagTriFaceSet_props hN e).2.2.2.2 hx
    rw [diagTriBdryFaces, Finset.mem_filter] at he
    rcases e with ⟨k, p, _⟩ | _
    · rcases (by have := of_decide_eq_false he.2; have := p.isLt; omega : p.1 = 0 ∨ p.1 = N) with
        hp0 | hpN
      · exact ⟨hcc, k, Or.inl (by simpa [hp0] using hx.1)⟩
      · exact ⟨hcc, k, Or.inr (by simpa [hpN, div_self hNpos.ne'] using hx.1)⟩
    · simp [isDiagTriIntFace] at he

private lemma diagTriIntFaces_ae_mem {N : ℕ} (hN : 0 < N) (e : DiagTriFace N)
    (he : e ∈ diagTriIntFaces N) :
    μHE[1] (diagTriFaceSet N e \ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  have hsub : diagTriFaceSet N e \ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ⋃ b ∈ diagTriBdryFaces N, (diagTriFaceSet N e ∩ diagTriFaceSet N b) :=
    fun x ⟨hx, hnot⟩ ↦ by
      have hfr : x ∈ frontier (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [unitSquareOpens.isOpen.frontier_eq]
        exact ⟨(diagTriFaceSet_props hN e).2.2.2.2 hx, hnot⟩
      rw [frontier_unitSquareOpens_eq_biUnion hN] at hfr
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hfr; exact mem_biUnion hb ⟨hx, hxb⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff
    (diagTriBdryFaces N).countable_toSet).2 fun b hb ↦ diagTriFace_pairwise_null hN fun heq ↦ ?_)
  subst heq; have h1 := (Finset.mem_filter.1 he).2; have h2 := (Finset.mem_filter.1 hb).2
  rw [h1] at h2; exact Bool.false_ne_true h2.symm

/-- Concrete 2D uniform `N × N` anti-diagonal right-triangle `PolytopalPartition` of `(0, 1)^2`
with `2 N^2` cells (`Fin N × Fin N × Bool`), splitting each grid square
`(i / N, (i + 1) / N) × (j / N, (j + 1) / N)` along `x 0 + x 1 = (i + j + 1) / N`. -/
def uniformDiagTriPartition (N : ℕ) (hN : 0 < N) : PolytopalPartition 2 unitSquareOpens :=
  let _ : Nonempty (Fin N × Fin N × Bool) := ⟨(⟨0, hN⟩, ⟨0, hN⟩, false)⟩
  PolytopalPartition.ofConvexCells
    (Fin N × Fin N × Bool) (DiagTriFace N) (by norm_num) (fun _ ↦ Option (Fin 2))
    diagTriNormal (diagTriOffset N)
    (by intro K m; exact diagTriNormal_norm K m) (by intro K; exact diagTriNormal_pairwise_ne K)
    (by intro K; exact diagTri_nonempty hN K)
    (by intro K; exact (FiniteElement.isBounded_openBox
      (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)).subset (diagTri_subset_unitSquare hN K))
    (by intro K; exact diagTri_subset_unitSquare hN K)
    (by exact diagTri_pairwise_disjoint hN) (by exact volume_sdiff_diagTri hN)
    (diagTriFaceSet N) diagTriFaceNormal diagTriFaceOffset
    (by rintro (⟨k, _, _⟩ | _); exacts [norm_diagTriAxisVec k,
        norm_diagTriVec2_eq_one _ _ (by nlinarith [inv_sqrt_two_sq])])
    (by rintro (⟨k, _, _⟩ | _) x hx <;> simp only [diagTriFaceSet, diagTriFaceNormal,
          diagTriFaceOffset, mem_ofPred_eq, inner_diagTriAxisVec, inner_diagTriVec2] at hx ⊢
        · exact hx.1
        · rw [← mul_add, hx.2])
    (by intro e; exact (diagTriFaceSet_props hN e).1)
    (by intro e; exact (diagTriFaceSet_props hN e).2.1)
    (by intro e; exact (diagTriFaceSet_props hN e).2.2.1)
    (by intro e; exact (diagTriFaceSet_props hN e).2.2.2.1)
    (by exact diagTriFace_pairwise_null hN) diagTriCellFaces diagTriOutNormal
    (by rintro K (⟨k, _, _⟩ | _) _ <;> cases hb : K.2.2 <;>
        simp [diagTriOutNormal, diagTriFaceNormal, hb])
    (by intro K e he; obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 he
        refine ⟨m, ?_, (polyhedronFacet_diagTri_eq hN K m).ge⟩
        cases m <;> cases hb : K.2.2 <;>
          simp [diagTriEdgeOfFacet, diagTriOutNormal, diagTriNormal, hb])
    (by intro K m
        have hsub : TauCeti.polyhedronFacet (diagTriNormal K) (diagTriOffset N K) m ⊆
            ⋃ e ∈ diagTriCellFaces K, diagTriFaceSet N e := by
          rw [polyhedronFacet_diagTri_eq hN K m]
          exact subset_biUnion_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
        rw [sdiff_eq_empty.2 hsub, measure_empty])
    (diagTriIntFaces N) (diagTriBdryFaces N)
    (by exact Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by rw [h1] at h2; cases h2)
    (by ext e; simp only [mem_union, Finset.mem_coe, diagTriIntFaces, diagTriBdryFaces,
          Finset.mem_filter, Finset.mem_univ, true_and, mem_univ, iff_true]
        cases isDiagTriIntFace e <;> simp)
    (by exact diagTriIntFaces_cells) (by exact diagTriIntFaces_ae_mem hN)
    (by exact diagTriBdryFaces_cells hN)
    (by intro e he; rw [frontier_unitSquareOpens_eq_biUnion hN]; exact subset_biUnion_of_mem he)
    (by rw [frontier_unitSquareOpens_eq_biUnion hN])

private lemma diam_diagTri {N : ℕ} (hN : 0 < N) (K : Fin N × Fin N × Bool) :
    Metric.diam (TauCeti.openPolyhedron (diagTriNormal K) (diagTriOffset N K)) =
      Real.sqrt 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [← Metric.diam_closure,
    TauCeti.closure_openPolyhedron_eq_closedPolyhedron (diagTri_nonempty hN K)]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_) ?_
  · obtain ⟨ax, bx, cx, dx⟩ := diagTri_closed_box_bounds K hx
    obtain ⟨ay, by_, cy, dy⟩ := diagTri_closed_box_bounds K hy
    have h0 : |x 0 - y 0| ≤ 1 / N :=
      abs_le.2 ⟨by linarith [add_div (K.1 : ℝ) 1 N], by linarith [add_div (K.1 : ℝ) 1 N]⟩
    have h1 : |x 1 - y 1| ≤ 1 / N :=
      abs_le.2 ⟨by linarith [add_div (K.2.1 : ℝ) 1 N], by linarith [add_div (K.2.1 : ℝ) 1 N]⟩
    have hsq : dist x y ^ 2 ≤ (Real.sqrt 2 / N) ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_two, div_pow, Real.sq_sqrt zero_le_two]
      simp only [PiLp.sub_apply]
      have h0s := sq_abs (x 0 - y 0) ▸ pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1s := sq_abs (x 1 - y 1) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith [show (1 / (N : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2 = 2 / (N : ℝ) ^ 2 by ring]
    nlinarith [dist_nonneg (x := x) (y := y), div_nonneg (Real.sqrt_nonneg 2) hNpos.le]
  · let p₁ := diagTriVec2 (((K.1 : ℝ) + 1) / N) ((K.2.1 : ℝ) / N)
    let p₂ := diagTriVec2 ((K.1 : ℝ) / N) (((K.2.1 : ℝ) + 1) / N)
    have h1 : (K.1 : ℝ) / N ≤ ((K.1 : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    have h2 : (K.2.1 : ℝ) / N ≤ ((K.2.1 : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hs : ((K.1 : ℝ) + 1) / N + (K.2.1 : ℝ) / N = ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N := by ring
    have hs' : (K.1 : ℝ) / N + ((K.2.1 : ℝ) + 1) / N = ((K.1 : ℝ) + (K.2.1 : ℝ) + 1) / N := by
      ring
    have hp₁ : p₁ ∈ TauCeti.closedPolyhedron (diagTriNormal K) (diagTriOffset N K) := by
      rw [mem_diagTri_closed_iff]; cases K.2.2 <;> simp [p₁, h1, h2, hs]
    have hp₂ : p₂ ∈ TauCeti.closedPolyhedron (diagTriNormal K) (diagTriOffset N K) := by
      rw [mem_diagTri_closed_iff]; cases K.2.2 <;> simp [p₂, h1, h2, hs']
    have hbdd : Bornology.IsBounded
        (TauCeti.closedPolyhedron (diagTriNormal K) (diagTriOffset N K)) := by
      rw [← TauCeti.closure_openPolyhedron_eq_closedPolyhedron (diagTri_nonempty hN K)]
      exact ((FiniteElement.isBounded_openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)).subset
        (diagTri_subset_unitSquare hN K)).closure
    have hdist : dist p₁ p₂ = Real.sqrt 2 / N := by
      have hsq : dist p₁ p₂ ^ 2 = (Real.sqrt 2 / N) ^ 2 := by
        rw [dist_eq_norm, norm_sq_eq_two, div_pow, Real.sq_sqrt zero_le_two]
        simp only [p₁, p₂, PiLp.sub_apply, diagTriVec2_zero, diagTriVec2_one]
        field_simp [hNpos.ne']; ring
      nlinarith [dist_nonneg (x := p₁) (y := p₂), div_nonneg (Real.sqrt_nonneg 2) hNpos.le]
    exact hdist ▸ Metric.dist_le_diam_of_mem hbdd hp₁ hp₂

/-- Every triangle element of `uniformDiagTriPartition N hN` has exact diameter `√2 / N`. -/
@[simp, grind =]
theorem cellDiam_uniformDiagTriPartition (N : ℕ) (hN : 0 < N)
    (K : (uniformDiagTriPartition N hN).Cell) :
    (uniformDiagTriPartition N hN).cellDiam K = Real.sqrt 2 / (N : ℝ) :=
  diam_diagTri hN K

/-- The global mesh size of `uniformDiagTriPartition N hN` equals `√2 / N`. -/
@[simp, grind =]
theorem meshSize_uniformDiagTriPartition (N : ℕ) (hN : 0 < N) :
    (uniformDiagTriPartition N hN).meshSize = Real.sqrt 2 / (N : ℝ) := by
  rw [PolytopalPartition.meshSize_def]
  simp_rw [cellDiam_uniformDiagTriPartition N hN]
  exact Finset.sup'_const Finset.univ_nonempty (Real.sqrt 2 / (N : ℝ))

/-- Explicit uniform shape regularity `IsShapeRegular 3 (1 / 8)` for
`uniformDiagTriPartition N hN` across all grid resolutions `N ≥ 1`. -/
theorem isShapeRegular_uniformDiagTriPartition (N : ℕ) (hN : 0 < N) :
    (uniformDiagTriPartition N hN).IsShapeRegular 3 (1 / 8) :=
  ⟨by norm_num, by norm_num,
   fun _ ↦ by change Fintype.card PUnit ≤ 3; simp,
   fun K ↦ (Finset.card_image_le (f := diagTriEdgeOfFacet K) (s := Finset.univ)).trans (by simp),
   fun _ _ ↦ by change Fintype.card (Option (Fin 2)) ≤ 3; simp,
   fun K _ ↦ ⟨diagTriCenter N K, by
     rw [cellDiam_uniformDiagTriPartition N hN K]; exact ball_diagTriCenter_subset hN K⟩,
   fun _ j₁ j₂ ↦ Subsingleton.elim (α := PUnit) j₁ j₂ ▸ Relation.ReflTransGen.refl⟩

/-- The family `uniformDiagTriPartition N hN` (`N ≥ 1`) is uniformly shape-regular with
combinatorial bound `N_sub = 3`. -/
theorem exists_isShapeRegular_uniformDiagTriPartition :
    ∃ ρ₀ > 0, ∀ (N : ℕ) (hN : 0 < N),
      (uniformDiagTriPartition N hN).IsShapeRegular 3 ρ₀ :=
  ⟨1 / 8, by norm_num, isShapeRegular_uniformDiagTriPartition⟩

end UniformDiagTri

end WeakGalerkin

end
