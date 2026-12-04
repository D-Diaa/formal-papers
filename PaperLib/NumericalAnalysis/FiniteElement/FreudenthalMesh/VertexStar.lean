module

public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.Triangulation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Measure

/-!
# Simplicial Vertex Stars, Overlap Multiplicity, and Finite-Overlap $L^2$ Bounds

Develops closed stars, vertex stars, combinatorial face stars and closures, and iterated vertex
stars ($\mathrm{star}(\mathrm{closure}(\mathrm{star}(\nu)))$) on general real geometric simplicial
complexes `Geometry.SimplicialComplex ℝ E`, specializes them to the uniform Freudenthal–Kuhn
triangulation `FiniteElement.freudenthalSimplicialComplex` of $[0, 1]^d \subset \mathbb{R}^d$ with
exact facet and interior-point overlap multiplicity $d + 1$ alongside corner-vertex sharpness
($2^d$ for all $N \ge 1$) and $N \ge 2$ strictness witnesses, and proves finite-overlap pointwise
and Bochner $L^2$ sum inequalities.

## Main declarations

- **General simplicial stars and iterated stars (`Geometry.SimplicialComplex`)**:
  `closedSimplexStar`, `vertexStar`, `faceStar`, `faceSetStar`, `faceClosure`,
  `iteratedVertexStar`, `closedSimplexStar_antitone`, `closedSimplexStar_subset_space`,
  `vertexStar_subset_space`, `self_mem_vertexStar`, `vertexStar_eq_empty_of_notMem_vertices`,
  `iUnion_vertexStar_eq_space`, `vertexStar_subset_iteratedVertexStar`,
  `iteratedVertexStar_subset_space`, `isCompact_closedSimplexStar`, `isClosed_closedSimplexStar`,
  `isCompact_vertexStar`, `isClosed_vertexStar`, `isCompact_iteratedVertexStar`,
  `isClosed_iteratedVertexStar`, `vertexStar_eq_biUnion_facets_of_forall_subset_facet`.
- **Freudenthal–Kuhn vertex stars and exact overlap multiplicity (`FiniteElement`)**:
  `exists_mem_facets_subset_of_mem_faces_freudenthalSimplicialComplex`,
  `vertexStar_freudenthalSimplicialComplex_eq_biUnion_facets`,
  `vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior`,
  `isCompact_vertexStar_freudenthalSimplicialComplex`,
  `isClosed_vertexStar_freudenthalSimplicialComplex`,
  `nonempty_interior_closedInterior_freudenthalSimplex`,
  `convexHull_subset_vertexStar_freudenthalSimplicialComplex_iff`,
  `ncard_vertices_subset_vertexStar_of_mem_facets`,
  `vertices_mem_vertexStar_eq_range_of_mem_interior_closedInterior`,
  `ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior`,
  `vertexStar_zero_freudenthalSimplicialComplex_one`,
  `zero_mem_vertexStar_freudenthalSimplicialComplex_one`,
  `ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one`,
  `ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex`,
  `vertexStar_zero_ssubset_unitCubeClosed_of_two_le`,
  `ae_volume_ncard_vertices_mem_vertexStar_le`.
- **Finite-overlap pointwise and Bochner $L^2$ bounds (`FiniteElement`)**:
  `norm_sum_sq_le_card_support_mul_sum_norm_sq`,
  `norm_sum_sq_le_ncard_support_mul_sum_norm_sq`,
  `integral_norm_sum_sq_le_of_ae_support_card_le`,
  `integral_norm_sum_sq_le_of_ae_support_ncard_le`,
  `integral_norm_sum_sq_le_of_support_subset_vertexStar`.
-/

@[expose] public section

open MeasureTheory Set

/-! ### 1. Simplicial Star, Closure, and Iterated Star on `Geometry.SimplicialComplex` -/

namespace Geometry.SimplicialComplex

section AlgebraicStar

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Geometric closed star $\mathrm{star}(p) = \bigcup_{s \in K,\, p \subseteq s} \mathrm{conv}(s)$
of a finite vertex set $p$ in a real geometric simplicial complex $K$. -/
def closedSimplexStar (K : SimplicialComplex ℝ E) (p : Finset E) : Set E :=
  ⋃ s ∈ K.faces, ⋃ (_ : p ⊆ s), convexHull ℝ (s : Set E)

/-- Definitional expansion of `Geometry.SimplicialComplex.closedSimplexStar`. -/
theorem closedSimplexStar_def (K : SimplicialComplex ℝ E) (p : Finset E) :
    K.closedSimplexStar p = ⋃ s ∈ K.faces, ⋃ (_ : p ⊆ s), convexHull ℝ (s : Set E) := rfl

/-- Membership characterization for `K.closedSimplexStar p`. -/
@[simp, grind =] theorem mem_closedSimplexStar_iff {K : SimplicialComplex ℝ E} {p : Finset E}
    {x : E} :
    x ∈ K.closedSimplexStar p ↔ ∃ s ∈ K.faces, p ⊆ s ∧ x ∈ convexHull ℝ (s : Set E) := by
  simp only [closedSimplexStar_def, mem_iUnion, exists_prop]

/-- Geometric closed vertex star $\mathrm{star}(\nu) = \mathrm{star}(\{\nu\})$ of a point
$\nu \in E$ in a real geometric simplicial complex $K$. -/
def vertexStar (K : SimplicialComplex ℝ E) (ν : E) : Set E := K.closedSimplexStar {ν}

/-- Definitional expansion of `Geometry.SimplicialComplex.vertexStar`. -/
theorem vertexStar_def (K : SimplicialComplex ℝ E) (ν : E) :
    K.vertexStar ν = K.closedSimplexStar {ν} := rfl

/-- Membership characterization for `K.vertexStar ν`. -/
@[simp, grind =] theorem mem_vertexStar_iff {K : SimplicialComplex ℝ E} {ν x : E} :
    x ∈ K.vertexStar ν ↔ ∃ s ∈ K.faces, ν ∈ s ∧ x ∈ convexHull ℝ (s : Set E) := by
  simp [vertexStar_def]

/-- Combinatorial star $\{s \in K.\mathrm{faces} \mid p \subseteq s\}$ of a finite vertex set $p$ in
$K$. -/
def faceStar (K : SimplicialComplex ℝ E) (p : Finset E) : Set (Finset E) :=
  {s ∈ K.faces | p ⊆ s}

/-- Definitional expansion of `Geometry.SimplicialComplex.faceStar`. -/
theorem faceStar_def (K : SimplicialComplex ℝ E) (p : Finset E) :
    K.faceStar p = {s ∈ K.faces | p ⊆ s} := rfl

/-- Membership characterization for `K.faceStar p`. -/
@[simp, grind =] theorem mem_faceStar_iff {K : SimplicialComplex ℝ E} {p s : Finset E} :
    s ∈ K.faceStar p ↔ s ∈ K.faces ∧ p ⊆ s := Iff.rfl

/-- Combinatorial star $\bigcup_{p \in S} K.\mathrm{faceStar}(p)$ of a collection of finite sets
$S$. -/
def faceSetStar (K : SimplicialComplex ℝ E) (S : Set (Finset E)) : Set (Finset E) :=
  ⋃ p ∈ S, K.faceStar p

/-- Definitional expansion of `Geometry.SimplicialComplex.faceSetStar`. -/
theorem faceSetStar_def (K : SimplicialComplex ℝ E) (S : Set (Finset E)) :
    K.faceSetStar S = ⋃ p ∈ S, K.faceStar p := rfl

/-- Membership characterization for `K.faceSetStar S`. -/
@[simp, grind =] theorem mem_faceSetStar_iff {K : SimplicialComplex ℝ E}
    {S : Set (Finset E)} {s : Finset E} :
    s ∈ K.faceSetStar S ↔ ∃ p ∈ S, s ∈ K.faces ∧ p ⊆ s := by
  simp only [faceSetStar_def, mem_iUnion, mem_faceStar_iff, exists_prop]

/-- Combinatorial closure $\{t \in K.\mathrm{faces} \mid \exists s \in S,\, t \subseteq s\}$ of a
collection of faces $S$ in $K$. -/
def faceClosure (K : SimplicialComplex ℝ E) (S : Set (Finset E)) : Set (Finset E) :=
  {t ∈ K.faces | ∃ s ∈ S, t ⊆ s}

/-- Definitional expansion of `Geometry.SimplicialComplex.faceClosure`. -/
theorem faceClosure_def (K : SimplicialComplex ℝ E) (S : Set (Finset E)) :
    K.faceClosure S = {t ∈ K.faces | ∃ s ∈ S, t ⊆ s} := rfl

/-- Membership characterization for `K.faceClosure S`. -/
@[simp, grind =] theorem mem_faceClosure_iff {K : SimplicialComplex ℝ E}
    {S : Set (Finset E)} {t : Finset E} :
    t ∈ K.faceClosure S ↔ t ∈ K.faces ∧ ∃ s ∈ S, t ⊆ s := Iff.rfl

/-- Iterated geometric vertex star, realizing $\mathrm{star}(\mathrm{closure}(\mathrm{star}(\nu)))$
as the union of convex hulls of faces meeting some face incident to $\nu$. -/
def iteratedVertexStar (K : SimplicialComplex ℝ E) (ν : E) : Set E :=
  ⋃ s ∈ K.faceSetStar (K.faceClosure (K.faceStar {ν})), convexHull ℝ (s : Set E)

/-- Definitional expansion of `Geometry.SimplicialComplex.iteratedVertexStar`. -/
theorem iteratedVertexStar_def (K : SimplicialComplex ℝ E) (ν : E) :
    K.iteratedVertexStar ν =
      ⋃ s ∈ K.faceSetStar (K.faceClosure (K.faceStar {ν})), convexHull ℝ (s : Set E) := rfl

/-- Membership characterization for `K.iteratedVertexStar ν`. -/
@[simp, grind =] theorem mem_iteratedVertexStar_iff {K : SimplicialComplex ℝ E} {ν x : E} :
    x ∈ K.iteratedVertexStar ν ↔
      ∃ s ∈ K.faceSetStar (K.faceClosure (K.faceStar {ν})), x ∈ convexHull ℝ (s : Set E) := by
  rw [iteratedVertexStar_def, mem_iUnion₂]
  exact exists_congr fun _ ↦ exists_prop

/-- `K.closedSimplexStar p` equals the union of `convexHull ℝ s` over `s ∈ K.faceStar p`. -/
theorem closedSimplexStar_eq_biUnion_faceStar (K : SimplicialComplex ℝ E) (p : Finset E) :
    K.closedSimplexStar p = ⋃ s ∈ K.faceStar p, convexHull ℝ (s : Set E) := by
  ext x
  simp only [mem_closedSimplexStar_iff, mem_iUnion, mem_faceStar_iff, exists_prop, and_assoc]

/-- At the empty vertex set, `K.closedSimplexStar ∅` coincides with `K.space`. -/
@[simp] theorem closedSimplexStar_empty (K : SimplicialComplex ℝ E) :
    K.closedSimplexStar ∅ = K.space := by
  ext x; simp [mem_space_iff]

/-- Every face in `K.faceStar p` belongs to `K.faces`. -/
theorem faceStar_subset_faces (K : SimplicialComplex ℝ E) (p : Finset E) :
    K.faceStar p ⊆ K.faces := fun _ hs ↦ hs.1

/-- Every face in `K.faceSetStar S` belongs to `K.faces`. -/
theorem faceSetStar_subset_faces (K : SimplicialComplex ℝ E) (S : Set (Finset E)) :
    K.faceSetStar S ⊆ K.faces := by
  intro s hs; obtain ⟨_, _, hsK, _⟩ := mem_faceSetStar_iff.mp hs; exact hsK

/-- Every face in `K.faceClosure S` belongs to `K.faces`. -/
theorem faceClosure_subset_faces (K : SimplicialComplex ℝ E) (S : Set (Finset E)) :
    K.faceClosure S ⊆ K.faces := fun _ ht ↦ ht.1

/-- Shared-vertex characterization of `K.iteratedVertexStar ν`: `x` belongs to the iterated star of
`ν` iff `x ∈ convexHull ℝ s` for some face `s ∈ K.faces` sharing a vertex with a face containing
`ν`. -/
theorem mem_iteratedVertexStar_iff_exists_shared_vertex {K : SimplicialComplex ℝ E} {ν x : E} :
    x ∈ K.iteratedVertexStar ν ↔
      ∃ s ∈ K.faces, (∃ u ∈ K.faces, ν ∈ u ∧ ∃ w, w ∈ s ∧ w ∈ u) ∧
        x ∈ convexHull ℝ (s : Set E) := by
  rw [mem_iteratedVertexStar_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨t, ht, hsK, hts⟩ := mem_faceSetStar_iff.mp hs
    obtain ⟨htK, u, hu, htu⟩ := mem_faceClosure_iff.mp ht
    obtain ⟨huK, hνu⟩ := mem_faceStar_iff.mp hu
    obtain ⟨w, hwt⟩ := K.nonempty_of_mem_faces htK
    exact ⟨s, hsK, ⟨u, huK, Finset.singleton_subset_iff.mp hνu, w, hts hwt, htu hwt⟩, hx⟩
  · rintro ⟨s, hsK, ⟨u, huK, hνu, w, hws, hwu⟩, hx⟩
    refine ⟨s, mem_faceSetStar_iff.mpr ⟨{w}, mem_faceClosure_iff.mpr
      ⟨K.down_closed hsK (Finset.singleton_subset_iff.mpr hws) (Finset.singleton_nonempty w),
       u, mem_faceStar_iff.mpr ⟨huK, Finset.singleton_subset_iff.mpr hνu⟩,
       Finset.singleton_subset_iff.mpr hwu⟩,
      hsK, Finset.singleton_subset_iff.mpr hws⟩, hx⟩

/-- Inclusion of vertex subsets reverses inclusion of geometric closed stars. -/
theorem closedSimplexStar_antitone (K : SimplicialComplex ℝ E) {p₁ p₂ : Finset E}
    (hp : p₁ ⊆ p₂) :
    K.closedSimplexStar p₂ ⊆ K.closedSimplexStar p₁ := by
  intro x hx
  obtain ⟨s, hs, hp₂s, hxs⟩ := mem_closedSimplexStar_iff.mp hx
  exact mem_closedSimplexStar_iff.mpr ⟨s, hs, hp.trans hp₂s, hxs⟩

/-- Every closed star `K.closedSimplexStar p` is contained in the underlying polyhedron
`K.space`. -/
theorem closedSimplexStar_subset_space (K : SimplicialComplex ℝ E) (p : Finset E) :
    K.closedSimplexStar p ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, _, hxs⟩ := mem_closedSimplexStar_iff.mp hx
  exact K.convexHull_subset_space hs hxs

/-- Every vertex star `K.vertexStar ν` is contained in `K.space`. -/
theorem vertexStar_subset_space (K : SimplicialComplex ℝ E) (ν : E) :
    K.vertexStar ν ⊆ K.space :=
  K.closedSimplexStar_subset_space {ν}

/-- If `s ∈ K.faces` and `ν ∈ s`, then `convexHull ℝ s ⊆ K.vertexStar ν`. -/
theorem convexHull_subset_vertexStar_of_mem_faces {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {ν : E} (hν : ν ∈ s) :
    convexHull ℝ (s : Set E) ⊆ K.vertexStar ν :=
  fun _ hx ↦ mem_vertexStar_iff.mpr ⟨s, hs, hν, hx⟩

/-- Every vertex `ν ∈ K.vertices` belongs to its own vertex star `K.vertexStar ν`. -/
theorem self_mem_vertexStar {K : SimplicialComplex ℝ E} {ν : E} (hν : ν ∈ K.vertices) :
    ν ∈ K.vertexStar ν :=
  mem_vertexStar_iff.mpr
    ⟨{ν}, mem_vertices.mp hν, Finset.mem_singleton_self ν, subset_convexHull ℝ _ (by simp)⟩

/-- If `ν ∉ K.vertices`, then `K.vertexStar ν` is empty. -/
theorem vertexStar_eq_empty_of_notMem_vertices {K : SimplicialComplex ℝ E} {ν : E}
    (hν : ν ∉ K.vertices) : K.vertexStar ν = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ hν ?_
  obtain ⟨s, hs, hνs, _⟩ := mem_vertexStar_iff.mp hx
  exact mem_vertices.mpr
    (K.down_closed hs (Finset.singleton_subset_iff.mpr hνs) (Finset.singleton_nonempty ν))

/-- A point `ν` belongs to `K.vertexStar ν` if and only if `ν ∈ K.vertices`. -/
theorem self_mem_vertexStar_iff {K : SimplicialComplex ℝ E} {ν : E} :
    ν ∈ K.vertexStar ν ↔ ν ∈ K.vertices :=
  ⟨fun h ↦ by_contra fun hnot ↦ by simp [K.vertexStar_eq_empty_of_notMem_vertices hnot] at h,
   K.self_mem_vertexStar⟩

/-- `K.vertexStar ν` is nonempty if and only if `ν ∈ K.vertices`. -/
@[simp] theorem vertexStar_nonempty_iff {K : SimplicialComplex ℝ E} {ν : E} :
    (K.vertexStar ν).Nonempty ↔ ν ∈ K.vertices :=
  ⟨fun ⟨_, hx⟩ ↦ by_contra fun hnot ↦ by
    simp [K.vertexStar_eq_empty_of_notMem_vertices hnot] at hx,
   fun hν ↦ ⟨ν, K.self_mem_vertexStar hν⟩⟩

/-- The vertex stars of `K` cover the underlying polyhedron `K.space`. -/
theorem iUnion_vertexStar_eq_space (K : SimplicialComplex ℝ E) :
    (⋃ ν ∈ K.vertices, K.vertexStar ν) = K.space := by
  refine Subset.antisymm (iUnion₂_subset fun ν _ ↦ K.vertexStar_subset_space ν) fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨ν, hνs⟩ := K.nonempty_of_mem_faces hs
  have hν : ν ∈ K.vertices := mem_vertices.mpr
    (K.down_closed hs (Finset.singleton_subset_iff.mpr hνs) (Finset.singleton_nonempty ν))
  exact mem_iUnion₂.mpr ⟨ν, hν, mem_vertexStar_iff.mpr ⟨s, hs, hνs, hxs⟩⟩

/-- Every vertex star `K.vertexStar ν` is contained in the iterated vertex star
`K.iteratedVertexStar ν`. -/
theorem vertexStar_subset_iteratedVertexStar (K : SimplicialComplex ℝ E) (ν : E) :
    K.vertexStar ν ⊆ K.iteratedVertexStar ν := by
  intro x hx
  obtain ⟨s, hs, hνs, hxs⟩ := mem_vertexStar_iff.mp hx
  exact mem_iteratedVertexStar_iff.mpr
    ⟨s, mem_faceSetStar_iff.mpr
      ⟨s, mem_faceClosure_iff.mpr
        ⟨hs, s, mem_faceStar_iff.mpr ⟨hs, Finset.singleton_subset_iff.mpr hνs⟩, Subset.rfl⟩,
       hs, Subset.rfl⟩, hxs⟩

/-- Every iterated vertex star `K.iteratedVertexStar ν` is contained in `K.space`. -/
theorem iteratedVertexStar_subset_space (K : SimplicialComplex ℝ E) (ν : E) :
    K.iteratedVertexStar ν ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_iteratedVertexStar_iff.mp hx
  exact K.convexHull_subset_space (K.faceSetStar_subset_faces _ hs) hxs

/-- If every face of `K` is contained in a facet, then `K.closedSimplexStar p` equals the union of
the convex hulls of all facets containing `p`. -/
theorem closedSimplexStar_eq_biUnion_facets_of_forall_subset_facet {K : SimplicialComplex ℝ E}
    (hfac : ∀ s ∈ K.faces, ∃ F ∈ K.facets, s ⊆ F) (p : Finset E) :
    K.closedSimplexStar p = ⋃ F ∈ K.facets, ⋃ (_ : p ⊆ F), convexHull ℝ (F : Set E) := by
  ext x; simp only [mem_closedSimplexStar_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hps, hxs⟩
    obtain ⟨F, hF, hsF⟩ := hfac s hs
    exact ⟨F, hF, hps.trans hsF, convexHull_mono (Finset.coe_subset.mpr hsF) hxs⟩
  · rintro ⟨F, hF, hpF, hxF⟩
    exact ⟨F, K.facets_subset hF, hpF, hxF⟩

/-- If every face of `K` is contained in a facet, then `K.vertexStar ν` equals the union of the
convex hulls of all facets containing `ν`. -/
theorem vertexStar_eq_biUnion_facets_of_forall_subset_facet {K : SimplicialComplex ℝ E}
    (hfac : ∀ s ∈ K.faces, ∃ F ∈ K.facets, s ⊆ F) (ν : E) :
    K.vertexStar ν = ⋃ F ∈ K.facets, ⋃ (_ : ν ∈ F), convexHull ℝ (F : Set E) := by
  simpa [vertexStar_def] using K.closedSimplexStar_eq_biUnion_facets_of_forall_subset_facet hfac {ν}

end AlgebraicStar

section TopologicalStar

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- In a real topological vector space, `K.closedSimplexStar p` is compact whenever `K` has
finitely many faces. -/
theorem isCompact_closedSimplexStar {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite)
    (p : Finset E) : IsCompact (K.closedSimplexStar p) := by
  rw [closedSimplexStar_eq_biUnion_faceStar]
  exact (hfin.subset (K.faceStar_subset_faces p)).isCompact_biUnion
    fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ

/-- In a Hausdorff real topological vector space, `K.closedSimplexStar p` is closed whenever `K` has
finitely many faces. -/
theorem isClosed_closedSimplexStar [T2Space E] {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite)
    (p : Finset E) : IsClosed (K.closedSimplexStar p) :=
  (K.isCompact_closedSimplexStar hfin p).isClosed

/-- In a real topological vector space, `K.vertexStar ν` is compact whenever `K` has finitely many
faces. -/
theorem isCompact_vertexStar {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite) (ν : E) :
    IsCompact (K.vertexStar ν) :=
  K.isCompact_closedSimplexStar hfin {ν}

/-- In a Hausdorff real topological vector space, `K.vertexStar ν` is closed whenever `K` has
finitely many faces. -/
theorem isClosed_vertexStar [T2Space E] {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite)
    (ν : E) : IsClosed (K.vertexStar ν) :=
  (K.isCompact_vertexStar hfin ν).isClosed

/-- In a real topological vector space, `K.iteratedVertexStar ν` is compact whenever `K` has
finitely many faces. -/
theorem isCompact_iteratedVertexStar {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite) (ν : E) :
    IsCompact (K.iteratedVertexStar ν) := by
  rw [iteratedVertexStar_def]
  exact (hfin.subset (K.faceSetStar_subset_faces _)).isCompact_biUnion
    fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ

/-- In a Hausdorff real topological vector space, `K.iteratedVertexStar ν` is closed whenever `K`
has finitely many faces. -/
theorem isClosed_iteratedVertexStar [T2Space E] {K : SimplicialComplex ℝ E} (hfin : K.faces.Finite)
    (ν : E) : IsClosed (K.iteratedVertexStar ν) :=
  (K.isCompact_iteratedVertexStar hfin ν).isClosed

end TopologicalStar

end Geometry.SimplicialComplex

/-! ### 2. Vertex Stars and Exact Overlap Multiplicity on `freudenthalSimplicialComplex` -/

namespace FiniteElement

section FreudenthalVertexStar

/-- Every face of `freudenthalSimplicialComplex d N hN` is contained in a facet. -/
theorem exists_mem_facets_subset_of_mem_faces_freudenthalSimplicialComplex {d N : ℕ} (hN : 1 ≤ N)
    {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hs : s ∈ (freudenthalSimplicialComplex d N hN).faces) :
    ∃ F ∈ (freudenthalSimplicialComplex d N hN).facets, s ⊆ F := by
  classical
  obtain ⟨_, b, hb, π, hsub⟩ := (mem_faces_freudenthalSimplicialComplex_iff hN).mp hs
  let F : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (freudenthalVertex d N b π)
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin d))) = Set.range (freudenthalVertex d N b π) := by
    simp [F]
  exact ⟨F, (mem_facets_freudenthalSimplicialComplex_iff hN).mpr ⟨b, hb, π, hF_coe⟩,
    Finset.coe_subset.mp (hsub.trans_eq hF_coe.symm)⟩

/-- On `freudenthalSimplicialComplex d N hN`, `vertexStar ν` equals the union of `convexHull ℝ F`
over all facets `F` containing `ν`. -/
theorem vertexStar_freudenthalSimplicialComplex_eq_biUnion_facets (d N : ℕ) (hN : 1 ≤ N)
    (ν : EuclideanSpace ℝ (Fin d)) :
    (freudenthalSimplicialComplex d N hN).vertexStar ν =
      ⋃ F ∈ (freudenthalSimplicialComplex d N hN).facets, ⋃ (_ : ν ∈ F),
        convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) :=
  (freudenthalSimplicialComplex d N hN).vertexStar_eq_biUnion_facets_of_forall_subset_facet
    (fun _ hs ↦ exists_mem_facets_subset_of_mem_faces_freudenthalSimplicialComplex hN hs) ν

/-- Explicit subcube-simplex union formula for the vertex star of `ν` in
`freudenthalSimplicialComplex d N hN`. -/
theorem vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior (d N : ℕ) (hN : 1 ≤ N)
    (ν : EuclideanSpace ℝ (Fin d)) :
    (freudenthalSimplicialComplex d N hN).vertexStar ν =
      ⋃ b ∈ cubeBaseFinset d N, ⋃ (π : Equiv.Perm (Fin d)),
        ⋃ (_ : ν ∈ Set.range (freudenthalVertex d N b π)),
          (freudenthalSimplex d N hN b π).closedInterior := by
  classical
  rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_facets]
  ext x; simp only [mem_iUnion, exists_prop, mem_facets_freudenthalSimplicialComplex_iff hN]
  constructor
  · rintro ⟨F, ⟨b, hb, π, hF⟩, hνF, hxF⟩
    have hν : ν ∈ Set.range (freudenthalVertex d N b π) := hF ▸ Finset.mem_coe.mpr hνF
    rw [hF, ← freudenthalSimplex_points d N hN b π,
      (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior] at hxF
    exact ⟨b, hb, π, hν, hxF⟩
  · rintro ⟨b, hb, π, hν, hx⟩
    let F : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (freudenthalVertex d N b π)
    have hF : (F : Set (EuclideanSpace ℝ (Fin d))) = Set.range (freudenthalVertex d N b π) := by
      simp [F]
    refine ⟨F, ⟨b, hb, π, hF⟩, Finset.mem_coe.mp (hF.symm ▸ hν), ?_⟩
    rwa [hF, ← freudenthalSimplex_points d N hN b π,
      (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior]

/-- Every vertex star of `freudenthalSimplicialComplex d N hN` is compact in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_vertexStar_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N)
    (ν : EuclideanSpace ℝ (Fin d)) :
    IsCompact ((freudenthalSimplicialComplex d N hN).vertexStar ν) :=
  (freudenthalSimplicialComplex d N hN).isCompact_vertexStar
    (finite_faces_freudenthalSimplicialComplex d N hN) ν

/-- Every vertex star of `freudenthalSimplicialComplex d N hN` is closed in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_vertexStar_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N)
    (ν : EuclideanSpace ℝ (Fin d)) :
    IsClosed ((freudenthalSimplicialComplex d N hN).vertexStar ν) :=
  (freudenthalSimplicialComplex d N hN).isClosed_vertexStar
    (finite_faces_freudenthalSimplicialComplex d N hN) ν

/-- Every iterated vertex star of `freudenthalSimplicialComplex d N hN` is compact in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_iteratedVertexStar_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N)
    (ν : EuclideanSpace ℝ (Fin d)) :
    IsCompact ((freudenthalSimplicialComplex d N hN).iteratedVertexStar ν) :=
  (freudenthalSimplicialComplex d N hN).isCompact_iteratedVertexStar
    (finite_faces_freudenthalSimplicialComplex d N hN) ν

/-- Every iterated vertex star of `freudenthalSimplicialComplex d N hN` is closed in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_iteratedVertexStar_freudenthalSimplicialComplex (d N : ℕ) (hN : 1 ≤ N)
    (ν : EuclideanSpace ℝ (Fin d)) :
    IsClosed ((freudenthalSimplicialComplex d N hN).iteratedVertexStar ν) :=
  (freudenthalSimplicialComplex d N hN).isClosed_iteratedVertexStar
    (finite_faces_freudenthalSimplicialComplex d N hN) ν

/-- Euclidean radius bound on Freudenthal vertex stars: every `x` in the vertex star of `ν` lies at
Euclidean distance at most $\sqrt{d} / N$ from `ν`. -/
theorem dist_le_of_mem_vertexStar_freudenthalSimplicialComplex {d N : ℕ} (hN : 1 ≤ N)
    {ν x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν) :
    dist x ν ≤ Real.sqrt (d : ℝ) / (N : ℝ) := by
  rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨b, _, π, ⟨k, rfl⟩, hx⟩ := hx
  rw [← diam_closedInterior_freudenthalSimplex hN b π]
  exact Metric.dist_le_diam_of_mem
    (freudenthalSimplex d N hN b π).isCompact_closedInterior.isBounded hx
    ((freudenthalSimplex d N hN b π).point_mem_closedInterior k)

/-- Coordinatewise $1 / N$ bound on Freudenthal vertex stars: every `x` in the vertex star of `ν`
satisfies $|x(r) - \nu(r)| \le 1 / N$ in every coordinate $r \in \mathrm{Fin}(d)$. -/
theorem abs_sub_le_one_div_of_mem_vertexStar_freudenthalSimplicialComplex {d N : ℕ} (hN : 1 ≤ N)
    {ν x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν)
    (r : Fin d) : |x r - ν r| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨b, _, π, ⟨k, rfl⟩, hx⟩ := hx
  have hxr := ((mem_closedInterior_freudenthalSimplex_iff hN b π x).mp hx).1 r
  have hνr := ((mem_closedInterior_freudenthalSimplex_iff hN b π (freudenthalVertex d N b π k)).mp
    ((freudenthalSimplex d N hN b π).point_mem_closedInterior k)).1 r
  exact abs_le.mpr ⟨by rw [neg_div', div_le_iff₀ hNpos]; linarith,
    (le_div_iff₀ hNpos).mpr (by linarith)⟩

/-- Every Freudenthal–Kuhn $d$-simplex has nonempty topological interior in
`EuclideanSpace ℝ (Fin d)`. -/
theorem nonempty_interior_closedInterior_freudenthalSimplex (d N : ℕ) (hN : 1 ≤ N)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) :
    (interior (freudenthalSimplex d N hN b π).closedInterior).Nonempty := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun r ↦ ((b r : ℝ) + ((d : ℝ) - (π.symm r : ℕ)) / ((d : ℝ) + 1)) / (N : ℝ)
  have hy : ∀ r : Fin d,
      (N : ℝ) * x r - (b r : ℝ) = ((d : ℝ) - (π.symm r : ℕ)) / ((d : ℝ) + 1) := fun r ↦ by
    change (N : ℝ) * (((b r : ℝ) + ((d : ℝ) - (π.symm r : ℕ)) / ((d : ℝ) + 1)) / (N : ℝ)) -
      (b r : ℝ) = _
    rw [mul_div_cancel₀ _ hN0, add_sub_cancel_left]
  refine ⟨x, (mem_interior_closedInterior_freudenthalSimplex_iff hN b π x).mpr
    ⟨fun r ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · rw [hy r]
    have hlt : ((π.symm r : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (π.symm r).isLt
    have hnn : (0 : ℝ) ≤ ((π.symm r : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨div_pos (by linarith) hd1, (div_lt_one hd1).mpr (by linarith)⟩
  · dsimp only
    rw [hy (π j), hy (π i)]
    simp only [Equiv.symm_apply_apply]
    have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (by linarith) hd1

private lemma eq_of_mem_interior_closedInterior_of_mem_closedInterior {d N : ℕ} (hN : 1 ≤ N)
    {b₁ b₂ : Fin d → ℤ} {π₁ π₂ : Equiv.Perm (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x ∈ interior (freudenthalSimplex d N hN b₁ π₁).closedInterior)
    (hx₂ : x ∈ (freudenthalSimplex d N hN b₂ π₂).closedInterior) :
    b₁ = b₂ ∧ π₁ = π₂ := by
  obtain ⟨h01₁, hanti₁⟩ := (mem_interior_closedInterior_freudenthalSimplex_iff hN b₁ π₁ x).mp hx₁
  obtain ⟨h01₂, hanti₂⟩ := (mem_closedInterior_freudenthalSimplex_iff hN b₂ π₂ x).mp hx₂
  obtain rfl : b₁ = b₂ := by
    ext r; have h1 := h01₁ r; have h2 := h01₂ r
    have hi1 : (-1 : ℤ) < b₁ r - b₂ r := by
      exact_mod_cast (by push_cast; linarith : (-1 : ℝ) < ((b₁ r - b₂ r : ℤ) : ℝ))
    have hi2 : b₁ r - b₂ r < (1 : ℤ) := by
      exact_mod_cast (by push_cast; linarith : ((b₁ r - b₂ r : ℤ) : ℝ) < 1)
    omega
  refine ⟨rfl, ?_⟩
  have hfid : (fun i ↦ π₂.symm (π₁ i)) = id := StrictMono.eq_id fun i j hij ↦ by
    by_contra hnot
    have h2 := hanti₂ (not_lt.mp hnot)
    simp only [Equiv.apply_symm_apply] at h2
    linarith [hanti₁ hij]
  exact Equiv.ext fun i ↦ (Equiv.symm_apply_eq π₂).mp (congrFun hfid i)

private lemma freudenthalVertex_mem_vertices {d N : ℕ} (hN : 1 ≤ N) {b : Fin d → ℤ}
    (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    freudenthalVertex d N b π k ∈ (freudenthalSimplicialComplex d N hN).vertices := by
  rw [vertices_freudenthalSimplicialComplex]
  exact ⟨kuhnVertex b π k, mem_cubeGridFinset_iff.mpr
    (forall_isCubeGridIndex_kuhnVertex_iff.mpr (mem_cubeBaseFinset_iff.mp hb) k),
    (freudenthalVertex_def d N b π k).symm⟩

/-- An interior point `x` of `(freudenthalSimplex d N hN b π).closedInterior` (`b ∈ cubeBaseFinset`)
lies in `vertexStar ν` if and only if `ν` is one of the $d + 1$ vertices of `(b, π)`. -/
theorem mem_vertexStar_freudenthalSimplicialComplex_of_mem_interior_closedInterior_iff {d N : ℕ}
    (hN : 1 ≤ N) {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d))
    {x ν : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (freudenthalSimplex d N hN b π).closedInterior) :
    x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν ↔
      ν ∈ Set.range (freudenthalVertex d N b π) := by
  rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨b', _, π', hν, hx'⟩
    obtain ⟨rfl, rfl⟩ := eq_of_mem_interior_closedInterior_of_mem_closedInterior hN hx hx'
    exact hν
  · intro hν
    exact ⟨b, hb, π, hν, interior_subset hx⟩

/-- For any facet `s` of `freudenthalSimplicialComplex d N hN` and any `ν`, `convexHull ℝ s` is
contained in `vertexStar ν` if and only if `ν ∈ s`. -/
theorem convexHull_subset_vertexStar_freudenthalSimplicialComplex_iff {d N : ℕ} (hN : 1 ≤ N)
    {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hs : s ∈ (freudenthalSimplicialComplex d N hN).facets)
    {ν : EuclideanSpace ℝ (Fin d)} :
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (freudenthalSimplicialComplex d N hN).vertexStar ν ↔ ν ∈ s := by
  refine ⟨fun hsub ↦ ?_, fun hν ↦
    (freudenthalSimplicialComplex d N hN).convexHull_subset_vertexStar_of_mem_faces
      ((freudenthalSimplicialComplex d N hN).facets_subset hs) hν⟩
  obtain ⟨b, hb, π, hs_eq⟩ := (mem_facets_freudenthalSimplicialComplex_iff hN).mp hs
  obtain ⟨x, hx⟩ := nonempty_interior_closedInterior_freudenthalSimplex d N hN b π
  have hxs : x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hs_eq, ← freudenthalSimplex_points d N hN b π,
      (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior]
    exact interior_subset hx
  have hν_range :=
    (mem_vertexStar_freudenthalSimplicialComplex_of_mem_interior_closedInterior_iff hN hb π hx).mp
      (hsub hxs)
  exact Finset.mem_coe.mp (hs_eq.symm ▸ hν_range)

/-- For any facet `s` of `freudenthalSimplicialComplex d N hN`, the set of vertices whose vertex
star contains `convexHull ℝ s` is precisely `(s : Set _)`. -/
theorem vertices_subset_vertexStar_eq_coe_of_mem_facets {d N : ℕ} (hN : 1 ≤ N)
    {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hs : s ∈ (freudenthalSimplicialComplex d N hN).facets) :
    {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (freudenthalSimplicialComplex d N hN).vertexStar ν} =
      (s : Set (EuclideanSpace ℝ (Fin d))) := by
  ext ν
  simp only [mem_sep_iff, convexHull_subset_vertexStar_freudenthalSimplicialComplex_iff hN hs,
    Finset.mem_coe, and_iff_right_iff_imp]
  intro hνs
  exact Geometry.SimplicialComplex.mem_vertices.mpr
    ((freudenthalSimplicialComplex d N hN).down_closed
      ((freudenthalSimplicialComplex d N hN).facets_subset hs)
      (Finset.singleton_subset_iff.mpr hνs) (Finset.singleton_nonempty ν))

/-- **Exact facet overlap multiplicity $d + 1$**: every facet `s` of
`freudenthalSimplicialComplex d N hN` is contained in the vertex stars of exactly $d + 1$ vertices.
-/
theorem ncard_vertices_subset_vertexStar_of_mem_facets {d N : ℕ} (hN : 1 ≤ N)
    {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hs : s ∈ (freudenthalSimplicialComplex d N hN).facets) :
    {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (freudenthalSimplicialComplex d N hN).vertexStar ν}.ncard = d + 1 := by
  rw [vertices_subset_vertexStar_eq_coe_of_mem_facets hN hs]
  obtain ⟨b, _, π, hs_eq⟩ := (mem_facets_freudenthalSimplicialComplex_iff hN).mp hs
  rw [hs_eq, Set.ncard_range_of_injective (freudenthalVertex_injective hN b π), Nat.card_fin]

/-- For every interior point `x` of `(freudenthalSimplex d N hN b π).closedInterior` with
`b ∈ cubeBaseFinset d N`, the set of mesh vertices whose vertex star contains `x` equals
`Set.range (freudenthalVertex d N b π)`. -/
theorem vertices_mem_vertexStar_eq_range_of_mem_interior_closedInterior {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (freudenthalSimplex d N hN b π).closedInterior) :
    {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν} =
      Set.range (freudenthalVertex d N b π) := by
  ext ν
  simp only [mem_sep_iff,
    mem_vertexStar_freudenthalSimplicialComplex_of_mem_interior_closedInterior_iff hN hb π hx,
    and_iff_right_iff_imp]
  rintro ⟨k, rfl⟩
  exact freudenthalVertex_mem_vertices hN hb π k

/-- **Exact interior-point overlap multiplicity $d + 1$**: every point in the open interior of any
Freudenthal–Kuhn $d$-simplex belongs to the vertex stars of exactly $d + 1$ mesh vertices. -/
theorem ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior {d N : ℕ} (hN : 1 ≤ N)
    {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (freudenthalSimplex d N hN b π).closedInterior) :
    {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν}.ncard = d + 1 := by
  rw [vertices_mem_vertexStar_eq_range_of_mem_interior_closedInterior hN hb π hx,
    Set.ncard_range_of_injective (freudenthalVertex_injective hN b π), Nat.card_fin]

/-- In dimension $d = 2$, every open-triangle interior point lies in exactly $3$ vertex stars. -/
theorem ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior_two {N : ℕ} (hN : 1 ≤ N)
    {b : Fin 2 → ℤ} (hb : b ∈ cubeBaseFinset 2 N) (π : Equiv.Perm (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (freudenthalSimplex 2 N hN b π).closedInterior) :
    {ν ∈ (freudenthalSimplicialComplex 2 N hN).vertices |
      x ∈ (freudenthalSimplicialComplex 2 N hN).vertexStar ν}.ncard = 3 :=
  ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior hN hb π hx

/-- In dimension $d = 3$, every open-tetrahedron interior point lies in exactly $4$ vertex stars. -/
theorem ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior_three {N : ℕ} (hN : 1 ≤ N)
    {b : Fin 3 → ℤ} (hb : b ∈ cubeBaseFinset 3 N) (π : Equiv.Perm (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior (freudenthalSimplex 3 N hN b π).closedInterior) :
    {ν ∈ (freudenthalSimplicialComplex 3 N hN).vertices |
      x ∈ (freudenthalSimplicialComplex 3 N hN).vertexStar ν}.ncard = 4 :=
  ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior hN hb π hx

private lemma eq_zero_of_mem_cubeBaseFinset_one {d : ℕ} {b : Fin d → ℤ}
    (hb : b ∈ cubeBaseFinset d 1) : b = 0 := by
  ext r
  obtain ⟨hlo, hhi⟩ := mem_cubeBaseFinset_iff.mp hb r
  simp only [Nat.cast_one, Pi.zero_apply] at hhi ⊢
  omega

/-- At resolution $N = 1$, the vertex star of the origin $0 \in \mathbb{R}^d$ in
`freudenthalSimplicialComplex d 1 le_rfl` is the entire closed unit hypercube $[0, 1]^d$. -/
theorem vertexStar_zero_freudenthalSimplicialComplex_one (d : ℕ) :
    (freudenthalSimplicialComplex d 1 le_rfl).vertexStar 0 = unitCubeClosed d := by
  refine Subset.antisymm
    (((freudenthalSimplicialComplex d 1 le_rfl).vertexStar_subset_space 0).trans_eq
      (space_freudenthalSimplicialComplex d 1 le_rfl)) ?_
  rw [← iUnion_closedInterior_freudenthalSimplex d 1 le_rfl,
    vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior]
  refine iUnion₂_mono fun b hb ↦ iUnion_mono fun π x hx ↦ ?_
  obtain rfl := eq_zero_of_mem_cubeBaseFinset_one hb
  exact mem_iUnion.mpr ⟨⟨0, by simp⟩, hx⟩

/-- **Boundary-vertex overlap sharpness at $N = 1$**: the origin $0 \in \mathbb{R}^d$ belongs to the
vertex star of **every** mesh vertex of `freudenthalSimplicialComplex d 1 le_rfl`. -/
theorem zero_mem_vertexStar_freudenthalSimplicialComplex_one {d : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ν ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertices) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertexStar ν := by
  rw [Geometry.SimplicialComplex.mem_vertices,
    mem_faces_freudenthalSimplicialComplex_iff le_rfl] at hν
  obtain ⟨_, b, hb, π, hsub⟩ := hν
  obtain rfl := eq_zero_of_mem_cubeBaseFinset_one hb
  have hν_range : ν ∈ Set.range (freudenthalVertex d 1 0 π) :=
    hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self ν))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
      (freudenthalSimplex d 1 le_rfl 0 π).closedInterior := by
    simpa using (freudenthalSimplex d 1 le_rfl 0 π).point_mem_closedInterior 0
  rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior]
  exact mem_iUnion₂.mpr ⟨0, hb, mem_iUnion₂.mpr ⟨π, hν_range, h0_mem⟩⟩

/-- At resolution $N = 1$, the set of mesh vertices whose vertex star contains $0$ is the entire
vertex set `(freudenthalSimplicialComplex d 1 le_rfl).vertices`. -/
theorem vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one (d : ℕ) :
    {ν ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertices |
      (0 : EuclideanSpace ℝ (Fin d)) ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertexStar ν} =
      (freudenthalSimplicialComplex d 1 le_rfl).vertices :=
  sep_eq_self_iff_mem_true.mpr fun _ hν ↦ zero_mem_vertexStar_freudenthalSimplicialComplex_one hν

/-- **Pointwise vertex-overlap sharpness ($2^d$ at $N = 1$)**: at resolution $N = 1$, the origin
$0 \in \mathbb{R}^d$ lies in the vertex stars of all $2^d$ vertices of
`freudenthalSimplicialComplex d 1 le_rfl`, showing that the interior overlap bound $d + 1$ does not
hold at mesh vertices on the boundary of simplices for $d \ge 2$. -/
theorem ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one (d : ℕ) :
    {ν ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertices |
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        (freudenthalSimplicialComplex d 1 le_rfl).vertexStar ν}.ncard = 2 ^ d := by
  rw [vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one,
    ncard_vertices_freudenthalSimplicialComplex]

/-- In dimension $d = 2$ at $N = 1$, the origin lies in $4 > 3$ vertex stars. -/
theorem ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one_two :
    {ν ∈ (freudenthalSimplicialComplex 2 1 le_rfl).vertices |
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (freudenthalSimplicialComplex 2 1 le_rfl).vertexStar ν}.ncard = 4 := by
  rw [ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one]; rfl

/-- In dimension $d = 3$ at $N = 1$, the origin lies in $8 > 4$ vertex stars. -/
theorem ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one_three :
    {ν ∈ (freudenthalSimplicialComplex 3 1 le_rfl).vertices |
      (0 : EuclideanSpace ℝ (Fin 3)) ∈
        (freudenthalSimplicialComplex 3 1 le_rfl).vertexStar ν}.ncard = 8 := by
  rw [ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one]; rfl

/-- For every dimension $d \ge 2$, the vertex-star overlap multiplicity $2^d$ at the origin for
$N = 1$ strictly exceeds the interior overlap multiplicity $d + 1$. -/
theorem lt_ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one {d : ℕ}
    (hd : 2 ≤ d) :
    d + 1 < {ν ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertices |
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        (freudenthalSimplicialComplex d 1 le_rfl).vertexStar ν}.ncard := by
  rw [ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ (2 + k) := Nat.one_le_two_pow
    calc 2 + (k + 1) + 1 = (2 + k + 1) + 1 := by omega
      _ < 2 ^ (2 + k) + 2 ^ (2 + k) := by omega
      _ = 2 ^ (2 + (k + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ]; omega

/-- At any resolution $N \ge 1$, the mesh vertices of `freudenthalSimplicialComplex d N hN` whose
closed vertex star contains the origin $0 \in \mathbb{R}^d$ are precisely the $2^d$ corner-subcube
grid points $\{z / N : z \in \{0, 1\}^d\}$. -/
theorem vertices_zero_mem_vertexStar_freudenthalSimplicialComplex {d N : ℕ} (hN : 1 ≤ N) :
    {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        (freudenthalSimplicialComplex d N hN).vertexStar ν} =
      freudenthalGridPoint d N '' (cubeGridFinset d 1 : Set (Fin d → ℤ)) := by
  ext ν; constructor
  · rintro ⟨_, h0ν⟩
    rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior] at h0ν
    obtain ⟨b, hb, h0ν⟩ := mem_iUnion₂.mp h0ν
    obtain ⟨π, ⟨k, rfl⟩, h0_cl⟩ := mem_iUnion₂.mp h0ν
    have hb0 : b = 0 := by
      rw [mem_closedInterior_freudenthalSimplex_iff] at h0_cl
      ext r
      have hlo := (mem_cubeBaseFinset_iff.mp hb r).1
      have hhi := (h0_cl.1 r).1
      simp only [PiLp.zero_apply, mul_zero, zero_sub, Left.nonneg_neg_iff] at hhi
      have hhi' : b r ≤ 0 := by exact_mod_cast hhi
      simp only [Pi.zero_apply]; omega
    subst hb0
    exact ⟨kuhnVertex 0 π k, Finset.mem_coe.mpr (mem_cubeGridFinset_iff.mpr
      (forall_isCubeGridIndex_kuhnVertex_iff.mpr (isCubeBaseIndex_zero le_rfl) k)),
      (freudenthalVertex_def d N 0 π k).symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hz1 : freudenthalGridPoint d 1 z ∈ (freudenthalSimplicialComplex d 1 le_rfl).vertices := by
      rw [vertices_freudenthalSimplicialComplex]; exact ⟨z, hz, rfl⟩
    have h01 := zero_mem_vertexStar_freudenthalSimplicialComplex_one hz1
    rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior] at h01
    obtain ⟨b, hb, h01⟩ := mem_iUnion₂.mp h01
    obtain rfl := eq_zero_of_mem_cubeBaseFinset_one hb
    obtain ⟨π, ⟨k, hk⟩, _⟩ := mem_iUnion₂.mp h01
    have hzk : kuhnVertex 0 π k = z :=
      freudenthalGridPoint_injective le_rfl (by simpa [freudenthalVertex_def] using hk)
    have hν_vert : freudenthalGridPoint d N z ∈
        (freudenthalSimplicialComplex d N hN).vertices := by
      rw [vertices_freudenthalSimplicialComplex]
      refine ⟨z, Finset.mem_coe.mpr (mem_cubeGridFinset_iff.mpr fun r ↦ ?_), rfl⟩
      obtain ⟨h0, h1⟩ := mem_cubeGridFinset_iff.mp (Finset.mem_coe.mp hz) r
      exact ⟨h0, h1.trans (by exact_mod_cast hN)⟩
    refine ⟨hν_vert, ?_⟩
    rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
        (freudenthalSimplex d N hN 0 π).closedInterior := by
      simpa using (freudenthalSimplex d N hN 0 π).point_mem_closedInterior 0
    exact mem_iUnion₂.mpr ⟨0, mem_cubeBaseFinset_iff.mpr (isCubeBaseIndex_zero hN),
      mem_iUnion₂.mpr ⟨π, ⟨k, by rw [freudenthalVertex_def, hzk]⟩, h0_mem⟩⟩

/-- **Pointwise vertex-overlap sharpness ($2^d$ for all $N \ge 1$)**: at every resolution $N \ge 1$,
the origin $0 \in \mathbb{R}^d$ lies in the closed vertex stars of exactly $2^d$ vertices of
`freudenthalSimplicialComplex d N hN` (namely $4 > 3$ in $d = 2$ and $8 > 4$ in $d = 3$). -/
theorem ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex {d N : ℕ} (hN : 1 ≤ N) :
    {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        (freudenthalSimplicialComplex d N hN).vertexStar ν}.ncard = 2 ^ d := by
  rw [vertices_zero_mem_vertexStar_freudenthalSimplicialComplex hN,
    Set.ncard_image_of_injective _ (freudenthalGridPoint_injective hN),
    Set.ncard_coe_finset, card_cubeGridFinset]

/-- For every dimension $d \ge 2$ and every resolution $N \ge 1$, the pointwise vertex-star overlap
multiplicity $2^d$ at the origin strictly exceeds the interior overlap multiplicity $d + 1$. -/
theorem lt_ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex {d N : ℕ}
    (hd : 2 ≤ d) (hN : 1 ≤ N) :
    d + 1 < {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        (freudenthalSimplicialComplex d N hN).vertexStar ν}.ncard := by
  rw [ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex hN,
    ← ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one d]
  exact lt_ncard_vertices_zero_mem_vertexStar_freudenthalSimplicialComplex_one hd

/-- **Strictness / non-tautology witness ($N \ge 2$)**: for $1 \le d$ and $2 \le N$, the vertex star
of the origin in `freudenthalSimplicialComplex d N` is a strict subset of $[0, 1]^d$. -/
theorem vertexStar_zero_ssubset_unitCubeClosed_of_two_le {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    (freudenthalSimplicialComplex d N (by omega)).vertexStar 0 ⊂ unitCubeClosed d := by
  have hN₁ : 1 ≤ N := by omega
  refine ssubset_iff_subset_not_subset.mpr
    ⟨((freudenthalSimplicialComplex d N hN₁).vertexStar_subset_space 0).trans_eq
      (space_freudenthalSimplicialComplex d N hN₁), fun hsub ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hx₁_cube : x₁ ∈ unitCubeClosed d := mem_unitCubeClosed_iff.mpr fun _ ↦
    ⟨by change (0 : ℝ) ≤ 1; norm_num, le_rfl⟩
  have hbd := abs_sub_le_one_div_of_mem_vertexStar_freudenthalSimplicialComplex hN₁
    (hsub hx₁_cube) ⟨0, hd⟩
  have hx₁_eval : x₁ ⟨0, hd⟩ - (0 : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩ = 1 := by simp [x₁]
  rw [hx₁_eval, abs_one, le_div_iff₀ (Nat.cast_pos.mpr hN₁), one_mul] at hbd
  have hN_le : N ≤ 1 := by exact_mod_cast hbd
  omega

/-- With respect to Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)`, almost every point $x$ belongs
to the vertex stars of at most $d + 1$ vertices of `freudenthalSimplicialComplex d N hN`. -/
theorem ae_volume_ncard_vertices_mem_vertexStar_le (d N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume,
      {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
        x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν}.ncard ≤ d + 1 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ b ∈ cubeBaseFinset d N, ⋃ π : Equiv.Perm (Fin d),
      frontier (freudenthalSimplex d N hN b π).closedInterior
  have hB_null : MeasureTheory.volume B = 0 := by
    refine (measure_biUnion_null_iff (cubeBaseFinset d N).finite_toSet.countable).mpr fun b _ ↦
      measure_iUnion_null fun π ↦ ?_
    rw [← (freudenthalSimplex d N hN b π).convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _).addHaar_frontier MeasureTheory.volume
  filter_upwards [compl_mem_ae_iff.mpr hB_null] with x hxB
  by_cases hxc : x ∈ unitCubeClosed d
  · rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hxc
    obtain ⟨b, hb, hxc⟩ := mem_iUnion₂.mp hxc
    obtain ⟨π, hx_cl⟩ := mem_iUnion.mp hxc
    have hx_int : x ∈ interior (freudenthalSimplex d N hN b π).closedInterior := by
      by_contra hx_not
      exact hxB (mem_iUnion₂.mpr ⟨b, hb, mem_iUnion.mpr ⟨π,
        ⟨subset_closure hx_cl, hx_not⟩⟩⟩)
    exact (ncard_vertices_mem_vertexStar_of_mem_interior_closedInterior hN hb π hx_int).le
  · have hemp : {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
        x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun ν ⟨_, hxν⟩ ↦ hxc ?_
      have hsub := ((freudenthalSimplicialComplex d N hN).vertexStar_subset_space ν).trans_eq
        (space_freudenthalSimplicialComplex d N hN)
      exact hsub hxν
    rw [hemp]; simp

end FreudenthalVertexStar

/-! ### 3. Finite-Overlap Pointwise & Bochner $L^2$ Sum Inequalities -/

section FiniteOverlapBounds

/-- **Pointwise finite-overlap norm-squared inequality**: in any seminormed additive commutative
group `F`, if at most `M` terms of `g : ι → F` are nonzero, then
`‖∑ i, g i‖ ^ 2 ≤ M * ∑ i, ‖g i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_support_mul_sum_norm_sq {ι F : Type*} [Fintype ι]
    [SeminormedAddCommGroup F] (g : ι → F) [DecidablePred fun i ↦ g i ≠ 0] {M : ℕ}
    (hsupp : (Finset.univ.filter fun i ↦ g i ≠ 0).card ≤ M) :
    ‖∑ i, g i‖ ^ 2 ≤ (M : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
  let S : Finset ι := Finset.univ.filter fun i ↦ g i ≠ 0
  have hsum_eq : ∑ i, g i = ∑ i ∈ S, g i :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)).symm
  have htri : ‖∑ i ∈ S, g i‖ ≤ ∑ i ∈ S, ‖g i‖ := norm_sum_le S g
  have hcs : (∑ i ∈ S, ‖g i‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖g i‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖g i‖)
  have hcard : (S.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hsupp
  have hsub_sq : ∑ i ∈ S, ‖g i‖ ^ 2 ≤ ∑ i, ‖g i‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg ‖g i‖
  calc ‖∑ i, g i‖ ^ 2
      = ‖∑ i ∈ S, g i‖ ^ 2 := by rw [hsum_eq]
    _ ≤ (∑ i ∈ S, ‖g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖g i‖ ^ 2 := hcs
    _ ≤ (M : ℝ) * ∑ i, ‖g i‖ ^ 2 :=
      mul_le_mul hcard hsub_sq (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg M)

/-- Decidability-free `Set.ncard` version of `norm_sum_sq_le_card_support_mul_sum_norm_sq`. -/
theorem norm_sum_sq_le_ncard_support_mul_sum_norm_sq {ι F : Type*} [Fintype ι]
    [SeminormedAddCommGroup F] (g : ι → F) {M : ℕ}
    (hsupp : {i : ι | g i ≠ 0}.ncard ≤ M) :
    ‖∑ i, g i‖ ^ 2 ≤ (M : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
  classical
  have hcoe : ((Finset.univ.filter fun i ↦ g i ≠ 0 : Finset ι) : Set ι) = {i : ι | g i ≠ 0} := by
    ext i; simp
  rw [← hcoe, Set.ncard_coe_finset] at hsupp
  exact norm_sum_sq_le_card_support_mul_sum_norm_sq g hsupp

/-- **Bochner $L^2$ finite-overlap inequality**: if each `g i : α → F` belongs to `MemLp · 2 μ` and
for `μ`-a.e. `x` at most `M` values `g i x` are nonzero, then
`∫ x, ‖∑ i, g i x‖ ^ 2 ∂μ ≤ M * ∑ i, ∫ x, ‖g i x‖ ^ 2 ∂μ`. -/
theorem integral_norm_sum_sq_le_of_ae_support_card_le {α ι F : Type*} [MeasurableSpace α]
    [Fintype ι] [NormedAddCommGroup F] (μ : Measure α) (g : ι → α → F)
    [∀ x, DecidablePred fun i ↦ g i x ≠ 0] {M : ℕ}
    (hg : ∀ i, MemLp (g i) 2 μ)
    (hsupp : ∀ᵐ x ∂μ, (Finset.univ.filter fun i ↦ g i x ≠ 0).card ≤ M) :
    ∫ x, ‖∑ i, g i x‖ ^ 2 ∂μ ≤ (M : ℝ) * ∑ i, ∫ x, ‖g i x‖ ^ 2 ∂μ := by
  have hint_i : ∀ i : ι, Integrable (fun x ↦ ‖g i x‖ ^ 2) μ :=
    fun i ↦ (hg i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hint_lhs : Integrable (fun x ↦ ‖∑ i, g i x‖ ^ 2) μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hg i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hint_rhs : Integrable (fun x ↦ (M : ℝ) * ∑ i, ‖g i x‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul (M : ℝ)
  have hae : (fun x ↦ ‖∑ i, g i x‖ ^ 2) ≤ᵐ[μ] fun x ↦ (M : ℝ) * ∑ i, ‖g i x‖ ^ 2 := by
    filter_upwards [hsupp] with x hx
    exact norm_sum_sq_le_card_support_mul_sum_norm_sq (fun i ↦ g i x) hx
  calc ∫ x, ‖∑ i, g i x‖ ^ 2 ∂μ
      ≤ ∫ x, (M : ℝ) * ∑ i, ‖g i x‖ ^ 2 ∂μ := integral_mono_ae hint_lhs hint_rhs hae
    _ = (M : ℝ) * ∫ x, ∑ i, ‖g i x‖ ^ 2 ∂μ := integral_const_mul (M : ℝ) _
    _ = (M : ℝ) * ∑ i, ∫ x, ‖g i x‖ ^ 2 ∂μ := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]

/-- Decidability-free `Set.ncard` version of `integral_norm_sum_sq_le_of_ae_support_card_le`. -/
theorem integral_norm_sum_sq_le_of_ae_support_ncard_le {α ι F : Type*} [MeasurableSpace α]
    [Fintype ι] [NormedAddCommGroup F] (μ : Measure α) (g : ι → α → F) {M : ℕ}
    (hg : ∀ i, MemLp (g i) 2 μ)
    (hsupp : ∀ᵐ x ∂μ, {i : ι | g i x ≠ 0}.ncard ≤ M) :
    ∫ x, ‖∑ i, g i x‖ ^ 2 ∂μ ≤ (M : ℝ) * ∑ i, ∫ x, ‖g i x‖ ^ 2 ∂μ := by
  classical
  refine integral_norm_sum_sq_le_of_ae_support_card_le μ g hg ?_
  filter_upwards [hsupp] with x hx
  have hcoe :
      ((Finset.univ.filter fun i ↦ g i x ≠ 0 : Finset ι) : Set ι) = {i : ι | g i x ≠ 0} := by
    ext i; simp
  rwa [← hcoe, Set.ncard_coe_finset] at hx

/-- **Freudenthal vertex-star $L^2$ overlap stability**: if `v : ι → EuclideanSpace ℝ (Fin d)`
injects into the vertices of `freudenthalSimplicialComplex d N hN`, each `g i` belongs to
`MemLp · 2 volume`, and each `g i` vanishes outside `vertexStar (v i)`, then
`∫ x, ‖∑ i, g i x‖ ^ 2 ≤ (d + 1) * ∑ i, ∫ x, ‖g i x‖ ^ 2`. -/
theorem integral_norm_sum_sq_le_of_support_subset_vertexStar
    {d N : ℕ} (hN : 1 ≤ N) {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (g : ι → EuclideanSpace ℝ (Fin d) → F) (hg : ∀ i, MemLp (g i) 2 MeasureTheory.volume)
    (hsupp : ∀ i x, x ∉ (freudenthalSimplicialComplex d N hN).vertexStar (v i) → g i x = 0) :
    ∫ x, ‖∑ i, g i x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
  have hfin_vert : (freudenthalSimplicialComplex d N hN).vertices.Finite := by
    rw [vertices_freudenthalSimplicialComplex]
    exact (cubeGridFinset d N).finite_toSet.image _
  refine integral_norm_sum_sq_le_of_ae_support_ncard_le MeasureTheory.volume g hg ?_
  filter_upwards [ae_volume_ncard_vertices_mem_vertexStar_le d N hN] with x hx
  have himg : v '' {i : ι | g i x ≠ 0} ⊆
      {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
        x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν} := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨hv i, by_contra fun hnot ↦ hi (hsupp i x hnot)⟩
  calc {i : ι | g i x ≠ 0}.ncard
      = (v '' {i : ι | g i x ≠ 0}).ncard := (Set.ncard_image_of_injective _ hvinj).symm
    _ ≤ {ν ∈ (freudenthalSimplicialComplex d N hN).vertices |
          x ∈ (freudenthalSimplicialComplex d N hN).vertexStar ν}.ncard :=
        Set.ncard_le_ncard himg (hfin_vert.subset fun _ h ↦ h.1)
    _ ≤ d + 1 := hx

end FiniteOverlapBounds

end FiniteElement
