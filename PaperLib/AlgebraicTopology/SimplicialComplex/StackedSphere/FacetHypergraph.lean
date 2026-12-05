module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceDeletion
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Facet Hypergraphs, Simplicial Transversals, and Facet Deletion

Facet structure, free faces, facet hypergraphs, vertex-transversal numbers, and facet-deletion
subcomplexes for `PreAbstractSimplicialComplex`, together with the exact vertex-cover number of the
complete `r`-uniform hypergraph $\binom{s}{r}$ on a finite ground set `s`.

## Main declarations

- `Hypergraph.completeUniformSubset`, `Hypergraph.isUniform_completeUniformSubset`,
  `Hypergraph.hasNonemptyEdges_completeUniformSubset`,
  `Hypergraph.vertexCoverNum_completeUniformSubset`:
  the complete `r`-uniform hypergraph on `s : Set V` and its exact extended vertex-cover number
  `((s.ncard - r + 1 : ℕ) : ℕ∞)` for finite `s` with `1 ≤ r ≤ s.ncard`.
- `PreAbstractSimplicialComplex.facets`, `PreAbstractSimplicialComplex.IsFreeFace`:
  the set of inclusion-maximal faces (`PreAbstractSimplicialComplex.IsFacet` from `FaceDeletion`)
  and faces contained in a unique facet (free faces), without `[DecidableEq ι]` or `[Fintype ι]`.
- `PreAbstractSimplicialComplex.IsPure.isFacet_iff`,
  `PreAbstractSimplicialComplex.IsPure.facets_eq`,
  `PreAbstractSimplicialComplex.IsPure.isFreeFace_and_card_eq_iff_isBoundaryRidge`,
  `PreAbstractSimplicialComplex.facets_pseudomanifoldBoundary`,
  `PreAbstractSimplicialComplex.IsPure.facets_pseudomanifoldBoundary_eq_freeFaces`,
  `PreAbstractSimplicialComplex.facets_simplex`,
  `PreAbstractSimplicialComplex.facets_simplexBoundary`:
  bridges between facets, codimension-one free faces, boundary ridges, $\partial_d K$, $\Delta(V)$,
  and $\partial\Delta(V)$.
- `PreAbstractSimplicialComplex.facetHypergraph`,
  `PreAbstractSimplicialComplex.IsTransversal`,
  `PreAbstractSimplicialComplex.transversalNum`,
  `PreAbstractSimplicialComplex.IsFinite.exists_isTransversal_ncard_eq`,
  `PreAbstractSimplicialComplex.IsFinite.add_transversalNum_le_of_disjoint`:
  the facet hypergraph on active vertices, simplicial transversals, minimum transversal cardinality,
  finiteness and optimality characterizations, and vertex-disjoint superadditivity.
- `PreAbstractSimplicialComplex.deleteFacets`,
  `PreAbstractSimplicialComplex.facets_deleteFacets`,
  `PreAbstractSimplicialComplex.edgeSet_facetHypergraph_deleteFacets`,
  `PreAbstractSimplicialComplex.transversalNum_deleteFacets_eq_vertexCoverNum_deleteEdges`:
  the facet-deletion subcomplex $K - F$, unconditional facet-set identity
  `(K.deleteFacets F).facets = K.facets \ F`, bridge to `Hypergraph.deleteEdges`, injective
  `map` invariance, and standard simplex / simplex-boundary benchmarks.
-/

public section

open scoped Hypergraph

/-! ### 1. Complete Uniform Hypergraphs and Their Vertex-Cover Number -/

namespace Hypergraph

section CompleteUniformSubset

variable {V : Type*}

/-- The complete `r`-uniform hypergraph $\binom{s}{r}$ on a vertex set `s : Set V`, whose
hyperedges are the finite `r`-element subsets of `s`. -/
def completeUniformSubset (s : Set V) (r : ℕ) : Hypergraph V where
  vertexSet := s
  edgeSet := {e : Set V | e ⊆ s ∧ e.Finite ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

@[simp] theorem completeUniformSubset_vertexSet (s : Set V) (r : ℕ) :
    V(completeUniformSubset s r) = s := by rfl

@[simp] theorem completeUniformSubset_edgeSet (s : Set V) (r : ℕ) :
    E(completeUniformSubset s r) = {e : Set V | e ⊆ s ∧ e.Finite ∧ e.ncard = r} := by rfl

@[grind =] theorem mem_completeUniformSubset_edgeSet_iff {s : Set V} {r : ℕ} {e : Set V} :
    e ∈ E(completeUniformSubset s r) ↔ e ⊆ s ∧ e.Finite ∧ e.ncard = r := by rfl

@[simp] theorem completeUniformSubset_order (s : Set V) (r : ℕ) :
    (completeUniformSubset s r).order = s.ncard := by
  rw [order_def, completeUniformSubset_vertexSet]

/-- For every `s : Set V` and `r : ℕ`, `completeUniformSubset s r` is `r`-uniform. -/
theorem isUniform_completeUniformSubset (s : Set V) (r : ℕ) :
    (completeUniformSubset s r).IsUniform r := by
  rw [isUniform_def]; exact fun _ he ↦ ⟨he.2.1, he.2.2⟩

/-- For `1 ≤ r`, every hyperedge of `completeUniformSubset s r` is nonempty. -/
theorem hasNonemptyEdges_completeUniformSubset (s : Set V) {r : ℕ} (hr : 1 ≤ r) :
    (completeUniformSubset s r).HasNonemptyEdges :=
  (isUniform_completeUniformSubset s r).hasNonemptyEdges hr

/-- **Exact vertex-cover number of the complete uniform hypergraph on a subset.** For a finite set
`s : Set V` and `1 ≤ r ≤ s.ncard`, the extended vertex-cover number of `completeUniformSubset s r`
is `((s.ncard - r + 1 : ℕ) : ℕ∞)`. -/
theorem vertexCoverNum_completeUniformSubset {s : Set V} {r : ℕ} (hs : s.Finite) (hr : 1 ≤ r)
    (hrs : r ≤ s.ncard) :
    (completeUniformSubset s r).vertexCoverNum = ((s.ncard - r + 1 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq (s := hs.toFinset)
      (by rw [← Set.ncard_eq_toFinset_card s hs]; omega : s.ncard - r + 1 ≤ hs.toFinset.card)
    have hTsub : (T₀ : Set V) ⊆ s := fun x hx ↦ (Set.Finite.mem_toFinset hs).mp (hT₀sub hx)
    have hcov : (completeUniformSubset s r).IsVertexCover (T₀ : Set V) := by
      rw [isVertexCover_iff]
      rintro e ⟨hes, hefin, hecard⟩
      by_contra hemp
      have hdisj : Disjoint e (T₀ : Set V) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
      have hunion_le : (e ∪ (T₀ : Set V)).ncard ≤ s.ncard :=
        Set.ncard_le_ncard (Set.union_subset hes hTsub) hs
      rw [Set.ncard_union_eq hdisj hefin T₀.finite_toSet, hecard, Set.ncard_coe_finset,
        hT₀card] at hunion_le
      omega
    calc
      (completeUniformSubset s r).vertexCoverNum ≤ (T₀ : Set V).encard :=
        hcov.vertexCoverNum_le_encard
      _ = ((s.ncard - r + 1 : ℕ) : ℕ∞) := by
        rw [← T₀.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, hT₀card]
  · rw [vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    have hTs_fin : (T ∩ s).Finite := hs.subset Set.inter_subset_right
    have hcov_inter : (completeUniformSubset s r).IsVertexCover (T ∩ s) := by
      simpa only [completeUniformSubset_vertexSet] using hT.inter_vertexSet
    have hcard_ge : s.ncard - r + 1 ≤ (T ∩ s).ncard := by
      by_contra hlt
      have hsdiff_fin : (s \ (T ∩ s)).Finite := hs.sdiff
      have hsdiff_card : r ≤ hsdiff_fin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hsdiff_fin,
          Set.ncard_sdiff (Set.inter_subset_right : T ∩ s ⊆ s) hTs_fin]; omega
      obtain ⟨E₀, hE₀sub, hE₀card⟩ := Finset.exists_subset_card_eq hsdiff_card
      have hEsub : (E₀ : Set V) ⊆ s \ (T ∩ s) :=
        fun x hx ↦ (Set.Finite.mem_toFinset hsdiff_fin).mp (hE₀sub hx)
      have hEmem : (E₀ : Set V) ∈ E(completeUniformSubset s r) :=
        ⟨hEsub.trans Set.sdiff_subset, E₀.finite_toSet, by rw [Set.ncard_coe_finset, hE₀card]⟩
      obtain ⟨x, hxE, hxTs⟩ := isVertexCover_iff.mp hcov_inter (E₀ : Set V) hEmem
      exact (hEsub hxE).2 hxTs
    calc
      ((s.ncard - r + 1 : ℕ) : ℕ∞) ≤ ((T ∩ s).ncard : ℕ∞) := Nat.cast_le.mpr hcard_ge
      _ = (T ∩ s).encard := hTs_fin.cast_ncard_eq
      _ ≤ T.encard := Set.encard_mono Set.inter_subset_left

end CompleteUniformSubset

end Hypergraph

/-! ### 2. Facets, Free Faces, and Pure / Boundary / Simplex Bridges -/

namespace PreAbstractSimplicialComplex

section FacetsAndFreeFaces

variable {ι : Type*}

/-- The set of facets (inclusion-maximal faces) of `K`. -/
def facets (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) := {σ : Finset ι | K.IsFacet σ}

theorem facets_def (K : PreAbstractSimplicialComplex ι) :
    K.facets = {σ : Finset ι | K.IsFacet σ} := by rfl

@[simp, grind =] theorem mem_facets_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.facets ↔ K.IsFacet σ := by rfl

@[simp] theorem facets_bot : (⊥ : PreAbstractSimplicialComplex ι).facets = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.mem

theorem facets_subset_faces {K : PreAbstractSimplicialComplex ι} : K.facets ⊆ K.faces :=
  fun _ h ↦ h.mem

/-- If `K` has finitely many faces, then `K` has finitely many facets. -/
theorem finite_facets_of_finite_faces {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) : K.facets.Finite := hfin.subset facets_subset_faces

/-- Every finite simplicial precomplex has finitely many facets. -/
theorem IsFinite.finite_facets {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite) :
    K.facets.Finite := finite_facets_of_finite_faces (isFinite_iff_faces_finite.mp hK)

/-- On a precomplex with finitely many faces, every face `τ ∈ K` is contained in at least one
facet `σ ∈ K.facets`. -/
theorem exists_isFacet_subset_of_finite_faces {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {τ : Finset ι} (hτ : τ ∈ K) :
    ∃ σ ∈ K.facets, τ ⊆ σ :=
  exists_isFacet_superset hfin hτ

/-- On a finite precomplex, every face `τ ∈ K` is contained in at least one facet `σ ∈ K.facets`. -/
theorem IsFinite.exists_mem_facets_subset {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) {τ : Finset ι} (hτ : τ ∈ K) : ∃ σ ∈ K.facets, τ ⊆ σ :=
  exists_isFacet_subset_of_finite_faces (isFinite_iff_faces_finite.mp hK) hτ

/-- On a precomplex with finitely many faces, `τ ∈ K` if and only if `τ` is nonempty and contained
in some facet of `K`. -/
theorem mem_iff_exists_mem_facets_of_finite_faces {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {τ : Finset ι} :
    τ ∈ K ↔ τ.Nonempty ∧ ∃ σ ∈ K.facets, τ ⊆ σ :=
  ⟨fun hτ ↦ ⟨(K.isRelLowerSet_faces hτ).1, exists_isFacet_subset_of_finite_faces hfin hτ⟩,
   fun ⟨hτ, _, hσ, hsub⟩ ↦ (K.isRelLowerSet_faces hσ.mem).2 hsub hτ⟩

/-- On a finite precomplex, `τ ∈ K` if and only if `τ` is nonempty and contained in some facet of
`K`. -/
theorem IsFinite.mem_iff_exists_mem_facets {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) {τ : Finset ι} :
    τ ∈ K ↔ τ.Nonempty ∧ ∃ σ ∈ K.facets, τ ⊆ σ :=
  mem_iff_exists_mem_facets_of_finite_faces (isFinite_iff_faces_finite.mp hK)

/-- A face `η` of `K` is a *free face* if `η ∈ K` and `η` is contained in a unique facet of `K`. -/
def IsFreeFace (K : PreAbstractSimplicialComplex ι) (η : Finset ι) : Prop :=
  η ∈ K ∧ ∃! σ : Finset ι, σ ∈ K.facets ∧ η ⊆ σ

theorem isFreeFace_def (K : PreAbstractSimplicialComplex ι) (η : Finset ι) :
    K.IsFreeFace η ↔ η ∈ K ∧ ∃! σ : Finset ι, σ ∈ K.facets ∧ η ⊆ σ := by rfl

theorem isFreeFace_iff {K : PreAbstractSimplicialComplex ι} {η : Finset ι} :
    K.IsFreeFace η ↔ η ∈ K ∧ ∃! σ : Finset ι, σ ∈ K.facets ∧ η ⊆ σ := by rfl

theorem IsFreeFace.mem {K : PreAbstractSimplicialComplex ι} {η : Finset ι}
    (h : K.IsFreeFace η) : η ∈ K := (isFreeFace_iff.mp h).1

/-! ### Pure, Boundary, and Standard Model Facet Bridges -/

/-- In a pure `d`-dimensional precomplex `K`, a finite set `σ` is a facet if and only if `σ ∈ K`
and `σ.card = d + 1`. -/
theorem IsPure.isFacet_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hp : K.IsPure d)
    {σ : Finset ι} : K.IsFacet σ ↔ σ ∈ K ∧ σ.card = d + 1 :=
  ⟨fun h ↦ ⟨h.mem, hp.card_eq_of_maximal (isFacet_iff_maximal.mp h)⟩,
   fun ⟨hσ, hcard⟩ ↦ PreAbstractSimplicialComplex.isFacet_iff.mpr
    ⟨hσ, fun _ hτ hsub ↦ (Finset.eq_of_subset_of_card_le hsub (hcard ▸ hp.card_le hτ)).symm⟩⟩

/-- In a pure `d`-dimensional precomplex `K`, the facets are precisely the faces of cardinality
`d + 1`. -/
theorem IsPure.facets_eq {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hp : K.IsPure d) :
    K.facets = {σ : Finset ι | σ ∈ K ∧ σ.card = d + 1} := Set.ext fun _ ↦ hp.isFacet_iff

/-- In a pure `d`-dimensional precomplex `K`, a finite set `η` is a free face of cardinality `d`
if and only if `η` is a boundary `d`-ridge of `K`. -/
theorem IsPure.isFreeFace_and_card_eq_iff_isBoundaryRidge {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} (hp : K.IsPure d) {η : Finset ι} :
    (K.IsFreeFace η ∧ η.card = d) ↔ K.IsBoundaryRidge d η := by
  rw [isFreeFace_iff, isBoundaryRidge_iff_existsUnique, isRidge_iff]
  have hcongr : ∀ σ : Finset ι, (σ ∈ K.facets ∧ η ⊆ σ) ↔ σ ∈ K.incidentFacets d η := fun σ ↦ by
    rw [mem_facets_iff, hp.isFacet_iff, mem_incidentFacets_iff]; tauto
  simp only [hcongr]; tauto

/-- For every precomplex `K` and `d : ℕ`, the facets of the pseudomanifold boundary
`K.pseudomanifoldBoundary d` are precisely the boundary `d`-ridges of `K`. -/
theorem facets_pseudomanifoldBoundary {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    (K.pseudomanifoldBoundary d).facets = {ρ : Finset ι | K.IsBoundaryRidge d ρ} := by
  ext σ
  rw [mem_facets_iff, isFacet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hσ, hmax⟩
    obtain ⟨-, ρ, hρ, hσρ⟩ := mem_pseudomanifoldBoundary_iff.mp hσ
    have hρK : ρ ∈ K := (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1).1
    have hρ_mem : ρ ∈ K.pseudomanifoldBoundary d :=
      mem_pseudomanifoldBoundary_iff.mpr ⟨(K.isRelLowerSet_faces hρK).1, ρ, hρ, Finset.Subset.rfl⟩
    exact hmax ρ hρ_mem hσρ ▸ hρ
  · intro hσ
    obtain ⟨hσK, hσcard⟩ := isRidge_iff.mp (isBoundaryRidge_iff.mp hσ).1
    refine ⟨mem_pseudomanifoldBoundary_iff.mpr
      ⟨(K.isRelLowerSet_faces hσK).1, σ, hσ, Finset.Subset.rfl⟩, fun τ hτ hστ ↦ ?_⟩
    obtain ⟨-, ρ, hρ, hτρ⟩ := mem_pseudomanifoldBoundary_iff.mp hτ
    have hρcard : ρ.card = d := (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1).2
    have hσρ : σ = ρ :=
      Finset.eq_of_subset_of_card_le (hστ.trans hτρ) (by rw [hσcard, hρcard])
    exact Finset.Subset.antisymm (hσρ ▸ hτρ) hστ

/-- In a pure `d`-dimensional precomplex `K`, the facets of `K.pseudomanifoldBoundary d` are
precisely the free faces of `K` of cardinality `d`. -/
theorem IsPure.facets_pseudomanifoldBoundary_eq_freeFaces {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} (hp : K.IsPure d) :
    (K.pseudomanifoldBoundary d).facets = {η : Finset ι | K.IsFreeFace η ∧ η.card = d} := by
  rw [facets_pseudomanifoldBoundary]
  ext η
  exact hp.isFreeFace_and_card_eq_iff_isBoundaryRidge.symm

/-- For a nonempty finite set `V`, the unique facet of `simplex V` is `V`. -/
theorem facets_simplex {V : Finset ι} (hV : V.Nonempty) : (simplex V).facets = {V} := by
  ext σ
  rw [mem_facets_iff, isFacet_simplex_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV, h⟩⟩

/-- For a finite set `V` with `2 ≤ V.card`, the facets of `simplexBoundary V` are the subsets
`σ ⊆ V` of cardinality `V.card - 1` (`σ.card + 1 = V.card`). -/
theorem facets_simplexBoundary {V : Finset ι} (hV : 2 ≤ V.card) :
    (simplexBoundary V).facets = {σ : Finset ι | σ ⊆ V ∧ σ.card + 1 = V.card} := by
  have hpure : (simplexBoundary V).IsPure (V.card - 2) := isPure_simplexBoundary (by omega)
  rw [hpure.facets_eq]
  ext σ
  simp only [Set.mem_ofPred_eq, mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
  refine ⟨fun ⟨⟨_, hsub, _⟩, hcard⟩ ↦ ⟨hsub, by omega⟩, fun ⟨hsub, hcard⟩ ↦ ?_⟩
  exact ⟨⟨Finset.card_pos.mp (by omega), hsub, fun h ↦ by rw [h] at hcard; omega⟩, by omega⟩

/-- Under `[DecidableEq ι]` and `2 ≤ V.card`, the facets of `simplexBoundary V` are the vertex
deletions `V.erase v` for `v ∈ V`. -/
theorem facets_simplexBoundary_eq_image_erase [DecidableEq ι] {V : Finset ι} (hV : 2 ≤ V.card) :
    (simplexBoundary V).facets = (fun v ↦ V.erase v) '' (V : Set ι) := by
  rw [facets_simplexBoundary hV]
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hsub]; omega : (V \ σ).card = 1)
    obtain ⟨hvV, hvσ⟩ := Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v)
    refine ⟨v, hvV, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
    · exact fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvσ (hxv ▸ hx), hsub hx⟩
    · rw [Finset.card_erase_of_mem hvV]; omega
  · rintro ⟨v, hvV, rfl⟩
    exact ⟨Finset.erase_subset v V, by rw [Finset.card_erase_of_mem hvV]; omega⟩

end FacetsAndFreeFaces

/-! ### 3. Facet Hypergraphs, Simplicial Transversals, and Transversal Numbers -/

section FacetHypergraphAndTransversal

variable {ι : Type*}

/-- The *facet hypergraph* of a simplicial precomplex `K`: its vertex set is `K.vertices` and its
hyperedges are the underlying vertex sets `(σ : Set ι)` of the facets `σ ∈ K.facets`. -/
def facetHypergraph (K : PreAbstractSimplicialComplex ι) : Hypergraph ι where
  vertexSet := K.vertices
  edgeSet := ((↑) : Finset ι → Set ι) '' K.facets
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨σ, hσ, rfl⟩ v hv; exact mem_vertices_of_mem hσ.mem hv

@[simp] theorem facetHypergraph_vertexSet (K : PreAbstractSimplicialComplex ι) :
    V(K.facetHypergraph) = K.vertices := by rfl

@[simp] theorem facetHypergraph_edgeSet (K : PreAbstractSimplicialComplex ι) :
    E(K.facetHypergraph) = ((↑) : Finset ι → Set ι) '' K.facets := by rfl

@[grind =] theorem mem_facetHypergraph_edgeSet_iff {K : PreAbstractSimplicialComplex ι}
    {e : Set ι} : e ∈ E(K.facetHypergraph) ↔ ∃ σ ∈ K.facets, (σ : Set ι) = e := by rfl

@[simp] theorem facetHypergraph_bot :
    (⊥ : PreAbstractSimplicialComplex ι).facetHypergraph = ⊥ := by ext <;> simp

/-- Every hyperedge of `K.facetHypergraph` is nonempty. -/
theorem hasNonemptyEdges_facetHypergraph (K : PreAbstractSimplicialComplex ι) :
    K.facetHypergraph.HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  rintro _ ⟨σ, hσ, rfl⟩; exact Finset.coe_nonempty.mpr hσ.nonempty

/-- If `K` is pure of dimension `d`, then `K.facetHypergraph` is `(d + 1)`-uniform. -/
theorem IsPure.isUniform_facetHypergraph {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hp : K.IsPure d) : K.facetHypergraph.IsUniform (d + 1) := by
  rw [Hypergraph.isUniform_def]
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨σ.finite_toSet, by rw [Set.ncard_coe_finset, (hp.isFacet_iff.mp hσ).2]⟩

/-- A subset `T : Set ι` is a *(facet) transversal* of `K` if `T` is a vertex cover of
`K.facetHypergraph`, i.e., `T` intersects every facet of `K`. -/
def IsTransversal (K : PreAbstractSimplicialComplex ι) (T : Set ι) : Prop :=
  K.facetHypergraph.IsVertexCover T

theorem isTransversal_def (K : PreAbstractSimplicialComplex ι) (T : Set ι) :
    K.IsTransversal T ↔ K.facetHypergraph.IsVertexCover T := by rfl

@[simp, grind =] theorem isTransversal_iff {K : PreAbstractSimplicialComplex ι} {T : Set ι} :
    K.IsTransversal T ↔ ∀ σ ∈ K.facets, ((σ : Set ι) ∩ T).Nonempty := by
  rw [isTransversal_def, Hypergraph.isVertexCover_iff, facetHypergraph_edgeSet]
  exact ⟨fun h σ hσ ↦ h (σ : Set ι) ⟨σ, hσ, rfl⟩, by rintro h _ ⟨σ, hσ, rfl⟩; exact h σ hσ⟩

/-- Simplicial transversals are upward-closed under set inclusion. -/
theorem IsTransversal.mono {K : PreAbstractSimplicialComplex ι} {T T' : Set ι}
    (hT : K.IsTransversal T) (hsub : T ⊆ T') : K.IsTransversal T' :=
  Hypergraph.IsVertexCover.mono hT hsub

/-- Restricting a transversal of `K` to `K.vertices` preserves the transversal property. -/
theorem IsTransversal.inter_vertices {K : PreAbstractSimplicialComplex ι} {T : Set ι}
    (hT : K.IsTransversal T) : K.IsTransversal (T ∩ K.vertices) :=
  Hypergraph.IsVertexCover.inter_vertexSet hT

/-- If `L.facets ⊆ K.facets`, every transversal of `K` is also a transversal of `L`. -/
theorem IsTransversal.of_facets_subset {K L : PreAbstractSimplicialComplex ι} {T : Set ι}
    (h : L.facets ⊆ K.facets) (hT : K.IsTransversal T) : L.IsTransversal T :=
  isTransversal_iff.mpr fun σ hσ ↦ isTransversal_iff.mp hT σ (h hσ)

/-- The active vertex set `K.vertices` is always a transversal of `K`. -/
theorem isTransversal_vertices (K : PreAbstractSimplicialComplex ι) :
    K.IsTransversal K.vertices :=
  (K.facetHypergraph.isVertexCover_vertexSet_iff_hasNonemptyEdges).mpr
    K.hasNonemptyEdges_facetHypergraph

/-- Under `[DecidableEq ι]`, a finite set `T : Finset ι` defines a transversal of `K` if and only
if `σ ∩ T` is nonempty for every facet `σ ∈ K.facets`. -/
theorem isTransversal_coe_finset_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {T : Finset ι} :
    K.IsTransversal (T : Set ι) ↔ ∀ σ ∈ K.facets, (σ ∩ T).Nonempty := by
  simp only [isTransversal_iff, ← Finset.coe_inter, Finset.coe_nonempty]

/-- The *transversal number* `τ(K) : ℕ` of a simplicial precomplex `K`, defined as
`K.facetHypergraph.vertexCoverNum.toNat` (the minimum cardinality of a finite facet transversal of
`K` whenever `K` admits a finite transversal, and `0` if `K.facetHypergraph.vertexCoverNum = ⊤`). -/
noncomputable def transversalNum (K : PreAbstractSimplicialComplex ι) : ℕ :=
  K.facetHypergraph.vertexCoverNum.toNat

theorem transversalNum_def (K : PreAbstractSimplicialComplex ι) :
    K.transversalNum = K.facetHypergraph.vertexCoverNum.toNat := by rfl

@[simp] theorem transversalNum_bot : (⊥ : PreAbstractSimplicialComplex ι).transversalNum = 0 := by
  rw [transversalNum_def, facetHypergraph_bot, Hypergraph.bot_vertexCoverNum]; rfl

/-- If `K` admits a finite transversal `T`, then `K.facetHypergraph.vertexCoverNum < ⊤`. -/
theorem vertexCoverNum_facetHypergraph_lt_top_of_isTransversal_finite
    {K : PreAbstractSimplicialComplex ι} {T : Set ι} (hT : K.IsTransversal T) (hfin : T.Finite) :
    K.facetHypergraph.vertexCoverNum < ⊤ :=
  lt_of_le_of_lt (Hypergraph.IsVertexCover.vertexCoverNum_le_encard hT) hfin.encard_lt_top

/-- Every finite precomplex has finite extended vertex-cover number on its facet hypergraph. -/
theorem IsFinite.vertexCoverNum_facetHypergraph_lt_top {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) : K.facetHypergraph.vertexCoverNum < ⊤ :=
  vertexCoverNum_facetHypergraph_lt_top_of_isTransversal_finite K.isTransversal_vertices hK

/-- On a finite precomplex `K`, `(K.transversalNum : ℕ∞)` agrees with
`K.facetHypergraph.vertexCoverNum`. -/
theorem IsFinite.coe_transversalNum_eq_vertexCoverNum {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) : (K.transversalNum : ℕ∞) = K.facetHypergraph.vertexCoverNum := by
  rw [transversalNum_def, ENat.natCast_toNat hK.vertexCoverNum_facetHypergraph_lt_top.ne]

/-- Every finite transversal `T` of `K` has natural cardinality at least `K.transversalNum`. -/
theorem IsTransversal.transversalNum_le_ncard {K : PreAbstractSimplicialComplex ι} {T : Set ι}
    (hT : K.IsTransversal T) (hfin : T.Finite) : K.transversalNum ≤ T.ncard := by
  have hlt := vertexCoverNum_facetHypergraph_lt_top_of_isTransversal_finite hT hfin
  have hle : K.facetHypergraph.vertexCoverNum ≤ (T.ncard : ℕ∞) := by
    rw [hfin.cast_ncard_eq]; exact Hypergraph.IsVertexCover.vertexCoverNum_le_encard hT
  rw [transversalNum_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hlt.ne]; exact hle

/-- Every finite-set transversal `T : Finset ι` of `K` satisfies `K.transversalNum ≤ T.card`. -/
theorem IsTransversal.transversalNum_le_card {K : PreAbstractSimplicialComplex ι} {T : Finset ι}
    (hT : K.IsTransversal (T : Set ι)) : K.transversalNum ≤ T.card := by
  simpa only [Set.ncard_coe_finset] using hT.transversalNum_le_ncard T.finite_toSet

/-- On a finite precomplex `K`, `m ≤ K.transversalNum` if and only if `m ≤ T.ncard` for every
finite transversal `T` of `K`. -/
theorem IsFinite.le_transversalNum_iff {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite)
    {m : ℕ} :
    m ≤ K.transversalNum ↔ ∀ T : Set ι, K.IsTransversal T → T.Finite → m ≤ T.ncard := by
  refine ⟨fun hm T hT hfin ↦ hm.trans (hT.transversalNum_le_ncard hfin), fun hall ↦ ?_⟩
  rw [← Nat.cast_le (α := ℕ∞), hK.coe_transversalNum_eq_vertexCoverNum,
    Hypergraph.vertexCoverNum_def]
  refine le_sInf ?_
  rintro _ ⟨T, hT, rfl⟩
  obtain hfin | hinf := T.finite_or_infinite
  · rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr (hall T hT hfin)
  · rw [hinf.encard_eq]; exact _root_.le_top

/-- On a finite precomplex `K`, `m ≤ K.transversalNum` if and only if `m ≤ T.card` for every
`T : Finset ι` whose coercion is a transversal of `K`. -/
theorem IsFinite.le_transversalNum_iff_finset {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) {m : ℕ} :
    m ≤ K.transversalNum ↔ ∀ T : Finset ι, K.IsTransversal (T : Set ι) → m ≤ T.card := by
  rw [hK.le_transversalNum_iff]
  refine ⟨fun h T hT ↦ by simpa only [Set.ncard_coe_finset] using h (T : Set ι) hT T.finite_toSet,
    fun h T hT hfin ↦ ?_⟩
  rw [Set.ncard_eq_toFinset_card T hfin]; exact h hfin.toFinset (by rwa [hfin.coe_toFinset])

/-- Every finite precomplex `K` admits an optimal finite transversal `T ⊆ K.vertices` of
cardinality `T.ncard = K.transversalNum`. -/
theorem IsFinite.exists_isTransversal_ncard_eq {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) :
    ∃ T ⊆ K.vertices, K.IsTransversal T ∧ T.Finite ∧ T.ncard = K.transversalNum := by
  have hne : (Set.encard '' {T : Set ι | K.facetHypergraph.IsVertexCover T}).Nonempty :=
    ⟨K.vertices.encard, K.vertices, K.isTransversal_vertices, rfl⟩
  obtain ⟨T₀, hT₀, hT₀eq⟩ := Set.mem_image _ _ _ |>.mp (csInf_mem hne)
  have hVfin : K.vertices.Finite := isFinite_def K |>.mp hK
  let T : Set ι := T₀ ∩ K.vertices
  have hTfin : T.Finite := hVfin.subset Set.inter_subset_right
  have hTcov : K.IsTransversal T := IsTransversal.inter_vertices hT₀
  refine ⟨T, Set.inter_subset_right, hTcov, hTfin,
    le_antisymm ?_ (hTcov.transversalNum_le_ncard hTfin)⟩
  rw [← Nat.cast_le (α := ℕ∞), hTfin.cast_ncard_eq, hK.coe_transversalNum_eq_vertexCoverNum,
    Hypergraph.vertexCoverNum_def, ← hT₀eq]
  exact Set.encard_mono Set.inter_subset_left

/-- Every finite precomplex `K` admits an optimal finite-set transversal `T : Finset ι` supported
in `K.vertices` with `T.card = K.transversalNum`. -/
theorem IsFinite.exists_finset_isTransversal_card_eq {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) :
    ∃ T : Finset ι, (T : Set ι) ⊆ K.vertices ∧
      K.IsTransversal (T : Set ι) ∧ T.card = K.transversalNum := by
  obtain ⟨T, hTsub, hTcov, hTfin, hTcard⟩ := hK.exists_isTransversal_ncard_eq
  exact ⟨hTfin.toFinset, by rwa [hTfin.coe_toFinset], by rwa [hTfin.coe_toFinset],
    by rwa [← Set.ncard_eq_toFinset_card T hTfin]⟩

/-- Facet-inclusion monotonicity of `transversalNum`: if `K` is finite and `L.facets ⊆ K.facets`,
then `L.transversalNum ≤ K.transversalNum`. -/
theorem IsFinite.transversalNum_le_of_facets_subset {K L : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) (h : L.facets ⊆ K.facets) : L.transversalNum ≤ K.transversalNum := by
  obtain ⟨T, -, hTcov, hTfin, hTcard⟩ := hK.exists_isTransversal_ncard_eq
  exact ((hTcov.of_facets_subset h).transversalNum_le_ncard hTfin).trans_eq hTcard

/-- **Vertex-disjoint superadditivity of `transversalNum`.** If `K` is finite and `K₁`, `K₂` have
disjoint active vertex sets with `K₁.facets ⊆ K.facets` and `K₂.facets ⊆ K.facets`, then
`K₁.transversalNum + K₂.transversalNum ≤ K.transversalNum`. -/
theorem IsFinite.add_transversalNum_le_of_disjoint {K K₁ K₂ : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) (hdisj : Disjoint K₁.vertices K₂.vertices)
    (h₁ : K₁.facets ⊆ K.facets) (h₂ : K₂.facets ⊆ K.facets) :
    K₁.transversalNum + K₂.transversalNum ≤ K.transversalNum := by
  obtain ⟨T, -, hTcov, hTfin, hTcard⟩ := hK.exists_isTransversal_ncard_eq
  let T₁ : Set ι := T ∩ K₁.vertices
  let T₂ : Set ι := T ∩ K₂.vertices
  have hT₁fin : T₁.Finite := hTfin.subset Set.inter_subset_left
  have hT₂fin : T₂.Finite := hTfin.subset Set.inter_subset_left
  have hT₁cov : K₁.IsTransversal T₁ := (hTcov.of_facets_subset h₁).inter_vertices
  have hT₂cov : K₂.IsTransversal T₂ := (hTcov.of_facets_subset h₂).inter_vertices
  have hdisjT : Disjoint T₁ T₂ := hdisj.mono Set.inter_subset_right Set.inter_subset_right
  calc
    K₁.transversalNum + K₂.transversalNum ≤ T₁.ncard + T₂.ncard :=
      Nat.add_le_add (hT₁cov.transversalNum_le_ncard hT₁fin) (hT₂cov.transversalNum_le_ncard hT₂fin)
    _ = (T₁ ∪ T₂).ncard := (Set.ncard_union_eq hdisjT hT₁fin hT₂fin).symm
    _ ≤ T.ncard :=
      Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left) hTfin
    _ = K.transversalNum := hTcard

end FacetHypergraphAndTransversal

/-! ### 4. Facet Deletion $K - F$ -/

section FacetDeletion

variable {ι : Type*}

/-- The *facet-deletion subcomplex* `K.deleteFacets F` ($K - F$), generated by all facets of `K`
not belonging to `F`. -/
def deleteFacets (K : PreAbstractSimplicialComplex ι) (F : Set (Finset ι)) :
    PreAbstractSimplicialComplex ι where
  faces := {τ : Finset ι | τ.Nonempty ∧ ∃ σ ∈ K.facets \ F, τ ⊆ σ}
  isRelLowerSet_faces := fun {_} ⟨hτ, σ, hσ, hτσ⟩ ↦
    ⟨hτ, fun _ hωτ hω ↦ ⟨hω, σ, hσ, hωτ.trans hτσ⟩⟩

theorem deleteFacets_def (K : PreAbstractSimplicialComplex ι) (F : Set (Finset ι)) :
    (K.deleteFacets F).faces = {τ : Finset ι | τ.Nonempty ∧ ∃ σ ∈ K.facets \ F, τ ⊆ σ} := by rfl

@[simp, grind =] theorem mem_deleteFacets_iff {K : PreAbstractSimplicialComplex ι}
    {F : Set (Finset ι)} {τ : Finset ι} :
    τ ∈ K.deleteFacets F ↔ τ.Nonempty ∧ ∃ σ ∈ K.facets \ F, τ ⊆ σ := by rfl

/-- Deleting facets always produces a subcomplex of `K`. -/
theorem deleteFacets_le_self (K : PreAbstractSimplicialComplex ι) (F : Set (Finset ι)) :
    K.deleteFacets F ≤ K :=
  fun _ ⟨hτ, _, hσ, hτσ⟩ ↦ (K.isRelLowerSet_faces hσ.1.mem).2 hτσ hτ

/-- Facet deletion preserves finiteness of a precomplex. -/
theorem IsFinite.deleteFacets {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite)
    (F : Set (Finset ι)) : (K.deleteFacets F).IsFinite :=
  hK.mono (K.deleteFacets_le_self F)

/-- On a precomplex with finitely many faces, deleting no facets recovers `K`. -/
theorem deleteFacets_empty_of_finite_faces {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) : K.deleteFacets ∅ = K :=
  SetLike.ext fun _ ↦ by
    rw [mem_deleteFacets_iff, Set.sdiff_empty, mem_iff_exists_mem_facets_of_finite_faces hfin]

/-- On a finite precomplex `K`, `K.deleteFacets ∅ = K`. -/
theorem IsFinite.deleteFacets_empty {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite) :
    K.deleteFacets ∅ = K :=
  deleteFacets_empty_of_finite_faces (isFinite_iff_faces_finite.mp hK)

/-- **Unconditional facet identity for `deleteFacets`.** For every precomplex `K` and every family
`F : Set (Finset ι)`, the facets of `K.deleteFacets F` are precisely `K.facets \ F`. -/
@[simp] theorem facets_deleteFacets (K : PreAbstractSimplicialComplex ι) (F : Set (Finset ι)) :
    (K.deleteFacets F).facets = K.facets \ F := by
  ext τ
  rw [mem_facets_iff, isFacet_iff, Set.mem_sdiff, mem_facets_iff]
  constructor
  · rintro ⟨hτ, hmax⟩
    obtain ⟨-, σ, hσ, hτσ⟩ := mem_deleteFacets_iff.mp hτ
    exact hmax σ (mem_deleteFacets_iff.mpr ⟨hσ.1.nonempty, σ, hσ, Finset.Subset.rfl⟩) hτσ ▸ hσ
  · rintro ⟨hτ, hτF⟩
    refine ⟨mem_deleteFacets_iff.mpr ⟨hτ.nonempty, τ, ⟨hτ, hτF⟩, Finset.Subset.rfl⟩,
      fun ω hω hτω ↦ ?_⟩
    obtain ⟨-, σ, hσ, hωσ⟩ := mem_deleteFacets_iff.mp hω
    exact Finset.Subset.antisymm
      ((hτ.eq_of_subset hσ.1.mem (hτω.trans hωσ)) ▸ hωσ) hτω

/-- The hyperedge set of `(K.deleteFacets F).facetHypergraph` agrees with the hyperedge set of
`K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)`. -/
theorem edgeSet_facetHypergraph_deleteFacets (K : PreAbstractSimplicialComplex ι)
    (F : Set (Finset ι)) :
    E((K.deleteFacets F).facetHypergraph) =
      E(K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)) := by
  rw [facetHypergraph_edgeSet, facets_deleteFacets, Set.image_sdiff Finset.coe_injective,
    Hypergraph.deleteEdges_edgeSet, facetHypergraph_edgeSet]

/-- A subset `T : Set ι` is a transversal of `K.deleteFacets F` if and only if `T` intersects
every facet `σ ∈ K.facets` with `σ ∉ F`. -/
theorem isTransversal_deleteFacets_iff {K : PreAbstractSimplicialComplex ι}
    {F : Set (Finset ι)} {T : Set ι} :
    (K.deleteFacets F).IsTransversal T ↔
      ∀ σ ∈ K.facets, σ ∉ F → ((σ : Set ι) ∩ T).Nonempty := by
  rw [isTransversal_iff, facets_deleteFacets]
  exact ⟨fun h σ hσ hσF ↦ h σ ⟨hσ, hσF⟩, fun h σ hσ ↦ h σ hσ.1 hσ.2⟩

/-- A subset `T : Set ι` is a transversal of `K.deleteFacets F` if and only if `T` is a vertex
cover of `K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)`. -/
theorem isTransversal_deleteFacets_iff_isVertexCover_deleteEdges
    {K : PreAbstractSimplicialComplex ι} {F : Set (Finset ι)} {T : Set ι} :
    (K.deleteFacets F).IsTransversal T ↔
      (K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)).IsVertexCover T := by
  rw [isTransversal_def, Hypergraph.isVertexCover_iff, Hypergraph.isVertexCover_iff,
    edgeSet_facetHypergraph_deleteFacets]

/-- The extended vertex-cover number of `(K.deleteFacets F).facetHypergraph` equals that of
`K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)`. -/
theorem vertexCoverNum_facetHypergraph_deleteFacets (K : PreAbstractSimplicialComplex ι)
    (F : Set (Finset ι)) :
    (K.deleteFacets F).facetHypergraph.vertexCoverNum =
      (K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)).vertexCoverNum := by
  rw [Hypergraph.vertexCoverNum_def, Hypergraph.vertexCoverNum_def]
  congr 2; ext T; exact isTransversal_deleteFacets_iff_isVertexCover_deleteEdges

/-- The transversal number of `K.deleteFacets F` coincides with the `.toNat` vertex-cover number of
`K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)`. -/
theorem transversalNum_deleteFacets_eq_vertexCoverNum_deleteEdges
    (K : PreAbstractSimplicialComplex ι) (F : Set (Finset ι)) :
    (K.deleteFacets F).transversalNum =
      (K.facetHypergraph.deleteEdges (((↑) : Finset ι → Set ι) '' F)).vertexCoverNum.toNat := by
  rw [transversalNum_def, vertexCoverNum_facetHypergraph_deleteFacets]

/-- On a finite precomplex `K`, deleting facets never increases `transversalNum`. -/
theorem IsFinite.transversalNum_deleteFacets_le {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) (F : Set (Finset ι)) :
    (K.deleteFacets F).transversalNum ≤ K.transversalNum :=
  hK.transversalNum_le_of_facets_subset (by rw [facets_deleteFacets]; exact Set.sdiff_subset)

/-- On a finite precomplex `K`, `transversalNum` is antitone in the set of deleted facets:
`F₁ ⊆ F₂` implies `(K.deleteFacets F₂).transversalNum ≤ (K.deleteFacets F₁).transversalNum`. -/
theorem IsFinite.transversalNum_deleteFacets_anti {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) {F₁ F₂ : Set (Finset ι)} (hF : F₁ ⊆ F₂) :
    (K.deleteFacets F₂).transversalNum ≤ (K.deleteFacets F₁).transversalNum :=
  (hK.deleteFacets F₁).transversalNum_le_of_facets_subset
    (by simp only [facets_deleteFacets]; exact Set.sdiff_subset_sdiff_right hF)

end FacetDeletion

/-! ### 5. Injective Relabeling Invariance (`PreAbstractSimplicialComplex.map`) -/

section MapInvariance

variable {ι κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι} {f : ι → κ}

/-- An injective vertex relabeling preserves and reflects facets. -/
theorem isFacet_map_iff {σ : Finset ι} (hf : Function.Injective f) :
    (K.map f).IsFacet (σ.image f) ↔ K.IsFacet σ := by
  rw [isFacet_iff, isFacet_iff, image_mem_map_iff hf]
  refine and_congr_right fun _ ↦ ⟨fun hmax τ hτ hστ ↦ ?_, fun hmax ω hω hσω ↦ ?_⟩
  · exact Finset.image_injective hf
      (hmax (τ.image f) (mem_map_iff.mpr ⟨τ, hτ, rfl⟩) (Finset.image_subset_image hστ))
  · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hω
    exact congrArg (Finset.image f) (hmax τ hτ ((Finset.image_subset_image_iff hf).mp hσω))

/-- Under an injective vertex map `f`, the facets of `K.map f` are the `Finset.image f`-images of
the facets of `K`. -/
theorem facets_map (hf : Function.Injective f) :
    (K.map f).facets = (fun σ : Finset ι ↦ σ.image f) '' K.facets := by
  ext ω
  rw [mem_facets_iff, Set.mem_image]
  refine ⟨fun hω ↦ ?_, by rintro ⟨σ, hσ, rfl⟩; exact (isFacet_map_iff hf).mpr hσ⟩
  obtain ⟨σ, _, rfl⟩ := mem_map_iff.mp hω.mem
  exact ⟨σ, (isFacet_map_iff hf).mp hω, rfl⟩

/-- An injective vertex relabeling preserves and reflects free faces. -/
theorem isFreeFace_map_iff {η : Finset ι} (hf : Function.Injective f) :
    (K.map f).IsFreeFace (η.image f) ↔ K.IsFreeFace η := by
  rw [isFreeFace_iff, isFreeFace_iff, image_mem_map_iff hf, facets_map hf]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ω, ⟨⟨σ, hσ, heq⟩, hηω⟩, huniq⟩
    rw [← heq] at hηω
    refine ⟨σ, ⟨hσ, (Finset.image_subset_image_iff hf).mp hηω⟩, fun τ ⟨hτ, hητ⟩ ↦ ?_⟩
    exact Finset.image_injective hf
      ((huniq (τ.image f) ⟨⟨τ, hτ, rfl⟩, Finset.image_subset_image hητ⟩).trans heq.symm)
  · rintro ⟨σ, ⟨hσ, hησ⟩, huniq⟩
    refine ⟨σ.image f, ⟨⟨σ, hσ, rfl⟩, Finset.image_subset_image hησ⟩, ?_⟩
    rintro ω ⟨⟨τ, hτ, rfl⟩, hητ⟩
    exact congrArg (Finset.image f) (huniq τ ⟨hτ, (Finset.image_subset_image_iff hf).mp hητ⟩)

/-- Under an injective vertex map `f`, `S : Set κ` is a transversal of `K.map f` if and only if
`f ⁻¹' S` is a transversal of `K`. -/
theorem isTransversal_map_iff_preimage {S : Set κ} (hf : Function.Injective f) :
    (K.map f).IsTransversal S ↔ K.IsTransversal (f ⁻¹' S) := by
  rw [isTransversal_iff, isTransversal_iff, facets_map hf]
  constructor
  · intro h σ hσ
    obtain ⟨y, hyσ, hyS⟩ := h (σ.image f) ⟨σ, hσ, rfl⟩
    obtain ⟨x, hxσ, rfl⟩ := Finset.mem_image.mp hyσ
    exact ⟨x, hxσ, hyS⟩
  · rintro h _ ⟨σ, hσ, rfl⟩
    obtain ⟨x, hxσ, hxS⟩ := h σ hσ
    exact ⟨f x, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hxσ), hxS⟩

/-- Under an injective vertex map `f`, `f '' T` is a transversal of `K.map f` if and only if `T` is
a transversal of `K`. -/
theorem isTransversal_map_iff {T : Set ι} (hf : Function.Injective f) :
    (K.map f).IsTransversal (f '' T) ↔ K.IsTransversal T := by
  rw [isTransversal_map_iff_preimage hf, Set.preimage_image_eq T hf]

/-- An injective vertex relabeling preserves the extended vertex-cover number of the facet
hypergraph. -/
theorem vertexCoverNum_facetHypergraph_map (hf : Function.Injective f) :
    (K.map f).facetHypergraph.vertexCoverNum = K.facetHypergraph.vertexCoverNum := by
  rw [Hypergraph.vertexCoverNum_def, Hypergraph.vertexCoverNum_def]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨T, hT, rfl⟩
    have hcov : (K.map f).facetHypergraph.IsVertexCover (f '' T) :=
      (isTransversal_map_iff hf).mpr hT
    exact hcov.vertexCoverNum_le_encard.trans_eq (hf.encard_image T)
  · rintro _ ⟨S, hS, rfl⟩
    have hcov : K.facetHypergraph.IsVertexCover (f ⁻¹' S) :=
      (isTransversal_map_iff_preimage hf).mp hS
    have hcard : (f ⁻¹' S).encard ≤ S.encard :=
      ENat.card_le_card_of_injective (f := fun x : f ⁻¹' S ↦ (⟨f x.1, x.2⟩ : S))
        fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
    exact hcov.vertexCoverNum_le_encard.trans hcard

/-- An injective vertex relabeling preserves `transversalNum`. -/
theorem transversalNum_map (hf : Function.Injective f) :
    (K.map f).transversalNum = K.transversalNum := by
  rw [transversalNum_def, transversalNum_def, vertexCoverNum_facetHypergraph_map hf]

/-- Facet deletion commutes with injective vertex relabeling:
`(K.map f).deleteFacets ((·.image f) '' F) = (K.deleteFacets F).map f`. -/
theorem deleteFacets_map (F : Set (Finset ι)) (hf : Function.Injective f) :
    (K.map f).deleteFacets ((fun σ : Finset ι ↦ σ.image f) '' F) = (K.deleteFacets F).map f := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_deleteFacets_iff, mem_map_iff, facets_map hf,
    ← Set.image_sdiff (Finset.image_injective hf)]
  constructor
  · rintro ⟨hω, _, ⟨σ, hσ, rfl⟩, hωσ⟩
    obtain ⟨τ, hτσ, rfl⟩ := Finset.subset_image_iff.mp hωσ
    exact ⟨τ, mem_deleteFacets_iff.mpr ⟨Finset.image_nonempty.mp hω, σ, hσ, hτσ⟩, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hτne, σ, hσ, hτσ⟩ := mem_deleteFacets_iff.mp hτ
    exact ⟨hτne.image f, σ.image f, ⟨σ, hσ, rfl⟩, Finset.image_subset_image hτσ⟩

end MapInvariance

/-! ### 6. Benchmarks and Concrete Separation Witnesses -/

section Benchmarks

variable {ι : Type*}

/-- Every nonempty simplex `simplex V` has transversal number `1`. -/
theorem transversalNum_simplex {V : Finset ι} (hV : V.Nonempty) :
    (simplex V).transversalNum = 1 := by
  have hfin : (simplex V).IsFinite := isFinite_iff_faces_finite.mpr (finite_faces_simplex V)
  refine le_antisymm ?_ ?_
  · have ⟨v, hv⟩ := hV
    have hcov : (simplex V).IsTransversal ({v} : Set ι) := by
      rw [isTransversal_iff, facets_simplex hV]
      intro σ hσ; rw [Set.mem_singleton_iff.mp hσ]; exact ⟨v, hv, Set.mem_singleton v⟩
    simpa only [Set.ncard_singleton] using hcov.transversalNum_le_ncard (Set.finite_singleton v)
  · rw [hfin.le_transversalNum_iff]
    intro T hT hTfin
    rw [isTransversal_iff, facets_simplex hV] at hT
    obtain ⟨x, -, hxT⟩ := hT V (Set.mem_singleton V)
    exact (Set.ncard_pos hTfin).mpr ⟨x, hxT⟩

/-- For `2 ≤ V.card`, the facet hypergraph of `simplexBoundary V` is the complete
`(V.card - 1)`-uniform hypergraph on `(V : Set ι)`. -/
theorem facetHypergraph_simplexBoundary {V : Finset ι} (hV : 2 ≤ V.card) :
    (simplexBoundary V).facetHypergraph =
      Hypergraph.completeUniformSubset (V : Set ι) (V.card - 1) := by
  refine Hypergraph.ext ?_ ?_
  · ext v
    rw [facetHypergraph_vertexSet, mem_vertices, singleton_mem_simplexBoundary,
      Hypergraph.completeUniformSubset_vertexSet, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun hEq ↦ ?_⟩⟩
    have hcard := congrArg Finset.card hEq; rw [Finset.card_singleton] at hcard; omega
  · ext e
    rw [facetHypergraph_edgeSet, facets_simplexBoundary hV,
      Hypergraph.completeUniformSubset_edgeSet]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, ⟨hsub, hcard⟩, rfl⟩
      exact ⟨Finset.coe_subset.mpr hsub, σ.finite_toSet, by rw [Set.ncard_coe_finset]; omega⟩
    · rintro ⟨hesub, hefin, hecard⟩
      exact ⟨hefin.toFinset, ⟨by rwa [← Finset.coe_subset, hefin.coe_toFinset],
        by rw [← Set.ncard_eq_toFinset_card e hefin]; omega⟩, hefin.coe_toFinset⟩

/-- For any finite set `V` with `2 ≤ V.card`, the simplex boundary `simplexBoundary V` has
transversal number `2`. -/
theorem transversalNum_simplexBoundary {V : Finset ι} (hV : 2 ≤ V.card) :
    (simplexBoundary V).transversalNum = 2 := by
  rw [transversalNum_def, facetHypergraph_simplexBoundary hV,
    Hypergraph.vertexCoverNum_completeUniformSubset V.finite_toSet (by omega)
      (by rw [Set.ncard_coe_finset]; omega), Set.ncard_coe_finset]
  have hcalc : V.card - (V.card - 1) + 1 = 2 := by omega
  rw [hcalc]; rfl

/-- Deleting a single facet `f` from `simplexBoundary V` (`2 ≤ V.card`) drops the transversal
number from `2` to `1` (the deleted facet's opposite vertex hits every remaining facet). -/
theorem transversalNum_deleteFacets_singleton_simplexBoundary {V : Finset ι} {f : Finset ι}
    (hV : 2 ≤ V.card) (hf : f ∈ (simplexBoundary V).facets) :
    ((simplexBoundary V).deleteFacets {f}).transversalNum = 1 := by
  classical
  obtain ⟨hfV, hfcard⟩ : f ⊆ V ∧ f.card + 1 = V.card := by rwa [facets_simplexBoundary hV] at hf
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hfV]; omega : (V \ f).card = 1)
  obtain ⟨hvV, hvf⟩ := Finset.mem_sdiff.mp (hv_eq.symm ▸ Finset.mem_singleton_self v)
  have hf_erase : f = V.erase v := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvf (hxv ▸ hx), hfV hx⟩)
    (by rw [Finset.card_erase_of_mem hvV]; omega)
  refine le_antisymm ?_ ?_
  · have hcov : ((simplexBoundary V).deleteFacets {f}).IsTransversal ({v} : Set ι) := by
      rw [isTransversal_deleteFacets_iff, facets_simplexBoundary hV]
      intro σ hσ hσf
      rw [Set.mem_singleton_iff] at hσf
      by_contra hmiss
      have hvσ : v ∉ σ := fun hvσ ↦ hmiss ⟨v, hvσ, Set.mem_singleton v⟩
      have heq : σ = V.erase v := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvσ (hxv ▸ hx), hσ.1 hx⟩)
        (by rw [Finset.card_erase_of_mem hvV]; have := hσ.2; omega)
      exact hσf (heq.trans hf_erase.symm)
    simpa only [Set.ncard_singleton] using hcov.transversalNum_le_ncard (Set.finite_singleton v)
  · have hfin : ((simplexBoundary V).deleteFacets {f}).IsFinite :=
      (isFinite_iff_faces_finite.mpr (finite_faces_simplexBoundary V)).deleteFacets {f}
    rw [hfin.le_transversalNum_iff]
    intro T hT hTfin
    obtain ⟨u, huf⟩ : f.Nonempty := Finset.card_pos.mp (by omega)
    have hg_mem : V.erase u ∈ (simplexBoundary V).facets := by
      rw [facets_simplexBoundary hV]
      exact ⟨Finset.erase_subset u V, by rw [Finset.card_erase_of_mem (hfV huf)]; omega⟩
    have hg_ne : V.erase u ≠ f := fun h ↦ Finset.notMem_erase u V (h.symm ▸ huf)
    obtain ⟨x, -, hxT⟩ :=
      isTransversal_deleteFacets_iff.mp hT (V.erase u) hg_mem (Set.mem_singleton_iff.not.mpr hg_ne)
    exact (Set.ncard_pos hTfin).mpr ⟨x, hxT⟩

/-- Concrete `Fin 4` benchmark: deleting two adjacent facets `{0, 1, 2}` and `{0, 1, 3}` from the
boundary of the standard `3`-simplex `{0, 1, 2, 3}` leaves the two facets `{0, 2, 3}` and
`{1, 2, 3}`, yielding transversal number `1`. -/
theorem transversalNum_deleteFacets_pair_simplexBoundary_fin_four :
    ((simplexBoundary ({0, 1, 2, 3} : Finset (Fin 4))).deleteFacets
      {{0, 1, 2}, {0, 1, 3}}).transversalNum = 1 := by
  let V : Finset (Fin 4) := {0, 1, 2, 3}
  have hV : 2 ≤ V.card := by decide
  have hf₁ : ({0, 1, 2} : Finset (Fin 4)) ∈ (simplexBoundary V).facets := by
    rw [facets_simplexBoundary hV]; exact ⟨by decide, by decide⟩
  have hfinV : (simplexBoundary V).IsFinite :=
    isFinite_iff_faces_finite.mpr (finite_faces_simplexBoundary V)
  refine le_antisymm ?_ ?_
  · calc
      ((simplexBoundary V).deleteFacets {{0, 1, 2}, {0, 1, 3}}).transversalNum
        ≤ ((simplexBoundary V).deleteFacets {{0, 1, 2}}).transversalNum :=
          hfinV.transversalNum_deleteFacets_anti (by simp)
      _ = 1 := transversalNum_deleteFacets_singleton_simplexBoundary hV hf₁
  · rw [(hfinV.deleteFacets _).le_transversalNum_iff]
    intro T hT hTfin
    have hg : ({0, 2, 3} : Finset (Fin 4)) ∈ (simplexBoundary V).facets := by
      rw [facets_simplexBoundary hV]; exact ⟨by decide, by decide⟩
    have hg_notMem : ({0, 2, 3} : Finset (Fin 4)) ∉
        ({{0, 1, 2}, {0, 1, 3}} : Set (Finset (Fin 4))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    obtain ⟨x, -, hxT⟩ := isTransversal_deleteFacets_iff.mp hT {0, 2, 3} hg hg_notMem
    exact (Set.ncard_pos hTfin).mpr ⟨x, hxT⟩

/-- Non-vacuity and sharpness witness on `Fin 4` for `IsFinite.add_transversalNum_le_of_disjoint`:
the union of two vertex-disjoint `1`-simplices `{0, 1}` and `{2, 3}` achieves equality
`transversalNum = 2 = 1 + 1`. -/
theorem transversalNum_sup_disjoint_simplex_fin_four :
    (simplex ({0, 1} : Finset (Fin 4)) ⊔ simplex {2, 3}).transversalNum = 2 := by
  let K₁ : PreAbstractSimplicialComplex (Fin 4) := simplex {0, 1}
  let K₂ : PreAbstractSimplicialComplex (Fin 4) := simplex {2, 3}
  let K : PreAbstractSimplicialComplex (Fin 4) := K₁ ⊔ K₂
  have hK : K.IsFinite := isFinite_of_finite K
  have hdisj : Disjoint K₁.vertices K₂.vertices := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rw [mem_vertices, singleton_mem_simplex] at hx₁ hx₂; revert x; decide
  have h₁ : K₁.facets ⊆ K.facets := by
    rw [facets_simplex (by decide), Set.singleton_subset_iff, mem_facets_iff, isFacet_iff]
    refine ⟨Or.inl (self_mem_simplex.mpr (by decide)), fun τ hτ hsub ↦ ?_⟩
    rcases hτ with hτ₁ | hτ₂
    · exact Finset.Subset.antisymm (mem_simplex.mp hτ₁).2 hsub
    · exact absurd ((mem_simplex.mp hτ₂).2 (hsub (by decide)) : (0 : Fin 4) ∈ ({2, 3} : Finset _))
        (by decide)
  have h₂ : K₂.facets ⊆ K.facets := by
    rw [facets_simplex (by decide), Set.singleton_subset_iff, mem_facets_iff, isFacet_iff]
    refine ⟨Or.inr (self_mem_simplex.mpr (by decide)), fun τ hτ hsub ↦ ?_⟩
    rcases hτ with hτ₁ | hτ₂
    · exact absurd ((mem_simplex.mp hτ₁).2 (hsub (by decide)) : (2 : Fin 4) ∈ ({0, 1} : Finset _))
        (by decide)
    · exact Finset.Subset.antisymm (mem_simplex.mp hτ₂).2 hsub
  refine le_antisymm ?_ ?_
  · have hcov : K.IsTransversal (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [isTransversal_coe_finset_iff]
      intro σ hσ
      rcases hσ.mem with hσ₁ | hσ₂
      · rw [← hσ.eq_of_subset (Or.inl (self_mem_simplex.mpr (by decide))) (mem_simplex.mp hσ₁).2]
        exact ⟨0, by decide⟩
      · rw [← hσ.eq_of_subset (Or.inr (self_mem_simplex.mpr (by decide))) (mem_simplex.mp hσ₂).2]
        exact ⟨2, by decide⟩
    exact hcov.transversalNum_le_card.trans_eq (by decide)
  · have hge := hK.add_transversalNum_le_of_disjoint hdisj h₁ h₂
    rwa [transversalNum_simplex (by decide), transversalNum_simplex (by decide)] at hge

end Benchmarks

end PreAbstractSimplicialComplex

end
