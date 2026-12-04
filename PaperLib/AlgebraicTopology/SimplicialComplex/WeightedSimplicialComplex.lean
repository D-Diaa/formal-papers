module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Weighted Simplicial Complexes, Group Actions, and Tree Complexes

This module develops finite weighted simplicial complexes over a finite vertex type `V`,
facet-copy carriers and adjacency relations, equivariant and external group actions,
canonical examples (full simplices, cycles, and paths), and tree-structured complexes.

## Main declarations

- `AlgebraicTopology.WeightedSimplicialComplex`, `WeightedSimplicialComplex.IsSimplex`,
  `WeightedSimplicialComplex.simplexes`, `WeightedSimplicialComplex.IsFacet`,
  `WeightedSimplicialComplex.facets`, `WeightedSimplicialComplex.incidentFacets`,
  `WeightedSimplicialComplex.FacetCopy`, `WeightedSimplicialComplex.collapse`,
  `WeightedSimplicialComplex.IncidentCopy`, `WeightedSimplicialComplex.restrict`,
  `WeightedSimplicialComplex.Adjacent`, `WeightedSimplicialComplex.Connected`.
- `AlgebraicTopology.WSCAction`, `WSCAction.actIncident`, `WSCAction.actFun`,
  `WSCAction.actIncidentFun`, `WSCAction.restrict_actFun`, `WSCAction.IsEquivariant`,
  `WSCAction.IsExternal`, `AlgebraicTopology.trivialWSCAction`.
- `AlgebraicTopology.fullSimplexWSC`, `AlgebraicTopology.permWSCAction`,
  `AlgebraicTopology.cycleWSC`, `AlgebraicTopology.cycleWSCFacetsEquivFin`,
  `AlgebraicTopology.cyclicWSCAction`, `AlgebraicTopology.pathWSC`,
  `AlgebraicTopology.pathWSCFacetsEquivFin`.
- `AlgebraicTopology.WeightedSimplicialComplex.primalGraph`,
  `AlgebraicTopology.WeightedSimplicialComplex.IsTree`,
  `AlgebraicTopology.reflectionActionPathWSCThree`,
  `AlgebraicTopology.nonExternal_reflection_pathWSC_three`.
-/

public section

namespace AlgebraicTopology

/-! ### 1. Weighted Simplicial Complexes and Facet-Copy Carriers -/

/-- A finite weighted simplicial complex on a finite vertex type `V`, assigning a natural-number
weight to each vertex subset so weights divide along inclusion and singletons have positive
weight. -/
@[ext]
structure WeightedSimplicialComplex (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Weight assigned to each finite subset of vertices (`0` on non-simplices). -/
  weight : Finset V → ℕ
  /-- Subset divisibility: whenever `S₁ ⊆ S₂`, the weight of `S₁` divides that of `S₂`. -/
  div_of_subset : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → weight S₁ ∣ weight S₂
  /-- Every singleton vertex set has strictly positive weight. -/
  singleton_pos : ∀ i : V, weight {i} ≠ 0

namespace WeightedSimplicialComplex

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `S₁ ⊆ S₂` and `S₂` has nonzero weight, then `S₁` also has nonzero weight. -/
theorem weight_subset_ne_zero (Ω : WeightedSimplicialComplex V) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (h₂ : Ω.weight S₂ ≠ 0) : Ω.weight S₁ ≠ 0 := by
  intro h₁
  have hdvd := Ω.div_of_subset hsub
  rw [h₁, zero_dvd_iff] at hdvd
  exact h₂ hdvd

/-- When `V` is nonempty, the empty vertex set has nonzero weight. -/
theorem weight_empty_ne_zero [Nonempty V] (Ω : WeightedSimplicialComplex V) :
    Ω.weight ∅ ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact Ω.weight_subset_ne_zero (Finset.empty_subset {i}) (Ω.singleton_pos i)

/-- Predicate asserting that `S` is a simplex of `Ω` (nonzero weight). -/
def IsSimplex (Ω : WeightedSimplicialComplex V) (S : Finset V) : Prop :=
  Ω.weight S ≠ 0

/-- Definitional equation for `WeightedSimplicialComplex.IsSimplex`. -/
theorem isSimplex_def (Ω : WeightedSimplicialComplex V) :
    Ω.IsSimplex = fun S ↦ Ω.weight S ≠ 0 := by rfl

/-- Characterization of simplices as vertex subsets of nonzero weight. -/
@[simp, grind =]
theorem isSimplex_iff (Ω : WeightedSimplicialComplex V) (S : Finset V) :
    Ω.IsSimplex S ↔ Ω.weight S ≠ 0 := by rfl

/-- Every singleton `{i}` is a simplex of `Ω`. -/
theorem isSimplex_singleton (Ω : WeightedSimplicialComplex V) (i : V) : Ω.IsSimplex {i} :=
  Ω.singleton_pos i

/-- Any subset of a simplex of `Ω` is again a simplex of `Ω`. -/
theorem isSimplex_subset (Ω : WeightedSimplicialComplex V) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (h₂ : Ω.IsSimplex S₂) : Ω.IsSimplex S₁ :=
  Ω.weight_subset_ne_zero hsub h₂

/-- When `V` is nonempty, the empty set is a simplex of `Ω`. -/
theorem isSimplex_empty [Nonempty V] (Ω : WeightedSimplicialComplex V) : Ω.IsSimplex ∅ :=
  Ω.weight_empty_ne_zero

/-- The finite set of all simplices of `Ω`. -/
def simplexes (Ω : WeightedSimplicialComplex V) : Finset (Finset V) :=
  Finset.univ.filter (fun S ↦ Ω.weight S ≠ 0)

/-- Definitional equation for `WeightedSimplicialComplex.simplexes`. -/
theorem simplexes_def (Ω : WeightedSimplicialComplex V) :
    Ω.simplexes = Finset.univ.filter (fun S ↦ Ω.weight S ≠ 0) := by rfl

/-- Membership in `Ω.simplexes` in terms of nonzero weight. -/
@[simp, grind =]
theorem mem_simplexes_iff (Ω : WeightedSimplicialComplex V) {S : Finset V} :
    S ∈ Ω.simplexes ↔ Ω.weight S ≠ 0 := by simp [simplexes]

/-- Membership in `Ω.simplexes` equals `Ω.IsSimplex S`. -/
theorem mem_simplexes_iff_isSimplex (Ω : WeightedSimplicialComplex V) {S : Finset V} :
    S ∈ Ω.simplexes ↔ Ω.IsSimplex S := Ω.mem_simplexes_iff

/-- Predicate asserting that `F` is a facet (inclusion-maximal simplex) of `Ω`. -/
def IsFacet (Ω : WeightedSimplicialComplex V) (F : Finset V) : Prop :=
  Ω.IsSimplex F ∧ ∀ S, Ω.IsSimplex S → F ⊆ S → S = F

/-- Definitional equation for `WeightedSimplicialComplex.IsFacet`. -/
theorem isFacet_def (Ω : WeightedSimplicialComplex V) :
    Ω.IsFacet = fun F ↦ Ω.IsSimplex F ∧ ∀ S, Ω.IsSimplex S → F ⊆ S → S = F := by rfl

/-- Characterization of facets as inclusion-maximal simplices. -/
theorem isFacet_iff (Ω : WeightedSimplicialComplex V) (F : Finset V) :
    Ω.IsFacet F ↔ Ω.IsSimplex F ∧ ∀ S, Ω.IsSimplex S → F ⊆ S → S = F := by rfl

/-- Every facet is a simplex. -/
theorem IsFacet.isSimplex {Ω : WeightedSimplicialComplex V} {F : Finset V}
    (hF : Ω.IsFacet F) : Ω.IsSimplex F := hF.1

/-- Any simplex containing a facet coincides with that facet. -/
theorem IsFacet.eq_of_subset {Ω : WeightedSimplicialComplex V} {F S : Finset V}
    (hF : Ω.IsFacet F) (hS : Ω.IsSimplex S) (hsub : F ⊆ S) : S = F := hF.2 S hS hsub

/-- The finite set of all facets of `Ω`. -/
def facets (Ω : WeightedSimplicialComplex V) : Finset (Finset V) :=
  Ω.simplexes.filter (fun F ↦ ∀ S ∈ Ω.simplexes, F ⊆ S → S = F)

/-- Definitional equation for `WeightedSimplicialComplex.facets`. -/
theorem facets_def (Ω : WeightedSimplicialComplex V) :
    Ω.facets = Ω.simplexes.filter (fun F ↦ ∀ S ∈ Ω.simplexes, F ⊆ S → S = F) := by rfl

/-- Membership in `Ω.facets` characterizes facets of `Ω`. -/
@[simp, grind =]
theorem mem_facets_iff (Ω : WeightedSimplicialComplex V) {F : Finset V} :
    F ∈ Ω.facets ↔ Ω.IsFacet F := by simp [facets, IsFacet]

/-- Every simplex of `Ω` is contained in some facet of `Ω`. -/
theorem exists_facet_superset (Ω : WeightedSimplicialComplex V) {S : Finset V}
    (hS : Ω.IsSimplex S) : ∃ F ∈ Ω.facets, S ⊆ F := by
  let T : Finset (Finset V) := Ω.simplexes.filter (S ⊆ ·)
  have hT : T.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Ω.mem_simplexes_iff.mpr hS, Finset.Subset.rfl⟩⟩
  obtain ⟨F, hFT, hmax⟩ := Finset.exists_maximal hT
  obtain ⟨hFmem, hSF⟩ := Finset.mem_filter.mp hFT
  refine ⟨F, Ω.mem_facets_iff.mpr ⟨Ω.mem_simplexes_iff.mp hFmem, fun S' hS' hFS' ↦ ?_⟩, hSF⟩
  have hS'T : S' ∈ T := Finset.mem_filter.mpr ⟨Ω.mem_simplexes_iff.mpr hS', hSF.trans hFS'⟩
  exact Finset.Subset.antisymm (hmax hS'T hFS') hFS'

/-- When `V` is nonempty, every facet of `Ω` is nonempty. -/
theorem nonempty_of_mem_facets [Nonempty V] (Ω : WeightedSimplicialComplex V) {F : Finset V}
    (hF : F ∈ Ω.facets) : F.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty V›
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  exact Finset.singleton_ne_empty i
    ((Ω.mem_facets_iff.mp hF).eq_of_subset (Ω.isSimplex_singleton i) (Finset.empty_subset {i}))

/-- The finite set of facets of `Ω` containing a vertex `i`. -/
def incidentFacets (Ω : WeightedSimplicialComplex V) (i : V) : Finset (Finset V) :=
  Ω.facets.filter (i ∈ ·)

/-- Definitional equation for `WeightedSimplicialComplex.incidentFacets`. -/
theorem incidentFacets_def (Ω : WeightedSimplicialComplex V) :
    Ω.incidentFacets = fun i ↦ Ω.facets.filter (i ∈ ·) := by rfl

/-- Membership in `Ω.incidentFacets i` in terms of `Ω.IsFacet`. -/
@[simp, grind =]
theorem mem_incidentFacets_iff (Ω : WeightedSimplicialComplex V) {i : V} {F : Finset V} :
    F ∈ Ω.incidentFacets i ↔ Ω.IsFacet F ∧ i ∈ F := by simp [incidentFacets]

/-- Membership in `Ω.incidentFacets i` in terms of `Ω.facets`. -/
theorem mem_incidentFacets_iff_mem_facets (Ω : WeightedSimplicialComplex V) {i : V}
    {F : Finset V} : F ∈ Ω.incidentFacets i ↔ F ∈ Ω.facets ∧ i ∈ F := by simp [incidentFacets]

/-- Every vertex `i` belongs to at least one facet of `Ω`. -/
theorem exists_mem_incidentFacets (Ω : WeightedSimplicialComplex V) (i : V) :
    ∃ F, F ∈ Ω.incidentFacets i := by
  obtain ⟨F, hF, hiF⟩ := Ω.exists_facet_superset (Ω.isSimplex_singleton i)
  exact ⟨F, Ω.mem_incidentFacets_iff_mem_facets.mpr ⟨hF, hiF (Finset.mem_singleton_self i)⟩⟩

/-- Facet-copy multiset carrier of `Ω`, pairing each facet `F` with a copy index in
`Fin (Ω.weight F)`. -/
@[expose]
def FacetCopy (Ω : WeightedSimplicialComplex V) : Type _ :=
  Σ F : Ω.facets, Fin (Ω.weight F.1)

/-- Definitional equation for `WeightedSimplicialComplex.FacetCopy`. -/
theorem facetCopy_def (Ω : WeightedSimplicialComplex V) :
    Ω.FacetCopy = Σ F : Ω.facets, Fin (Ω.weight F.1) := by rfl

instance instFintypeFacetCopy (Ω : WeightedSimplicialComplex V) : Fintype Ω.FacetCopy :=
  inferInstanceAs (Fintype (Σ F : Ω.facets, Fin (Ω.weight F.1)))

instance instDecidableEqFacetCopy (Ω : WeightedSimplicialComplex V) :
    DecidableEq Ω.FacetCopy :=
  inferInstanceAs (DecidableEq (Σ F : Ω.facets, Fin (Ω.weight F.1)))

/-- The underlying facet of a facet copy `x : Ω.FacetCopy`. -/
def collapse (Ω : WeightedSimplicialComplex V) (x : Ω.FacetCopy) : Ω.facets := x.1

/-- Definitional equation for `WeightedSimplicialComplex.collapse`. -/
theorem collapse_def (Ω : WeightedSimplicialComplex V) : Ω.collapse = fun x ↦ x.1 := by rfl

/-- Application rule for `WeightedSimplicialComplex.collapse`. -/
@[simp, grind =]
theorem collapse_apply (Ω : WeightedSimplicialComplex V) (x : Ω.FacetCopy) :
    Ω.collapse x = x.1 := by rfl

/-- The subtype of facet copies of `Ω` whose underlying facet contains `i`. -/
@[expose]
def IncidentCopy (Ω : WeightedSimplicialComplex V) (i : V) : Type _ :=
  {x : Ω.FacetCopy // i ∈ x.1.1}

/-- Definitional equation for `WeightedSimplicialComplex.IncidentCopy`. -/
theorem incidentCopy_def (Ω : WeightedSimplicialComplex V) (i : V) :
    Ω.IncidentCopy i = {x : Ω.FacetCopy // i ∈ x.1.1} := by rfl

instance instFintypeIncidentCopy (Ω : WeightedSimplicialComplex V) (i : V) :
    Fintype (Ω.IncidentCopy i) :=
  inferInstanceAs (Fintype {x : Ω.FacetCopy // i ∈ x.1.1})

instance instDecidableEqIncidentCopy (Ω : WeightedSimplicialComplex V) (i : V) :
    DecidableEq (Ω.IncidentCopy i) :=
  inferInstanceAs (DecidableEq {x : Ω.FacetCopy // i ∈ x.1.1})

/-- Restrict a function on `Ω.FacetCopy` to the facet copies incident to `i`. -/
def restrict (Ω : WeightedSimplicialComplex V) (i : V) {I : Type*}
    (α : Ω.FacetCopy → I) : Ω.IncidentCopy i → I := fun x ↦ α x.1

/-- Definitional equation for `WeightedSimplicialComplex.restrict`. -/
theorem restrict_def (Ω : WeightedSimplicialComplex V) (i : V) {I : Type*}
    (α : Ω.FacetCopy → I) : Ω.restrict i α = fun x ↦ α x.1 := by rfl

/-- Pointwise evaluation of `WeightedSimplicialComplex.restrict`. -/
@[simp, grind =]
theorem restrict_apply (Ω : WeightedSimplicialComplex V) (i : V) {I : Type*}
    (α : Ω.FacetCopy → I) (x : Ω.IncidentCopy i) : Ω.restrict i α x = α x.1 := by rfl

/-- Total number of facet copies of `Ω` equals the sum of facet weights. -/
theorem card_facetCopy (Ω : WeightedSimplicialComplex V) :
    Fintype.card Ω.FacetCopy = ∑ F ∈ Ω.facets, Ω.weight F := by
  change Fintype.card (Σ F : Ω.facets, Fin (Ω.weight F.1)) = _
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Finset.sum_coe_sort Ω.facets (fun F ↦ Ω.weight F)

/-- Number of facet copies incident to `i` equals the sum of weights of facets containing `i`. -/
theorem card_incidentCopy (Ω : WeightedSimplicialComplex V) (i : V) :
    Fintype.card (Ω.IncidentCopy i) = ∑ F ∈ Ω.incidentFacets i, Ω.weight F := by
  let e : Ω.IncidentCopy i ≃ Σ F : Ω.incidentFacets i, Fin (Ω.weight F.1) :=
    { toFun := fun x ↦
        ⟨⟨x.1.1.1, Ω.mem_incidentFacets_iff_mem_facets.mpr ⟨x.1.1.2, x.2⟩⟩, x.1.2⟩
      invFun := fun y ↦
        ⟨⟨⟨y.1.1, (Ω.mem_incidentFacets_iff_mem_facets.mp y.1.2).1⟩, y.2⟩,
          (Ω.mem_incidentFacets_iff_mem_facets.mp y.1.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Finset.sum_coe_sort (Ω.incidentFacets i) (fun F ↦ Ω.weight F)

/-- Two vertices are adjacent in `Ω` if they share at least one common incident facet. -/
def Adjacent (Ω : WeightedSimplicialComplex V) (i j : V) : Prop :=
  (Ω.incidentFacets i ∩ Ω.incidentFacets j).Nonempty

/-- Definitional equation for `WeightedSimplicialComplex.Adjacent`. -/
theorem adjacent_def (Ω : WeightedSimplicialComplex V) :
    Ω.Adjacent = fun i j ↦ (Ω.incidentFacets i ∩ Ω.incidentFacets j).Nonempty := by rfl

/-- Characterization of vertex adjacency in terms of common incident facets. -/
@[simp, grind =]
theorem adjacent_iff (Ω : WeightedSimplicialComplex V) (i j : V) :
    Ω.Adjacent i j ↔ (Ω.incidentFacets i ∩ Ω.incidentFacets j).Nonempty := by rfl

/-- Equivalent existential characterization of vertex adjacency via a shared facet. -/
theorem adjacent_iff_exists (Ω : WeightedSimplicialComplex V) {i j : V} :
    Ω.Adjacent i j ↔ ∃ F ∈ Ω.facets, i ∈ F ∧ j ∈ F := by
  simp only [Adjacent, Finset.Nonempty, Finset.mem_inter, mem_incidentFacets_iff_mem_facets]
  exact ⟨fun ⟨F, ⟨hF, hi⟩, ⟨_, hj⟩⟩ ↦ ⟨F, hF, hi, hj⟩,
    fun ⟨F, hF, hi, hj⟩ ↦ ⟨F, ⟨hF, hi⟩, ⟨hF, hj⟩⟩⟩

/-- Vertex adjacency is symmetric. -/
theorem adjacent_symm (Ω : WeightedSimplicialComplex V) {i j : V}
    (h : Ω.Adjacent i j) : Ω.Adjacent j i := by rwa [adjacent_iff, Finset.inter_comm]

/-- Every vertex is adjacent to itself. -/
theorem adjacent_self (Ω : WeightedSimplicialComplex V) (i : V) : Ω.Adjacent i i := by
  obtain ⟨F, hF⟩ := Ω.exists_mem_incidentFacets i
  exact ⟨F, Finset.mem_inter.mpr ⟨hF, hF⟩⟩

/-- Connectivity between vertices of `Ω` (reflexive-transitive closure of `Ω.Adjacent`). -/
def Connected (Ω : WeightedSimplicialComplex V) (i j : V) : Prop :=
  Relation.ReflTransGen Ω.Adjacent i j

/-- Definitional equation for `WeightedSimplicialComplex.Connected`. -/
theorem connected_def (Ω : WeightedSimplicialComplex V) :
    Ω.Connected = Relation.ReflTransGen Ω.Adjacent := by rfl

/-- Characterization of vertex connectivity as reflexive-transitive closure of adjacency. -/
@[simp, grind =]
theorem connected_iff (Ω : WeightedSimplicialComplex V) (i j : V) :
    Ω.Connected i j ↔ Relation.ReflTransGen Ω.Adjacent i j := by rfl

/-- Vertex connectivity is reflexive. -/
theorem connected_refl (Ω : WeightedSimplicialComplex V) (i : V) : Ω.Connected i i :=
  Relation.ReflTransGen.refl

/-- Vertex connectivity is symmetric. -/
theorem connected_symm (Ω : WeightedSimplicialComplex V) {i j : V}
    (h : Ω.Connected i j) : Ω.Connected j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (Ω.adjacent_symm hstep)).trans ih

/-- Vertex connectivity is transitive. -/
theorem connected_trans (Ω : WeightedSimplicialComplex V) {i j k : V}
    (hij : Ω.Connected i j) (hjk : Ω.Connected j k) : Ω.Connected i k := hij.trans hjk

end Basic

end WeightedSimplicialComplex

/-! ### 2. Group Actions and External Actions -/

/-- A group action of `G` on a weighted simplicial complex `Ω`, consisting of compatible actions
on vertices and facet copies preserving weights and facet supports. -/
structure WSCAction (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) where
  /-- Action on vertices. -/
  actV : G → V → V
  /-- Identity acts trivially on vertices. -/
  actV_one : ∀ i : V, actV 1 i = i
  /-- Associativity of the vertex action. -/
  actV_mul : ∀ g h : G, ∀ i : V, actV (g * h) i = actV g (actV h i)
  /-- Action on facet copies. -/
  actF : G → Ω.FacetCopy → Ω.FacetCopy
  /-- Identity acts trivially on facet copies. -/
  actF_one : ∀ x : Ω.FacetCopy, actF 1 x = x
  /-- Associativity of the facet-copy action. -/
  actF_mul : ∀ g h : G, ∀ x : Ω.FacetCopy, actF (g * h) x = actF g (actF h x)
  /-- Vertex action preserves subset weights. -/
  weight_actV : ∀ g : G, ∀ S : Finset V, Ω.weight (S.image (actV g)) = Ω.weight S
  /-- Facet-copy action covers the vertex-image action on underlying facets. -/
  collapse_actF : ∀ g : G, ∀ x : Ω.FacetCopy, (actF g x).1.1 = x.1.1.image (actV g)

attribute [simp] WSCAction.actV_one WSCAction.actF_one

private lemma mem_facets_image_of_inv {V : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) (f g : V → V) (hfg : ∀ i, f (g i) = i)
    (hgf : ∀ i, g (f i) = i) (hwf : ∀ S : Finset V, Ω.weight (S.image f) = Ω.weight S)
    (hwg : ∀ S : Finset V, Ω.weight (S.image g) = Ω.weight S) {F : Finset V}
    (hF : F ∈ Ω.facets) : F.image f ∈ Ω.facets := by
  obtain ⟨hFsimp, hFmax⟩ := Ω.mem_facets_iff.mp hF
  refine Ω.mem_facets_iff.mpr ⟨by rw [Ω.isSimplex_iff, hwf]; exact hFsimp, fun S hS hsub ↦ ?_⟩
  have hS' : Ω.IsSimplex (S.image g) := by rw [Ω.isSimplex_iff, hwg]; exact hS
  have himg_gf : ∀ T : Finset V, (T.image f).image g = T := fun T ↦ by
    rw [Finset.image_image]; exact (Finset.image_congr fun i _ ↦ hgf i).trans (Finset.image_id)
  have himg_fg : ∀ T : Finset V, (T.image g).image f = T := fun T ↦ by
    rw [Finset.image_image]; exact (Finset.image_congr fun i _ ↦ hfg i).trans (Finset.image_id)
  have hsub' : F ⊆ S.image g := by
    have hm := Finset.image_subset_image (f := g) hsub
    rwa [himg_gf] at hm
  have heq := congrArg (Finset.image f) (hFmax (S.image g) hS' hsub')
  rwa [himg_fg] at heq

namespace WSCAction

section ActionAPI

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω)

/-- Applying `g⁻¹` then `g` to a vertex returns the original vertex. -/
@[simp]
theorem actV_inv_actV (g : G) (i : V) : A.actV g⁻¹ (A.actV g i) = i := by
  rw [← A.actV_mul, inv_mul_cancel, A.actV_one]

/-- Applying `g` then `g⁻¹` to a vertex returns the original vertex. -/
@[simp]
theorem actV_actV_inv (g : G) (i : V) : A.actV g (A.actV g⁻¹ i) = i := by
  rw [← A.actV_mul, mul_inv_cancel, A.actV_one]

/-- Every group element acts bijectively on vertices. -/
theorem actV_bijective (g : G) : Function.Bijective (A.actV g) :=
  Function.bijective_iff_has_inverse.mpr ⟨A.actV g⁻¹, A.actV_inv_actV g, A.actV_actV_inv g⟩

/-- Applying `g⁻¹` then `g` to a facet copy returns the original facet copy. -/
@[simp]
theorem actF_inv_actF (g : G) (x : Ω.FacetCopy) : A.actF g⁻¹ (A.actF g x) = x := by
  rw [← A.actF_mul, inv_mul_cancel, A.actF_one]

/-- Applying `g` then `g⁻¹` to a facet copy returns the original facet copy. -/
@[simp]
theorem actF_actF_inv (g : G) (x : Ω.FacetCopy) : A.actF g (A.actF g⁻¹ x) = x := by
  rw [← A.actF_mul, mul_inv_cancel, A.actF_one]

/-- Every group element acts bijectively on facet copies. -/
theorem actF_bijective (g : G) : Function.Bijective (A.actF g) :=
  Function.bijective_iff_has_inverse.mpr ⟨A.actF g⁻¹, A.actF_inv_actF g, A.actF_actF_inv g⟩

/-- The vertex action sends facets to facets. -/
theorem mem_facets_image_actV (g : G) {F : Finset V} (hF : F ∈ Ω.facets) :
    F.image (A.actV g) ∈ Ω.facets :=
  mem_facets_image_of_inv Ω (A.actV g) (A.actV g⁻¹) (A.actV_actV_inv g) (A.actV_inv_actV g)
    (A.weight_actV g) (A.weight_actV g⁻¹) hF

/-- A vertex image of `F` is a facet iff `F` is a facet. -/
theorem mem_facets_image_actV_iff (g : G) {F : Finset V} :
    F.image (A.actV g) ∈ Ω.facets ↔ F ∈ Ω.facets := by
  refine ⟨fun h ↦ ?_, A.mem_facets_image_actV g⟩
  have hback := A.mem_facets_image_actV g⁻¹ h
  have hcomp : A.actV g⁻¹ ∘ A.actV g = id := funext (A.actV_inv_actV g)
  rwa [Finset.image_image, hcomp, Finset.image_id] at hback

/-- A vertex image of `F` satisfies `IsFacet` iff `F` does. -/
@[simp, grind =]
theorem isFacet_image_actV_iff (g : G) {F : Finset V} :
    Ω.IsFacet (F.image (A.actV g)) ↔ Ω.IsFacet F := by
  simp only [← WeightedSimplicialComplex.mem_facets_iff]
  exact A.mem_facets_image_actV_iff g

/-- Equivalence between facet copies incident to `i` and those incident to `A.actV g i`. -/
def actIncident (g : G) {i : V} : Ω.IncidentCopy i ≃ Ω.IncidentCopy (A.actV g i) where
  toFun x := ⟨A.actF g x.1, by rw [A.collapse_actF]; exact Finset.mem_image_of_mem _ x.2⟩
  invFun y := ⟨A.actF g⁻¹ y.1, by
    rw [A.collapse_actF]; have hm := Finset.mem_image_of_mem (A.actV g⁻¹) y.2; simpa using hm⟩
  left_inv x := Subtype.ext (A.actF_inv_actF g x.1)
  right_inv y := Subtype.ext (A.actF_actF_inv g y.1)

/-- Definitional equation for `WSCAction.actIncident`. -/
theorem actIncident_def (g : G) {i : V} (x : Ω.IncidentCopy i) :
    A.actIncident g x =
      ⟨A.actF g x.1, by rw [A.collapse_actF]; exact Finset.mem_image_of_mem _ x.2⟩ := by rfl

/-- Underlying facet copy of `A.actIncident g x`. -/
@[simp, grind =]
theorem actIncident_apply_val (g : G) {i : V} (x : Ω.IncidentCopy i) :
    (A.actIncident g x).1 = A.actF g x.1 := by rfl

/-- Underlying facet copy of `(A.actIncident g).symm y`. -/
@[simp, grind =]
theorem actIncident_symm_apply_val (g : G) {i : V} (y : Ω.IncidentCopy (A.actV g i)) :
    ((A.actIncident g).symm y).1 = A.actF g⁻¹ y.1 := by rfl

/-- The identity element acts trivially on underlying facet copies under `actIncident`. -/
theorem actIncident_one {i : V} (x : Ω.IncidentCopy i) : (A.actIncident 1 x).1 = x.1 := by
  simp

/-- Multiplicativity of `actIncident` on underlying facet copies. -/
theorem actIncident_mul (g h : G) {i : V} (x : Ω.IncidentCopy i) :
    (A.actIncident (g * h) x).1 = (A.actIncident g (A.actIncident h x)).1 := by
  simp [A.actF_mul]

/-- The inverse `(A.actIncident g).symm` matches `A.actIncident g⁻¹` on underlying facet
copies. -/
theorem actIncident_symm (g : G) {i : V} (y : Ω.IncidentCopy (A.actV g i)) :
    ((A.actIncident g).symm y).1 = (A.actIncident g⁻¹ y).1 := by rfl

/-- Induced left action of `G` on functions `Ω.FacetCopy → I`. -/
def actFun (g : G) {I : Type*} (α : Ω.FacetCopy → I) : Ω.FacetCopy → I :=
  fun x ↦ α (A.actF g⁻¹ x)

/-- Definitional equation for `WSCAction.actFun`. -/
theorem actFun_def (g : G) {I : Type*} (α : Ω.FacetCopy → I) :
    A.actFun g α = fun x ↦ α (A.actF g⁻¹ x) := by rfl

/-- Pointwise evaluation of `WSCAction.actFun`. -/
@[simp, grind =]
theorem actFun_apply (g : G) {I : Type*} (α : Ω.FacetCopy → I) (x : Ω.FacetCopy) :
    A.actFun g α x = α (A.actF g⁻¹ x) := by rfl

/-- The identity element acts trivially via `actFun`. -/
@[simp]
theorem actFun_one {I : Type*} (α : Ω.FacetCopy → I) : A.actFun 1 α = α := by ext x; simp

/-- Left-action multiplicativity for `actFun`. -/
theorem actFun_mul (g h : G) {I : Type*} (α : Ω.FacetCopy → I) :
    A.actFun (g * h) α = A.actFun g (A.actFun h α) := by
  ext x; simp [mul_inv_rev, A.actF_mul]

/-- Induced left action of `G` on local incident functions `Ω.IncidentCopy i → I`. -/
def actIncidentFun (g : G) {i : V} {I : Type*} (β : Ω.IncidentCopy i → I) :
    Ω.IncidentCopy (A.actV g i) → I :=
  fun y ↦ β ((A.actIncident g).symm y)

/-- Definitional equation for `WSCAction.actIncidentFun`. -/
theorem actIncidentFun_def (g : G) {i : V} {I : Type*} (β : Ω.IncidentCopy i → I) :
    A.actIncidentFun g β = fun y ↦ β ((A.actIncident g).symm y) := by rfl

/-- Pointwise evaluation of `WSCAction.actIncidentFun`. -/
@[simp, grind =]
theorem actIncidentFun_apply (g : G) {i : V} {I : Type*} (β : Ω.IncidentCopy i → I)
    (y : Ω.IncidentCopy (A.actV g i)) :
    A.actIncidentFun g β y = β ((A.actIncident g).symm y) := by rfl

/-- Identity action property for `actIncidentFun`. -/
theorem actIncidentFun_one {i : V} {I : Type*} (β : Ω.IncidentCopy i → I)
    (y : Ω.IncidentCopy (A.actV 1 i)) :
    A.actIncidentFun 1 β y = β ⟨y.1, by simpa [A.actV_one] using y.2⟩ := by
  simp only [actIncidentFun_apply]
  exact congrArg β (Subtype.ext (by simp))

/-- Multiplicativity of `actIncidentFun`. -/
theorem actIncidentFun_mul (g h : G) {i : V} {I : Type*} (β : Ω.IncidentCopy i → I)
    (z : Ω.IncidentCopy (A.actV (g * h) i)) :
    A.actIncidentFun (g * h) β z =
      A.actIncidentFun g (A.actIncidentFun h β) ⟨z.1, by simpa [A.actV_mul] using z.2⟩ := by
  refine congrArg β (Subtype.ext ?_)
  let z' : Ω.IncidentCopy (A.actV g (A.actV h i)) := ⟨z.1, by simpa [A.actV_mul] using z.2⟩
  have h1 : ((A.actIncident (g * h)).symm z).1 = A.actF (g * h)⁻¹ z.1 :=
    A.actIncident_symm_apply_val (g * h) z
  have h2 : ((A.actIncident h).symm ((A.actIncident g).symm z')).1 =
      A.actF h⁻¹ (A.actF g⁻¹ z.1) :=
    (A.actIncident_symm_apply_val h _).trans
      (congrArg (A.actF h⁻¹) (A.actIncident_symm_apply_val g z'))
  have h3 : A.actF (g * h)⁻¹ z.1 = A.actF h⁻¹ (A.actF g⁻¹ z.1) := by
    rw [mul_inv_rev, A.actF_mul]
  exact h1.trans (h3.trans h2.symm)

/-- Key commutation between restriction and induced group action on coefficient functions. -/
theorem restrict_actFun (g : G) (i : V) {I : Type*} (α : Ω.FacetCopy → I) :
    Ω.restrict (A.actV g i) (A.actFun g α) = A.actIncidentFun g (Ω.restrict i α) := by
  ext y; simp

/-- Equivariance of a vertex map `f : V → Y` with respect to `A.actV` and `actY`. -/
def IsEquivariant {Y : Type*} (actY : G → Y → Y) (f : V → Y) : Prop :=
  ∀ (g : G) (i : V), f (A.actV g i) = actY g (f i)

/-- Definitional equation for `WSCAction.IsEquivariant`. -/
theorem isEquivariant_def {Y : Type*} (actY : G → Y → Y) (f : V → Y) :
    A.IsEquivariant actY f ↔ ∀ (g : G) (i : V), f (A.actV g i) = actY g (f i) := by rfl

/-- Characterization of equivariant vertex maps. -/
@[simp, grind =]
theorem isEquivariant_iff {Y : Type*} (actY : G → Y → Y) (f : V → Y) :
    A.IsEquivariant actY f ↔ ∀ (g : G) (i : V), f (A.actV g i) = actY g (f i) := by rfl

/-- A `WSCAction` is external if every group element fixing a vertex `i` fixes every facet copy
incident to `i`. -/
def IsExternal : Prop :=
  ∀ (g : G) (i : V), A.actV g i = i → ∀ x : Ω.IncidentCopy i, A.actF g x.1 = x.1

/-- Definitional equation for `WSCAction.IsExternal`. -/
theorem isExternal_def :
    A.IsExternal ↔
      ∀ (g : G) (i : V), A.actV g i = i → ∀ x : Ω.IncidentCopy i, A.actF g x.1 = x.1 := by rfl

/-- Characterization of external group actions. -/
@[simp, grind =]
theorem isExternal_iff :
    A.IsExternal ↔
      ∀ (g : G) (i : V), A.actV g i = i → ∀ x : Ω.IncidentCopy i, A.actF g x.1 = x.1 := by rfl

end ActionAPI

end WSCAction

/-- The trivial `WSCAction` of any group `G` on `Ω`. -/
def trivialWSCAction (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) : WSCAction G Ω where
  actV _ i := i
  actV_one _ := rfl
  actV_mul _ _ _ := rfl
  actF _ x := x
  actF_one _ := rfl
  actF_mul _ _ _ := rfl
  weight_actV _ _ := by simp
  collapse_actF _ _ := by simp

/-- Definitional action components of `trivialWSCAction`. -/
theorem trivialWSCAction_def (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) :
    (trivialWSCAction G Ω).actV = (fun _ i ↦ i) ∧
      (trivialWSCAction G Ω).actF = (fun _ x ↦ x) := by exact ⟨rfl, rfl⟩

/-- Vertex action of `trivialWSCAction` is the identity. -/
@[simp, grind =]
theorem trivialWSCAction_actV (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) (g : G) (i : V) :
    (trivialWSCAction G Ω).actV g i = i := by rfl

/-- Facet-copy action of `trivialWSCAction` is the identity. -/
@[simp, grind =]
theorem trivialWSCAction_actF (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) (g : G) (x : Ω.FacetCopy) :
    (trivialWSCAction G Ω).actF g x = x := by rfl

/-- The trivial action on any weighted simplicial complex is external. -/
theorem isExternal_trivialWSCAction (G : Type*) [Group G] {V : Type*} [Fintype V]
    [DecidableEq V] (Ω : WeightedSimplicialComplex V) :
    (trivialWSCAction G Ω).IsExternal := by simp

/-! ### 3. Canonical Examples: Full Simplex, Cycle, and Path Complexes -/

section Examples

private lemma unitWeight_div_of_subset {V : Type*} (P : Finset V → Prop) [DecidablePred P]
    (hdown : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ S₂ → P S₂ → P S₁) {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    (if P S₁ then 1 else 0) ∣ (if P S₂ then 1 else 0) := by
  by_cases h₂ : P S₂
  · simp [h₂, hdown hsub h₂]
  · simp [h₂]

/-- The full simplex weighted simplicial complex on `V`, assigning weight `1` to every subset. -/
def fullSimplexWSC (V : Type*) [Fintype V] [DecidableEq V] :
    WeightedSimplicialComplex V where
  weight _ := 1
  div_of_subset _ := one_dvd 1
  singleton_pos _ := Nat.one_ne_zero

/-- Definitional weight function of `fullSimplexWSC`. -/
theorem fullSimplexWSC_def (V : Type*) [Fintype V] [DecidableEq V] :
    (fullSimplexWSC V).weight = fun _ ↦ 1 := by rfl

/-- Every vertex subset has weight `1` in `fullSimplexWSC V`. -/
@[simp, grind =]
theorem fullSimplexWSC_weight (V : Type*) [Fintype V] [DecidableEq V] (S : Finset V) :
    (fullSimplexWSC V).weight S = 1 := by rfl

/-- The unique facet of `fullSimplexWSC V` is `Finset.univ`. -/
@[simp]
theorem fullSimplexWSC_facets (V : Type*) [Fintype V] [DecidableEq V] :
    (fullSimplexWSC V).facets = {Finset.univ} := by
  ext F
  simp only [WeightedSimplicialComplex.mem_facets_iff, WeightedSimplicialComplex.isFacet_iff,
    WeightedSimplicialComplex.isSimplex_iff, fullSimplexWSC_weight, ne_eq, one_ne_zero,
    not_false_eq_true, forall_true_left, true_and, Finset.mem_singleton]
  exact ⟨fun hmax ↦ (hmax Finset.univ (Finset.subset_univ F)).symm,
    fun h S hsub ↦ by subst h; exact Finset.Subset.antisymm (Finset.subset_univ S) hsub⟩

/-- `fullSimplexWSC V` has a unique facet copy. -/
instance instUniqueFacetCopyFullSimplexWSC (V : Type*) [Fintype V] [DecidableEq V] :
    Unique (fullSimplexWSC V).FacetCopy where
  default := ⟨⟨Finset.univ, by simp⟩, ⟨0, by simp⟩⟩
  uniq x := by
    rcases x with ⟨⟨F, hF⟩, ⟨k, hk⟩⟩
    have hFuniv : F = Finset.univ := by simpa using hF
    subst hFuniv
    have hk0 : k = 0 := by
      have hk1 : k < 1 := Nat.lt_of_lt_of_eq hk (fullSimplexWSC_weight V Finset.univ)
      omega
    subst hk0
    rfl

/-- Every vertex in `fullSimplexWSC V` has a unique incident facet copy. -/
instance instUniqueIncidentCopyFullSimplexWSC (V : Type*) [Fintype V] [DecidableEq V]
    (i : V) : Unique ((fullSimplexWSC V).IncidentCopy i) where
  default := ⟨⟨⟨Finset.univ, by simp⟩, ⟨0, by simp⟩⟩, Finset.mem_univ i⟩
  uniq x := by
    rcases x with ⟨⟨⟨F, hF⟩, ⟨k, hk⟩⟩, _⟩
    have hFuniv : F = Finset.univ := by simpa using hF
    subst hFuniv
    have hk0 : k = 0 := by
      have hk1 : k < 1 := Nat.lt_of_lt_of_eq hk (fullSimplexWSC_weight V Finset.univ)
      omega
    subst hk0
    rfl

/-- Action of the symmetric group `Equiv.Perm V` on `fullSimplexWSC V`. -/
def permWSCAction (V : Type*) [Fintype V] [DecidableEq V] :
    WSCAction (Equiv.Perm V) (fullSimplexWSC V) where
  actV g i := g i
  actV_one _ := rfl
  actV_mul _ _ _ := rfl
  actF _ x := x
  actF_one _ := rfl
  actF_mul _ _ _ := rfl
  weight_actV _ _ := by simp
  collapse_actF g x := by
    have hFuniv : x.1.1 = Finset.univ := by simpa using x.1.2
    rw [hFuniv]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ ⟨g⁻¹ v, by simp⟩, fun _ ↦ trivial⟩

/-- Definitional action components of `permWSCAction`. -/
theorem permWSCAction_def (V : Type*) [Fintype V] [DecidableEq V] :
    (permWSCAction V).actV = (fun g i ↦ g i) ∧
      (permWSCAction V).actF = (fun _ x ↦ x) := by exact ⟨rfl, rfl⟩

/-- Vertex action of `permWSCAction V` applies `g`. -/
@[simp, grind =]
theorem permWSCAction_actV (V : Type*) [Fintype V] [DecidableEq V]
    (g : Equiv.Perm V) (i : V) : (permWSCAction V).actV g i = g i := by rfl

/-- Facet-copy action of `permWSCAction V` is the identity. -/
@[simp, grind =]
theorem permWSCAction_actF (V : Type*) [Fintype V] [DecidableEq V]
    (g : Equiv.Perm V) (x : (fullSimplexWSC V).FacetCopy) :
    (permWSCAction V).actF g x = x := by rfl

/-- The permutation action on `fullSimplexWSC V` is external. -/
theorem isExternal_permWSCAction (V : Type*) [Fintype V] [DecidableEq V] :
    (permWSCAction V).IsExternal := by simp

private lemma pairWeight_div_of_subset {V ι : Type*} (e : ι → Finset V)
    [∀ S : Finset V, Decidable (S.card ≤ 1 ∨ ∃ i, S = e i)]
    (hcard : ∀ i, (e i).card ≤ 2) {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    (if S₁.card ≤ 1 ∨ ∃ i, S₁ = e i then 1 else 0) ∣
      (if S₂.card ≤ 1 ∨ ∃ i, S₂ = e i then 1 else 0) :=
  unitWeight_div_of_subset (fun S ↦ S.card ≤ 1 ∨ ∃ i, S = e i) (fun {A B} hAB hB ↦ by
    rcases hB with hc | ⟨i, rfl⟩
    · exact Or.inl ((Finset.card_le_card hAB).trans hc)
    · rcases Nat.lt_or_eq_of_le ((Finset.card_le_card hAB).trans (hcard i)) with hl | he
      · exact Or.inl (Nat.lt_succ_iff.mp hl)
      · exact Or.inr ⟨i, Finset.eq_of_subset_of_card_le hAB ((hcard i).trans he.symm.le)⟩) hsub

private lemma pairEdge_mem_facets {V ι : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) (e : ι → Finset V)
    [∀ S : Finset V, Decidable (S.card ≤ 1 ∨ ∃ j, S = e j)]
    (hspec : ∀ S, Ω.weight S = if S.card ≤ 1 ∨ ∃ j, S = e j then 1 else 0)
    (hcard : ∀ j, (e j).card ≤ 2) (i : ι) (hi : (e i).card = 2) : e i ∈ Ω.facets := by
  refine (WeightedSimplicialComplex.mem_facets_iff _).mpr ⟨?_, fun S hS hsub ↦ ?_⟩
  · rw [WeightedSimplicialComplex.isSimplex_iff, hspec]
    split_ifs with h
    · exact Nat.one_ne_zero
    · exact absurd (Or.inr ⟨i, rfl⟩) h
  · rw [WeightedSimplicialComplex.isSimplex_iff, hspec] at hS
    split_ifs at hS with hcond
    · rcases hcond with h1 | ⟨j, rfl⟩
      · have : 2 ≤ S.card := hi ▸ Finset.card_le_card hsub; omega
      · exact (Finset.eq_of_subset_of_card_le hsub ((hcard j).trans hi.symm.le)).symm
    · exact absurd rfl hS

private lemma pair_weight_of_mem_facets {V ι : Type*} [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) (e : ι → Finset V)
    [∀ S : Finset V, Decidable (S.card ≤ 1 ∨ ∃ j, S = e j)]
    (hspec : ∀ S, Ω.weight S = if S.card ≤ 1 ∨ ∃ j, S = e j then 1 else 0)
    {F : Finset V} (hF : F ∈ Ω.facets) : Ω.weight F = 1 := by
  have hne : Ω.weight F ≠ 0 := (WeightedSimplicialComplex.mem_facets_iff _).mp hF |>.1
  rw [hspec] at hne ⊢
  split_ifs at hne ⊢ <;> simp_all

private def cycleNext {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

private lemma cycleNext_val {n : ℕ} (i : Fin n) :
    (cycleNext i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  dsimp [cycleNext]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.1 + 1 = n := by have := i.isLt; omega
    rw [this, Nat.mod_self]

private lemma cycleNext_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycleNext i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cycleNext_val] at hv; split_ifs at hv <;> omega

private lemma cycleNext_inj {n : ℕ} {i j : Fin n} (h : cycleNext i = cycleNext j) : i = j := by
  have hv := congrArg Fin.val h; rw [cycleNext_val, cycleNext_val] at hv
  ext; have := i.isLt; have := j.isLt; split_ifs at hv <;> omega

private def cyclePrev {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ i.pos⟩

private lemma cycleNext_cyclePrev {n : ℕ} (i : Fin n) : cycleNext (cyclePrev i) = i := by
  ext; dsimp [cycleNext, cyclePrev]
  have hi := i.isLt; have h0n : 0 < n := i.pos
  by_cases hi0 : i.1 = 0
  · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · have hm : (i.1 + n - 1) % n = i.1 - 1 := by
      rw [show i.1 + n - 1 = i.1 - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

private lemma cyclePrev_cycleNext {n : ℕ} (i : Fin n) : cyclePrev (cycleNext i) = i :=
  cycleNext_inj (cycleNext_cyclePrev (cycleNext i))

private lemma cycle_edge_inj {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (h : ({i, cycleNext i} : Finset (Fin n)) = {j, cycleNext j}) : i = j := by
  by_contra hne
  have hi : i ∈ ({j, cycleNext j} : Finset (Fin n)) := h ▸ Finset.mem_insert_self i _
  have hj : j ∈ ({i, cycleNext i} : Finset (Fin n)) := h.symm ▸ Finset.mem_insert_self j _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hcc : cycleNext (cycleNext i) = i := by
    rw [← hj.resolve_left (Ne.symm hne)]; exact (hi.resolve_left hne).symm
  have hv := congrArg Fin.val hcc; rw [cycleNext_val, cycleNext_val] at hv
  have := i.isLt; split_ifs at hv <;> omega

/-- The `n`-cycle weighted simplicial complex on `Fin n`, assigning weight `1` to subsets of
cardinality `≤ 1` and cyclic adjacent pairs `{i, i + 1 mod n}`, and `0` elsewhere. -/
def cycleWSC (n : ℕ) : WeightedSimplicialComplex (Fin n) where
  weight S :=
    if S.card ≤ 1 ∨ ∃ i : Fin n, S = {i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩} then 1 else 0
  div_of_subset hsub :=
    pairWeight_div_of_subset (fun i : Fin n ↦ {i, cycleNext i}) (fun _ ↦ Finset.card_le_two) hsub
  singleton_pos i := by simp

/-- Definitional weight formula for `cycleWSC n`. -/
theorem cycleWSC_def (n : ℕ) :
    (cycleWSC n).weight = fun S ↦
      if S.card ≤ 1 ∨ ∃ i : Fin n, S = {i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩}
      then 1 else 0 := by rfl

/-- Evaluation of `(cycleWSC n).weight`. -/
@[simp, grind =]
theorem cycleWSC_weight (n : ℕ) (S : Finset (Fin n)) :
    (cycleWSC n).weight S =
      if S.card ≤ 1 ∨ ∃ i : Fin n, S = {i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩}
      then 1 else 0 := by rfl

/-- Every facet of `cycleWSC n` has weight `1`. -/
theorem cycleWSC_weight_of_mem_facets (n : ℕ) {F : Finset (Fin n)}
    (hF : F ∈ (cycleWSC n).facets) : (cycleWSC n).weight F = 1 :=
  pair_weight_of_mem_facets (cycleWSC n) (fun i ↦ {i, cycleNext i}) (cycleWSC_weight n) hF

private lemma cycle_edge_mem_facets {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ({i, cycleNext i} : Finset (Fin n)) ∈ (cycleWSC n).facets :=
  pairEdge_mem_facets (cycleWSC n) (fun j ↦ {j, cycleNext j}) (cycleWSC_weight n)
    (fun _ ↦ Finset.card_le_two) i (Finset.card_pair (cycleNext_ne hn i).symm)

private lemma mem_facets_cycleWSC_iff {n : ℕ} (hn : 2 ≤ n) {F : Finset (Fin n)} :
    F ∈ (cycleWSC n).facets ↔ ∃ i : Fin n, F = {i, cycleNext i} := by
  refine ⟨fun hF ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ cycle_edge_mem_facets hn i⟩
  obtain ⟨hsimp, hmax⟩ := (WeightedSimplicialComplex.mem_facets_iff _).mp hF
  rw [WeightedSimplicialComplex.isSimplex_iff, cycleWSC_weight] at hsimp
  split_ifs at hsimp with hcond
  · rcases hcond with hcard | ⟨i, rfl⟩
    · exfalso; rcases Nat.lt_or_eq_of_le hcard with h0 | h1
      · have hFe : F = ∅ := Finset.card_eq_zero.mp (by omega); subst hFe
        exact Finset.insert_ne_empty _ _ (hmax _ ((WeightedSimplicialComplex.mem_facets_iff _).mp
          (cycle_edge_mem_facets hn ⟨0, by omega⟩)).1 (Finset.empty_subset _))
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        have heq := hmax _ ((WeightedSimplicialComplex.mem_facets_iff _).mp
          (cycle_edge_mem_facets hn i)).1 (by simp)
        exact cycleNext_ne hn i (Finset.mem_singleton.mp (heq ▸ by simp))
    · exact ⟨i, rfl⟩
  · exact absurd rfl hsimp

/-- For `n ≥ 3`, the facets of `cycleWSC n` are in canonical bijection with `Fin n`. -/
noncomputable def cycleWSCFacetsEquivFin {n : ℕ} (hn : 3 ≤ n) :
    Fin n ≃ (cycleWSC n).facets :=
  Equiv.ofBijective
    (fun i ↦ ⟨{i, cycleNext i}, cycle_edge_mem_facets (by omega) i⟩)
    ⟨fun _ _ h ↦ cycle_edge_inj hn (congrArg Subtype.val h),
     fun F ↦ by obtain ⟨i, hi⟩ := (mem_facets_cycleWSC_iff (by omega)).mp F.2
                exact ⟨i, Subtype.ext hi.symm⟩⟩

/-- Definitional underlying facet map for `cycleWSCFacetsEquivFin`. -/
theorem cycleWSCFacetsEquivFin_def {n : ℕ} (hn : 3 ≤ n) :
    (fun i : Fin n ↦ (cycleWSCFacetsEquivFin hn i).1) = fun i ↦
      ({i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩} : Finset (Fin n)) := by rfl

/-- Underlying facet of `cycleWSCFacetsEquivFin hn i`. -/
@[simp, grind =]
theorem cycleWSCFacetsEquivFin_apply {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleWSCFacetsEquivFin hn i).1 =
      ({i, ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩} : Finset (Fin n)) := by rfl

/-- For `n ≥ 3`, every vertex of `cycleWSC n` has exactly `2` incident facet copies. -/
theorem card_incidentCopy_cycleWSC {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Fintype.card ((cycleWSC n).IncidentCopy i) = 2 := by
  rw [WeightedSimplicialComplex.card_incidentCopy]
  let F₁ : Finset (Fin n) := {i, cycleNext i}
  let F₂ : Finset (Fin n) := {cyclePrev i, i}
  have hinc : (cycleWSC n).incidentFacets i = {F₁, F₂} := by
    ext F
    rw [WeightedSimplicialComplex.mem_incidentFacets_iff_mem_facets,
      mem_facets_cycleWSC_iff (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hij⟩
      rcases Finset.mem_insert.mp hij with rfl | hnxt
      · exact Or.inl rfl
      · have hj : j = cyclePrev i :=
          ((congrArg cyclePrev (Finset.mem_singleton.mp hnxt)).trans
            (cyclePrev_cycleNext j)).symm
        subst hj; exact Or.inr (by simp [F₂, cycleNext_cyclePrev])
    · rintro (rfl | rfl)
      · exact ⟨⟨i, rfl⟩, Finset.mem_insert_self i _⟩
      · exact ⟨⟨cyclePrev i, by simp [F₂, cycleNext_cyclePrev]⟩, by simp [F₂]⟩
  have hne : F₁ ≠ F₂ := fun heq ↦ by
    have heq' : ({i, cycleNext i} : Finset (Fin n)) = {cyclePrev i, cycleNext (cyclePrev i)} := by
      simpa [F₁, F₂, cycleNext_cyclePrev, Finset.pair_comm] using heq
    have hip := cycle_edge_inj hn heq'
    have hnxt := congrArg cycleNext hip
    rw [cycleNext_cyclePrev] at hnxt; exact cycleNext_ne (by omega) i hnxt
  rw [hinc, Finset.sum_pair hne]
  have h1 := cycleWSC_weight_of_mem_facets n (cycle_edge_mem_facets (by omega) i)
  have h2 : (cycleWSC n).weight F₂ = 1 := cycleWSC_weight_of_mem_facets n
    (by simpa [F₂, cycleNext_cyclePrev] using cycle_edge_mem_facets (by omega) (cyclePrev i))
  change (cycleWSC n).weight F₁ + (cycleWSC n).weight F₂ = 2
  rw [h1, h2]

private def mkWSCActionFromActV {G V : Type*} [Group G] [Fintype V] [DecidableEq V]
    (Ω : WeightedSimplicialComplex V) (actV : G → V → V)
    (hone : ∀ i, actV 1 i = i) (hmul : ∀ g h i, actV (g * h) i = actV g (actV h i))
    (hwt : ∀ g S, Ω.weight (S.image (actV g)) = Ω.weight S) : WSCAction G Ω where
  actV := actV
  actV_one := hone
  actV_mul := hmul
  actF g x :=
    ⟨⟨x.1.1.image (actV g),
      mem_facets_image_of_inv Ω (actV g) (actV g⁻¹)
        (fun i ↦ by rw [← hmul, mul_inv_cancel, hone])
        (fun i ↦ by rw [← hmul, inv_mul_cancel, hone]) (hwt g) (hwt g⁻¹) x.1.2⟩,
      ⟨x.2.1, by rw [hwt]; exact x.2.2⟩⟩
  actF_one x := by
    have himg : x.1.1.image (actV 1) = x.1.1 :=
      (Finset.image_congr fun i _ ↦ hone i).trans Finset.image_id
    exact Sigma.ext (Subtype.ext himg) ((Fin.heq_ext_iff (hwt 1 x.1.1)).mpr rfl)
  actF_mul g h x := by
    have himg : x.1.1.image (actV (g * h)) = (x.1.1.image (actV h)).image (actV g) := by
      rw [Finset.image_image]; exact Finset.image_congr fun i _ ↦ hmul g h i
    exact Sigma.ext (Subtype.ext himg)
      ((Fin.heq_ext_iff (by rw [hwt, hwt, hwt])).mpr rfl)
  weight_actV := hwt
  collapse_actF _ _ := rfl

private def cyclicActV {n : ℕ} (g : Multiplicative (ZMod n)) (i : Fin n) : Fin n :=
  ⟨(i.1 + g.toAdd.val) % n, Nat.mod_lt _ i.pos⟩

private lemma cyclicActV_one {n : ℕ} (i : Fin n) :
    cyclicActV (1 : Multiplicative (ZMod n)) i = i := by
  ext; dsimp [cyclicActV]; have : NeZero n := ⟨i.pos.ne'⟩; simp [Nat.mod_eq_of_lt i.isLt]

private lemma cyclicActV_mul {n : ℕ} (g h : Multiplicative (ZMod n)) (i : Fin n) :
    cyclicActV (g * h) i = cyclicActV g (cyclicActV h i) := by
  ext; dsimp [cyclicActV]; have : NeZero n := ⟨i.pos.ne'⟩
  rw [ZMod.val_add, Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega

private lemma cyclicActV_weight {n : ℕ} (g : Multiplicative (ZMod n)) (S : Finset (Fin n)) :
    (cycleWSC n).weight (S.image (cyclicActV g)) = (cycleWSC n).weight S := by
  have hsim : ∀ (h : Multiplicative (ZMod n)) (T : Finset (Fin n)),
      (cycleWSC n).IsSimplex T → (cycleWSC n).IsSimplex (T.image (cyclicActV h)) := by
    intro h T hT
    rw [WeightedSimplicialComplex.isSimplex_iff, cycleWSC_weight] at hT ⊢
    split_ifs at hT with hcond
    · split_ifs with hc
      · exact Nat.one_ne_zero
      · exfalso; apply hc
        rcases hcond with hcard | ⟨i, rfl⟩
        · exact Or.inl (Finset.card_image_le.trans hcard)
        · refine Or.inr ⟨cyclicActV h i, ?_⟩
          have hnxt : cyclicActV h ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ =
              ⟨((cyclicActV h i).1 + 1) % n, Nat.mod_lt _ (cyclicActV h i).pos⟩ := by
            ext; dsimp [cyclicActV]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
          rw [Finset.image_insert, Finset.image_singleton, hnxt]
    · exact absurd rfl hT
  have himg_inv : (S.image (cyclicActV g)).image (cyclicActV g⁻¹) = S := by
    have hcomp : cyclicActV g⁻¹ ∘ cyclicActV g = id := funext fun i ↦ by
      rw [Function.comp_apply, ← cyclicActV_mul, inv_mul_cancel, cyclicActV_one]; rfl
    rw [Finset.image_image, hcomp, Finset.image_id]
  by_cases hS : (cycleWSC n).weight S = 0
  · have hS' : (cycleWSC n).weight (S.image (cyclicActV g)) = 0 := by
      by_contra hne
      have hs := hsim g⁻¹ (S.image (cyclicActV g)) hne
      rw [himg_inv, WeightedSimplicialComplex.isSimplex_iff] at hs; exact hs hS
    rw [hS, hS']
  · have hs := hsim g S hS
    rw [WeightedSimplicialComplex.isSimplex_iff] at hs
    rw [cycleWSC_weight] at hS hs ⊢; split_ifs at hS hs ⊢ <;> simp_all

/-- Cyclic rotation action of `Multiplicative (ZMod n)` on `cycleWSC n`. -/
def cyclicWSCAction (n : ℕ) : WSCAction (Multiplicative (ZMod n)) (cycleWSC n) :=
  mkWSCActionFromActV (cycleWSC n) cyclicActV cyclicActV_one cyclicActV_mul cyclicActV_weight

/-- Definitional vertex action of `cyclicWSCAction`. -/
theorem cyclicWSCAction_def (n : ℕ) :
    (cyclicWSCAction n).actV = fun g i ↦
      ⟨(i.1 + g.toAdd.val) % n, Nat.mod_lt _ i.pos⟩ := by rfl

/-- Vertex action of `cyclicWSCAction n`. -/
@[simp, grind =]
theorem cyclicWSCAction_actV (n : ℕ) (g : Multiplicative (ZMod n)) (i : Fin n) :
    (cyclicWSCAction n).actV g i = ⟨(i.1 + g.toAdd.val) % n, Nat.mod_lt _ i.pos⟩ := by rfl

/-- Underlying facet of `(cyclicWSCAction n).actF g x`. -/
@[simp, grind =]
theorem cyclicWSCAction_actF_fst (n : ℕ) (g : Multiplicative (ZMod n))
    (x : (cycleWSC n).FacetCopy) :
    ((cyclicWSCAction n).actF g x).1.1 = x.1.1.image ((cyclicWSCAction n).actV g) := by rfl

/-- The cyclic rotation action on `cycleWSC n` is external (and free on vertices). -/
theorem isExternal_cyclicWSCAction (n : ℕ) : (cyclicWSCAction n).IsExternal := by
  intro g i hgi x
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [cyclicWSCAction_actV] at hgi
  have hval : (i.1 + g.toAdd.val) % n = i.1 := congrArg Fin.val hgi
  have hlt_i : i.1 < n := i.isLt; have hlt_g : g.toAdd.val < n := ZMod.val_lt g.toAdd
  have hg0 : g.toAdd.val = 0 := by
    by_cases hsum : i.1 + g.toAdd.val < n
    · rw [Nat.mod_eq_of_lt hsum] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hg0' : g.toAdd = 0 :=
    @ZMod.val_injective n _ g.toAdd 0 (by simpa [ZMod.val_zero] using hg0)
  have hg1 : g = 1 := Multiplicative.toAdd.injective (by simpa using hg0')
  subst hg1; simp

private def pathEdge (n : ℕ) (i : Fin (n - 1)) : Finset (Fin n) :=
  {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}

private lemma pathEdge_card {n : ℕ} (i : Fin (n - 1)) : (pathEdge n i).card = 2 :=
  Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; simp only at this; omega)

private lemma pathEdge_inj {n : ℕ} {i j : Fin (n - 1)} (h : pathEdge n i = pathEdge n j) :
    i = j := by
  have hi : (⟨i.1, by omega⟩ : Fin n) ∈ pathEdge n j := h ▸ Finset.mem_insert_self _ _
  have hj : (⟨j.1, by omega⟩ : Fin n) ∈ pathEdge n i := h.symm ▸ Finset.mem_insert_self _ _
  simp only [pathEdge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi hj; ext; omega

/-- The `n`-vertex path weighted simplicial complex on `Fin n`, assigning weight `1` to subsets
of cardinality `≤ 1` and adjacent pairs `{i, i + 1}` (`i + 1 < n`), and `0` elsewhere. -/
def pathWSC (n : ℕ) : WeightedSimplicialComplex (Fin n) where
  weight S := if S.card ≤ 1 ∨ ∃ i : Fin (n - 1), S = pathEdge n i then 1 else 0
  div_of_subset hsub := pairWeight_div_of_subset (pathEdge n) (fun _ ↦ Finset.card_le_two) hsub
  singleton_pos i := by simp

/-- Definitional weight formula for `pathWSC n`. -/
theorem pathWSC_def (n : ℕ) :
    (pathWSC n).weight = fun S ↦
      if S.card ≤ 1 ∨ ∃ i : Fin (n - 1), S = {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}
      then 1 else 0 := by rfl

/-- Evaluation of `(pathWSC n).weight`. -/
@[simp, grind =]
theorem pathWSC_weight (n : ℕ) (S : Finset (Fin n)) :
    (pathWSC n).weight S =
      if S.card ≤ 1 ∨ ∃ i : Fin (n - 1), S = {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}
      then 1 else 0 := by rfl

/-- Characterization of weight-`1` sets in `pathWSC n` using natural-number bounds. -/
theorem pathWSC_weight_eq_one_iff (n : ℕ) (S : Finset (Fin n)) :
    (pathWSC n).weight S = 1 ↔
      S.card ≤ 1 ∨ ∃ (i : ℕ) (hi : i + 1 < n), S = {⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩} := by
  rw [pathWSC_weight]; split_ifs with h
  · simp only [true_iff]; rcases h with hc | ⟨i, rfl⟩
    · exact Or.inl hc
    · exact Or.inr ⟨i.1, by omega, rfl⟩
  · simp only [false_iff]; rintro (hc | ⟨i, hi, hS⟩)
    · exact h (Or.inl hc)
    · exact h (Or.inr ⟨⟨i, by omega⟩, hS⟩)

/-- Every facet of `pathWSC n` has weight `1`. -/
theorem pathWSC_weight_of_mem_facets (n : ℕ) {F : Finset (Fin n)}
    (hF : F ∈ (pathWSC n).facets) : (pathWSC n).weight F = 1 :=
  pair_weight_of_mem_facets (pathWSC n) (pathEdge n) (pathWSC_weight n) hF

private lemma pathEdge_mem_facets {n : ℕ} (i : Fin (n - 1)) :
    pathEdge n i ∈ (pathWSC n).facets :=
  pairEdge_mem_facets (pathWSC n) (pathEdge n) (pathWSC_weight n)
    (fun _ ↦ Finset.card_le_two) i (pathEdge_card i)

private lemma mem_facets_pathWSC_iff {n : ℕ} (hn : 2 ≤ n) {F : Finset (Fin n)} :
    F ∈ (pathWSC n).facets ↔ ∃ i : Fin (n - 1), F = pathEdge n i := by
  refine ⟨fun hF ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ pathEdge_mem_facets i⟩
  obtain ⟨hsimp, hmax⟩ := (WeightedSimplicialComplex.mem_facets_iff _).mp hF
  rw [WeightedSimplicialComplex.isSimplex_iff, pathWSC_weight] at hsimp
  split_ifs at hsimp with hcond
  · rcases hcond with hcard | ⟨i, rfl⟩
    · exfalso; rcases Nat.lt_or_eq_of_le hcard with h0 | h1
      · have hFe : F = ∅ := Finset.card_eq_zero.mp (by omega); subst hFe
        exact Finset.insert_ne_empty _ _ (hmax _ ((WeightedSimplicialComplex.mem_facets_iff _).mp
          (pathEdge_mem_facets (n := n) ⟨0, by omega⟩)).1 (Finset.empty_subset _))
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1; have hklt := k.isLt
        by_cases hk : k.1 + 1 < n
        · let j : Fin (n - 1) := ⟨k.1, by omega⟩
          have heq := hmax _ ((WeightedSimplicialComplex.mem_facets_iff _).mp
            (pathEdge_mem_facets j)).1 (by simp [pathEdge, j])
          have hmem : (⟨k.1 + 1, hk⟩ : Fin n) ∈ ({k} : Finset (Fin n)) :=
            heq ▸ by simp [pathEdge, j]
          have := congrArg Fin.val (Finset.mem_singleton.mp hmem); simp only at this; omega
        · let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
          have hsub : ({k} : Finset (Fin n)) ⊆ pathEdge n j := fun x hx ↦ by
            rw [Finset.mem_singleton.mp hx]
            simp only [pathEdge, j, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            right; omega
          have heq := hmax _ ((WeightedSimplicialComplex.mem_facets_iff _).mp
            (pathEdge_mem_facets j)).1 hsub
          have hmem : (⟨k.1 - 1, by omega⟩ : Fin n) ∈ ({k} : Finset (Fin n)) :=
            heq ▸ by simp [pathEdge, j]
          have := congrArg Fin.val (Finset.mem_singleton.mp hmem); simp only at this; omega
    · exact ⟨i, rfl⟩
  · exact absurd rfl hsimp

/-- For `n ≥ 2`, the facets of `pathWSC n` are in canonical bijection with `Fin (n - 1)`. -/
noncomputable def pathWSCFacetsEquivFin {n : ℕ} (hn : 2 ≤ n) :
    Fin (n - 1) ≃ (pathWSC n).facets :=
  Equiv.ofBijective
    (fun i ↦ ⟨pathEdge n i, pathEdge_mem_facets i⟩)
    ⟨fun _ _ h ↦ pathEdge_inj (congrArg Subtype.val h),
     fun F ↦ by obtain ⟨i, hi⟩ := (mem_facets_pathWSC_iff hn).mp F.2
                exact ⟨i, Subtype.ext hi.symm⟩⟩

/-- Definitional underlying facet map for `pathWSCFacetsEquivFin`. -/
theorem pathWSCFacetsEquivFin_def {n : ℕ} (hn : 2 ≤ n) :
    (fun i : Fin (n - 1) ↦ (pathWSCFacetsEquivFin hn i).1) = fun i ↦
      ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Finset (Fin n)) := by rfl

/-- Underlying facet of `pathWSCFacetsEquivFin hn i`. -/
@[simp, grind =]
theorem pathWSCFacetsEquivFin_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (pathWSCFacetsEquivFin hn i).1 =
      ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Finset (Fin n)) := by rfl

end Examples

/-! ### 4. Tree Weighted Simplicial Complexes -/

namespace WeightedSimplicialComplex

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The primal `1`-skeleton graph of `Ω`: distinct vertices `i ≠ j` are adjacent iff they belong
to a common facet of `Ω`. -/
def primalGraph (Ω : WeightedSimplicialComplex V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ F ∈ Ω.facets, i ∈ F ∧ j ∈ F
  symm := ⟨fun _ _ ⟨hne, F, hF, hi, hj⟩ ↦ ⟨hne.symm, F, hF, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional adjacency relation for `WeightedSimplicialComplex.primalGraph`. -/
theorem primalGraph_def (Ω : WeightedSimplicialComplex V) :
    Ω.primalGraph.Adj = fun i j ↦ i ≠ j ∧ ∃ F ∈ Ω.facets, i ∈ F ∧ j ∈ F := by rfl

/-- Adjacency characterization for `Ω.primalGraph`. -/
@[simp, grind =]
theorem primalGraph_adj (Ω : WeightedSimplicialComplex V) (i j : V) :
    Ω.primalGraph.Adj i j ↔ i ≠ j ∧ ∃ F, Ω.IsFacet F ∧ i ∈ F ∧ j ∈ F := by simp [primalGraph]

/-- `Ω.primalGraph` relates distinct vertices iff they are adjacent in `Ω`. -/
theorem primalGraph_adj_iff_adjacent (Ω : WeightedSimplicialComplex V) (i j : V) :
    Ω.primalGraph.Adj i j ↔ i ≠ j ∧ Ω.Adjacent i j := by
  rw [primalGraph_adj, adjacent_iff_exists]; simp

/-- The primal graph of `pathWSC n` equals `SimpleGraph.pathGraph n`. -/
theorem primalGraph_pathWSC (n : ℕ) : (pathWSC n).primalGraph = SimpleGraph.pathGraph n := by
  ext u v
  rw [primalGraph_adj, SimpleGraph.pathGraph_adj]
  by_cases hn2 : n < 2
  · have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
    subst huv; simp
  · have hn : 2 ≤ n := by omega
    simp_rw [← mem_facets_iff, mem_facets_pathWSC_iff hn]
    constructor
    · rintro ⟨hne, F, ⟨i, rfl⟩, hu, hv⟩
      simp only [pathEdge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu hv
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;> omega
    · rintro (huv | hvu)
      · have hv := v.isLt
        refine ⟨fun h ↦ by subst h; omega, pathEdge n ⟨u.1, by omega⟩,
          ⟨⟨u.1, by omega⟩, rfl⟩, by simp [pathEdge], ?_⟩
        simp only [pathEdge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        right; exact huv.symm
      · have hu := u.isLt
        refine ⟨fun h ↦ by subst h; omega, pathEdge n ⟨v.1, by omega⟩,
          ⟨⟨v.1, by omega⟩, rfl⟩, ?_, by simp [pathEdge]⟩
        simp only [pathEdge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        right; exact hvu.symm

/-- A weighted simplicial complex is a *tree complex* if every facet has weight `1` and cardinality
at most `2`, and its primal graph is a graph-theoretic tree. -/
def IsTree (Ω : WeightedSimplicialComplex V) : Prop :=
  (∀ F ∈ Ω.facets, Ω.weight F = 1) ∧ (∀ F ∈ Ω.facets, F.card ≤ 2) ∧ Ω.primalGraph.IsTree

/-- Definitional equation for `WeightedSimplicialComplex.IsTree`. -/
theorem isTree_def (Ω : WeightedSimplicialComplex V) :
    Ω.IsTree ↔
      (∀ F ∈ Ω.facets, Ω.weight F = 1) ∧ (∀ F ∈ Ω.facets, F.card ≤ 2) ∧
        Ω.primalGraph.IsTree := by rfl

/-- Characterization of tree weighted simplicial complexes. -/
theorem isTree_iff (Ω : WeightedSimplicialComplex V) :
    Ω.IsTree ↔
      (∀ F ∈ Ω.facets, Ω.weight F = 1) ∧ (∀ F ∈ Ω.facets, F.card ≤ 2) ∧
        Ω.primalGraph.IsTree := by rfl

/-- Any tree weighted simplicial complex has a nonempty vertex set. -/
theorem IsTree.nonempty {Ω : WeightedSimplicialComplex V} (hΩ : Ω.IsTree) : Nonempty V :=
  hΩ.2.2.connected.nonempty

/-- Every vertex subset in a tree weighted simplicial complex has weight at most `1`. -/
theorem IsTree.weight_le_one {Ω : WeightedSimplicialComplex V} (hΩ : Ω.IsTree)
    (S : Finset V) : Ω.weight S ≤ 1 := by
  by_cases h0 : Ω.weight S = 0
  · omega
  · obtain ⟨F, hF, hSF⟩ := Ω.exists_facet_superset ((Ω.isSimplex_iff S).mpr h0)
    have hdvd := Ω.div_of_subset hSF; rw [hΩ.1 F hF, Nat.dvd_one] at hdvd; omega

/-- For `1 ≤ n`, the path complex `pathWSC n` is a tree weighted simplicial complex. -/
theorem IsTree.pathWSC {n : ℕ} (hn : 1 ≤ n) : (_root_.AlgebraicTopology.pathWSC n).IsTree := by
  refine ⟨fun F hF ↦ pathWSC_weight_of_mem_facets n hF, fun F hF ↦ ?_, ?_⟩
  · have h1 := pathWSC_weight_of_mem_facets n hF; rw [pathWSC_weight] at h1
    split_ifs at h1 with hcond
    rcases hcond with hc | ⟨_, rfl⟩
    · omega
    · exact Finset.card_le_two
  · rw [primalGraph_pathWSC]; exact SimpleGraph.isTree_pathGraph.mpr (by omega)

end Tree

end WeightedSimplicialComplex

private def fin3Reflect (i : Fin 3) : Fin 3 := ⟨2 - i.1, by omega⟩

private lemma fin3Reflect_invol (i : Fin 3) : fin3Reflect (fin3Reflect i) = i := by
  ext; dsimp [fin3Reflect]; have := i.isLt; omega

private def reflectionActV (g : Multiplicative (ZMod 2)) (i : Fin 3) : Fin 3 :=
  if g.toAdd = 0 then i else fin3Reflect i

private lemma reflectionActV_one (i : Fin 3) :
    reflectionActV (1 : Multiplicative (ZMod 2)) i = i := by simp [reflectionActV]

private lemma reflectionActV_mul (g h : Multiplicative (ZMod 2)) (i : Fin 3) :
    reflectionActV (g * h) i = reflectionActV g (reflectionActV h i) := by
  change reflectionActV (Multiplicative.ofAdd (g.toAdd + h.toAdd)) i =
    reflectionActV g (reflectionActV h i)
  dsimp [reflectionActV]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) g.toAdd with hg | hg <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) h.toAdd with hh | hh <;>
    simp [hg, hh, (by decide : (1 : ZMod 2) + 1 = 0), fin3Reflect_invol]

private lemma reflectionActV_weight (g : Multiplicative (ZMod 2)) (S : Finset (Fin 3)) :
    (pathWSC 3).weight (S.image (reflectionActV g)) = (pathWSC 3).weight S := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) g.toAdd with ha | ha
  · have hid : reflectionActV g = id := by ext i; simp [reflectionActV, ha]
    rw [hid, Finset.image_id]
  · have hfun : reflectionActV g = fin3Reflect := by ext i; simp [reflectionActV, ha]
    rw [hfun]
    have himg : ∀ T : Finset (Fin 3),
        (pathWSC 3).IsSimplex T → (pathWSC 3).IsSimplex (T.image fin3Reflect) := by
      intro T hT; rw [WeightedSimplicialComplex.isSimplex_iff, pathWSC_weight] at hT ⊢
      split_ifs at hT with hcond
      · split_ifs with hc
        · exact Nat.one_ne_zero
        · exfalso; apply hc; rcases hcond with h1 | ⟨i, rfl⟩
          · exact Or.inl (Finset.card_image_le.trans h1)
          · fin_cases i
            · refine Or.inr ⟨⟨1, by omega⟩, ?_⟩; ext x; fin_cases x <;> simp [fin3Reflect]
            · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩; ext x; fin_cases x <;> simp [fin3Reflect]
      · exact absurd rfl hT
    have hinvol : (S.image fin3Reflect).image fin3Reflect = S := by
      rw [Finset.image_image, (funext fin3Reflect_invol : fin3Reflect ∘ fin3Reflect = id),
        Finset.image_id]
    by_cases hS : (pathWSC 3).weight S = 0
    · have hS' : (pathWSC 3).weight (S.image fin3Reflect) = 0 := by
        by_contra hne; have hb := himg _ hne
        rw [hinvol, WeightedSimplicialComplex.isSimplex_iff] at hb; exact hb hS
      rw [hS, hS']
    · have ht := WeightedSimplicialComplex.IsTree.pathWSC (n := 3) (by omega)
      have h1 : (pathWSC 3).weight S = 1 := by have := ht.weight_le_one S; omega
      have hne : (pathWSC 3).weight (S.image fin3Reflect) ≠ 0 := himg S hS
      have h1' : (pathWSC 3).weight (S.image fin3Reflect) = 1 := by
        have := ht.weight_le_one (S.image fin3Reflect); omega
      rw [h1, h1']

/-- Reflection action of `Multiplicative (ZMod 2)` on `pathWSC 3`, fixing `1` and swapping
`0 ↔ 2`. -/
def reflectionActionPathWSCThree : WSCAction (Multiplicative (ZMod 2)) (pathWSC 3) :=
  mkWSCActionFromActV (pathWSC 3) reflectionActV reflectionActV_one reflectionActV_mul
    reflectionActV_weight

/-- Definitional vertex action of `reflectionActionPathWSCThree`. -/
theorem reflectionActionPathWSCThree_def :
    reflectionActionPathWSCThree.actV = fun g i ↦
      if g.toAdd = 0 then i else ⟨2 - i.1, by omega⟩ := by rfl

/-- Vertex action of `reflectionActionPathWSCThree`. -/
@[simp, grind =]
theorem reflectionActionPathWSCThree_actV (g : Multiplicative (ZMod 2)) (i : Fin 3) :
    reflectionActionPathWSCThree.actV g i =
      if g.toAdd = 0 then i else ⟨2 - i.1, by omega⟩ := by rfl

/-- Underlying facet of `reflectionActionPathWSCThree.actF g x`. -/
@[simp, grind =]
theorem reflectionActionPathWSCThree_actF_fst (g : Multiplicative (ZMod 2))
    (x : (pathWSC 3).FacetCopy) :
    (reflectionActionPathWSCThree.actF g x).1.1 =
      x.1.1.image (reflectionActionPathWSCThree.actV g) := by rfl

/-- Concrete witness of a non-external action on a tree complex: the reflection of `pathWSC 3`
fixes vertex `1` while swapping its two incident facets `{0, 1}` and `{1, 2}`. -/
theorem nonExternal_reflection_pathWSC_three : ¬reflectionActionPathWSCThree.IsExternal := by
  intro hext
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hfix : reflectionActionPathWSCThree.actV g 1 = 1 := by simp [g]
  let F01 : Finset (Fin 3) := {0, 1}
  have hF01 : F01 ∈ (pathWSC 3).facets := by
    simpa [F01, pathEdge] using pathEdge_mem_facets (n := 3) ⟨0, by omega⟩
  have hw1 : 0 < (pathWSC 3).weight F01 := by
    have := pathWSC_weight_of_mem_facets 3 hF01; omega
  let x : (pathWSC 3).IncidentCopy 1 := ⟨⟨⟨F01, hF01⟩, ⟨0, hw1⟩⟩, by simp [F01]⟩
  have hfst := congrArg (fun z : (pathWSC 3).FacetCopy ↦ z.1.1) (hext g 1 hfix x)
  rw [reflectionActionPathWSCThree_actF_fst] at hfst
  have h0_in : (0 : Fin 3) ∈ x.1.1.1 := by simp [x, F01]
  have h0_notin : (0 : Fin 3) ∉ x.1.1.1.image (reflectionActionPathWSCThree.actV g) := by
    simp [x, F01, g]
  exact h0_notin (hfst ▸ h0_in)

end AlgebraicTopology
