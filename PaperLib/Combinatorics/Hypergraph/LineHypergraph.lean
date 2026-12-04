module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Line Hypergraphs of Simple Graphs, Matching-Independence Duality, and Cubic Coloring

This module develops the line hypergraph `SimpleGraph.lineHypergraph` of a simple graph `G` (whose
vertices are the edges `G.edgeSet` and whose hyperedges are the incident-edge stars
`G.incEdgeHyperedge v` for `v : V`), establishes uniformity and `r`-partiteness bridges from
regularity and proper edge colorings, proves the vertex-deletion matching-independence identity
`ν(H(G) - S) = α(G - V(S))` for graphs without isolated vertices, proves that every finite cubic
Hamiltonian graph is `3`-edge-colorable (and hence has a `3`-partite `3`-uniform line hypergraph),
and provides `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

- `SimpleGraph.incEdgeHyperedge`, `SimpleGraph.lineHypergraph`,
  `SimpleGraph.Iso.lineHypergraphIso`: incident-edge stars, line hypergraph construction on
  `G.edgeSet`, and graph-isomorphism covariance.
- `SimpleGraph.incEdgeHyperedge_nonempty_iff`, `SimpleGraph.inter_incEdgeHyperedge_nonempty_iff`,
  `SimpleGraph.disjoint_incEdgeHyperedge_iff`, `SimpleGraph.ncard_incEdgeHyperedge_eq_degree`:
  nonemptiness, intersection, disjointness, and degree-cardinality identities for incident-edge
  hyperedges.
- `SimpleGraph.IsRegularOfDegree.isUniform_lineHypergraph`,
  `SimpleGraph.IsProperEdgeColoring.isPartite_lineHypergraph`: `r`-regularity gives `r`-uniformity,
  and a proper `r`-edge-coloring of an `r`-regular graph makes `G.lineHypergraph` `r`-partite.
- `SimpleGraph.deleteVertices_lineHypergraph_matchingNum_eq_indepNum`,
  `SimpleGraph.lineHypergraph_matchingNum_eq_indepNum`,
  `SimpleGraph.deleteVertices_pair_lineHypergraph_matchingNum_eq`: matching number of
  `lineHypergraph` under arbitrary and pair vertex deletions equals the independence number of the
  residual graph when `G` has no isolated vertices.
- `SimpleGraph.exists_isProperEdgeColoring_fin_three_of_isRegularOfDegree_three_of_isHamiltonian`,
  `SimpleGraph.isPartite_lineHypergraph_of_isRegularOfDegree_three_of_isHamiltonian`: every finite
  cubic Hamiltonian graph admits a proper `3`-edge-coloring and has a `3`-partite line hypergraph.
- `SimpleGraph.isPartite_lineHypergraph_cycleGraph_four`,
  `SimpleGraph.lineHypergraph_matchingNum_cycleGraph_four_eq_indepNum`,
  `SimpleGraph.lineHypergraph_matchingNum_ne_indepNum_singleEdgeFinFour`,
  `SimpleGraph.not_exists_isProperEdgeColoring_top_fin_three_two`: non-vacuity witness on
  `cycleGraph 4` and sharpness witnesses for isolated vertices and `2`-regularity/oddness on `K_3`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section LineHypergraph

variable {V W : Type*}

/-- The hyperedge of `G.lineHypergraph` corresponding to a vertex `v : V`, consisting of all edges
of `G` incident to `v`. -/
def incEdgeHyperedge (G : SimpleGraph V) (v : V) : Set G.edgeSet :=
  {e : G.edgeSet | v ∈ (e : Sym2 V)}

/-- Definitional unfolding of `SimpleGraph.incEdgeHyperedge`. -/
lemma incEdgeHyperedge_def (G : SimpleGraph V) (v : V) :
    G.incEdgeHyperedge v = {e : G.edgeSet | v ∈ (e : Sym2 V)} := rfl

/-- Membership characterization for `SimpleGraph.incEdgeHyperedge`. -/
@[simp, grind =]
theorem mem_incEdgeHyperedge_iff {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    e ∈ G.incEdgeHyperedge v ↔ v ∈ (e : Sym2 V) := Iff.rfl

/-- An incident-edge hyperedge `G.incEdgeHyperedge v` is nonempty if and only if `v` has at least
one neighbor in `G`. -/
theorem incEdgeHyperedge_nonempty_iff {G : SimpleGraph V} {v : V} :
    (G.incEdgeHyperedge v).Nonempty ↔ (G.neighborSet v).Nonempty := by
  constructor
  · rintro ⟨⟨e, he⟩, hv⟩
    refine ⟨Sym2.Mem.other hv, ?_⟩
    change s(v, Sym2.Mem.other hv) ∈ G.edgeSet
    rwa [Sym2.other_spec hv]
  · rintro ⟨w, hvw⟩
    exact ⟨⟨s(v, w), hvw⟩, Sym2.mem_mk_left v w⟩

/-- Two incident-edge hyperedges `G.incEdgeHyperedge u` and `G.incEdgeHyperedge v` intersect if
and only if `u = v` with `u` non-isolated, or `u` and `v` are adjacent in `G`. -/
theorem inter_incEdgeHyperedge_nonempty_iff {G : SimpleGraph V} {u v : V} :
    (G.incEdgeHyperedge u ∩ G.incEdgeHyperedge v).Nonempty ↔
      (u = v ∧ (G.neighborSet u).Nonempty) ∨ G.Adj u v := by
  constructor
  · rintro ⟨⟨e, he⟩, hu, hv⟩
    by_cases huv : u = v
    · exact Or.inl ⟨huv, incEdgeHyperedge_nonempty_iff.mp ⟨⟨e, he⟩, hu⟩⟩
    · exact Or.inr (G.adj_iff_exists_edge.mpr ⟨huv, e, he, hu, hv⟩)
  · rintro (⟨rfl, ⟨w, h⟩⟩ | huv)
    · exact ⟨⟨s(u, w), h⟩, Sym2.mem_mk_left u w, Sym2.mem_mk_left u w⟩
    · exact ⟨⟨s(u, v), huv⟩, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩

/-- Characterization of disjointness for two incident-edge hyperedges `G.incEdgeHyperedge u` and
`G.incEdgeHyperedge v`. -/
theorem disjoint_incEdgeHyperedge_iff {G : SimpleGraph V} {u v : V} :
    Disjoint (G.incEdgeHyperedge u) (G.incEdgeHyperedge v) ↔
      ¬ ((u = v ∧ (G.neighborSet u).Nonempty) ∨ G.Adj u v) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    inter_incEdgeHyperedge_nonempty_iff]

/-- For distinct vertices `u ≠ v`, `G.incEdgeHyperedge u` and `G.incEdgeHyperedge v` are disjoint
if and only if `u` and `v` are not adjacent in `G`. -/
theorem disjoint_incEdgeHyperedge_iff_not_adj {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    Disjoint (G.incEdgeHyperedge u) (G.incEdgeHyperedge v) ↔ ¬ G.Adj u v := by
  rw [disjoint_incEdgeHyperedge_iff]
  simp [huv]

private noncomputable def incEdgeHyperedgeEquivNeighborSet (G : SimpleGraph V) (v : V) :
    G.incEdgeHyperedge v ≃ G.neighborSet v where
  toFun e := ⟨Sym2.Mem.other e.2, by
    change s(v, Sym2.Mem.other e.2) ∈ G.edgeSet
    rw [Sym2.other_spec e.2]
    exact e.1.2⟩
  invFun w := ⟨⟨s(v, w.1), w.2⟩, Sym2.mem_mk_left v w.1⟩
  left_inv e := Subtype.ext <| Subtype.ext <| Sym2.other_spec e.2
  right_inv w := Subtype.ext <| by
    have hspec : s(v, Sym2.Mem.other (Sym2.mem_mk_left v w.1)) = s(v, w.1) :=
      Sym2.other_spec (Sym2.mem_mk_left v w.1)
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, hw⟩ | ⟨hvw, _⟩
    · exact hw
    · exact False.elim (w.2.ne hvw)

/-- Every vertex with finitely many neighbors has finite incident-edge hyperedge
`G.incEdgeHyperedge v`. -/
theorem finite_incEdgeHyperedge (G : SimpleGraph V) (v : V) [Finite (G.neighborSet v)] :
    (G.incEdgeHyperedge v).Finite :=
  have _ : Finite (G.incEdgeHyperedge v) :=
    Finite.of_equiv (G.neighborSet v) (incEdgeHyperedgeEquivNeighborSet G v).symm
  Set.toFinite _

/-- The cardinality of `G.incEdgeHyperedge v` equals `G.degree v`. -/
theorem ncard_incEdgeHyperedge_eq_degree (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.incEdgeHyperedge v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (incEdgeHyperedgeEquivNeighborSet G v),
    Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree v]

/-- The *line hypergraph* `G.lineHypergraph` of a simple graph `G`: its vertices are the edges
`G.edgeSet` of `G`, and its hyperedges are the incident-edge stars `G.incEdgeHyperedge v` for
`v : V`. -/
def lineHypergraph (G : SimpleGraph V) : Hypergraph G.edgeSet where
  vertexSet := Set.univ
  edgeSet := {f : Set G.edgeSet | ∃ v : V, f = G.incEdgeHyperedge v}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `SimpleGraph.lineHypergraph`. -/
lemma lineHypergraph_def (G : SimpleGraph V) :
    G.lineHypergraph =
      { vertexSet := Set.univ
        edgeSet := {f : Set G.edgeSet | ∃ v : V, f = G.incEdgeHyperedge v}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `G.lineHypergraph` is `Set.univ : Set G.edgeSet`. -/
@[simp]
theorem lineHypergraph_vertexSet (G : SimpleGraph V) :
    G.lineHypergraph.vertexSet = Set.univ := rfl

/-- The hyperedge set of `G.lineHypergraph` consists of the incident-edge stars
`G.incEdgeHyperedge v`. -/
theorem lineHypergraph_edgeSet (G : SimpleGraph V) :
    G.lineHypergraph.edgeSet = {f : Set G.edgeSet | ∃ v : V, f = G.incEdgeHyperedge v} := rfl

/-- Membership characterization for the hyperedges of `G.lineHypergraph`. -/
@[simp, grind =]
theorem mem_lineHypergraph_edgeSet_iff {G : SimpleGraph V} {f : Set G.edgeSet} :
    f ∈ G.lineHypergraph.edgeSet ↔ ∃ v : V, f = G.incEdgeHyperedge v := Iff.rfl

/-- Every vertex star `G.incEdgeHyperedge v` is a hyperedge of `G.lineHypergraph`. -/
theorem incEdgeHyperedge_mem_lineHypergraph (G : SimpleGraph V) (v : V) :
    G.incEdgeHyperedge v ∈ G.lineHypergraph.edgeSet := ⟨v, rfl⟩

/-- Any graph isomorphism `φ : G ≃g H` induces an isomorphism of line hypergraphs
`G.lineHypergraph.Iso H.lineHypergraph`. -/
def Iso.lineHypergraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.lineHypergraph.Iso H.lineHypergraph :=
  let toEq : G.lineHypergraph.vertexSet ≃ H.lineHypergraph.vertexSet :=
    { toFun := fun e ↦ ⟨⟨e.1.1.map φ, by
        rcases e.1 with ⟨⟨a, b⟩, hab⟩; exact φ.map_adj_iff.mpr hab⟩, Set.mem_univ _⟩
      invFun := fun e ↦ ⟨⟨e.1.1.map φ.symm, by
        rcases e.1 with ⟨⟨a, b⟩, hab⟩; exact φ.symm.map_adj_iff.mpr hab⟩, Set.mem_univ _⟩
      left_inv := fun e ↦ Subtype.ext <| Subtype.ext <| by simp [Sym2.map_map]
      right_inv := fun e ↦ Subtype.ext <| Subtype.ext <| by simp [Sym2.map_map] }
  have hmap : ∀ (v : V),
      Hypergraph.mapSet toEq (G.incEdgeHyperedge v) = H.incEdgeHyperedge (φ v) := fun v ↦ by
    ext ⟨e', he'⟩
    rw [Hypergraph.mem_mapSet_iff]
    simp only [mem_incEdgeHyperedge_iff]
    constructor
    · rintro ⟨x, hv, hx⟩
      have h' : e' = x.1.1.map φ := (congrArg Subtype.val hx).symm
      rw [h', Sym2.mem_map]
      exact ⟨v, hv, rfl⟩
    · intro hv
      have he_mem : e'.map φ.symm ∈ G.edgeSet := by
        induction e' using Sym2.ind with | _ a b => exact φ.symm.map_adj_iff.mpr he'
      refine ⟨⟨⟨e'.map φ.symm, he_mem⟩, Set.mem_univ _⟩, ?_, Subtype.ext ?_⟩
      · rw [Sym2.mem_map]
        exact ⟨φ v, hv, φ.symm_apply_apply v⟩
      · change (e'.map φ.symm).map φ = e'
        simp [Sym2.map_map]
  have hmap_symm : ∀ (w : W),
      Hypergraph.mapSet toEq.symm (H.incEdgeHyperedge w) = G.incEdgeHyperedge (φ.symm w) :=
    fun w ↦ by
      ext ⟨e, he⟩
      rw [Hypergraph.mem_mapSet_iff]
      simp only [mem_incEdgeHyperedge_iff]
      constructor
      · rintro ⟨x, hw, hx⟩
        have h' : e = x.1.1.map φ.symm := (congrArg Subtype.val hx).symm
        rw [h', Sym2.mem_map]
        exact ⟨w, hw, rfl⟩
      · intro hw
        have he'_mem : e.map φ ∈ H.edgeSet := by
          induction e using Sym2.ind with | _ a b => exact φ.map_adj_iff.mpr he
        refine ⟨⟨⟨e.map φ, he'_mem⟩, Set.mem_univ _⟩, ?_, Subtype.ext ?_⟩
        · rw [Sym2.mem_map]
          exact ⟨φ.symm w, hw, φ.apply_symm_apply w⟩
        · change (e.map φ).map φ.symm = e
          simp [Sym2.map_map]
  Hypergraph.Iso.ofBijectiveEdges toEq
    (fun _ ⟨v, hv⟩ ↦ hv ▸ (hmap v).symm ▸ H.incEdgeHyperedge_mem_lineHypergraph (φ v))
    (fun _ ⟨w, hw⟩ ↦ hw ▸ (hmap_symm w).symm ▸ G.incEdgeHyperedge_mem_lineHypergraph (φ.symm w))

/-- The underlying vertex bijection of `φ.lineHypergraphIso` acts on edges by `Sym2.map φ`. -/
theorem Iso.lineHypergraphIso_toEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : G.lineHypergraph.vertexSet) :
    (φ.lineHypergraphIso.toEquiv e : H.edgeSet).1 = e.1.1.map φ := rfl

/-- The line hypergraph of an `r`-regular locally finite simple graph is `r`-uniform. -/
theorem IsRegularOfDegree.isUniform_lineHypergraph {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) : G.lineHypergraph.IsUniform r := by
  rintro _ ⟨v, rfl⟩
  exact ⟨G.finite_incEdgeHyperedge v, (G.ncard_incEdgeHyperedge_eq_degree v).trans (hreg v)⟩

/-- If `G` is `r`-regular and admits a proper `r`-edge-coloring, then its line hypergraph
`G.lineHypergraph` is `r`-partite. -/
theorem IsProperEdgeColoring.isPartite_lineHypergraph {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {c : G.EdgeLabeling (Fin r)} (hc : G.IsProperEdgeColoring c) :
    G.lineHypergraph.IsPartite r := by
  classical
  rw [Hypergraph.isPartite_iff_exists_coloring]
  refine ⟨fun e ↦ c e.1, ?_⟩
  rintro _ ⟨v, rfl⟩ i
  have huniq : ∀ e₁ e₂ : G.edgeSet, e₁ ∈ G.incEdgeHyperedge v → e₂ ∈ G.incEdgeHyperedge v →
      c e₁ = c e₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ hcol
    by_contra hne
    exact hc (lineGraph_adj_iff_exists.mpr ⟨hne, v, he₁, he₂⟩) hcol
  let S : Finset G.edgeSet := (G.finite_incEdgeHyperedge v).toFinset
  have hScard : S.card = r := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, G.ncard_incEdgeHyperedge_eq_degree v,
      hreg v]
  have hinj : Set.InjOn c (S : Set G.edgeSet) := fun e₁ he₁ e₂ he₂ hcol ↦
    huniq e₁ e₂ (by simpa [S] using he₁) (by simpa [S] using he₂) hcol
  have himg : S.image c = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Finset.card_image_of_injOn hinj, hScard])
  obtain ⟨e, heS, hce⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
  have he : e ∈ G.incEdgeHyperedge v := by simpa [S] using heS
  exact ⟨⟨e, Set.mem_univ e⟩, ⟨he, hce⟩, fun ⟨e', _⟩ ⟨he', hce'⟩ ↦
    Subtype.ext (huniq e' e he' he (hce'.trans hce.symm))⟩

end LineHypergraph

section MatchingIndependence

variable {V : Type*}

private lemma indepNum_induce_univ [Finite V] {G : SimpleGraph V} :
    (G.induce (Set.univ : Set V)).indepNum = G.indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (G.induce (Set.univ : Set V)).exists_isNIndepSet_indepNum
    have hind : G.IsIndepSet ((s.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
        at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hs.isIndepSet hu' hv' (fun h ↦ huv (congrArg Subtype.val h)) hadj
    simpa [hs.card_eq] using hind.card_le_indepNum
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    let emb : V ↪ (Set.univ : Set V) :=
      ⟨fun v ↦ ⟨v, Set.mem_univ v⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
    let s' : Finset (Set.univ : Set V) := s.map emb
    have hind : (G.induce (Set.univ : Set V)).IsIndepSet (s' : Set (Set.univ : Set V)) := by
      intro u hu v hv huv hadj
      simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hs.isIndepSet hu' hv' (fun h ↦ huv (congrArg emb h)) hadj
    simpa [s', hs.card_eq] using hind.card_le_indepNum

/-- **Vertex-deletion matching-independence duality.** For any finite simple graph `G` without
isolated vertices and any edge subset `S : Set G.edgeSet`, deleting `S` from `G.lineHypergraph`
yields extended matching number equal to the independence number of the subgraph induced on the
vertices untouched by `S`. -/
theorem deleteVertices_lineHypergraph_matchingNum_eq_indepNum [Finite V] {G : SimpleGraph V}
    (hne : ∀ v : V, (G.neighborSet v).Nonempty) (S : Set G.edgeSet) :
    (G.lineHypergraph.deleteVertices S).matchingNum =
      ((G.induce {v : V | ∀ e ∈ S, v ∉ (e : Sym2 V)}).indepNum : ℕ∞) := by
  classical
  let U : Set V := {v : V | ∀ e ∈ S, v ∉ (e : Sym2 V)}
  have hdisj_iff : ∀ v : V, Disjoint (G.incEdgeHyperedge v) S ↔ v ∈ U := fun v ↦ by
    simp only [U, Set.mem_ofPred_eq, Set.disjoint_left, mem_incEdgeHyperedge_iff]
    exact ⟨fun h e heS hv ↦ h hv heS, fun h e hve heS ↦ h e heS hve⟩
  have hmem_del : ∀ f : Set G.edgeSet,
      f ∈ (G.lineHypergraph.deleteVertices S).edgeSet ↔ ∃ v : U, f = G.incEdgeHyperedge v.1 :=
    fun f ↦ by
      rw [Hypergraph.mem_deleteVertices_edgeSet_iff, mem_lineHypergraph_edgeSet_iff]
      constructor
      · rintro ⟨⟨v, rfl⟩, hdisj⟩
        exact ⟨⟨v, (hdisj_iff v).mp hdisj⟩, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨⟨v.1, rfl⟩, (hdisj_iff v.1).mpr v.2⟩
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨M, hM, rfl⟩
    have hex : ∀ f : M, ∃ v : U, f.1 = G.incEdgeHyperedge v.1 :=
      fun f ↦ (hmem_del f.1).mp (hM.1 f.2)
    let φ : M → U := fun f ↦ (hex f).choose
    have hφ_spec : ∀ f : M, f.1 = G.incEdgeHyperedge (φ f).1 := fun f ↦ (hex f).choose_spec
    have hφ_inj : Function.Injective φ := fun f₁ f₂ heq ↦ by
      apply Subtype.ext
      rw [hφ_spec f₁, hφ_spec f₂, heq]
    have _ : Finite M := Finite.of_injective φ hφ_inj
    have _ : Fintype M := Fintype.ofFinite M
    let I : Finset U := Finset.univ.image φ
    have hI_ind : (G.induce U).IsIndepSet (I : Set U) := by
      intro u₁ hu₁ u₂ hu₂ hne_u hadj
      simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu₁ hu₂
      obtain ⟨f₁, rfl⟩ := hu₁
      obtain ⟨f₂, rfl⟩ := hu₂
      have hf_ne : f₁.1 ≠ f₂.1 := fun heq ↦ hne_u (congrArg φ (Subtype.ext heq))
      have hdisj := hM.2 f₁.2 f₂.2 hf_ne
      rw [hφ_spec f₁, hφ_spec f₂] at hdisj
      exact Set.disjoint_left.mp hdisj
        (mem_incEdgeHyperedge_iff.mpr (Sym2.mem_mk_left (φ f₁).1 (φ f₂).1) :
          (⟨s((φ f₁).1, (φ f₂).1), hadj⟩ : G.edgeSet) ∈ G.incEdgeHyperedge (φ f₁).1)
        (mem_incEdgeHyperedge_iff.mpr (Sym2.mem_mk_right (φ f₁).1 (φ f₂).1))
    have hcard : M.encard = (I.card : ℕ∞) := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ← Set.coe_fintypeCard]
    rw [hcard]
    exact Nat.cast_le.mpr hI_ind.card_le_indepNum
  · obtain ⟨I, hI⟩ := (G.induce U).exists_isNIndepSet_indepNum
    let M : Set (Set G.edgeSet) := (fun u : U ↦ G.incEdgeHyperedge u.1) '' (I : Set U)
    have hM_inj : Set.InjOn (fun u : U ↦ G.incEdgeHyperedge u.1) (I : Set U) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      by_contra hne_u
      have hne_val : u₁.1 ≠ u₂.1 := fun h ↦ hne_u (Subtype.ext h)
      obtain ⟨e, he⟩ := incEdgeHyperedge_nonempty_iff.mpr (hne u₁.1)
      have hinter : (G.incEdgeHyperedge u₁.1 ∩ G.incEdgeHyperedge u₂.1).Nonempty :=
        ⟨e, he, heq ▸ he⟩
      rcases inter_incEdgeHyperedge_nonempty_iff.mp hinter with ⟨hval, -⟩ | hadj
      · exact hne_val hval
      · exact hI.isIndepSet hu₁ hu₂ hne_u hadj
    have hM : (G.lineHypergraph.deleteVertices S).IsMatching M := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, -, rfl⟩
        exact (hmem_del _).mpr ⟨u, rfl⟩
      · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne_f
        have hne_u : u₁ ≠ u₂ := fun h ↦ hne_f (congrArg (fun u : U ↦ G.incEdgeHyperedge u.1) h)
        have hne_val : u₁.1 ≠ u₂.1 := fun h ↦ hne_u (Subtype.ext h)
        exact (disjoint_incEdgeHyperedge_iff_not_adj hne_val).mpr
          (hI.isIndepSet hu₁ hu₂ hne_u)
    calc ((G.induce U).indepNum : ℕ∞) = (I.card : ℕ∞) := by rw [hI.card_eq]
      _ = (I : Set U).encard := (Set.encard_coe_eq_coe_finsetCard I).symm
      _ = M.encard := (hM_inj.encard_image).symm
      _ ≤ (G.lineHypergraph.deleteVertices S).matchingNum := hM.encard_le_matchingNum

/-- For a finite simple graph `G` without isolated vertices, `G.lineHypergraph.matchingNum`
equals `G.indepNum`. -/
theorem lineHypergraph_matchingNum_eq_indepNum [Finite V] {G : SimpleGraph V}
    (hne : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.lineHypergraph.matchingNum = (G.indepNum : ℕ∞) := by
  have h := deleteVertices_lineHypergraph_matchingNum_eq_indepNum hne (∅ : Set G.edgeSet)
  have hU : {v : V | ∀ e ∈ (∅ : Set G.edgeSet), v ∉ (e : Sym2 V)} = Set.univ := by
    ext v; simp
  rw [Hypergraph.deleteVertices_empty, hU, indepNum_induce_univ] at h
  exact h

/-- Deleting two edges `s(u, v)` and `s(x, y)` from `G.lineHypergraph` yields extended matching
number equal to the independence number of `G.induce ({u, v, x, y} : Set V)ᶜ` when `G` has no
isolated vertices. -/
theorem deleteVertices_pair_lineHypergraph_matchingNum_eq [Finite V] {G : SimpleGraph V}
    (hne : ∀ v : V, (G.neighborSet v).Nonempty) {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) :
    (G.lineHypergraph.deleteVertices
        ({⟨s(u, v), huv⟩, ⟨s(x, y), hxy⟩} : Set G.edgeSet)).matchingNum =
      ((G.induce ({u, v, x, y} : Set V)ᶜ).indepNum : ℕ∞) := by
  have hset : {w : V | ∀ e ∈ ({⟨s(u, v), huv⟩, ⟨s(x, y), hxy⟩} : Set G.edgeSet),
      w ∉ (e : Sym2 V)} = ({u, v, x, y} : Set V)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Sym2.mem_iff, not_or, Set.mem_compl_iff]
    tauto
  rw [← hset]
  exact deleteVertices_lineHypergraph_matchingNum_eq_indepNum hne
    ({⟨s(u, v), huv⟩, ⟨s(x, y), hxy⟩} : Set G.edgeSet)

end MatchingIndependence

section CubicHamiltonianColoring

variable {V : Type*}

private lemma degree_eq_three {G : SimpleGraph V} [instLF : G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (v : V) (inst : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst = 3 := by
  rw [← @card_neighborSet_eq_degree V G v inst, Subsingleton.elim inst (instLF v),
    @card_neighborSet_eq_degree V G v (instLF v)]
  exact hreg v

private lemma even_card_of_isRegularOfDegree_three [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree_eq_three hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact ⟨#G.edgeFinset - Fintype.card V, by omega⟩

/-- Every finite cubic Hamiltonian graph admits a proper `3`-edge-coloring: alternate colors `0`
and `1` along an even-length Hamiltonian cycle, and assign color `2` to all remaining edges. -/
theorem exists_isProperEdgeColoring_fin_three_of_isRegularOfDegree_three_of_isHamiltonian
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hham : G.IsHamiltonian) :
    ∃ c : G.EdgeLabeling (Fin 3), G.IsProperEdgeColoring c := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨v₀⟩ := hham.nonempty
  have heven : Even (Fintype.card V) := even_card_of_isRegularOfDegree_three hreg
  have hfour : 4 ≤ Fintype.card V := by
    have hlt := G.degree_lt_card_verts v₀
    rw [degree_eq_three hreg v₀] at hlt
    exact hlt
  obtain ⟨a₀, w, hw⟩ := hham (by omega)
  let n : ℕ := Fintype.card V
  have hwlen : w.length = n := hw.length_eq
  have hwelen : w.edges.length = n := (Walk.length_edges w).trans hwlen
  have hwnodup : w.edges.Nodup := hw.isCycle.isTrail.edges_nodup
  let c : G.EdgeLabeling (Fin 3) := fun e ↦
    if (e : Sym2 V) ∈ w.edges then
      if (w.edges.idxOf (e : Sym2 V)) % 2 = 0 then 0 else 1
    else 2
  refine ⟨c, ?_⟩
  intro e₁ e₂ hadj hcol
  obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
  obtain ⟨k₀, hvk₀, hk₀⟩ := Walk.mem_support_iff_exists_getVert.mp (hw.mem_support v)
  let k : ℕ := if k₀ = n then 0 else k₀
  have hkn : k < n := by dsimp [k]; split_ifs <;> omega
  have hvk : w.getVert k = v := by
    dsimp [k]
    split_ifs with h
    · rw [Walk.getVert_zero, ← Walk.getVert_length w, hwlen, ← h]
      exact hvk₀
    · exact hvk₀
  let j : ℕ := if k = 0 then n - 1 else k - 1
  have hjn : j < n := by dsimp [j]; split_ifs <;> omega
  have hjk_ne : j ≠ k := by dsimp [j]; split_ifs <;> omega
  have hjk_par : j % 2 ≠ k % 2 := by
    obtain ⟨m, hm⟩ := heven
    dsimp [j]
    split_ifs <;> omega
  have hvj : v ∈ w.edges[j]'(by omega) := by
    rw [Walk.getElem_edges]
    dsimp [j]
    split_ifs with hk0
    · have hnp : w.getVert (n - 1 + 1) = v := by
        rw [show n - 1 + 1 = w.length by omega, Walk.getVert_length, ← Walk.getVert_zero w, ← hk0,
          hvk]
      rw [hnp]
      exact Sym2.mem_mk_right _ _
    · have hkp : k - 1 + 1 = k := by omega
      rw [hkp, hvk]
      exact Sym2.mem_mk_right _ _
  have hvk_edge : v ∈ w.edges[k]'(by omega) := by
    rw [Walk.getElem_edges, hvk]
    exact Sym2.mem_mk_left _ _
  have hedge_eq : ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → (e : Sym2 V) ∈ w.edges →
      w.edges.idxOf (e : Sym2 V) = j ∨ w.edges.idxOf (e : Sym2 V) = k := by
    intro e hve hew
    let i := w.edges.idxOf (e : Sym2 V)
    have hil : i < w.edges.length := List.idxOf_lt_length_of_mem hew
    have hei : (e : Sym2 V) = w.edges[i]'hil := (List.getElem_idxOf hil).symm
    rw [hei, Walk.getElem_edges, Sym2.mem_iff] at hve
    rcases hve with hv_i | hv_ip1
    · right
      exact hw.isCycle.getVert_injOn' (by rw [Set.mem_ofPred_eq, hwlen]; omega)
        (by rw [Set.mem_ofPred_eq, hwlen]; omega) (hv_i.symm.trans hvk.symm)
    · left
      by_cases hip1 : i + 1 < n
      · have heq : i + 1 = k := hw.isCycle.getVert_injOn'
          (by rw [Set.mem_ofPred_eq, hwlen]; omega) (by rw [Set.mem_ofPred_eq, hwlen]; omega)
          (hv_ip1.symm.trans hvk.symm)
        have hk0 : k ≠ 0 := by omega
        dsimp [j]; simp only [hk0, ↓reduceIte]; omega
      · have hip1_eq : i + 1 = w.length := by omega
        rw [hip1_eq, Walk.getVert_length, ← Walk.getVert_zero w] at hv_ip1
        have hk0 : k = 0 := hw.isCycle.getVert_injOn'
          (by rw [Set.mem_ofPred_eq, hwlen]; omega) (by rw [Set.mem_ofPred_eq, hwlen]; omega)
          (hvk.trans hv_ip1)
        dsimp [j]; simp only [hk0, ↓reduceIte]; omega
  by_cases h1 : (e₁ : Sym2 V) ∈ w.edges <;> by_cases h2 : (e₂ : Sym2 V) ∈ w.edges
  · have hval_ne : (e₁ : Sym2 V) ≠ (e₂ : Sym2 V) := fun h ↦ hne (Subtype.ext h)
    have hidx_ne : w.edges.idxOf (e₁ : Sym2 V) ≠ w.edges.idxOf (e₂ : Sym2 V) := fun h ↦ by
      have hi1 := List.idxOf_lt_length_of_mem h1
      have hi2 := List.idxOf_lt_length_of_mem h2
      have he1 : w.edges[w.edges.idxOf (e₁ : Sym2 V)] = (e₁ : Sym2 V) := List.getElem_idxOf hi1
      have he2 : w.edges[w.edges.idxOf (e₂ : Sym2 V)] = (e₂ : Sym2 V) := List.getElem_idxOf hi2
      apply hval_ne
      rw [← he1, ← he2]
      congr 1
    have hpar_ne : w.edges.idxOf (e₁ : Sym2 V) % 2 ≠ w.edges.idxOf (e₂ : Sym2 V) % 2 := by
      rcases hedge_eq e₁ hv₁ h1 with h1j | h1k <;> rcases hedge_eq e₂ hv₂ h2 with h2j | h2k
      · exact absurd (h1j.trans h2j.symm) hidx_ne
      · rwa [h1j, h2k]
      · rw [h1k, h2j]; exact hjk_par.symm
      · exact absurd (h1k.trans h2k.symm) hidx_ne
    simp only [c, h1, h2, ↓reduceIte] at hcol
    split_ifs at hcol with hp1 hp2
    · exact hpar_ne (by omega)
    · exact absurd hcol (by decide)
    · exact absurd hcol (by decide)
    · exact hpar_ne (by omega)
  · simp only [c, h1, h2, ↓reduceIte] at hcol
    split_ifs at hcol <;> exact absurd hcol (by decide)
  · simp only [c, h1, h2, ↓reduceIte] at hcol
    split_ifs at hcol <;> exact absurd hcol (by decide)
  · let ej : Sym2 V := w.edges[j]'(by omega)
    let ek : Sym2 V := w.edges[k]'(by omega)
    have hej_mem : ej ∈ G.incidenceFinset v :=
      mem_incidenceFinset.mpr ⟨w.edges_subset_edgeSet (List.getElem_mem _), hvj⟩
    have hek_mem : ek ∈ G.incidenceFinset v :=
      mem_incidenceFinset.mpr ⟨w.edges_subset_edgeSet (List.getElem_mem _), hvk_edge⟩
    have he1_mem : (e₁ : Sym2 V) ∈ G.incidenceFinset v :=
      mem_incidenceFinset.mpr ⟨e₁.2, hv₁⟩
    have he2_mem : (e₂ : Sym2 V) ∈ G.incidenceFinset v :=
      mem_incidenceFinset.mpr ⟨e₂.2, hv₂⟩
    have hejk : ej ≠ ek := fun h ↦ hjk_ne ((hwnodup.getElem_inj_iff).mp h)
    have hej_not1 : ej ≠ (e₁ : Sym2 V) := fun h ↦ h1 (h ▸ List.getElem_mem _)
    have hej_not2 : ej ≠ (e₂ : Sym2 V) := fun h ↦ h2 (h ▸ List.getElem_mem _)
    have hek_not1 : ek ≠ (e₁ : Sym2 V) := fun h ↦ h1 (h ▸ List.getElem_mem _)
    have hek_not2 : ek ≠ (e₂ : Sym2 V) := fun h ↦ h2 (h ▸ List.getElem_mem _)
    have h4 : ({ej, ek, (e₁ : Sym2 V), (e₂ : Sym2 V)} : Finset (Sym2 V)) ⊆
        G.incidenceFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hne_12 : (e₁ : Sym2 V) ≠ (e₂ : Sym2 V) := fun h ↦ hne (Subtype.ext h)
    have hcard4 : ({ej, ek, (e₁ : Sym2 V), (e₂ : Sym2 V)} : Finset (Sym2 V)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_12]
      · simp [hek_not1, hek_not2]
      · simp [hejk, hej_not1, hej_not2]
    have hle := Finset.card_le_card h4
    rw [hcard4, G.card_incidenceFinset_eq_degree v, degree_eq_three hreg v] at hle
    omega

/-- The line hypergraph of any finite cubic Hamiltonian graph is `3`-partite (and `3`-uniform). -/
theorem isPartite_lineHypergraph_of_isRegularOfDegree_three_of_isHamiltonian
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hham : G.IsHamiltonian) :
    G.lineHypergraph.IsPartite 3 := by
  obtain ⟨c, hc⟩ :=
    exists_isProperEdgeColoring_fin_three_of_isRegularOfDegree_three_of_isHamiltonian hreg hham
  exact hc.isPartite_lineHypergraph hreg

end CubicHamiltonianColoring

section Witnesses

/-- An explicit proper `2`-edge-coloring of `cycleGraph 4`. -/
def cycleGraphFourEdgeColoring : (cycleGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun i j _ ↦ if i.val + j.val = 1 ∨ i.val + j.val = 5 then 0 else 1)
    (fun i j _ ↦ by simp only [add_comm])

/-- Evaluation of `cycleGraphFourEdgeColoring` on adjacent vertices of `cycleGraph 4`. -/
@[simp, grind =]
theorem cycleGraphFourEdgeColoring_get (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
    cycleGraphFourEdgeColoring.get i j h =
      if i.val + j.val = 1 ∨ i.val + j.val = 5 then 0 else 1 := rfl

/-- `cycleGraphFourEdgeColoring` is a proper `2`-edge-coloring of `cycleGraph 4`. -/
theorem isProperEdgeColoring_cycleGraphFourEdgeColoring :
    (cycleGraph 4).IsProperEdgeColoring cycleGraphFourEdgeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  simp only [← EdgeLabeling.get_eq, cycleGraphFourEdgeColoring_get] at hcol
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> revert h₁ h₂ hcol <;> decide

/-- Positive non-vacuity witness: `(cycleGraph 4).lineHypergraph` is `2`-partite. -/
theorem isPartite_lineHypergraph_cycleGraph_four :
    (cycleGraph 4).lineHypergraph.IsPartite 2 :=
  isProperEdgeColoring_cycleGraphFourEdgeColoring.isPartite_lineHypergraph
    (fun _ ↦ cycleGraph_degree_three_le)

/-- The independence number of `cycleGraph 4` is `2`. -/
@[simp]
theorem indepNum_cycleGraph_four : (cycleGraph 4).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have h01 : ¬ (0 ∈ s ∧ 1 ∈ s) := fun ⟨h0, h1⟩ ↦
      hs.isIndepSet h0 h1 (by decide) (by decide)
    have h23 : ¬ (2 ∈ s ∧ 3 ∈ s) := fun ⟨h2, h3⟩ ↦
      hs.isIndepSet h2 h3 (by decide) (by decide)
    have hunion : s = ({x ∈ ({0, 1} : Finset (Fin 4)) | x ∈ s} ∪
        {x ∈ ({2, 3} : Finset (Fin 4)) | x ∈ s}) := by
      ext x; fin_cases x <;> simp
    have hdisj : Disjoint ({x ∈ ({0, 1} : Finset (Fin 4)) | x ∈ s})
        ({x ∈ ({2, 3} : Finset (Fin 4)) | x ∈ s}) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1.1 with rfl | rfl <;> rcases hx2.1 with h | h <;> simp at h
    have hsplit : s.card = #{x ∈ ({0, 1} : Finset (Fin 4)) | x ∈ s} +
        #{x ∈ ({2, 3} : Finset (Fin 4)) | x ∈ s} := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hc1 : #{x ∈ ({0, 1} : Finset (Fin 4)) | x ∈ s} ≤ 1 := by
      by_contra! hgt
      have hsub1 : {x ∈ ({0, 1} : Finset (Fin 4)) | x ∈ s} ⊆ {0, 1} := Finset.filter_subset _ _
      have heq : {x ∈ ({0, 1} : Finset (Fin 4)) | x ∈ s} = {0, 1} :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair (by decide)]; omega)
      exact h01 ⟨(Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self 0 {1})).2,
        (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))).2⟩
    have hc2 : #{x ∈ ({2, 3} : Finset (Fin 4)) | x ∈ s} ≤ 1 := by
      by_contra! hgt
      have hsub2 : {x ∈ ({2, 3} : Finset (Fin 4)) | x ∈ s} ⊆ {2, 3} := Finset.filter_subset _ _
      have heq : {x ∈ ({2, 3} : Finset (Fin 4)) | x ∈ s} = {2, 3} :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair (by decide)]; omega)
      exact h23 ⟨(Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self 2 {3})).2,
        (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 3))).2⟩
    omega
  · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hne hadj
      fin_cases x <;> fin_cases y <;> revert hx hy hne hadj <;> decide
    simpa using hind.card_le_indepNum

/-- Positive witness: `(cycleGraph 4).lineHypergraph.matchingNum = 2 = (cycleGraph 4).indepNum`. -/
theorem lineHypergraph_matchingNum_cycleGraph_four_eq_indepNum :
    (cycleGraph 4).lineHypergraph.matchingNum = 2 ∧
      (cycleGraph 4).lineHypergraph.matchingNum = ((cycleGraph 4).indepNum : ℕ∞) := by
  have heq : (cycleGraph 4).lineHypergraph.matchingNum = ((cycleGraph 4).indepNum : ℕ∞) :=
    lineHypergraph_matchingNum_eq_indepNum fun v ↦
      ⟨v + 1, by simp [cycleGraph_adj]⟩
  exact ⟨by simpa [indepNum_cycleGraph_four] using heq, heq⟩

private lemma edgeSet_singleEdgeFinFour :
    (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}).edgeSet = {s((0 : Fin 4), 1)} := by
  ext e
  rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; decide⟩⟩

/-- Sharpness witness for isolated vertices: on the single-edge graph
`SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}` with two isolated vertices, the line hypergraph
has extended matching number `2` while the graph has independence number `3`. -/
theorem lineHypergraph_matchingNum_ne_indepNum_singleEdgeFinFour :
    (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}).lineHypergraph.matchingNum = 2 ∧
      (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}).indepNum = 3 ∧
      (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}).lineHypergraph.matchingNum ≠
        ((SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}).indepNum : ℕ∞) := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}
  have hadj01 : G.Adj 0 1 := by simp [G, fromEdgeSet_adj]
  let e₀ : G.edgeSet := ⟨s(0, 1), hadj01⟩
  have he_uniq : ∀ e : G.edgeSet, e = e₀ := fun e ↦ Subtype.ext <| by
    have hmem : e.1 ∈ ({s((0 : Fin 4), 1)} : Set (Sym2 (Fin 4))) :=
      edgeSet_singleEdgeFinFour ▸ e.2
    exact Set.mem_singleton_iff.mp hmem
  have hE : G.lineHypergraph.edgeSet = {∅, Set.univ} := by
    ext f
    simp only [mem_lineHypergraph_edgeSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v
      · right; ext e; simp [he_uniq e, e₀]
      · right; ext e; simp [he_uniq e, e₀]
      · left; ext e; simp [he_uniq e, e₀]
      · left; ext e; simp [he_uniq e, e₀]
    · rintro (rfl | rfl)
      · exact ⟨2, by ext e; simp [he_uniq e, e₀]⟩
      · exact ⟨0, by ext e; simp [he_uniq e, e₀]⟩
  have hnu : G.lineHypergraph.matchingNum = 2 := by
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨M, hM, rfl⟩
      calc M.encard ≤ G.lineHypergraph.edgeSet.encard := Set.encard_le_encard hM.1
        _ = ({∅, Set.univ} : Set (Set G.edgeSet)).encard := by rw [hE]
        _ ≤ ({Set.univ} : Set (Set G.edgeSet)).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by simp only [Set.encard_singleton]; norm_cast
    · have hne_emp : (∅ : Set G.edgeSet) ≠ Set.univ := fun h ↦ by
        have := h ▸ Set.mem_univ e₀
        exact this
      have hM : G.lineHypergraph.IsMatching ({∅, Set.univ} : Set (Set G.edgeSet)) := by
        refine ⟨by rw [hE], fun a ha b hb _ ↦ ?_⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact disjoint_bot_left
        · exact disjoint_bot_left
        · exact disjoint_bot_right
        · contradiction
      simpa [Set.encard_pair hne_emp] using hM.encard_le_matchingNum
  have halpha : G.indepNum = 3 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
      rw [← hs.card_eq]
      have h01 : ¬ (0 ∈ s ∧ 1 ∈ s) := fun ⟨h0, h1⟩ ↦
        hs.isIndepSet h0 h1 (by decide) hadj01
      by_contra! hgt
      have hfour : s.card = 4 := le_antisymm (Finset.card_le_univ s |>.trans_eq (by simp)) hgt
      have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hfour)
      exact h01 ⟨huniv ▸ Finset.mem_univ 0, huniv ▸ Finset.mem_univ 1⟩
    · have hind : G.IsIndepSet (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro x hx y hy hne hadj
        fin_cases x <;> fin_cases y <;> simp_all [G, fromEdgeSet_adj]
      simpa using hind.card_le_indepNum
  exact ⟨hnu, halpha, by rw [hnu, halpha]; decide⟩

/-- Sharpness witness for `3`-regularity and evenness in cubic Hamiltonian edge coloring:
`K_3` (`⊤ : SimpleGraph (Fin 3)`) is `2`-regular and Hamiltonian, yet admits no proper
`2`-edge-coloring. -/
theorem not_exists_isProperEdgeColoring_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (⊤ : SimpleGraph (Fin 3)).IsHamiltonian ∧
      ¬ ∃ c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2),
        (⊤ : SimpleGraph (Fin 3)).IsProperEdgeColoring c :=
  ⟨by simpa using IsRegularOfDegree.top (V := Fin 3),
    isHamiltonian_top (by decide),
    fun h ↦ not_colorable_lineGraph_top_fin_three_two
      (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr h)⟩

end Witnesses

end SimpleGraph
