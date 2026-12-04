/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.Colored.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform.Basic

/-!
# Complements, Pullbacks, Shadows, and Monochromatic Slices of Uniform Hypergraphs

This module develops structural operations on `k`-uniform hypergraphs across set-based
(`Combinatorics.UniformHypergraph V k`) and finite-edge (`TauCeti.UniformHypergraph k V`)
representations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.UniformHypergraph.Embeds`: injective subhypergraph embedding `F ↪ H` between set-based
  `r`-uniform hypergraphs on arbitrary vertex types.
- `PaperLib.UniformHypergraph.complement`: uniform hypergraph complement on `V`, consisting of all
  `k`-element subsets not in `H.edges`.
- `PaperLib.UniformHypergraph.comap`: contravariant pullback of a `k`-uniform hypergraph along a
  vertex embedding `f : W ↪ V`.
- `PaperLib.FinUniformHypergraph.twoUniformEquivSimpleGraph`: equivalence between finite `2`-uniform
  hypergraphs on `V` and `SimpleGraph V`.
- `PaperLib.FinUniformHypergraph.vertexDegree`, `PaperLib.FinUniformHypergraph.codegree`,
  `PaperLib.FinUniformHypergraph.link`, `PaperLib.FinUniformHypergraph.shadow`,
  `PaperLib.FinUniformHypergraph.complement`, `PaperLib.FinUniformHypergraph.comap`: finite-edge
  counterparts of vertex degree, subset codegree, `(k - 1)`-uniform vertex link, `(r - 1)`-uniform
  lower shadow, complement, and embedding pullback.
- `PaperLib.Colored3Graph.monochromaticSlice`, `PaperLib.Colored3Graph.finMonochromaticSlice`:
  extraction of `c`-monochromatic `3`-uniform hypergraph fibers from an edge-colored `3`-graph.

## Main results

- `PaperLib.UniformHypergraph.card_edges_finsetEquiv`,
  `PaperLib.UniformHypergraph.edgeDensity_finsetEquiv`,
  `PaperLib.UniformHypergraph.le_iff_edges_finsetEquiv_subset`,
  `PaperLib.UniformHypergraph.toHypergraph_finsetEquiv`: preservation of edge counts, rational edge
  densities, subhypergraph order,lattice bounds, and coercion to `Hypergraph V`.
- `PaperLib.FinUniformHypergraph.card_edges_link`,
  `PaperLib.FinUniformHypergraph.sum_vertexDegree`,
  `PaperLib.FinUniformHypergraph.local_lym_mul`,
  `PaperLib.FinUniformHypergraph.local_lym_edgeDensity`: link cardinality, double-counting
  handshaking identity, and multiplicative and normalized Local LYM shadow inequalities.
- `PaperLib.UniformHypergraph.complement_involutive`,
  `PaperLib.UniformHypergraph.comap_comap`,
  `PaperLib.UniformHypergraph.induce_eq_comap_subtype`,
  `PaperLib.UniformHypergraph.complement_comap`,
  `PaperLib.UniformHypergraph.complement_induce`: involution, contravariant functoriality, and
  commutation of uniform complements with pullbacks and induced subhypergraphs.
- `PaperLib.Colored3Graph.monochromaticSlice_comap`,
  `PaperLib.Colored3Graph.pairwiseDisjoint_monochromaticSlice_edges`,
  `PaperLib.Colored3Graph.iUnion_monochromaticSlice_eq_top`: pullback functoriality and partition of
  all `3`-subsets into pairwise disjoint monochromatic `3`-uniform slices.

## References

- Claude Berge (1989), *Hypergraphs: Combinatorics of Finite Sets*, North-Holland Mathematical
  Library, Vol. 45, `doi:10.1016/S0924-6509(08)X7007-2`.
- Zoltán Füredi (1988), *Matchings and covers in hypergraphs*, Graphs and Combinatorics 4,
  pp. 115–206, `doi:10.1007/BF01864160`.
- Dhruv Mubayi and Yi Zhao (2007), *Co-degree density of hypergraphs*, Journal of Combinatorial
  Theory, Series A 114, pp. 1118–1132, `doi:10.1016/j.jcta.2006.11.006`.
-/

public section

open Finset
open Combinatorics.UniformHypergraph

namespace PaperLib

/-! ### Finite-Edge Equivalence and Subhypergraph Embeddings -/

namespace UniformHypergraph

section FinsetEquiv

variable {U V W : Type*}

/-- Edge cardinality is preserved under `Combinatorics.UniformHypergraph.equivTauCeti`. -/
theorem card_edges_finsetEquiv [Fintype V] {k : ℕ}
    (H : Combinatorics.UniformHypergraph V k) [DecidablePred (· ∈ H.edges)] :
    #(equivTauCeti H).edges = H.edgeFinset.card := by
  simp only [equivTauCeti_apply, edges_toTauCeti]

/-- Rational edge density under `Combinatorics.UniformHypergraph.equivTauCeti` equals
`|E(H)| / C(|V|, k)`. -/
theorem edgeDensity_finsetEquiv [Fintype V] {k : ℕ}
    (H : Combinatorics.UniformHypergraph V k) [DecidablePred (· ∈ H.edges)] :
    (equivTauCeti H).edgeDensity =
      (H.edgeFinset.card : ℚ) / ((Fintype.card V).choose k : ℚ) := by
  rw [TauCeti.UniformHypergraph.edgeDensity_def, card_edges_finsetEquiv]

/-- `Combinatorics.UniformHypergraph.equivTauCeti` preserves and reflects subhypergraph
inclusion. -/
theorem le_iff_edges_finsetEquiv_subset [Fintype V] {k : ℕ}
    {H₁ H₂ : Combinatorics.UniformHypergraph V k} :
    H₁ ≤ H₂ ↔ (equivTauCeti H₁).edges ⊆ (equivTauCeti H₂).edges := by
  rw [Combinatorics.UniformHypergraph.le_iff_edges_subset, Finset.coe_subset.symm]
  constructor
  · intro hsub e he
    exact (mem_edges_equivTauCeti H₂).mpr (hsub ((mem_edges_equivTauCeti H₁).mp he))
  · intro hsub e he
    exact (mem_edges_equivTauCeti H₂).mp (hsub ((mem_edges_equivTauCeti H₁).mpr he))

/-- The bottom `k`-uniform hypergraph maps to `TauCeti.UniformHypergraph.empty`. -/
theorem finsetEquiv_bot [Fintype V] (k : ℕ) :
    equivTauCeti (⊥ : Combinatorics.UniformHypergraph V k) =
      TauCeti.UniformHypergraph.empty k V := by
  ext e
  simp only [mem_edges_equivTauCeti, edges_bot, Set.mem_empty_iff_false,
    TauCeti.UniformHypergraph.edges_empty, notMem_empty]

/-- Inverse transport maps `TauCeti.UniformHypergraph.empty` to `⊥`. -/
theorem finsetEquiv_symm_empty [Fintype V] (k : ℕ) :
    equivTauCeti.symm (TauCeti.UniformHypergraph.empty k V) =
      (⊥ : Combinatorics.UniformHypergraph V k) := by
  ext e
  simp only [equivTauCeti_symm_apply, mem_edges_ofTauCeti, TauCeti.UniformHypergraph.edges_empty,
    notMem_empty, edges_bot, Set.mem_empty_iff_false]

/-- The top `k`-uniform hypergraph maps to `TauCeti.UniformHypergraph.complete`. -/
theorem finsetEquiv_top [Fintype V] (k : ℕ) :
    equivTauCeti (⊤ : Combinatorics.UniformHypergraph V k) =
      TauCeti.UniformHypergraph.complete k V := by
  ext e
  simp only [mem_edges_equivTauCeti, edges_top, Set.mem_ofPred_eq,
    TauCeti.UniformHypergraph.mem_edges_complete]

/-- Inverse transport maps `TauCeti.UniformHypergraph.complete` to `⊤`. -/
theorem finsetEquiv_symm_complete [Fintype V] (k : ℕ) :
    equivTauCeti.symm (TauCeti.UniformHypergraph.complete k V) =
      (⊤ : Combinatorics.UniformHypergraph V k) := by
  ext e
  simp only [equivTauCeti_symm_apply, mem_edges_ofTauCeti,
    TauCeti.UniformHypergraph.mem_edges_complete, edges_top, Set.mem_ofPred_eq]

/-- Coercion to `Hypergraph V` commutes with `Combinatorics.UniformHypergraph.equivTauCeti`. -/
@[simp]
theorem toHypergraph_finsetEquiv [Fintype V] {k : ℕ}
    (H : Combinatorics.UniformHypergraph V k) :
    (equivTauCeti H).toHypergraph = H.toHypergraph := by
  ext
  · simp only [TauCeti.UniformHypergraph.toHypergraph_vertexSet,
      Combinatorics.UniformHypergraph.toHypergraph_vertexSet]
  · rename_i s
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet,
      Combinatorics.UniformHypergraph.toHypergraph_def]
    simp only [Set.mem_ofPred_eq, mem_edges_equivTauCeti, Set.mem_image]

/-- Injective subhypergraph embedding `F ↪ H` between `r`-uniform hypergraphs on arbitrary
(possibly infinite) vertex types `U` and `V`. -/
def Embeds {r : ℕ} (F : Combinatorics.UniformHypergraph U r)
    (H : Combinatorics.UniformHypergraph V r) : Prop :=
  ∃ f : U ↪ V, ∀ ⦃e : Finset U⦄, e ∈ F.edges → e.map f ∈ H.edges

/-- Characterization of `Embeds` via vertex embeddings preserving hyperedges. -/
@[grind =]
theorem embeds_iff {r : ℕ} {F : Combinatorics.UniformHypergraph U r}
    {H : Combinatorics.UniformHypergraph V r} :
    Embeds F H ↔ ∃ f : U ↪ V, ∀ ⦃e : Finset U⦄, e ∈ F.edges → e.map f ∈ H.edges :=
  Iff.rfl

/-- Every uniform hypergraph embeds into itself. -/
theorem embeds_refl {r : ℕ} (H : Combinatorics.UniformHypergraph V r) : Embeds H H :=
  ⟨Function.Embedding.refl V, fun _ he ↦ by simpa only [map_refl] using he⟩

/-- Composition of uniform subhypergraph embeddings. -/
theorem Embeds.trans {r : ℕ} {F : Combinatorics.UniformHypergraph U r}
    {G : Combinatorics.UniformHypergraph V r} {H : Combinatorics.UniformHypergraph W r}
    (h₁ : Embeds F G) (h₂ : Embeds G H) : Embeds F H := by
  rcases h₁ with ⟨f, hf⟩
  rcases h₂ with ⟨g, hg⟩
  refine ⟨f.trans g, fun e he ↦ ?_⟩
  rw [← Finset.map_map]
  exact hg (hf he)

end FinsetEquiv

/-! ### Complements, Induced Subhypergraphs, and Comaps -/

section ComplementComap

variable {V W U : Type*}

/-- The complement `k`-uniform hypergraph on `V`, whose hyperedges are the `k`-element subsets of
`V` not belonging to `H.edges`. -/
def complement {k : ℕ} (H : Combinatorics.UniformHypergraph V k) :
    Combinatorics.UniformHypergraph V k where
  edges := {e : Finset V | e.card = k ∧ e ∉ H.edges}
  edge_card _ he := he.1

/-- Edge membership characterization for `complement`. -/
@[grind =]
theorem mem_complement_edges {k : ℕ} (H : Combinatorics.UniformHypergraph V k) {e : Finset V} :
    e ∈ (complement H).edges ↔ e.card = k ∧ e ∉ H.edges :=
  Iff.rfl

/-- Taking the uniform complement is an involution. -/
@[simp]
theorem complement_involutive {k : ℕ} (H : Combinatorics.UniformHypergraph V k) :
    complement (complement H) = H := by
  ext e
  simp only [mem_complement_edges]
  exact ⟨fun h ↦ Classical.byContradiction fun hne ↦ h.2 ⟨h.1, hne⟩,
    fun he ↦ ⟨H.edge_card he, fun h ↦ h.2 he⟩⟩

/-- Complement of `⊥` is `⊤`. -/
@[simp]
theorem complement_bot (V : Type*) (k : ℕ) :
    complement (⊥ : Combinatorics.UniformHypergraph V k) = ⊤ := by
  ext e
  simp only [mem_complement_edges, edges_bot, Set.mem_empty_iff_false, not_false_eq_true, and_true,
    edges_top, Set.mem_ofPred_eq]

/-- Complement of `⊤` is `⊥`. -/
@[simp]
theorem complement_top (V : Type*) (k : ℕ) :
    complement (⊤ : Combinatorics.UniformHypergraph V k) = ⊥ := by
  ext e
  simp only [mem_complement_edges, edges_top, Set.mem_ofPred_eq, and_not_self, edges_bot,
    Set.mem_empty_iff_false]

/-- Contravariant pullback (comap) of a `k`-uniform hypergraph along a vertex embedding
`f : W ↪ V`. -/
def comap {k : ℕ} (H : Combinatorics.UniformHypergraph V k) (f : W ↪ V) :
    Combinatorics.UniformHypergraph W k where
  edges := {e : Finset W | e.map f ∈ H.edges}
  edge_card e he := by
    have hcard := H.edge_card he
    simpa only [card_map] using hcard

/-- Edge membership characterization for `comap`. -/
@[simp, grind =]
theorem mem_comap_edges {k : ℕ} (H : Combinatorics.UniformHypergraph V k) (f : W ↪ V)
    {e : Finset W} :
    e ∈ (comap H f).edges ↔ e.map f ∈ H.edges :=
  Iff.rfl

/-- Pullback along the identity embedding is the identity. -/
@[simp]
theorem comap_refl {k : ℕ} (H : Combinatorics.UniformHypergraph V k) :
    comap H (Function.Embedding.refl V) = H := by
  ext e
  simp only [mem_comap_edges, map_refl]

/-- Pullback is contravariantly functorial under composition of vertex embeddings. -/
theorem comap_comap {k : ℕ} (H : Combinatorics.UniformHypergraph V k)
    (f : W ↪ V) (g : U ↪ W) :
    comap (comap H f) g = comap H (g.trans f) := by
  ext e
  simp only [mem_comap_edges, map_map]

/-- Induced subhypergraph `H.induce S` coincides with pullback along the subtype inclusion
`Function.Embedding.subtype (· ∈ S)`. -/
theorem induce_eq_comap_subtype {k : ℕ} (H : Combinatorics.UniformHypergraph V k) (S : Set V) :
    H.induce S = comap H (Function.Embedding.subtype (· ∈ S)) := by
  ext e
  simp only [Combinatorics.UniformHypergraph.mem_induce_edges, mem_comap_edges]

/-- Uniform complement commutes with pullback along any vertex embedding `f : W ↪ V`. -/
theorem complement_comap {k : ℕ} (H : Combinatorics.UniformHypergraph V k) (f : W ↪ V) :
    complement (comap H f) = comap (complement H) f := by
  ext e
  simp only [mem_complement_edges, mem_comap_edges, card_map]

/-- Uniform complement commutes with induced subhypergraphs on any subset `S : Set V`. -/
theorem complement_induce {k : ℕ} (H : Combinatorics.UniformHypergraph V k) (S : Set V) :
    complement (H.induce S) = (complement H).induce S := by
  rw [induce_eq_comap_subtype, induce_eq_comap_subtype]
  exact complement_comap H (Function.Embedding.subtype (· ∈ S))

end ComplementComap

end UniformHypergraph

/-! ### Finite-Edge Hypergraph Degrees, Links, Shadows, Complements, and Pullbacks -/

namespace FinUniformHypergraph

variable {V W : Type*}

/-- Canonical equivalence between finite `2`-uniform hypergraphs on `V` and `SimpleGraph V`. -/
noncomputable def twoUniformEquivSimpleGraph (V : Type*) [Fintype V] :
    TauCeti.UniformHypergraph 2 V ≃ SimpleGraph V :=
  equivTauCeti.symm.trans (Combinatorics.UniformHypergraph.equivSimpleGraph V)

/-- Inverse of `twoUniformEquivSimpleGraph` agrees with `SimpleGraph.toUniformHypergraph`. -/
@[simp]
theorem twoUniformEquivSimpleGraph_symm_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (twoUniformEquivSimpleGraph V).symm G = G.toUniformHypergraph := by
  ext e
  simp only [twoUniformEquivSimpleGraph, Equiv.symm_trans_apply, Equiv.symm_symm,
    Combinatorics.UniformHypergraph.equivSimpleGraph_symm_apply, mem_edges_equivTauCeti,
    Combinatorics.UniformHypergraph.ofSimpleGraph_edges_def, Set.mem_ofPred_eq,
    SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨u, v, hadj, hset⟩
    have heq : e = ({u, v} : Finset V) := Finset.coe_injective (by simpa using hset)
    rw [heq]
    refine ⟨?_, Finset.card_pair (G.ne_of_adj hadj)⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hab
  · rintro ⟨hclique, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    have hadj : G.Adj u v := hclique (by simp) (by simp) huv
    exact ⟨u, v, hadj, by simp⟩

/-- Vertex degree in a finite-edge `k`-uniform hypergraph `H`. -/
def vertexDegree [DecidableEq V] {k : ℕ} (H : TauCeti.UniformHypergraph k V) (v : V) : ℕ :=
  #(H.edges.filter (v ∈ ·))

/-- Subset codegree in a finite-edge `k`-uniform hypergraph `H`. -/
def codegree [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (S : Finset V) : ℕ :=
  #(H.edges.filter (S ⊆ ·))

/-- The `(k - 1)`-uniform vertex link of `v` in a finite-edge `k`-uniform hypergraph `H`. -/
def link [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (v : V) : TauCeti.UniformHypergraph (k - 1) V where
  edges := (H.edges.filter (v ∈ ·)).image (fun e ↦ e.erase v)
  edge_card f hf := by
    rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    rw [Finset.card_erase_of_mem he.2, H.edge_card e he.1]

/-- Edge membership characterization for `link`. -/
@[grind =]
theorem mem_link_edges [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (v : V) {f : Finset V} :
    f ∈ (link H v).edges ↔ v ∉ f ∧ insert v f ∈ H.edges := by
  change f ∈ (H.edges.filter (v ∈ ·)).image (fun e ↦ e.erase v) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    exact ⟨Finset.notMem_erase v e, by rw [Finset.insert_erase he.2]; exact he.1⟩
  · rintro ⟨hvf, hins⟩
    exact ⟨insert v f, Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self v f⟩,
      Finset.erase_insert hvf⟩

/-- Vertex degree of `ofTauCeti H` agrees with `FinUniformHypergraph.vertexDegree H`. -/
@[simp]
theorem vertexDegree_toSet [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (v : V) :
    (ofTauCeti H).vertexDegree v = vertexDegree H v := by
  rw [Combinatorics.UniformHypergraph.vertexDegree_def, edgeFinset_ofTauCeti]
  rfl

/-- Codegree of `ofTauCeti H` agrees with `FinUniformHypergraph.codegree H`. -/
@[simp]
theorem codegree_toSet [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (S : Finset V) :
    (ofTauCeti H).codegree S = codegree H S := by
  rw [Combinatorics.UniformHypergraph.codegree_def, edgeFinset_ofTauCeti]
  rfl

/-- `ofTauCeti` intertwines `FinUniformHypergraph.link` with `linkHypergraph`. -/
@[simp]
theorem link_toSet [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (v : V) :
    ofTauCeti (link H v) = (ofTauCeti H).linkHypergraph v := by
  ext f
  simp only [mem_edges_ofTauCeti, mem_link_edges,
    Combinatorics.UniformHypergraph.mem_linkHypergraph_edges]

/-- The number of edges in `link H v` equals `vertexDegree H v`. -/
@[simp]
theorem card_edges_link [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (v : V) :
    #(link H v).edges = vertexDegree H v := by
  refine Finset.card_image_of_injOn ?_
  intro e₁ he₁ e₂ he₂ hEq
  dsimp only at hEq
  rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
  have h1 := Finset.insert_erase he₁.2
  have h2 := Finset.insert_erase he₂.2
  rw [← h1, ← h2, hEq]

/-- Double-counting handshaking identity for finite-edge `k`-uniform hypergraphs. -/
theorem sum_vertexDegree [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) :
    ∑ v : V, vertexDegree H v = k * #H.edges := by
  have h := Combinatorics.UniformHypergraph.sum_vertexDegree (ofTauCeti H)
  simpa only [vertexDegree_toSet, edgeFinset_ofTauCeti] using h

/-- The `(r - 1)`-uniform lower shadow of a finite-edge `r`-uniform hypergraph `H`. -/
def shadow [DecidableEq V] {r : ℕ} (H : TauCeti.UniformHypergraph r V) :
    TauCeti.UniformHypergraph (r - 1) V where
  edges := Finset.shadow H.edges
  edge_card _ ht := by
    rcases Finset.mem_shadow_iff.mp ht with ⟨e, he, v, hv, rfl⟩
    rw [Finset.card_erase_of_mem hv, H.edge_card e he]

/-- Edge membership characterization for `shadow`. -/
@[grind =]
theorem mem_shadow_edges [DecidableEq V] {r : ℕ} (H : TauCeti.UniformHypergraph r V)
    {t : Finset V} :
    t ∈ (shadow H).edges ↔ ∃ e ∈ H.edges, ∃ v ∈ e, e.erase v = t :=
  Finset.mem_shadow_iff

/-- `ofTauCeti` intertwines `FinUniformHypergraph.shadow` and `lowerShadow`. -/
@[simp]
theorem shadow_toSet [DecidableEq V] {r : ℕ} (H : TauCeti.UniformHypergraph r V) :
    ofTauCeti (shadow H) = (ofTauCeti H).lowerShadow := by
  ext t
  simp only [mem_edges_ofTauCeti, mem_shadow_edges,
    Combinatorics.UniformHypergraph.mem_lowerShadow_edges]

/-- Multiplicative Local LYM / Kruskal–Katona shadow inequality for finite-edge uniform
hypergraphs: `#H.edges * r ≤ #(shadow H).edges * (|V| - r + 1)`. -/
theorem local_lym_mul [Fintype V] [DecidableEq V] {r : ℕ}
    (H : TauCeti.UniformHypergraph r V) :
    #H.edges * r ≤ #(shadow H).edges * (Fintype.card V - r + 1) := by
  have h := Combinatorics.UniformHypergraph.local_lym_mul (ofTauCeti H)
  rw [edgeFinset_ofTauCeti, Combinatorics.UniformHypergraph.edgeFinset_lowerShadow,
    edgeFinset_ofTauCeti] at h
  exact h

/-- Normalized edge-density monotonicity under lower shadow (`1 ≤ r ≤ |V|`):
`H.edgeDensity ≤ (shadow H).edgeDensity`. -/
theorem local_lym_edgeDensity [Fintype V] [DecidableEq V] {r : ℕ}
    (H : TauCeti.UniformHypergraph r V) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V) :
    H.edgeDensity ≤ (shadow H).edgeDensity := by
  have hrat :
      ((ofTauCeti H).edgeFinset.card : ℚ) / ((Fintype.card V).choose r : ℚ) ≤
        ((ofTauCeti H).lowerShadow.edgeFinset.card : ℚ) /
          ((Fintype.card V).choose (r - 1) : ℚ) :=
    Combinatorics.UniformHypergraph.local_lym_div (𝕜 := ℚ) (ofTauCeti H) hr hrn
  rw [edgeFinset_ofTauCeti, Combinatorics.UniformHypergraph.edgeFinset_lowerShadow,
    edgeFinset_ofTauCeti] at hrat
  rw [TauCeti.UniformHypergraph.edgeDensity_def, TauCeti.UniformHypergraph.edgeDensity_def]
  exact hrat

/-- Complement of a finite-edge `k`-uniform hypergraph on a finite vertex type `V`. -/
def complement [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) : TauCeti.UniformHypergraph k V where
  edges := (Finset.univ : Finset V).powersetCard k \ H.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2

/-- `ofTauCeti` intertwines `FinUniformHypergraph.complement` and `UniformHypergraph.complement`. -/
@[simp]
theorem complement_toSet [Fintype V] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) :
    ofTauCeti (complement H) = UniformHypergraph.complement (ofTauCeti H) := by
  ext e
  simp only [mem_edges_ofTauCeti, complement, mem_sdiff, mem_powersetCard, subset_univ, true_and,
    UniformHypergraph.mem_complement_edges]

/-- Pullback of a finite-edge `k`-uniform hypergraph along a vertex embedding `f : W ↪ V`. -/
def comap [Fintype W] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (f : W ↪ V) : TauCeti.UniformHypergraph k W where
  edges := ((Finset.univ : Finset W).powersetCard k).filter (fun e ↦ e.map f ∈ H.edges)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- `ofTauCeti` intertwines `FinUniformHypergraph.comap` and `UniformHypergraph.comap`. -/
@[simp]
theorem comap_toSet [Fintype W] [DecidableEq V] {k : ℕ}
    (H : TauCeti.UniformHypergraph k V) (f : W ↪ V) :
    ofTauCeti (comap H f) = UniformHypergraph.comap (ofTauCeti H) f := by
  ext e
  simp only [mem_edges_ofTauCeti, comap, mem_filter, mem_powersetCard, subset_univ, true_and,
    UniformHypergraph.mem_comap_edges]
  refine ⟨And.right, fun he ↦ ⟨?_, he⟩⟩
  have hcard := H.edge_card _ he
  simpa only [card_map] using hcard

end FinUniformHypergraph

/-! ### Monochromatic Fiber Extraction from Colored `3`-Graphs -/

namespace Colored3Graph

variable {κ V W : Type*}

/-- The `3`-uniform hypergraph of all `3`-element subsets of `V` assigned color `c` in an
edge-colored `3`-graph `G : TauCeti.Colored3Graph κ V`. -/
def monochromaticSlice (G : TauCeti.Colored3Graph κ V) (c : κ) :
    Combinatorics.UniformHypergraph V 3 where
  edges := {e : Finset V | ∃ he : e.card = 3, G.color ⟨e, he⟩ = c}
  edge_card _ he := he.1

/-- Edge membership characterization for `monochromaticSlice`. -/
@[grind =]
theorem mem_monochromaticSlice_edges (G : TauCeti.Colored3Graph κ V) (c : κ) {e : Finset V} :
    e ∈ (monochromaticSlice G c).edges ↔ ∃ he : e.card = 3, G.color ⟨e, he⟩ = c :=
  Iff.rfl

/-- In a constant-colored `3`-graph of color `c`, the `c`-monochromatic slice is `⊤`. -/
@[simp]
theorem monochromaticSlice_const_self (c : κ) (V : Type*) :
    monochromaticSlice (TauCeti.Colored3Graph.const (V := V) c) c = ⊤ := by
  ext e
  simp only [mem_monochromaticSlice_edges, TauCeti.Colored3Graph.color_const, exists_prop,
    and_true, edges_top, Set.mem_ofPred_eq]

/-- In a constant-colored `3`-graph of color `c`, any distinct color `c' ≠ c` yields `⊥`. -/
@[simp]
theorem monochromaticSlice_const_of_ne {c c' : κ} (hne : c' ≠ c) (V : Type*) :
    monochromaticSlice (TauCeti.Colored3Graph.const (V := V) c) c' = ⊥ := by
  ext e
  simp only [mem_monochromaticSlice_edges, TauCeti.Colored3Graph.color_const, hne.symm,
    exists_false, edges_bot, Set.mem_empty_iff_false]

/-- Extracting monochromatic slices commutes with pulling back along a vertex embedding
`f : W ↪ V`. -/
theorem monochromaticSlice_comap (G : TauCeti.Colored3Graph κ V) (f : W ↪ V) (c : κ) :
    monochromaticSlice (G.comap f) c = UniformHypergraph.comap (monochromaticSlice G c) f := by
  ext e
  simp only [mem_monochromaticSlice_edges, TauCeti.Colored3Graph.color_comap,
    UniformHypergraph.mem_comap_edges]
  constructor
  · rintro ⟨he, hcol⟩
    refine ⟨by simpa using he, ?_⟩
    have hsub :
        (⟨e.map f, by simpa using he⟩ : Set.powersetCard V 3) =
          Set.powersetCard.map 3 f ⟨e, he⟩ := Subtype.ext rfl
    rwa [hsub]
  · rintro ⟨hemap, hcol⟩
    have he : e.card = 3 := by simpa using hemap
    refine ⟨he, ?_⟩
    have hsub :
        Set.powersetCard.map 3 f ⟨e, he⟩ =
          (⟨e.map f, hemap⟩ : Set.powersetCard V 3) := Subtype.ext rfl
    rwa [hsub]

/-- Finite-edge `3`-uniform hypergraph slice of color `c` in `G : TauCeti.Colored3Graph κ V`. -/
def finMonochromaticSlice [Fintype V] [DecidableEq κ]
    (G : TauCeti.Colored3Graph κ V) (c : κ) : TauCeti.UniformHypergraph 3 V where
  edges := ((Finset.univ : Finset V).powersetCard 3).filter
    (fun e ↦ if he : e.card = 3 then G.color ⟨e, he⟩ = c else false)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- `ofTauCeti` intertwines `finMonochromaticSlice` and `monochromaticSlice`. -/
@[simp]
theorem finMonochromaticSlice_toSet [Fintype V] [DecidableEq κ]
    (G : TauCeti.Colored3Graph κ V) (c : κ) :
    ofTauCeti (finMonochromaticSlice G c) = monochromaticSlice G c := by
  ext e
  simp only [mem_edges_ofTauCeti, finMonochromaticSlice, mem_filter, mem_powersetCard, subset_univ,
    true_and, mem_monochromaticSlice_edges]
  constructor
  · rintro ⟨he, hcond⟩
    simp only [he, ↓reduceDIte] at hcond
    exact ⟨he, hcond⟩
  · rintro ⟨he, hcol⟩
    refine ⟨he, ?_⟩
    simp only [he, ↓reduceDIte, hcol]

/-- Monochromatic slices of distinct colors have disjoint edge sets. -/
theorem pairwiseDisjoint_monochromaticSlice_edges (G : TauCeti.Colored3Graph κ V)
    {c₁ c₂ : κ} (hne : c₁ ≠ c₂) :
    Disjoint (monochromaticSlice G c₁).edges (monochromaticSlice G c₂).edges := by
  rw [Set.disjoint_left]
  rintro e ⟨_, hc₁⟩ ⟨_, hc₂⟩
  exact hne (hc₁.symm.trans hc₂)

/-- The union of monochromatic slices over all `c : κ` covers
`(⊤ : Combinatorics.UniformHypergraph V 3).edges`. -/
theorem iUnion_monochromaticSlice_eq_top (G : TauCeti.Colored3Graph κ V) :
    (⋃ c : κ, (monochromaticSlice G c).edges) =
      (⊤ : Combinatorics.UniformHypergraph V 3).edges := by
  ext e
  simp only [Set.mem_iUnion, mem_monochromaticSlice_edges,
    Combinatorics.UniformHypergraph.mem_edges_top]
  exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨G.color ⟨e, he⟩, he, rfl⟩⟩

end Colored3Graph

section Examples

private def twoColored3GraphFin4 : TauCeti.Colored3Graph Bool (Fin 4) where
  color s := decide ((0 : Fin 4) ∈ (s : Finset (Fin 4)))

example :
    let H := equivTauCeti fanoHypergraph;
    #H.edges = 7 ∧
      (∀ v : Fin 7, FinUniformHypergraph.vertexDegree H v = 3) ∧
      (∀ v : Fin 7, #(FinUniformHypergraph.link H v).edges = 3) ∧
      #(FinUniformHypergraph.complement H).edges = 28 := by
  dsimp only
  have hcard : #(equivTauCeti fanoHypergraph).edges = 7 := by
    rw [UniformHypergraph.card_edges_finsetEquiv, card_edgeFinset_fanoHypergraph]
  have hdeg : ∀ v : Fin 7,
      FinUniformHypergraph.vertexDegree (equivTauCeti fanoHypergraph) v = 3 := by
    intro v
    rw [← FinUniformHypergraph.vertexDegree_toSet, equivTauCeti_apply]
    simp only [ofTauCeti_toTauCeti, vertexDegree_fanoHypergraph]
  have hlink : ∀ v : Fin 7,
      #(FinUniformHypergraph.link (equivTauCeti fanoHypergraph) v).edges = 3 :=
    fun v ↦ (FinUniformHypergraph.card_edges_link _ v).trans (hdeg v)
  have hcompl : #(FinUniformHypergraph.complement (equivTauCeti fanoHypergraph)).edges = 28 := by
    rw [equivTauCeti_apply]
    change #((Finset.univ : Finset (Fin 7)).powersetCard 3 \ fanoHypergraph.toTauCeti.edges) = 28
    have hsub : fanoHypergraph.toTauCeti.edges ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 3 :=
      TauCeti.UniformHypergraph.edges_subset_powersetCard _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, edges_toTauCeti, card_edgeFinset_fanoHypergraph]
    decide
  exact ⟨hcard, hdeg, hlink, hcompl⟩

example :
    #(Colored3Graph.finMonochromaticSlice twoColored3GraphFin4 true).edges = 3 ∧
      #(Colored3Graph.finMonochromaticSlice twoColored3GraphFin4 false).edges = 1 ∧
      Disjoint (Colored3Graph.monochromaticSlice twoColored3GraphFin4 true).edges
        (Colored3Graph.monochromaticSlice twoColored3GraphFin4 false).edges :=
  ⟨by decide, by decide,
    Colored3Graph.pairwiseDisjoint_monochromaticSlice_edges twoColored3GraphFin4 (by decide)⟩

end Examples

end PaperLib
