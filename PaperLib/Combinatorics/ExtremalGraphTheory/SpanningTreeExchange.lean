/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Spanning Tree Exchange Graph: Connectedness and Diameter

For a simple graph `G` on a vertex type `V`, the *spanning tree exchange graph*
`PaperLib.SimpleGraph.spanningTreeExchangeGraph G` has as vertices the spanning trees of `G`
(subtypes `{T : SimpleGraph V // T ≤ G ∧ T.IsTree}`), with two spanning trees `T₁` and `T₂`
adjacent when their edge sets have symmetric difference of cardinality `2`, i.e., `T₂` is obtained
from `T₁` by inserting one edge of `G` and deleting one edge of `T₁`.

We prove the fundamental exchange property on finite connected graphs of order `n`:
1. If `T₁ ≠ T₂` are spanning trees of `G`, there exists a spanning tree `T'` of `G` adjacent to
   `T₁` in `spanningTreeExchangeGraph G` with `|E(T') \ E(T₂)| = |E(T₁) \ E(T₂)| - 1`.
2. By induction on `|E(T₁) \ E(T₂)|`, the graph `spanningTreeExchangeGraph G` is connected and
   satisfies `dist(T₁, T₂) ≤ |E(T₁) \ E(T₂)| ≤ n - 1`, whence its diameter is at most `n - 1`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.spanningTreeExchangeGraph`: the spanning tree exchange graph on
  `{T : SimpleGraph V // T ≤ G ∧ T.IsTree}`.

## Main results

* `PaperLib.SimpleGraph.spanningTreeExchangeGraph_def`,
  `PaperLib.SimpleGraph.spanningTreeExchangeGraph_adj`: definitional and `simp`/`grind`
  characterizations of adjacency.
* `PaperLib.SimpleGraph.exists_spanningTree_exchange`: single-edge tree exchange decreasing the
  edge difference to a target spanning tree by one.
* `PaperLib.SimpleGraph.spanningTreeExchangeGraph_reachable_and_dist_le`: distance between two
  spanning trees is bounded by `|E(T₁) \ E(T₂)|`.
* `PaperLib.SimpleGraph.spanningTreeExchangeGraph_connected`: connectedness of the spanning tree
  exchange graph of any finite connected graph.
* `PaperLib.SimpleGraph.spanningTreeExchangeGraph_diam_le`: the diameter of the spanning tree
  exchange graph of a finite connected graph of order `n` is at most `n - 1`.
* `PaperLib.SimpleGraph.spanningTreeExchangeGraph_top_fin3_nontrivial`: explicit witness on `K₃`
  showing two distinct adjacent spanning trees and a non-adjacent pair.

## References

* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press, Chapters 1–2 (Basis
  exchange and graphic matroids), doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 9780198566946.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Chapter 1,
  §1.5 (Trees and forests), doi:10.1007/978-3-662-70107-2.

## Tags

spanning tree, tree exchange graph, graph diameter, simple graph
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped symmDiff

/-! ### Definition and basic API -/

/-- The **spanning tree exchange graph** of a simple graph `G`: its vertices are spanning trees
`T ≤ G`, and two spanning trees `T₁, T₂` are adjacent when `|E(T₁) ∆ E(T₂)| = 2`. -/
def spanningTreeExchangeGraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph {T : SimpleGraph V // T ≤ G ∧ T.IsTree} where
  Adj T₁ T₂ := (T₁.1.edgeSet ∆ T₂.1.edgeSet).ncard = 2
  symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun _ h ↦ by
    simp only [symmDiff_self, Set.bot_eq_empty, Set.ncard_empty] at h
    omega⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.spanningTreeExchangeGraph`. -/
theorem spanningTreeExchangeGraph_def {V : Type*} (G : SimpleGraph V)
    (T₁ T₂ : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) :
    (spanningTreeExchangeGraph G).Adj T₁ T₂ ↔ (T₁.1.edgeSet ∆ T₂.1.edgeSet).ncard = 2 :=
  Iff.rfl

/-- Characterization of adjacency in `PaperLib.SimpleGraph.spanningTreeExchangeGraph`. -/
@[simp, grind =]
theorem spanningTreeExchangeGraph_adj {V : Type*} {G : SimpleGraph V}
    {T₁ T₂ : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}} :
    (spanningTreeExchangeGraph G).Adj T₁ T₂ ↔ (T₁.1.edgeSet ∆ T₂.1.edgeSet).ncard = 2 :=
  Iff.rfl

/-! ### Set-theoretic exchange helpers -/

private lemma exchange_symmDiff_eq {α : Type*} {A : Set α} {a b : α}
    (haA : a ∈ A) (hbA : b ∉ A) :
    A ∆ ((A ∪ {b}) \ {a}) = {a, b} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  constructor
  · rintro (⟨hxA, h⟩ | ⟨⟨hxA | rfl, hxa⟩, hxA'⟩)
    · left
      by_contra hxa
      exact h ⟨Or.inl hxA, hxa⟩
    · exact False.elim (hxA' hxA)
    · right
      rfl
  · rintro (rfl | rfl)
    · left
      exact ⟨haA, fun ⟨_, h⟩ ↦ h rfl⟩
    · right
      exact ⟨⟨Or.inr rfl, fun h ↦ hbA (h ▸ haA)⟩, hbA⟩

private lemma exchange_symmDiff_ncard {α : Type*} {A : Set α} {a b : α}
    (haA : a ∈ A) (hbA : b ∉ A) :
    (A ∆ ((A ∪ {b}) \ {a})).ncard = 2 := by
  rw [exchange_symmDiff_eq haA hbA]
  exact Set.ncard_pair (fun h ↦ hbA (h ▸ haA))

private lemma exchange_diff_eq {α : Type*} {A B : Set α} {a b : α} (hbB : b ∈ B) :
    ((A ∪ {b}) \ {a}) \ B = (A \ B) \ {a} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hxA | rfl, hxa⟩, hxB⟩
    · exact ⟨⟨hxA, hxB⟩, hxa⟩
    · exact False.elim (hxB hbB)
  · rintro ⟨⟨hxA, hxB⟩, hxa⟩
    exact ⟨⟨Or.inl hxA, hxa⟩, hxB⟩

private lemma exchange_diff_ncard_add_one {α : Type*} [Finite α] {A B : Set α} {a b : α}
    (haA : a ∈ A) (haB : a ∉ B) (hbB : b ∈ B) :
    (((A ∪ {b}) \ {a}) \ B).ncard + 1 = (A \ B).ncard := by
  rw [exchange_diff_eq hbB]
  exact Set.ncard_sdiff_singleton_add_one ⟨haA, haB⟩

private lemma exchange_ncard_eq {α : Type*} [Finite α] {A : Set α} {a b : α}
    (haA : a ∈ A) (hbA : b ∉ A) :
    ((A ∪ {b}) \ {a}).ncard = A.ncard := by
  have h1 : a ∈ A ∪ {b} := Or.inl haA
  have h2 := Set.ncard_sdiff_singleton_add_one h1
  have h3 : (A ∪ {b}).ncard = A.ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hbA]
  omega

/-! ### Tree exchange step, connectedness, and diameter -/

private lemma eq_of_isTree_of_le {V : Type*} {T₁ T₂ : SimpleGraph V}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hle : T₂ ≤ T₁) : T₁ = T₂ :=
  le_antisymm ((isTree_iff_minimal_connected.mp hT₁).2 hT₂.connected hle) hle

private lemma exists_mem_edges_notMem_edgeSet {V : Type*} {T₁ T₂ : SimpleGraph V}
    (hT₂ : T₂.IsTree) {u' v' : V} (huv' : T₂.Adj u' v') (hnadj₁ : ¬ T₁.Adj u' v')
    (p : T₁.Walk u' v') (hp : p.IsPath) :
    ∃ e ∈ p.edges, e ∉ T₂.edgeSet := by
  by_contra! hsub
  let p₂ : T₂.Walk u' v' := p.transfer T₂ hsub
  have hp₂ : p₂.IsPath := hp.transfer hsub
  have huniq : (⟨p₂, hp₂⟩ : T₂.Path u' v') = Path.singleton huv' :=
    (hT₂.isAcyclic.subsingleton_path _ _).elim ⟨p₂, hp₂⟩ (Path.singleton huv')
  have hedges : p₂.edges = [s(u', v')] := by
    simpa using congrArg (fun (q : T₂.Path u' v') ↦ q.1.edges) huniq
  rw [Walk.edges_transfer] at hedges
  have hmem : s(u', v') ∈ p.edges := by
    simp only [hedges, List.mem_cons, List.not_mem_nil, or_false]
  exact hnadj₁ (p.adj_of_mem_edges hmem)

private lemma edgeSet_exchange {V : Type*} {T₁ : SimpleGraph V} {u v u' v' : V} (hne' : u' ≠ v') :
    ((T₁ ⊔ fromEdgeSet {s(u', v')}).deleteEdges {s(u, v)}).edgeSet =
      (T₁.edgeSet ∪ {s(u', v')}) \ {s(u, v)} := by
  rw [edgeSet_deleteEdges, edgeSet_sup, edgeSet_fromEdgeSet]
  have hdiag : ({s(u', v')} : Set (Sym2 V)) \ Sym2.diagSet = {s(u', v')} := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro rfl
    exact ⟨rfl, by simpa using hne'⟩
  rw [hdiag]

private lemma not_isBridge_sup_fromEdgeSet_of_mem_edges {V : Type*}
    {T₁ : SimpleGraph V} {u v u' v' : V} (huv₁ : T₁.Adj u v) (hne' : u' ≠ v')
    (hnadj₁ : ¬ T₁.Adj u' v') {p : T₁.Walk u' v'} (hp : p.IsPath)
    (hep : s(u, v) ∈ p.edges) :
    ¬ (T₁ ⊔ fromEdgeSet {s(u', v')}).IsBridge s(u, v) := by
  let G' := T₁ ⊔ fromEdgeSet {s(u', v')}
  rw [isBridge_iff_forall_cycle_notMem (Or.inl huv₁)]
  intro hcyc
  let p' : G'.Walk u' v' := p.map (.ofLE le_sup_left)
  have hp' : p'.IsPath := hp.mapLe le_sup_left
  have huv'_G' : G'.Adj u' v' := Or.inr (by
    simp only [fromEdgeSet_adj, Set.mem_singleton_iff, ne_eq, hne',
      not_false_eq_true, and_self])
  have hnotmem : s(v', u') ∉ p'.edges := by
    rw [Sym2.eq_swap, p.edges_mapLe_eq_edges le_sup_left]
    intro hmem
    exact hnadj₁ (p.adj_of_mem_edges hmem)
  have hc : (Walk.cons huv'_G'.symm p').IsCycle :=
    Path.cons_isCycle ⟨p', hp'⟩ huv'_G'.symm hnotmem
  refine hcyc (Walk.cons huv'_G'.symm p') hc ?_
  simp [p', p.edges_mapLe_eq_edges le_sup_left, hep]

/-- **Single-edge spanning tree exchange**: given two distinct spanning trees `T₁ ≠ T₂` of a finite
graph `G`, there is a spanning tree `T'` of `G` differing from `T₁` by one edge exchange
(`|E(T₁) ∆ E(T')| = 2`) with `|E(T') \ E(T₂)| + 1 = |E(T₁) \ E(T₂)|`. -/
theorem exists_spanningTree_exchange {V : Type*} [Finite V] {G T₁ T₂ : SimpleGraph V}
    (hT₁G : T₁ ≤ G) (hT₁ : T₁.IsTree) (hT₂G : T₂ ≤ G) (hT₂ : T₂.IsTree) (hne : T₁ ≠ T₂) :
    ∃ T' : SimpleGraph V, T' ≤ G ∧ T'.IsTree ∧
      (T₁.edgeSet ∆ T'.edgeSet).ncard = 2 ∧
      (T'.edgeSet \ T₂.edgeSet).ncard + 1 = (T₁.edgeSet \ T₂.edgeSet).ncard := by
  -- Step 1: pick an edge `s(u', v') ∈ E(T₂) \ E(T₁)` and an edge `s(u, v)` on the `T₁`-path
  -- from `u'` to `v'` that lies outside `E(T₂)`.
  have hex : ∃ u' v' : V, T₂.Adj u' v' ∧ ¬ T₁.Adj u' v' := by
    by_contra! h
    exact hne (eq_of_isTree_of_le hT₁ hT₂ (le_iff_adj.mpr h))
  obtain ⟨u', v', huv', hnadj₁⟩ := hex
  obtain ⟨p, hp⟩ := hT₁.connected.exists_isPath u' v'
  obtain ⟨e, hep, he₂⟩ := exists_mem_edges_notMem_edgeSet hT₂ huv' hnadj₁ p hp
  -- Step 2: insert `s(u', v')` into `T₁` and delete `s(u, v)` to form `T'`.
  induction e using Sym2.ind with
  | _ u v =>
    have huv₁ : T₁.Adj u v := p.adj_of_mem_edges hep
    let G' := T₁ ⊔ fromEdgeSet {s(u', v')}
    let T' := G'.deleteEdges {s(u, v)}
    have hG'_conn : G'.Connected := hT₁.connected.mono le_sup_left
    have hnbridge : ¬ G'.IsBridge s(u, v) :=
      not_isBridge_sup_fromEdgeSet_of_mem_edges huv₁ huv'.ne hnadj₁ hp hep
    have hT'_conn : T'.Connected :=
      hG'_conn.preconnected.connected_deleteEdges_of_not_isBridge hnbridge
    have hT'_edges : T'.edgeSet = (T₁.edgeSet ∪ {s(u', v')}) \ {s(u, v)} :=
      edgeSet_exchange huv'.ne
    have haA : s(u, v) ∈ T₁.edgeSet := by simpa using huv₁
    have haB : s(u, v) ∉ T₂.edgeSet := he₂
    have hbA : s(u', v') ∉ T₁.edgeSet := by simpa using hnadj₁
    have hbB : s(u', v') ∈ T₂.edgeSet := by simpa using huv'
    -- Step 3: verify `T' ≤ G`, `T'.IsTree`, symmetric difference `2`, and edge-difference descent.
    have hT'G : T' ≤ G := by
      refine le_trans (G'.deleteEdges_le _) (sup_le hT₁G ?_)
      rw [fromEdgeSet_le]
      intro x hx
      exact hx.1 ▸ edgeSet_mono hT₂G hbB
    have hT'_tree : T'.IsTree := by
      rw [isTree_iff_connected_and_card]
      refine ⟨hT'_conn, ?_⟩
      have hcard₁ := (isTree_iff_connected_and_card.mp hT₁).2
      have hncard := exchange_ncard_eq haA hbA
      rw [← hT'_edges, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hncard
      omega
    refine ⟨T', hT'G, hT'_tree, ?_, ?_⟩
    · rw [hT'_edges]
      exact exchange_symmDiff_ncard haA hbA
    · rw [hT'_edges]
      exact exchange_diff_ncard_add_one haA haB hbB

/-- Any two spanning trees `T₁, T₂` of a finite graph `G` are reachable from each other in
`PaperLib.SimpleGraph.spanningTreeExchangeGraph G` at distance at most `|E(T₁) \ E(T₂)|`. -/
theorem spanningTreeExchangeGraph_reachable_and_dist_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (T₁ T₂ : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) :
    (spanningTreeExchangeGraph G).Reachable T₁ T₂ ∧
      (spanningTreeExchangeGraph G).dist T₁ T₂ ≤ (T₁.1.edgeSet \ T₂.1.edgeSet).ncard := by
  suffices h : ∀ (k : ℕ) (T₁ T₂ : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}),
      (T₁.1.edgeSet \ T₂.1.edgeSet).ncard = k →
      (spanningTreeExchangeGraph G).Reachable T₁ T₂ ∧
        (spanningTreeExchangeGraph G).dist T₁ T₂ ≤ k from h _ T₁ T₂ rfl
  intro k
  induction k with
  | zero =>
    intro T₁ T₂ hk
    have hsub : T₁.1 ≤ T₂.1 := by
      rw [← edgeSet_subset_edgeSet, ← Set.sdiff_eq_empty]
      exact (Set.ncard_eq_zero (s := T₁.1.edgeSet \ T₂.1.edgeSet)).mp hk
    have heq : T₁ = T₂ := Subtype.ext (eq_of_isTree_of_le T₂.2.2 T₁.2.2 hsub).symm
    subst heq
    exact ⟨Reachable.refl _, by simp⟩
  | succ k ih =>
    intro T₁ T₂ hk
    have hne : T₁.1 ≠ T₂.1 := by
      intro h
      rw [h, Set.sdiff_self, Set.ncard_empty] at hk
      omega
    obtain ⟨T'_graph, hT'G, hT'_tree, hadj, hdiff⟩ :=
      exists_spanningTree_exchange T₁.2.1 T₁.2.2 T₂.2.1 T₂.2.2 hne
    let T' : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨T'_graph, hT'G, hT'_tree⟩
    have hadj_H : (spanningTreeExchangeGraph G).Adj T₁ T' := hadj
    have hk' : (T'.1.edgeSet \ T₂.1.edgeSet).ncard = k := by
      change (T'_graph.edgeSet \ T₂.1.edgeSet).ncard = k
      omega
    obtain ⟨hr, hd⟩ := ih T' T₂ hk'
    have hr₁ : (spanningTreeExchangeGraph G).Reachable T₁ T' := hadj_H.reachable
    have hd₁ : (spanningTreeExchangeGraph G).dist T₁ T' = 1 := dist_eq_one_iff_adj.mpr hadj_H
    refine ⟨hr₁.trans hr, ?_⟩
    have htri := hr₁.dist_triangle_left T₂
    omega

/-- The spanning tree exchange graph of a finite connected graph is connected. -/
theorem spanningTreeExchangeGraph_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : (spanningTreeExchangeGraph G).Connected := by
  obtain ⟨T₀, hT₀G, hT₀_tree⟩ := hG.exists_isTree_le
  have : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨T₀, hT₀G, hT₀_tree⟩⟩
  exact ⟨fun T₁ T₂ ↦ (spanningTreeExchangeGraph_reachable_and_dist_le G T₁ T₂).1⟩

/-- The diameter of the spanning tree exchange graph of a finite connected graph of order `n` is
at most `n - 1`. -/
theorem spanningTreeExchangeGraph_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : (spanningTreeExchangeGraph G).diam ≤ Fintype.card V - 1 := by
  have hconn := spanningTreeExchangeGraph_connected hG
  have : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := hconn.nonempty
  obtain ⟨T₁, T₂, hdiam⟩ := exists_dist_eq_diam (G := spanningTreeExchangeGraph G)
  rw [← hdiam]
  have hd := (spanningTreeExchangeGraph_reachable_and_dist_le G T₁ T₂).2
  refine le_trans hd ?_
  have hle : (T₁.1.edgeSet \ T₂.1.edgeSet).ncard ≤ T₁.1.edgeSet.ncard :=
    Set.ncard_le_ncard Set.sdiff_subset
  have hcard := (isTree_iff_connected_and_card.mp T₁.2.2).2
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Nat.sub_add_cancel hpos] at hcard
  exact le_trans hle (Nat.add_right_cancel hcard).le

/-! ### Positive and negative witnesses on `K₃` -/

private def path012 : SimpleGraph (Fin 3) :=
  fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}

private def path021 : SimpleGraph (Fin 3) :=
  fromEdgeSet {s((0 : Fin 3), 2), s(2, 1)}

private lemma fromEdgeSet_pair_edgeSet_fin3 {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) :
    (fromEdgeSet {s(a, b), s(b, c)}).edgeSet = {s(a, b), s(b, c)} := by
  ext e
  simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.mem_diagSet]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl, by simpa using hab⟩
  · exact ⟨Or.inr rfl, by simpa using hbc⟩

private lemma isTree_fromEdgeSet_pair_fin3 {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (fromEdgeSet {s(a, b), s(b, c)}).IsTree := by
  rw [isTree_iff_connected_and_card]
  have hadj₁ : (fromEdgeSet {s(a, b), s(b, c)}).Adj a b := by simp [hab]
  have hadj₂ : (fromEdgeSet {s(a, b), s(b, c)}).Adj b c := by simp [hbc]
  have hcard3 : ({a, b, c} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hbc
    · simp [hab, hac]
  have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard3)
  have hreach : ∀ x : Fin 3, (fromEdgeSet {s(a, b), s(b, c)}).Reachable b x := by
    intro x
    have hx : x ∈ ({a, b, c} : Finset (Fin 3)) := huniv.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hadj₁.symm.reachable
    · exact Reachable.refl _
    · exact hadj₂.reachable
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  have hpair_ne : s(a, b) ≠ s(b, c) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  rw [Nat.card_coe_set_eq, fromEdgeSet_pair_edgeSet_fin3 hab hbc,
    Set.ncard_pair hpair_ne, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma path012_edgeSet : path012.edgeSet = {s((0 : Fin 3), 1), s(1, 2)} :=
  fromEdgeSet_pair_edgeSet_fin3 (by decide) (by decide)

private lemma path021_edgeSet : path021.edgeSet = {s((0 : Fin 3), 2), s(2, 1)} :=
  fromEdgeSet_pair_edgeSet_fin3 (by decide) (by decide)

private lemma path012_isTree : path012.IsTree :=
  isTree_fromEdgeSet_pair_fin3 (by decide) (by decide) (by decide)

private lemma path021_isTree : path021.IsTree :=
  isTree_fromEdgeSet_pair_fin3 (by decide) (by decide) (by decide)

/-- Explicit positive and negative adjacency witness for
`PaperLib.SimpleGraph.spanningTreeExchangeGraph` on `K₃`: there exist two distinct adjacent
spanning trees `T₁ ≠ T₂` (paths `0-1-2` and `0-2-1`) with `T₁` not adjacent to itself. -/
theorem spanningTreeExchangeGraph_top_fin3_nontrivial :
    let H := spanningTreeExchangeGraph (⊤ : SimpleGraph (Fin 3))
    ∃ T₁ T₂ : {T : SimpleGraph (Fin 3) // T ≤ ⊤ ∧ T.IsTree},
      T₁ ≠ T₂ ∧ H.Adj T₁ T₂ ∧ ¬ H.Adj T₁ T₁ := by
  let T₁ : {T : SimpleGraph (Fin 3) // T ≤ ⊤ ∧ T.IsTree} := ⟨path012, le_top, path012_isTree⟩
  let T₂ : {T : SimpleGraph (Fin 3) // T ≤ ⊤ ∧ T.IsTree} := ⟨path021, le_top, path021_isTree⟩
  have hadj : (spanningTreeExchangeGraph (⊤ : SimpleGraph (Fin 3))).Adj T₁ T₂ := by
    rw [spanningTreeExchangeGraph_adj]
    change (path012.edgeSet ∆ path021.edgeSet).ncard = 2
    rw [path012_edgeSet, path021_edgeSet]
    have hsd : ({s((0 : Fin 3), 1), s(1, 2)} : Set (Sym2 (Fin 3))) ∆
        {s((0 : Fin 3), 2), s(2, 1)} = {s((0 : Fin 3), 1), s(0, 2)} := by
      rw [Sym2.eq_swap (a := 2) (b := 1)]
      ext e
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl | rfl, h⟩ | ⟨rfl | rfl, h⟩)
        · exact Or.inl rfl
        · exact absurd (Or.inr rfl) h
        · exact Or.inr rfl
        · exact absurd (Or.inr rfl) h
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, by decide⟩
        · exact Or.inr ⟨Or.inl rfl, by decide⟩
    rw [hsd, Set.ncard_pair (by decide)]
  exact ⟨T₁, T₂,
    fun h ↦ (spanningTreeExchangeGraph (⊤ : SimpleGraph (Fin 3))).loopless.irrefl T₁ (h ▸ hadj),
    hadj, (spanningTreeExchangeGraph (⊤ : SimpleGraph (Fin 3))).loopless.irrefl T₁⟩

end PaperLib.SimpleGraph
