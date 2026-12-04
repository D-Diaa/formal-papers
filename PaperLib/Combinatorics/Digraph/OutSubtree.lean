/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite Rooted Out-Subtrees of Directed Graphs

Under standard Lean axioms, this module develops finite rooted out-subtrees (`OutSubtree D r`) of
a directed graph `D : Digraph V`, bridging them with `Digraph.IsBranching` and undirected trees
(`SimpleGraph.Subgraph`, `SimpleGraph.IsTree`), together with descendant/child surgery operations:

1. **Spanning out-subtree extraction**: any finite vertex set `S` containing `r` whose vertices are
   reachable from `r` inside `S` admits a spanning `OutSubtree D r` (`exists_spanning_outSubtree`).
2. **Undirected tree bridge**: on `bidirected G` for an undirected graph `G : SimpleGraph V`,
   finite rooted out-subtrees correspond in both directions to finite connected acyclic subgraphs
   (`OutSubtree.toSimpleSubgraph_isTree`, `exists_outSubtree_of_connected_subgraph`).
3. **Descendant and child surgery**: upward-closed deletion (`OutSubtree.removeUpward`), child
   subtree bundling (`OutSubtree.childBundle`), and full descendant restriction
   (`OutSubtree.subtreeAt`), with pairwise disjointness of distinct children's descendant sets.

## Main definitions

* `PaperLib.Digraph.OutSubtree`: finite out-arborescence subgraph of `D` rooted at `r`.
* `PaperLib.Digraph.OutSubtree.weight`: additive vertex weight `∑ v ∈ T.verts, c v`.
* `PaperLib.Digraph.OutSubtree.descendants`, `PaperLib.Digraph.OutSubtree.children`: descendant
  and child vertex sets in an `OutSubtree`.
* `PaperLib.Digraph.bidirected`: symmetric digraph associated with `G : SimpleGraph V`.
* `PaperLib.Digraph.OutSubtree.removeUpward`, `PaperLib.Digraph.OutSubtree.childBundle`,
  `PaperLib.Digraph.OutSubtree.subtreeAt`: induced out-subtree surgery operations.

## Main results

* `PaperLib.Digraph.OutSubtree.isBranching`: every `OutSubtree` is a `Digraph.IsBranching`.
* `PaperLib.Digraph.exists_spanning_outSubtree`: shortest-distance extraction of a spanning
  `OutSubtree` on any reachable finite vertex subset.
* `PaperLib.Digraph.OutSubtree.toSimpleSubgraph_isTree`,
  `PaperLib.Digraph.exists_outSubtree_of_connected_subgraph`: bidirectional correspondence with
  undirected trees in `SimpleGraph V`.
* `PaperLib.Digraph.OutSubtree.disjoint_descendants_children`,
  `PaperLib.Digraph.OutSubtree.descendants_erase_eq_biUnion_children`: descendant partition across
  children.

## References

* J. Edmonds, *Optimum branchings*, Journal of Research of the National Bureau of Standards **71B**
  (1967), 233–240.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Volume B, Springer, 2003,
  Chapter 52, ISBN 978-3-540-44389-6.

## Tags

digraph, out-tree, arborescence, branching, undirected tree
-/

public section

namespace PaperLib.Digraph

section Core

variable {V : Type*}

/-- A finite **out-subtree** (rooted out-arborescence subgraph) of a digraph `D : Digraph V`
rooted at `r : V`: a finite vertex set `verts` containing `r` together with a subdigraph
`graph ≤ D` supported on `verts` in which `r` has in-degree `0`, every `v ∈ verts \ {r}` has a
unique incoming arc, and every `v ∈ verts` is reachable from `r` along `graph`. -/
@[ext]
structure OutSubtree (D : _root_.Digraph V) (r : V) where
  /-- Finite set of vertices belonging to the out-subtree. -/
  verts : Finset V
  /-- Arc relation of the out-subtree. -/
  graph : _root_.Digraph V
  /-- The root belongs to `verts`. -/
  root_mem : r ∈ verts
  /-- Every arc of `graph` belongs to the ambient digraph `D`. -/
  graph_le : graph ≤ D
  /-- Every arc of `graph` has both endpoints in `verts`. -/
  edge_mem : ∀ ⦃u v : V⦄, graph.Adj u v → u ∈ verts ∧ v ∈ verts
  /-- No arc of `graph` enters the root `r`. -/
  no_in_root : ∀ ⦃u : V⦄, ¬ graph.Adj u r
  /-- Every non-root vertex in `verts` has a unique incoming arc in `graph`. -/
  in_unique : ∀ ⦃v : V⦄, v ∈ verts → v ≠ r → ∃! u : V, graph.Adj u v
  /-- Every vertex in `verts` is reachable from `r` along directed arcs of `graph`. -/
  reachable : ∀ ⦃v : V⦄, v ∈ verts → Relation.ReflTransGen graph.Adj r v

/-- Trivial singleton out-subtree `{r}` with no arcs. -/
def OutSubtree.singleton (D : _root_.Digraph V) (r : V) : OutSubtree D r where
  verts := {r}
  graph := ⊥
  root_mem := Finset.mem_singleton_self r
  graph_le := bot_le
  edge_mem _ _ h := False.elim h
  no_in_root _ h := h
  in_unique _ hv hne := absurd (Finset.mem_singleton.mp hv) hne
  reachable _ hv := (Finset.mem_singleton.mp hv) ▸ Relation.ReflTransGen.refl

instance (D : _root_.Digraph V) (r : V) : Inhabited (OutSubtree D r) :=
  ⟨OutSubtree.singleton D r⟩

@[simp]
theorem OutSubtree.singleton_verts (D : _root_.Digraph V) (r : V) :
    (OutSubtree.singleton D r).verts = {r} := by rfl

/-- Monotonicity of `OutSubtree` in the ambient digraph `D`. -/
def OutSubtree.mono {D D' : _root_.Digraph V} {r : V} (hle : D ≤ D') (T : OutSubtree D r) :
    OutSubtree D' r where
  verts := T.verts
  graph := T.graph
  root_mem := T.root_mem
  graph_le := T.graph_le.trans hle
  edge_mem := T.edge_mem
  no_in_root := T.no_in_root
  in_unique := T.in_unique
  reachable := T.reachable

@[simp]
theorem OutSubtree.mono_verts {D D' : _root_.Digraph V} {r : V} (hle : D ≤ D')
    (T : OutSubtree D r) :
    (T.mono hle).verts = T.verts := by rfl

/-- Additive vertex weight `∑ v ∈ T.verts, c v` of an out-subtree `T`. -/
@[expose]
def OutSubtree.weight {M : Type*} [AddCommMonoid M] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (c : V → M) : M :=
  ∑ v ∈ T.verts, c v

theorem OutSubtree.weight_eq_sum {M : Type*} [AddCommMonoid M] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (c : V → M) :
    T.weight c = ∑ v ∈ T.verts, c v := rfl

@[simp]
theorem OutSubtree.weight_singleton {M : Type*} [AddCommMonoid M] (D : _root_.Digraph V) (r : V)
    (c : V → M) :
    (OutSubtree.singleton D r).weight c = c r := by
  simp [OutSubtree.weight]

theorem OutSubtree.weight_nonneg {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {D : _root_.Digraph V} {r : V} (T : OutSubtree D r) {c : V → M}
    (hc : ∀ v ∈ T.verts, 0 ≤ c v) :
    0 ≤ T.weight c :=
  Finset.sum_nonneg hc

theorem OutSubtree.le_weight_of_mem {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {D : _root_.Digraph V} {r : V} (T : OutSubtree D r) {c : V → M}
    (hc : ∀ u ∈ T.verts, 0 ≤ c u) {v : V} (hv : v ∈ T.verts) :
    c v ≤ T.weight c :=
  Finset.single_le_sum hc hv

/-- Every `OutSubtree` is a global branching (`Digraph.IsBranching`) on `V`. -/
theorem OutSubtree.isBranching {D : _root_.Digraph V} {r : V} (T : OutSubtree D r) :
    T.graph.IsBranching := by
  classical
  have hin : ∀ ⦃u₁ u₂ v : V⦄, T.graph.Adj u₁ v → T.graph.Adj u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    have hv : v ∈ T.verts := (T.edge_mem h1).2
    have hne : v ≠ r := fun h ↦ T.no_in_root (h ▸ h1)
    exact (T.in_unique hv hne).unique h1 h2
  let H : _root_.Digraph {v : V // v ∈ T.verts} :=
    { Adj := fun a b ↦ T.graph.Adj a.1 b.1 }
  have hArb : H.IsOutArborescence ⟨r, T.root_mem⟩ := by
    rw [_root_.Digraph.isOutArborescence_iff]
    refine ⟨fun u hu ↦ T.no_in_root hu, ?_, ?_⟩
    · intro ⟨v, hv⟩ hne
      have hvr : v ≠ r := fun h ↦ hne (Subtype.ext h)
      obtain ⟨u, huv, hu_uniq⟩ := T.in_unique hv hvr
      exact ⟨⟨u, (T.edge_mem huv).1⟩, huv, fun ⟨w, _⟩ hwv ↦ Subtype.ext (hu_uniq w hwv)⟩
    · intro ⟨v, hv⟩
      have hreach := T.reachable hv
      have hlift : ∀ {x y : V} (hx : x ∈ T.verts) (hy : y ∈ T.verts),
          Relation.ReflTransGen T.graph.Adj x y →
          Relation.ReflTransGen H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy hxy
        induction hxy with
        | refl => exact .refl
        | @tail b c _ hbc ih =>
          have hb : b ∈ T.verts := (T.edge_mem hbc).1
          exact (ih hb).tail hbc
      exact hlift T.root_mem hv hreach
  have hB_sub : H.IsBranching := _root_.Digraph.IsBranching.of_isOutArborescence hArb
  refine ⟨hin, fun v hcyc ↦ ?_⟩
  have hv_mem : v ∈ T.verts := by
    rcases hcyc with ⟨hvv⟩ | ⟨_, hzv⟩
    · exact (T.edge_mem hvv).2
    · exact (T.edge_mem hzv).2
  have hlift_tg : ∀ {x y : V} (hx : x ∈ T.verts) (hy : y ∈ T.verts),
      Relation.TransGen T.graph.Adj x y →
      Relation.TransGen H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    induction hxy with
    | single h => exact .single h
    | @tail b c _ hbc ih =>
      have hb : b ∈ T.verts := (T.edge_mem hbc).1
      exact (ih hb).tail hbc
  exact hB_sub.acyclic (hlift_tg hv_mem hv_mem hcyc)

/-- **Spanning Out-Subtree Extraction**: if `S : Finset V` contains `r` and every `v ∈ S` is
reachable from `r` along arcs of `H ≤ D` staying inside `S`, then `H` contains a spanning
`OutSubtree D r` with vertex set `S`. -/
theorem exists_spanning_outSubtree {D H : _root_.Digraph V} {r : V} {S : Finset V}
    (hHD : H ≤ D) (hr : r ∈ S)
    (hreach : ∀ v ∈ S, Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ H.Adj x y) r v) :
    ∃ T : OutSubtree D r, T.verts = S ∧ T.graph ≤ H := by
  classical
  let stepRel : V → V → Prop := fun x y ↦ x ∈ S ∧ y ∈ S ∧ H.Adj x y
  let reachN : ℕ → V → Prop := fun n v ↦
    Nat.rec (motive := fun _ ↦ V → Prop) (fun w ↦ w = r)
      (fun _ prev w ↦ ∃ u, prev u ∧ stepRel u w) n v
  have hreach_of_rtg : ∀ {w : V}, Relation.ReflTransGen stepRel r w → ∃ n : ℕ, reachN n w := by
    intro w hr_w
    induction hr_w with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, b, hn, hbc⟩
  have hreach_exists : ∀ v ∈ S, ∃ n : ℕ, reachN n v := fun v hv ↦ hreach_of_rtg (hreach v hv)
  let dist : ∀ v ∈ S, ℕ := fun v hv ↦ Nat.find (hreach_exists v hv)
  have hdist_pos : ∀ {v : V} (hv : v ∈ S), v ≠ r →
      ∃ u : V, ∃ hu : u ∈ S, H.Adj u v ∧ dist u hu < dist v hv := by
    intro v hv hvr
    have hspec := Nat.find_spec (hreach_exists v hv)
    rcases hk : dist v hv with _ | m
    · dsimp only [dist] at hk
      rw [hk] at hspec
      exact absurd hspec hvr
    · dsimp only [dist] at hk
      rw [hk] at hspec
      obtain ⟨u, hu_m, huS, _, huv⟩ := hspec
      have hm_ge : dist u huS ≤ m := Nat.find_min' (hreach_exists u huS) hu_m
      exact ⟨u, huS, huv, by omega⟩
  let parent : ∀ v : V, v ∈ S → v ≠ r → V :=
    fun v hv hvr ↦ Classical.choose (hdist_pos hv hvr)
  have hparent_spec : ∀ {v : V} (hv : v ∈ S) (hvr : v ≠ r),
      ∃ hu : parent v hv hvr ∈ S,
        H.Adj (parent v hv hvr) v ∧ dist (parent v hv hvr) hu < dist v hv :=
    fun hv hvr ↦ Classical.choose_spec (hdist_pos hv hvr)
  let G_T : _root_.Digraph V :=
    { Adj := fun u v ↦ ∃ hv : v ∈ S, ∃ hvr : v ≠ r, parent v hv hvr = u }
  have hGT_le_H : G_T ≤ H := by
    rintro u v ⟨hv, hvr, rfl⟩
    exact (hparent_spec hv hvr).choose_spec.1
  have hGT_reach : ∀ n : ℕ, ∀ v : V, ∀ hv : v ∈ S, dist v hv ≤ n →
      Relation.ReflTransGen G_T.Adj r v := by
    intro n
    induction n with
    | zero =>
      intro v hv hd0
      have h0 : dist v hv = 0 := Nat.le_zero.mp hd0
      have hv_eq : v = r := by
        have hspec := Nat.find_spec (hreach_exists v hv)
        dsimp only [dist] at h0
        rwa [h0] at hspec
      exact hv_eq ▸ .refl
    | succ m ih =>
      intro v hv hdm
      by_cases hvr : v = r
      · exact hvr ▸ .refl
      · obtain ⟨huS, _, hlt⟩ := hparent_spec hv hvr
        exact (ih (parent v hv hvr) huS (by omega)).tail ⟨hv, hvr, rfl⟩
  refine ⟨{
    verts := S
    graph := G_T
    root_mem := hr
    graph_le := hGT_le_H.trans hHD
    edge_mem := by
      rintro u v ⟨hv, hvr, rfl⟩
      exact ⟨(hparent_spec hv hvr).choose, hv⟩
    no_in_root := by
      rintro u ⟨_, hrr, _⟩
      exact hrr rfl
    in_unique := by
      intro v hv hvr
      refine ⟨parent v hv hvr, ⟨hv, hvr, rfl⟩, ?_⟩
      rintro u ⟨hv', hvr', rfl⟩
      rfl
    reachable := fun v hv ↦ hGT_reach (dist v hv) v hv le_rfl
  }, rfl, hGT_le_H⟩

end Core

section UndirectedBridge

variable {V : Type*}

/-- The symmetric digraph associated with an undirected simple graph `G : SimpleGraph V`, having
directed arcs `(u, v)` and `(v, u)` for every undirected edge `G.Adj u v`. -/
def bidirected (G : SimpleGraph V) : _root_.Digraph V where
  Adj u v := G.Adj u v

@[simp]
theorem bidirected_adj {G : SimpleGraph V} {u v : V} :
    (bidirected G).Adj u v ↔ G.Adj u v := by rfl

/-- Underlying undirected subgraph of `G` determined by `T : OutSubtree (bidirected G) r`. -/
def OutSubtree.toSimpleSubgraph {G : SimpleGraph V} {r : V}
    (T : OutSubtree (bidirected G) r) : G.Subgraph where
  verts := (T.verts : Set V)
  Adj u v := T.graph.Adj u v ∨ T.graph.Adj v u
  adj_sub h := h.elim (fun huv ↦ T.graph_le huv) (fun hvu ↦ (T.graph_le hvu).symm)
  edge_vert h := h.elim (fun huv ↦ (T.edge_mem huv).1) (fun hvu ↦ (T.edge_mem hvu).2)
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp]
theorem OutSubtree.toSimpleSubgraph_verts {G : SimpleGraph V} {r : V}
    (T : OutSubtree (bidirected G) r) :
    T.toSimpleSubgraph.verts = (T.verts : Set V) := by rfl

/-- Every `OutSubtree (bidirected G) r` induces an undirected tree (`SimpleGraph.IsTree`) on its
vertex set. -/
theorem OutSubtree.toSimpleSubgraph_isTree {G : SimpleGraph V} {r : V}
    (T : OutSubtree (bidirected G) r) :
    T.toSimpleSubgraph.coe.IsTree := by
  have hwalk : ∀ {x y : V} (hx : x ∈ T.verts) (hy : y ∈ T.verts),
      Relation.ReflTransGen T.graph.Adj x y →
      T.toSimpleSubgraph.coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    induction hxy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      have hb : b ∈ T.verts := (T.edge_mem hbc).1
      have hadj : T.toSimpleSubgraph.coe.Adj ⟨b, hb⟩ ⟨c, hy⟩ := Or.inl hbc
      exact (ih hb).trans hadj.reachable
  have hne_sub : Nonempty T.toSimpleSubgraph.verts := ⟨⟨r, T.root_mem⟩⟩
  have hconn : T.toSimpleSubgraph.coe.Connected :=
    { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
        (hwalk T.root_mem hu (T.reachable hu)).symm.trans
          (hwalk T.root_mem hv (T.reachable hv)) }
  have hacyc_global : (SimpleGraph.fromRel T.graph.Adj).IsAcyclic :=
    T.isBranching.toSimpleGraph_isAcyclic
  refine ⟨hconn, ?_⟩
  intro u p hp
  let hom : T.toSimpleSubgraph.coe →g SimpleGraph.fromRel T.graph.Adj :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ ⟨Subtype.val_injective.ne hab.ne, hab⟩ }
  exact hacyc_global (p.map hom) (hp.map Subtype.val_injective)

/-- Every finite connected subgraph `H` of `G` containing `r` admits a spanning
`OutSubtree (bidirected G) r` on the same finite vertex set `S`. -/
theorem exists_outSubtree_of_connected_subgraph {G : SimpleGraph V} {H : G.Subgraph} {r : V}
    {S : Finset V} (hconn : H.Connected) (hverts : (S : Set V) = H.verts) (hr : r ∈ S) :
    ∃ T : OutSubtree (bidirected G) r, T.verts = S := by
  have hrH : r ∈ H.verts := hverts ▸ hr
  have hreach : ∀ v ∈ S,
      Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ (bidirected G).Adj x y) r v := by
    intro v hv
    have hvH : v ∈ H.verts := hverts ▸ hv
    obtain ⟨w⟩ := hconn ⟨r, hrH⟩ ⟨v, hvH⟩
    have hwalk : ∀ {a b : H.verts}, H.coe.Walk a b →
        Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ (bidirected G).Adj x y) a.1 b.1 := by
      intro a b q
      induction q with
      | nil => exact .refl
      | @cons x y z hxy _ ih =>
        have hxS : x.1 ∈ S := by
          have : x.1 ∈ (S : Set V) := hverts.symm ▸ x.2
          exact this
        have hyS : y.1 ∈ S := by
          have : y.1 ∈ (S : Set V) := hverts.symm ▸ y.2
          exact this
        exact Relation.ReflTransGen.head ⟨hxS, hyS, H.adj_sub hxy⟩ ih
    exact hwalk w
  obtain ⟨T, hTverts, _⟩ := exists_spanning_outSubtree le_rfl hr hreach
  exact ⟨T, hTverts⟩

end UndirectedBridge

section SubtreeSurgery

variable {V : Type*}

private lemma transGen_of_adj_of_reflTransGen {R : V → V → Prop} {a b c : V}
    (hab : R a b) (hbc : Relation.ReflTransGen R b c) :
    Relation.TransGen R a c := by
  induction hbc with
  | refl => exact .single hab
  | tail _ hcd ih => exact ih.tail hcd

/-- Set of descendants of `v` in `T`: vertices in `T.verts` reachable from `v` via `T.graph`. -/
noncomputable def OutSubtree.descendants {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (v : V) : Finset V :=
  by
    classical
    exact T.verts.filter fun w ↦ Relation.ReflTransGen T.graph.Adj v w

/-- Direct children of `v` in `T`: vertices `u ∈ T.verts` with `T.graph.Adj v u`. -/
noncomputable def OutSubtree.children {D : _root_.Digraph V} {r : V} (T : OutSubtree D r)
    (v : V) : Finset V :=
  by
    classical
    exact T.verts.filter fun u ↦ T.graph.Adj v u

theorem OutSubtree.mem_descendants_iff {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v w : V} :
    w ∈ T.descendants v ↔ w ∈ T.verts ∧ Relation.ReflTransGen T.graph.Adj v w := by
  classical
  simp [OutSubtree.descendants]

theorem OutSubtree.mem_children_iff {D : _root_.Digraph V} {r : V} (T : OutSubtree D r)
    {v u : V} :
    u ∈ T.children v ↔ T.graph.Adj v u := by
  classical
  simp only [OutSubtree.children, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ (T.edge_mem h).2

theorem OutSubtree.self_mem_descendants {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) :
    v ∈ T.descendants v :=
  (T.mem_descendants_iff).mpr ⟨hv, .refl⟩

theorem OutSubtree.descendants_subset_verts {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (v : V) :
    T.descendants v ⊆ T.verts :=
  fun _ hw ↦ ((T.mem_descendants_iff).mp hw).1

theorem OutSubtree.descendants_root {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) :
    T.descendants r = T.verts := by
  ext w
  rw [T.mem_descendants_iff]
  exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, T.reachable hw⟩⟩

theorem OutSubtree.descendants_upward {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v x y : V} (hx : x ∈ T.descendants v) (hxy : T.graph.Adj x y) :
    y ∈ T.descendants v :=
  (T.mem_descendants_iff).mpr ⟨(T.edge_mem hxy).2, ((T.mem_descendants_iff).mp hx).2.tail hxy⟩

theorem OutSubtree.root_notMem_descendants_of_ne {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hvr : v ≠ r) :
    r ∉ T.descendants v := by
  intro hr_mem
  have hreach := ((T.mem_descendants_iff).mp hr_mem).2
  rcases hreach with _ | ⟨_, hzr⟩
  · exact hvr rfl
  · exact T.no_in_root hzr

theorem OutSubtree.parent_notMem_descendants {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v u : V} (hvu : T.graph.Adj v u) :
    v ∉ T.descendants u := by
  intro hv
  have hreach := ((T.mem_descendants_iff).mp hv).2
  exact T.isBranching.acyclic (transGen_of_adj_of_reflTransGen hvu hreach)

theorem OutSubtree.card_descendants_lt_of_adj {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v u : V} (hvu : T.graph.Adj v u) :
    (T.descendants u).card < (T.descendants v).card := by
  refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨hwT, hreach⟩ := (T.mem_descendants_iff).mp hw
    exact (T.mem_descendants_iff).mpr ⟨hwT, Relation.ReflTransGen.head hvu hreach⟩
  · exact T.parent_notMem_descendants hvu (hsub (T.self_mem_descendants (T.edge_mem hvu).1))

theorem OutSubtree.disjoint_descendants_children {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v u₁ u₂ : V} (hu₁ : T.graph.Adj v u₁) (hu₂ : T.graph.Adj v u₂)
    (hne : u₁ ≠ u₂) :
    Disjoint (T.descendants u₁) (T.descendants u₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have hr₁ := ((T.mem_descendants_iff).mp hw₁).2
  have hr₂ := ((T.mem_descendants_iff).mp hw₂).2
  have hstep : ∀ {z : V}, Relation.ReflTransGen T.graph.Adj u₁ z →
      Relation.ReflTransGen T.graph.Adj u₂ z → False := by
    intro z hz₁
    induction hz₁ with
    | refl =>
      intro hz₂
      cases hz₂ with
      | refl => exact hne rfl
      | @tail y _ hy hyu₁ =>
        have hyv : y = v := T.isBranching.in_unique hyu₁ hu₁
        subst hyv
        exact T.isBranching.acyclic (transGen_of_adj_of_reflTransGen hu₂ hy)
    | @tail b c h_ub hbc ih =>
      intro hc₂
      cases hc₂ with
      | refl =>
        have hbv : b = v := T.isBranching.in_unique hbc hu₂
        subst hbv
        exact T.isBranching.acyclic (transGen_of_adj_of_reflTransGen hu₁ h_ub)
      | @tail d _ hd hdc =>
        have hdb : d = b := T.isBranching.in_unique hdc hbc
        subst hdb
        exact ih hd
  exact hstep hr₁ hr₂

theorem OutSubtree.descendants_erase_eq_biUnion_children [DecidableEq V] {D : _root_.Digraph V}
    {r : V} (T : OutSubtree D r) (v : V) :
    (T.descendants v).erase v = (T.children v).biUnion T.descendants := by
  ext w
  simp only [Finset.mem_erase, T.mem_descendants_iff, Finset.mem_biUnion, T.mem_children_iff]
  constructor
  · rintro ⟨hwv, hwT, hreach⟩
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨u, hvu, huw⟩
    · exact absurd rfl hwv
    · exact ⟨u, hvu, hwT, huw⟩
  · rintro ⟨u, hvu, hwT, huw⟩
    refine ⟨fun h ↦ ?_, hwT, Relation.ReflTransGen.head hvu huw⟩
    subst h
    exact T.parent_notMem_descendants hvu ((T.mem_descendants_iff).mpr ⟨hwT, huw⟩)

/-- Removing an upward-closed vertex set `X` avoiding `r` from `T : OutSubtree D r` produces an
induced `OutSubtree D r` on `T.verts \ X`. -/
def OutSubtree.removeUpward [DecidableEq V] {D : _root_.Digraph V} {r : V} (T : OutSubtree D r)
    (X : Finset V) (hrX : r ∉ X)
    (hup : ∀ ⦃x y : V⦄, x ∈ X → T.graph.Adj x y → y ∈ X) : OutSubtree D r where
  verts := T.verts \ X
  graph := { Adj := fun u v ↦ u ∈ T.verts \ X ∧ v ∈ T.verts \ X ∧ T.graph.Adj u v }
  root_mem := Finset.mem_sdiff.mpr ⟨T.root_mem, hrX⟩
  graph_le _ _ h := T.graph_le h.2.2
  edge_mem _ _ h := ⟨h.1, h.2.1⟩
  no_in_root _ h := T.no_in_root h.2.2
  in_unique := by
    intro v hv hvr
    obtain ⟨hvT, hvX⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, huv, huniq⟩ := T.in_unique hvT hvr
    have huT : u ∈ T.verts := (T.edge_mem huv).1
    have huX : u ∉ X := fun hx ↦ hvX (hup hx huv)
    exact ⟨u, ⟨Finset.mem_sdiff.mpr ⟨huT, huX⟩, hv, huv⟩, fun w hw ↦ huniq w hw.2.2⟩
  reachable := by
    intro v hv
    have hreach := T.reachable (Finset.mem_sdiff.mp hv).1
    have hback : ∀ {x : V}, Relation.ReflTransGen T.graph.Adj r x → x ∈ T.verts \ X →
        Relation.ReflTransGen
          (fun a b ↦ a ∈ T.verts \ X ∧ b ∈ T.verts \ X ∧ T.graph.Adj a b) r x := by
      intro x hrx
      induction hrx with
      | refl => exact fun _ ↦ .refl
      | @tail b c _ hbc ih =>
        intro hc
        obtain ⟨_, hcX⟩ := Finset.mem_sdiff.mp hc
        have hb : b ∈ T.verts \ X :=
          Finset.mem_sdiff.mpr ⟨(T.edge_mem hbc).1, fun hbX ↦ hcX (hup hbX hbc)⟩
        exact (ih hb).tail ⟨hb, hc, hbc⟩
    exact hback hreach hv

/-- Induced out-subtree rooted at `v ∈ T.verts` consisting of `v` and the descendants of a subset
`C` of `T`-children of `v`. -/
noncomputable def OutSubtree.childBundle [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) (C : Finset V)
    (hC : C ⊆ T.children v) : OutSubtree D v where
  verts := insert v (C.biUnion T.descendants)
  graph := { Adj := fun x y ↦ x ∈ insert v (C.biUnion T.descendants) ∧
      y ∈ insert v (C.biUnion T.descendants) ∧ T.graph.Adj x y }
  root_mem := Finset.mem_insert_self v _
  graph_le _ _ h := T.graph_le h.2.2
  edge_mem _ _ h := ⟨h.1, h.2.1⟩
  no_in_root := by
    intro x ⟨hx, _, hxv⟩
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact T.isBranching.loopless x hxv
    · obtain ⟨u, huC, hxu⟩ := Finset.mem_biUnion.mp hxC
      have hvu : T.graph.Adj v u := (T.mem_children_iff).mp (hC huC)
      have hreach := ((T.mem_descendants_iff).mp hxu).2
      exact T.parent_notMem_descendants hvu
        ((T.mem_descendants_iff).mpr ⟨hv, hreach.tail hxv⟩)
  in_unique := by
    intro w hw hwv
    have hwC : w ∈ C.biUnion T.descendants := (Finset.mem_insert.mp hw).resolve_left hwv
    obtain ⟨u, huC, hwu⟩ := Finset.mem_biUnion.mp hwC
    have hvu : T.graph.Adj v u := (T.mem_children_iff).mp (hC huC)
    obtain ⟨_, hreach⟩ := (T.mem_descendants_iff).mp hwu
    cases hreach with
    | refl =>
      refine ⟨v, ⟨Finset.mem_insert_self v _, hw, hvu⟩, fun z hz ↦ ?_⟩
      exact T.isBranching.in_unique hz.2.2 hvu
    | @tail p _ hp hpw =>
      have hp_desc : p ∈ T.descendants u :=
        (T.mem_descendants_iff).mpr ⟨(T.edge_mem hpw).1, hp⟩
      have hp_mem : p ∈ insert v (C.biUnion T.descendants) :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, huC, hp_desc⟩)
      refine ⟨p, ⟨hp_mem, hw, hpw⟩, fun z hz ↦ ?_⟩
      exact T.isBranching.in_unique hz.2.2 hpw
  reachable := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwC
    · exact .refl
    · obtain ⟨u, huC, hwu⟩ := Finset.mem_biUnion.mp hwC
      have hvu : T.graph.Adj v u := (T.mem_children_iff).mp (hC huC)
      have hu_mem : u ∈ insert v (C.biUnion T.descendants) :=
        Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨u, huC, T.self_mem_descendants (T.edge_mem hvu).2⟩)
      have hstep0 :
          Relation.ReflTransGen
            (fun a b ↦ a ∈ insert v (C.biUnion T.descendants) ∧
              b ∈ insert v (C.biUnion T.descendants) ∧ T.graph.Adj a b) v u :=
        Relation.ReflTransGen.single ⟨Finset.mem_insert_self v _, hu_mem, hvu⟩
      have hwalk : ∀ {z : V}, Relation.ReflTransGen T.graph.Adj u z →
          Relation.ReflTransGen
            (fun a b ↦ a ∈ insert v (C.biUnion T.descendants) ∧
              b ∈ insert v (C.biUnion T.descendants) ∧ T.graph.Adj a b) u z := by
        intro z huz
        induction huz with
        | refl => exact .refl
        | @tail a b hab hab_adj ih =>
          have ha_desc : a ∈ T.descendants u :=
            (T.mem_descendants_iff).mpr ⟨(T.edge_mem hab_adj).1, hab⟩
          have hb_desc : b ∈ T.descendants u := T.descendants_upward ha_desc hab_adj
          exact ih.tail ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, huC, ha_desc⟩),
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, huC, hb_desc⟩), hab_adj⟩
      exact hstep0.trans (hwalk ((T.mem_descendants_iff).mp hwu).2)

@[simp]
theorem OutSubtree.childBundle_verts [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) (C : Finset V) (hC : C ⊆ T.children v) :
    (T.childBundle hv C hC).verts = insert v (C.biUnion T.descendants) := by rfl

theorem OutSubtree.childBundle_graph_adj [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) (C : Finset V) (hC : C ⊆ T.children v)
    (x y : V) :
    (T.childBundle hv C hC).graph.Adj x y ↔
      x ∈ insert v (C.biUnion T.descendants) ∧
        y ∈ insert v (C.biUnion T.descendants) ∧ T.graph.Adj x y := by rfl

/-- Full descendant out-subtree of `T` rooted at `v ∈ T.verts`. -/
noncomputable def OutSubtree.subtreeAt {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) : OutSubtree D v where
  verts := T.descendants v
  graph := { Adj := fun x y ↦ x ∈ T.descendants v ∧ y ∈ T.descendants v ∧ T.graph.Adj x y }
  root_mem := T.self_mem_descendants hv
  graph_le _ _ h := T.graph_le h.2.2
  edge_mem _ _ h := ⟨h.1, h.2.1⟩
  no_in_root := by
    intro u ⟨hu_desc, _, huv⟩
    have hreach := ((T.mem_descendants_iff).mp hu_desc).2
    exact T.isBranching.acyclic (transGen_of_adj_of_reflTransGen huv hreach)
  in_unique := by
    intro w hw hwv
    have hreach := ((T.mem_descendants_iff).mp hw).2
    cases hreach with
    | refl => exact absurd rfl hwv
    | @tail p _ hp hpw =>
      have hp_desc : p ∈ T.descendants v :=
        (T.mem_descendants_iff).mpr ⟨(T.edge_mem hpw).1, hp⟩
      exact ⟨p, ⟨hp_desc, hw, hpw⟩, fun z hz ↦ T.isBranching.in_unique hz.2.2 hpw⟩
  reachable := by
    intro w hw
    have hwalk : ∀ {z : V}, Relation.ReflTransGen T.graph.Adj v z →
        Relation.ReflTransGen
          (fun x y ↦ x ∈ T.descendants v ∧ y ∈ T.descendants v ∧ T.graph.Adj x y) v z := by
      intro z hvz
      induction hvz with
      | refl => exact .refl
      | @tail a b hab hab_adj ih =>
        have ha_desc : a ∈ T.descendants v :=
          (T.mem_descendants_iff).mpr ⟨(T.edge_mem hab_adj).1, hab⟩
        have hb_desc : b ∈ T.descendants v := T.descendants_upward ha_desc hab_adj
        exact ih.tail ⟨ha_desc, hb_desc, hab_adj⟩
    exact hwalk ((T.mem_descendants_iff).mp hw).2

@[simp]
theorem OutSubtree.subtreeAt_verts {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) :
    (T.subtreeAt hv).verts = T.descendants v := by rfl

theorem OutSubtree.subtreeAt_graph_adj {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {v : V} (hv : v ∈ T.verts) (x y : V) :
    (T.subtreeAt hv).graph.Adj x y ↔
      x ∈ T.descendants v ∧ y ∈ T.descendants v ∧ T.graph.Adj x y := by rfl

@[simp]
theorem OutSubtree.removeUpward_verts [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (X : Finset V) (hrX : r ∉ X)
    (hup : ∀ ⦃x y : V⦄, x ∈ X → T.graph.Adj x y → y ∈ X) :
    (T.removeUpward X hrX hup).verts = T.verts \ X := by rfl

theorem OutSubtree.removeUpward_graph_adj [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (X : Finset V) (hrX : r ∉ X)
    (hup : ∀ ⦃x y : V⦄, x ∈ X → T.graph.Adj x y → y ∈ X) (x y : V) :
    (T.removeUpward X hrX hup).graph.Adj x y ↔
      x ∈ T.verts \ X ∧ y ∈ T.verts \ X ∧ T.graph.Adj x y := by rfl

/-- Non-degenerate sanity check on a 4-vertex path digraph over `Fin 4`. -/
private theorem path_four_spanning_check :
    let D : _root_.Digraph (Fin 4) := { Adj := fun u v ↦ u.val + 1 = v.val }
    ∃ T : OutSubtree D 0, T.verts = Finset.univ ∧ (T.children 0).card = 1 := by
  let D : _root_.Digraph (Fin 4) := { Adj := fun u v ↦ u.val + 1 = v.val }
  have hreach : ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      Relation.ReflTransGen
        (fun x y : Fin 4 ↦ x ∈ (Finset.univ : Finset (Fin 4)) ∧
          y ∈ (Finset.univ : Finset (Fin 4)) ∧ D.Adj x y) 0 v := by
    intro v _
    rcases v with ⟨_ | _ | _ | _ | k, hk⟩
    · exact .refl
    · exact .single ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
    · exact (Relation.ReflTransGen.single
        (b := (1 : Fin 4)) ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩).tail
        ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
    · exact ((Relation.ReflTransGen.single
        (b := (1 : Fin 4)) ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩).tail
        (c := (2 : Fin 4)) ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩).tail
        ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
    · omega
  obtain ⟨T, hTverts, hTle⟩ :=
    exists_spanning_outSubtree le_rfl (Finset.mem_univ (0 : Fin 4)) hreach
  have h1mem : (1 : Fin 4) ∈ T.verts := hTverts ▸ Finset.mem_univ 1
  obtain ⟨p, hp1, _⟩ := T.in_unique h1mem (by decide)
  have hp0 : p = 0 := by
    have hpD : D.Adj p 1 := hTle hp1
    rcases p with ⟨_ | k, hk⟩
    · rfl
    · dsimp [D] at hpD
      omega
  subst hp0
  have hch : T.children 0 = {1} := by
    ext u
    rw [T.mem_children_iff, Finset.mem_singleton]
    refine ⟨fun h0u ↦ ?_, fun h ↦ h ▸ hp1⟩
    have hD : D.Adj 0 u := hTle h0u
    rcases u with ⟨_ | _ | k, hk⟩
    · dsimp [D] at hD
      omega
    · rfl
    · dsimp [D] at hD
      omega
  exact ⟨T, hTverts, by simp [hch]⟩

end SubtreeSurgery

end PaperLib.Digraph
