module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Completely Independent Spanning Trees and Hasunuma's Characterization

This module develops the theory of completely independent spanning trees (CIST) on simple graphs
`G : SimpleGraph V`, Hasunuma's internal-vertex characterization across arbitrary vertex types and
its finite degree specialization, monotonicity and edge-counting obstructions, small-order
benchmarks, and spanning-tree synthesis from pairwise separated connected dominating cores:

1. **Openly disjoint walks** (`PaperLib.SimpleGraph.Walk.OpenlyDisjoint`): pairs of `(u, v)`-walks
   that are both internally vertex-disjoint (`SimpleGraph.Walk.InternallyDisjoint`) and
   edge-disjoint.
2. **Internal vertices, leaves, and leaf-covering** (`PaperLib.SimpleGraph.IsInternalVertex`,
   `PaperLib.SimpleGraph.IsLeafVertex`, `PaperLib.SimpleGraph.CoversLeaf`): vertices with at least
   two distinct neighbors, their complement, and the leaf-covering incidence relation, together with
   finite degree characterizations (`1 < T.degree x` and `T.degree x ≤ 1`).
3. **Completely independent spanning trees and Hasunuma's theorem**
   (`PaperLib.SimpleGraph.AreCIST`, `PaperLib.SimpleGraph.HasCIST`,
   `PaperLib.SimpleGraph.areCIST_iff_edgeDisjoint_and_subsingleton_internal`,
   `PaperLib.SimpleGraph.areCIST_iff_edgeDisjoint_and_atMostOne_degree_gt_one`): equivalence between
   pairwise open disjointness of unique tree paths and pairwise edge-disjointness combined with
   each vertex being internal in at most one tree.
4. **Basic properties, counting bounds, and benchmarks** (`PaperLib.SimpleGraph.hasCIST_zero`,
   `PaperLib.SimpleGraph.Connected.hasCIST_one`, `PaperLib.SimpleGraph.AreCIST.mono`,
   `PaperLib.SimpleGraph.HasCIST.mono`, `PaperLib.SimpleGraph.HasCIST.of_le`,
   `PaperLib.SimpleGraph.Iso.hasCIST_iff`,
   `PaperLib.SimpleGraph.HasCIST.mul_pred_card_le_ncard_edgeSet`,
   `PaperLib.SimpleGraph.HasCIST.two_mul_le_card`,
   `PaperLib.SimpleGraph.hasCIST_top_fin_four_two`,
   `PaperLib.SimpleGraph.not_hasCIST_cycleGraph_four_two`).
5. **Core-augmentation synthesis** (`PaperLib.SimpleGraph.bipartiteEdges`,
   `PaperLib.SimpleGraph.HasDisjointBicover`,
   `PaperLib.SimpleGraph.hasCIST_of_pairwise_hasDisjointBicover`,
   `PaperLib.SimpleGraph.hasDisjointBicover_of_completeBetween`,
   `PaperLib.SimpleGraph.hasDisjointBicover_of_ncard_ge_two_of_completeBetween`): extending
   pairwise disjoint connected dominating sets equipped with edge-disjoint bipartite bi-covers to
   `k` completely independent spanning trees.

## Main definitions

- `PaperLib.SimpleGraph.Walk.OpenlyDisjoint`
- `PaperLib.SimpleGraph.IsInternalVertex`, `PaperLib.SimpleGraph.IsLeafVertex`,
  `PaperLib.SimpleGraph.CoversLeaf`
- `PaperLib.SimpleGraph.AreCIST`, `PaperLib.SimpleGraph.HasCIST`
- `PaperLib.SimpleGraph.bipartiteEdges`, `PaperLib.SimpleGraph.HasDisjointBicover`

## Main results

- `PaperLib.SimpleGraph.Walk.openlyDisjoint_def`, `PaperLib.SimpleGraph.Walk.openlyDisjoint_iff`,
  `PaperLib.SimpleGraph.Walk.OpenlyDisjoint.internallyDisjoint`,
  `PaperLib.SimpleGraph.Walk.OpenlyDisjoint.disjoint_edges`,
  `PaperLib.SimpleGraph.Walk.OpenlyDisjoint.symm`,
  `PaperLib.SimpleGraph.Walk.openlyDisjoint_comm`,
  `PaperLib.SimpleGraph.Walk.openlyDisjoint_nil_left`,
  `PaperLib.SimpleGraph.Walk.openlyDisjoint_nil_right`
- `PaperLib.SimpleGraph.isInternalVertex_iff_one_lt_degree`,
  `PaperLib.SimpleGraph.isLeafVertex_iff_degree_le_one`,
  `PaperLib.SimpleGraph.AreCIST.isSpanningTree`
- `PaperLib.SimpleGraph.areCIST_iff_edgeDisjoint_and_subsingleton_internal`,
  `PaperLib.SimpleGraph.areCIST_iff_edgeDisjoint_and_atMostOne_degree_gt_one`
- `PaperLib.SimpleGraph.hasCIST_zero`, `PaperLib.SimpleGraph.Connected.hasCIST_one`,
  `PaperLib.SimpleGraph.AreCIST.mono`, `PaperLib.SimpleGraph.HasCIST.mono`,
  `PaperLib.SimpleGraph.HasCIST.of_le`, `PaperLib.SimpleGraph.Iso.hasCIST_iff`,
  `PaperLib.SimpleGraph.HasCIST.mul_pred_card_le_ncard_edgeSet`,
  `PaperLib.SimpleGraph.HasCIST.two_mul_le_card`,
  `PaperLib.SimpleGraph.hasCIST_top_fin_four_two`,
  `PaperLib.SimpleGraph.not_hasCIST_cycleGraph_four_two`
- `PaperLib.SimpleGraph.exists_areCIST_of_pairwise_hasDisjointBicover`,
  `PaperLib.SimpleGraph.hasCIST_of_pairwise_hasDisjointBicover`,
  `PaperLib.SimpleGraph.hasDisjointBicover_of_completeBetween`,
  `PaperLib.SimpleGraph.hasDisjointBicover_of_ncard_ge_two_of_completeBetween`

## References

- T. Hasunuma, *Completely independent spanning trees in the underlying graph of a line digraph*,
  Discrete Mathematics 234 (2001), 149–157.
- T. Araki, *Dirac's Condition for Completely Independent Spanning Trees*, Journal of Graph Theory
  77 (2014), 171–179.
- R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Openly Disjoint Walks -/

namespace Walk

section OpenlyDisjoint

variable {V : Type*} {G : SimpleGraph V}

/-- Two `(u, v)`-walks `p` and `q` in `G` are *openly disjoint* if they are both internally
vertex-disjoint (sharing no vertex other than `u` and `v`) and edge-disjoint (sharing no unordered
edge). -/
def OpenlyDisjoint {u v : V} (p q : G.Walk u v) : Prop :=
  p.InternallyDisjoint q ∧ p.edges.Disjoint q.edges

theorem openlyDisjoint_def {u v : V} (p q : G.Walk u v) :
    OpenlyDisjoint p q ↔ p.InternallyDisjoint q ∧ p.edges.Disjoint q.edges :=
  Iff.rfl

@[grind =]
theorem openlyDisjoint_iff {u v : V} {p q : G.Walk u v} :
    OpenlyDisjoint p q ↔ p.InternallyDisjoint q ∧ p.edges.Disjoint q.edges :=
  Iff.rfl

/-- Openly disjoint walks are internally vertex-disjoint. -/
theorem OpenlyDisjoint.internallyDisjoint {u v : V} {p q : G.Walk u v}
    (h : OpenlyDisjoint p q) : p.InternallyDisjoint q :=
  h.1

/-- Openly disjoint walks have disjoint edge lists. -/
theorem OpenlyDisjoint.disjoint_edges {u v : V} {p q : G.Walk u v}
    (h : OpenlyDisjoint p q) : p.edges.Disjoint q.edges :=
  h.2

/-- Symmetry of `PaperLib.SimpleGraph.Walk.OpenlyDisjoint`. -/
theorem OpenlyDisjoint.symm {u v : V} {p q : G.Walk u v}
    (h : OpenlyDisjoint p q) : OpenlyDisjoint q p :=
  ⟨h.1.symm, h.2.symm⟩

/-- Commutativity of `PaperLib.SimpleGraph.Walk.OpenlyDisjoint`. -/
theorem openlyDisjoint_comm {u v : V} {p q : G.Walk u v} :
    OpenlyDisjoint p q ↔ OpenlyDisjoint q p :=
  ⟨.symm, .symm⟩

@[simp]
theorem openlyDisjoint_nil_left {u : V} (p : G.Walk u u) :
    OpenlyDisjoint (_root_.SimpleGraph.Walk.nil : G.Walk u u) p := by
  rw [openlyDisjoint_def, _root_.SimpleGraph.Walk.internallyDisjoint_def]
  refine ⟨fun v hv _ ↦ ?_, by simp⟩
  simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
  exact .inl hv

@[simp]
theorem openlyDisjoint_nil_right {u : V} (p : G.Walk u u) :
    OpenlyDisjoint p (_root_.SimpleGraph.Walk.nil : G.Walk u u) :=
  (openlyDisjoint_nil_left p).symm

private lemma support_mapLe {H G : SimpleGraph V} (hle : H ≤ G) {u v : V} (p : H.Walk u v) :
    (p.mapLe hle).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [_root_.SimpleGraph.Walk.mapLe, ih]

private lemma edges_mapLe {H G : SimpleGraph V} (hle : H ≤ G) {u v : V} (p : H.Walk u v) :
    (p.mapLe hle).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [_root_.SimpleGraph.Walk.mapLe, ih]

private lemma openlyDisjoint_mapLe_iff {H₁ H₂ G : SimpleGraph V} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G)
    {u v : V} {p : H₁.Walk u v} {q : H₂.Walk u v} :
    OpenlyDisjoint (p.mapLe h₁) (q.mapLe h₂) ↔
      (∀ z ∈ p.support, z ∈ q.support → z = u ∨ z = v) ∧ p.edges.Disjoint q.edges := by
  rw [openlyDisjoint_def, _root_.SimpleGraph.Walk.internallyDisjoint_def,
    support_mapLe, support_mapLe, edges_mapLe, edges_mapLe]

end OpenlyDisjoint

end Walk

/-! ### 2. Internal Vertices, Leaves, and Leaf-Covering -/

section InternalLeaf

variable {V : Type*}

/-- A vertex `x` is an *internal vertex* of a graph `T` if `x` has at least two distinct neighbors
in `T`. -/
def IsInternalVertex (T : SimpleGraph V) (x : V) : Prop :=
  ∃ u v : V, u ≠ v ∧ T.Adj x u ∧ T.Adj x v

theorem isInternalVertex_def (T : SimpleGraph V) (x : V) :
    IsInternalVertex T x ↔ ∃ u v : V, u ≠ v ∧ T.Adj x u ∧ T.Adj x v :=
  Iff.rfl

@[grind =]
theorem isInternalVertex_iff {T : SimpleGraph V} {x : V} :
    IsInternalVertex T x ↔ ∃ u v : V, u ≠ v ∧ T.Adj x u ∧ T.Adj x v :=
  Iff.rfl

/-- When the neighbor set of `x` in `T` is finite, `x` is internal in `T` if and only if
`1 < T.degree x`. -/
theorem isInternalVertex_iff_one_lt_degree {T : SimpleGraph V} {x : V}
    [Fintype (T.neighborSet x)] : IsInternalVertex T x ↔ 1 < T.degree x := by
  rw [isInternalVertex_iff, ← T.card_neighborFinset_eq_degree, Finset.one_lt_card]
  simp only [mem_neighborFinset]
  exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨u, hu, v, hv, huv⟩,
    fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, v, huv, hu, hv⟩⟩

/-- A vertex `x` is a *leaf* (non-internal vertex, including isolated vertices on trivial trees)
of `T` if `x` has at most one neighbor in `T`. -/
def IsLeafVertex (T : SimpleGraph V) (x : V) : Prop :=
  ¬ IsInternalVertex T x

theorem isLeafVertex_def (T : SimpleGraph V) (x : V) :
    IsLeafVertex T x ↔ ¬ IsInternalVertex T x :=
  Iff.rfl

@[simp, grind =]
theorem isLeafVertex_iff {T : SimpleGraph V} {x : V} :
    IsLeafVertex T x ↔ ¬ IsInternalVertex T x :=
  Iff.rfl

/-- When the neighbor set of `x` in `T` is finite, `x` is a leaf vertex of `T` if and only if
`T.degree x ≤ 1`. -/
theorem isLeafVertex_iff_degree_le_one {T : SimpleGraph V} {x : V}
    [Fintype (T.neighborSet x)] : IsLeafVertex T x ↔ T.degree x ≤ 1 := by
  rw [isLeafVertex_iff, isInternalVertex_iff_one_lt_degree, not_lt]

/-- Vertex `x` *covers* leaf `y` in `T` if `x` is internal in `T`, `y` is not internal in `T`, and
`x` is adjacent to `y` in `T`. -/
def CoversLeaf (T : SimpleGraph V) (x y : V) : Prop :=
  IsInternalVertex T x ∧ IsLeafVertex T y ∧ T.Adj x y

theorem coversLeaf_def (T : SimpleGraph V) (x y : V) :
    CoversLeaf T x y ↔ IsInternalVertex T x ∧ IsLeafVertex T y ∧ T.Adj x y :=
  Iff.rfl

@[grind =]
theorem coversLeaf_iff {T : SimpleGraph V} {x y : V} :
    CoversLeaf T x y ↔ IsInternalVertex T x ∧ IsLeafVertex T y ∧ T.Adj x y :=
  Iff.rfl

end InternalLeaf

/-! ### 3. Completely Independent Spanning Trees -/

section CISTDefs

variable {V : Type*}

/-- A `k`-tuple `T : Fin k → SimpleGraph V` is a family of *completely independent spanning trees*
(*CIST*) of `G` if each `T i` is a spanning tree of `G` and, for every pair of vertices `x, y : V`
and distinct indices `i ≠ j`, the unique `(x, y)`-paths in `T i` and `T j` are openly disjoint in
`G`. -/
def AreCIST (G : SimpleGraph V) {k : ℕ} (T : Fin k → SimpleGraph V) : Prop :=
  ∃ hspan : ∀ i : Fin k, T i ≤ G ∧ (T i).IsTree,
    ∀ x y : V, Pairwise fun i j : Fin k ↦
      Walk.OpenlyDisjoint (((hspan i).2.uniquePath x y).mapLe (hspan i).1)
        (((hspan j).2.uniquePath x y).mapLe (hspan j).1)

theorem areCIST_def (G : SimpleGraph V) {k : ℕ} (T : Fin k → SimpleGraph V) :
    AreCIST G T ↔
      ∃ hspan : ∀ i : Fin k, T i ≤ G ∧ (T i).IsTree,
        ∀ x y : V, Pairwise fun i j : Fin k ↦
          Walk.OpenlyDisjoint (((hspan i).2.uniquePath x y).mapLe (hspan i).1)
            (((hspan j).2.uniquePath x y).mapLe (hspan j).1) :=
  Iff.rfl

/-- Every member of a CIST family is a spanning subgraph of `G`. -/
theorem AreCIST.le {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCIST G T) (i : Fin k) : T i ≤ G :=
  let ⟨hspan, _⟩ := h; (hspan i).1

/-- Every member of a CIST family is a tree on `V`. -/
theorem AreCIST.isTree {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCIST G T) (i : Fin k) : (T i).IsTree :=
  let ⟨hspan, _⟩ := h; (hspan i).2

/-- The edge set of every member of a CIST family is a spanning tree of `G`. -/
theorem AreCIST.isSpanningTree {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCIST G T) (i : Fin k) : G.IsSpanningTree (T i).edgeSet :=
  isSpanningTree_edgeSet_iff.mpr ⟨h.le i, h.isTree i⟩

/-- Distinct trees in a CIST family have openly disjoint unique paths between every pair of
vertices. -/
theorem AreCIST.openlyDisjoint {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCIST G T) (x y : V) {i j : Fin k} (hij : i ≠ j) :
    Walk.OpenlyDisjoint (((h.isTree i).uniquePath x y).mapLe (h.le i))
      (((h.isTree j).uniquePath x y).mapLe (h.le j)) :=
  let ⟨_, hdisj⟩ := h; hdisj x y hij

/-- A simple graph `G` *admits `k` completely independent spanning trees* (`HasCIST G k`) if there
exists a `k`-tuple `T : Fin k → SimpleGraph V` satisfying `AreCIST G T`. -/
def HasCIST (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V, AreCIST G T

theorem hasCIST_def (G : SimpleGraph V) (k : ℕ) :
    HasCIST G k ↔ ∃ T : Fin k → SimpleGraph V, AreCIST G T :=
  Iff.rfl

@[grind =]
theorem hasCIST_iff {G : SimpleGraph V} {k : ℕ} :
    HasCIST G k ↔ ∃ T : Fin k → SimpleGraph V, AreCIST G T :=
  Iff.rfl

end CISTDefs

/-! ### 4. Hasunuma's Characterization Theorem -/

section Hasunuma

variable {V : Type*}

/-- Every interior vertex of a simple path in `H` has at least two distinct neighbors in `H`. -/
private lemma Walk.IsPath.isInternalVertex_of_mem_support {H : SimpleGraph V} {x y z : V}
    {r : H.Walk x y} (hr : r.IsPath) (hz : z ∈ r.support) (hzx : z ≠ x) (hzy : z ≠ y) :
    IsInternalVertex H z := by
  classical
  let r₁ := r.takeUntil z hz
  let r₂ := r.dropUntil z hz
  have hspec : r₁.append r₂ = r := r.take_spec hz
  have hr_app := (_root_.SimpleGraph.Walk.isPath_append r₁ r₂).mp (hspec ▸ hr)
  have hr₁_not_nil : ¬ r₁.reverse.Nil := by
    rw [_root_.SimpleGraph.Walk.nil_reverse]
    intro hnil
    exact hzx hnil.eq.symm
  have hr₂_not_nil : ¬ r₂.Nil := fun hnil ↦ hzy hnil.eq
  refine ⟨r₁.reverse.snd, r₂.snd, ?_, r₁.reverse.adj_snd hr₁_not_nil, r₂.adj_snd hr₂_not_nil⟩
  intro heq
  have hu : r₁.reverse.snd ∈ r₁.support := by
    have hmem := List.mem_of_mem_tail (r₁.reverse.snd_mem_tail_support hr₁_not_nil)
    rwa [_root_.SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
  have hw : r₂.snd ∈ r₂.support.tail := r₂.snd_mem_tail_support hr₂_not_nil
  exact hr_app.2.2 hu (heq ▸ hw)

/-- In a tree `H`, removing a vertex `x` separates any two distinct neighbors of `x`. -/
private lemma IsTree.not_reachable_induce_compl_singleton_of_adj_ne {H : SimpleGraph V}
    (hH : H.IsTree) {x a₁ a₂ : V} (ha₁ : H.Adj x a₁) (ha₂ : H.Adj x a₂) (hne : a₁ ≠ a₂) :
    ¬ (H.induce ({x}ᶜ : Set V)).Reachable
      ⟨a₁, Set.mem_compl_singleton_iff.mpr ha₁.ne'⟩
      ⟨a₂, Set.mem_compl_singleton_iff.mpr ha₂.ne'⟩ := by
  classical
  rintro ⟨w⟩
  let p := w.toPath.1.map (Embedding.induce ({x}ᶜ : Set V)).toHom
  have hp : p.IsPath := w.toPath.2.map Subtype.val_injective
  let q : H.Walk a₁ a₂ :=
    _root_.SimpleGraph.Walk.cons ha₁.symm
      (_root_.SimpleGraph.Walk.cons ha₂ _root_.SimpleGraph.Walk.nil)
  have hq : q.IsPath := by
    rw [_root_.SimpleGraph.Walk.isPath_def]
    simp [q, ha₁.ne', ha₂.ne, hne]
  have hpq : p = q :=
    (hH.uniquePath_eq_of_isPath hp).trans (hH.uniquePath_eq_of_isPath hq).symm
  have hx_q : x ∈ q.support := by simp [q]
  have hx_not_p : x ∉ p.support := by
    rw [_root_.SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨⟨z, hz⟩, _, hzx⟩
    exact Set.mem_compl_singleton_iff.mp hz hzx
  exact hx_not_p (hpq ▸ hx_q)

/-- If `u` and `v` are separated by deleting `x` from a tree `H`, then `x` lies on the unique path
between `u` and `v` in `H`. -/
private lemma IsTree.mem_uniquePath_support_of_not_reachable_induce_compl_singleton
    {H : SimpleGraph V} (hH : H.IsTree) {x : V} {u v : ({x}ᶜ : Set V)}
    (hsep : ¬ (H.induce ({x}ᶜ : Set V)).Reachable u v) :
    x ∈ (hH.uniquePath u.1 v.1).support := by
  by_contra hx
  apply hsep
  refine ⟨(hH.uniquePath u.1 v.1).induce ({x}ᶜ : Set V) fun z hz ↦ ?_⟩
  exact Set.mem_compl_singleton_iff.mpr fun hzx ↦ hx (hzx ▸ hz)

/-- **Hasunuma's Characterization Theorem**: a `k`-tuple `T` is a family of completely independent
spanning trees of `G` if and only if each `T i` is a spanning tree of `G`, the edge sets
`(T i).edgeSet` are pairwise disjoint, and every vertex `x : V` is internal in at most one `T i`. -/
theorem areCIST_iff_edgeDisjoint_and_subsingleton_internal {G : SimpleGraph V} {k : ℕ}
    {T : Fin k → SimpleGraph V} :
    AreCIST G T ↔
      (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise (fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) ∧
        ∀ x : V, {i : Fin k | IsInternalVertex (T i) x}.Subsingleton := by
  refine ⟨fun h ↦ ⟨fun i ↦ ⟨h.le i, h.isTree i⟩, ?_, ?_⟩, fun ⟨hspan, hedges, hint⟩ ↦ ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hei hej
      have hpi : (h.isTree i).uniquePath u v = hei.toWalk :=
        ((h.isTree i).uniquePath_eq_of_isPath hei.isPath_toWalk).symm
      have hpj : (h.isTree j).uniquePath u v = hej.toWalk :=
        ((h.isTree j).uniquePath_eq_of_isPath hej.isPath_toWalk).symm
      have hdisj := (Walk.openlyDisjoint_mapLe_iff (h.le i) (h.le j)).mp
        (h.openlyDisjoint u v hij) |>.2
      rw [hpi, hpj] at hdisj
      exact hdisj (List.mem_singleton_self _) (List.mem_singleton_self _)
  · intro x i hi j hj
    by_contra hij
    obtain ⟨a₁, a₂, ha_ne, ha₁, ha₂⟩ := hi
    obtain ⟨b₁, b₂, hb_ne, hb₁, hb₂⟩ := hj
    let a₁' : ({x}ᶜ : Set V) := ⟨a₁, Set.mem_compl_singleton_iff.mpr ha₁.ne'⟩
    let a₂' : ({x}ᶜ : Set V) := ⟨a₂, Set.mem_compl_singleton_iff.mpr ha₂.ne'⟩
    let b₁' : ({x}ᶜ : Set V) := ⟨b₁, Set.mem_compl_singleton_iff.mpr hb₁.ne'⟩
    let b₂' : ({x}ᶜ : Set V) := ⟨b₂, Set.mem_compl_singleton_iff.mpr hb₂.ne'⟩
    have hsep_a := IsTree.not_reachable_induce_compl_singleton_of_adj_ne (h.isTree i)
      ha₁ ha₂ ha_ne
    have hsep_b := IsTree.not_reachable_induce_compl_singleton_of_adj_ne (h.isTree j)
      hb₁ hb₂ hb_ne
    have hex : ∃ u v : ({x}ᶜ : Set V),
        ¬ ((T i).induce ({x}ᶜ : Set V)).Reachable u v ∧
          ¬ ((T j).induce ({x}ᶜ : Set V)).Reachable u v := by
      by_cases hrib : ((T i).induce ({x}ᶜ : Set V)).Reachable b₁' b₂'
      · have hex_u : ∃ u : ({x}ᶜ : Set V),
            ¬ ((T i).induce ({x}ᶜ : Set V)).Reachable u b₁' := by
          by_cases hr1 : ((T i).induce ({x}ᶜ : Set V)).Reachable a₁' b₁'
          · exact ⟨a₂', fun hr2 ↦ hsep_a (hr1.trans hr2.symm)⟩
          · exact ⟨a₁', hr1⟩
        obtain ⟨u, hu_b₁⟩ := hex_u
        have hu_b₂ : ¬ ((T i).induce ({x}ᶜ : Set V)).Reachable u b₂' :=
          fun hr ↦ hu_b₁ (hr.trans hrib.symm)
        by_cases hrj : ((T j).induce ({x}ᶜ : Set V)).Reachable u b₁'
        · exact ⟨u, b₂', hu_b₂, fun hrj2 ↦ hsep_b (hrj.symm.trans hrj2)⟩
        · exact ⟨u, b₁', hu_b₁, hrj⟩
      · exact ⟨b₁', b₂', hrib, hsep_b⟩
    obtain ⟨u, v, hsep_i, hsep_j⟩ := hex
    have hxi :=
      IsTree.mem_uniquePath_support_of_not_reachable_induce_compl_singleton (h.isTree i) hsep_i
    have hxj :=
      IsTree.mem_uniquePath_support_of_not_reachable_induce_compl_singleton (h.isTree j) hsep_j
    have hint_uv := (Walk.openlyDisjoint_mapLe_iff (h.le i) (h.le j)).mp
      (h.openlyDisjoint u.1 v.1 hij) |>.1 x hxi hxj
    rcases hint_uv with hxu | hxv
    · exact u.2 hxu.symm
    · exact v.2 hxv.symm
  · refine ⟨hspan, fun x y i j hij ↦ ?_⟩
    dsimp only
    rw [Walk.openlyDisjoint_mapLe_iff]
    refine ⟨fun z hzi hzj ↦ ?_, fun e hei hej ↦ ?_⟩
    · by_contra! hz
      have hzi_int : IsInternalVertex (T i) z :=
        Walk.IsPath.isInternalVertex_of_mem_support
          ((hspan i).2.uniquePath_isPath x y) hzi hz.1 hz.2
      have hzj_int : IsInternalVertex (T j) z :=
        Walk.IsPath.isInternalVertex_of_mem_support
          ((hspan j).2.uniquePath_isPath x y) hzj hz.1 hz.2
      exact hij (hint z hzi_int hzj_int)
    · exact Set.disjoint_left.mp (hedges hij)
        (((hspan i).2.uniquePath x y).edges_subset_edgeSet hei)
        (((hspan j).2.uniquePath x y).edges_subset_edgeSet hej)

/-- **Hasunuma's Characterization Theorem (finite degree form)**: on a finite vertex type `V`, a
`k`-tuple `T` of decidable graphs is a family of completely independent spanning trees of `G` if
and only if each `T i` is a spanning tree of `G`, the trees are pairwise edge-disjoint, and every
vertex `x : V` has `1 < (T i).degree x` for at most one index `i`. -/
theorem areCIST_iff_edgeDisjoint_and_atMostOne_degree_gt_one [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {T : Fin k → SimpleGraph V} [∀ i, DecidableRel (T i).Adj] :
    AreCIST G T ↔
      (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise (fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) ∧
        ∀ x : V, {i : Fin k | 1 < (T i).degree x}.Subsingleton := by
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal]
  simp_rw [isInternalVertex_iff_one_lt_degree]

end Hasunuma

/-! ### 5. Basic Properties, Counting Bounds, and Small-Order Benchmarks -/

section BasicProperties

variable {V W : Type*}

@[simp]
theorem hasCIST_zero (G : SimpleGraph V) : HasCIST G 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩

/-- Every connected simple graph admits `1` completely independent spanning tree. -/
theorem Connected.hasCIST_one {G : SimpleGraph V} (hG : G.Connected) : HasCIST G 1 := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_spanning_tree
  exact ⟨fun _ ↦ T, fun _ ↦ ⟨hTG, hT⟩, fun _ _ i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- Enlarging the ambient graph `G ≤ G'` preserves any CIST family `T`. -/
theorem AreCIST.mono {G G' : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCIST G T) (hGG' : G ≤ G') : AreCIST G' T := by
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal] at h ⊢
  exact ⟨fun i ↦ ⟨(h.1 i).1.trans hGG', (h.1 i).2⟩, h.2⟩

/-- Enlarging the ambient graph `G ≤ G'` preserves existence of `k` CIST. -/
theorem HasCIST.mono {G G' : SimpleGraph V} {k : ℕ} (h : HasCIST G k) (hGG' : G ≤ G') :
    HasCIST G' k :=
  let ⟨T, hT⟩ := h; ⟨T, hT.mono hGG'⟩

/-- Restricting a `k`-tuple of CIST along `Fin.castLE` shows that `HasCIST G k` implies
`HasCIST G ℓ` whenever `ℓ ≤ k`. -/
theorem HasCIST.of_le {G : SimpleGraph V} {k ℓ : ℕ} (h : HasCIST G k) (hℓk : ℓ ≤ k) :
    HasCIST G ℓ := by
  obtain ⟨T, hT⟩ := h
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal] at hT
  refine ⟨fun i ↦ T (Fin.castLE hℓk i), ?_⟩
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal]
  refine ⟨fun i ↦ hT.1 (Fin.castLE hℓk i), ?_, ?_⟩
  · intro i j hij
    exact hT.2.1 ((Fin.castLE_injective hℓk).ne hij)
  · intro x i hi j hj
    exact Fin.castLE_injective hℓk (hT.2.2 x hi hj)

private lemma Iso.areCIST_comap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    {T : Fin k → SimpleGraph W} (hT : AreCIST H T) :
    AreCIST G (fun i ↦ (T i).comap e) := by
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal] at hT ⊢
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun x i hi j hj ↦ ?_⟩
  · refine ⟨fun u v huv ↦ e.map_rel_iff.mp ((hT.1 i).1 huv), ?_⟩
    let ei : (T i).comap e ≃g T i := ⟨e.toEquiv, Iff.rfl⟩
    exact ei.isTree_iff.mpr (hT.1 i).2
  · refine Set.disjoint_left.mpr fun edge hi hj ↦ ?_
    induction edge using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, comap_adj] at hi hj
      exact Set.disjoint_left.mp (hT.2.1 hij) ((T i).mem_edgeSet.mpr hi) ((T j).mem_edgeSet.mpr hj)
  · obtain ⟨u₁, v₁, huv₁, hxu₁, hxv₁⟩ := hi
    obtain ⟨u₂, v₂, huv₂, hxu₂, hxv₂⟩ := hj
    exact hT.2.2 (e x) ⟨e u₁, e v₁, e.injective.ne huv₁, hxu₁, hxv₁⟩
      ⟨e u₂, e v₂, e.injective.ne huv₂, hxu₂, hxv₂⟩

/-- Existence of `k` completely independent spanning trees is invariant under graph isomorphism. -/
theorem Iso.hasCIST_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    HasCIST G k ↔ HasCIST H k :=
  ⟨fun ⟨_, hT⟩ ↦ ⟨_, Iso.areCIST_comap e.symm hT⟩, fun ⟨_, hT⟩ ↦ ⟨_, Iso.areCIST_comap e hT⟩⟩

/-- On a finite nonempty vertex set `V`, any graph `G` admitting `k` CIST has at least
`k * (|V| - 1)` edges. -/
theorem HasCIST.mul_pred_card_le_ncard_edgeSet [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (h : HasCIST G k) : k * (Fintype.card V - 1) ≤ G.edgeSet.ncard := by
  classical
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨T, hT⟩ := h
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal] at hT
  have hsub : (Finset.univ.biUnion fun i : Fin k ↦ (T i).edgeFinset) ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hei⟩ := he
    exact edgeFinset_mono (hT.1 i).1 hei
  have hpdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun i ↦ (T i).edgeFinset := by
    intro i _ j _ hij
    exact Finset.disjoint_coe.mp (by simpa using hT.2.1 hij)
  have hcard : ∀ i : Fin k, (T i).edgeFinset.card = Fintype.card V - 1 := by
    intro i
    have hc := (hT.1 i).2.card_edgeFinset
    omega
  calc
    k * (Fintype.card V - 1)
        = ∑ i : Fin k, (T i).edgeFinset.card := by simp [hcard]
    _ = (Finset.univ.biUnion fun i : Fin k ↦ (T i).edgeFinset).card :=
        (Finset.card_biUnion hpdisj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    _ = G.edgeSet.ncard := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- On a finite vertex set `V` of size at least `2`, admitting `k` CIST forces `2 * k ≤ |V|`. -/
theorem HasCIST.two_mul_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ} (h : HasCIST G k)
    (hV : 2 ≤ Fintype.card V) : 2 * k ≤ Fintype.card V := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htop : HasCIST (⊤ : SimpleGraph V) k := h.mono le_top
  have hle := htop.mul_pred_card_le_ncard_edgeSet
  rw [← (⊤ : SimpleGraph V).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right] at hle
  have hmul : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card V * (Fintype.card V - 1) := by
    have hdiv := Nat.mul_div_le (Fintype.card V * (Fintype.card V - 1)) 2
    omega
  have hsub_pos : 0 < Fintype.card V - 1 := by omega
  exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) hsub_pos

private def k4Perm : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by decide
  right_inv := by decide

private def k4CIST : Fin 2 → SimpleGraph (Fin 4)
  | 0 => pathGraph 4
  | 1 => (pathGraph 4).comap k4Perm

private instance instDecidableRelK4CISTAdj (i : Fin 2) : DecidableRel (k4CIST i).Adj :=
  match i with
  | 0 => inferInstanceAs (DecidableRel (pathGraph 4).Adj)
  | 1 => inferInstanceAs (DecidableRel ((pathGraph 4).comap k4Perm).Adj)

/-- The complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) admits `2` completely independent spanning
trees, realized by the two complementary Hamiltonian `4`-paths `0 - 1 - 2 - 3` and
`1 - 3 - 0 - 2`. -/
theorem hasCIST_top_fin_four_two : HasCIST (⊤ : SimpleGraph (Fin 4)) 2 := by
  refine ⟨k4CIST, ?_⟩
  rw [areCIST_iff_edgeDisjoint_and_atMostOne_degree_gt_one]
  refine ⟨fun i ↦ ⟨le_top, ?_⟩, ?_, ?_⟩
  · fin_cases i
    · exact isTree_pathGraph_add_one 3
    · let e : (pathGraph 4).comap k4Perm ≃g pathGraph 4 := ⟨k4Perm, Iff.rfl⟩
      exact e.isTree_iff.mpr (isTree_pathGraph_add_one 3)
  · have hdisj : ∀ i j : Fin 2, i ≠ j →
        ∀ u v : Fin 4, (k4CIST i).Adj u v → ¬ (k4CIST j).Adj u v := by decide
    refine fun i j hij ↦ Set.disjoint_left.mpr fun edge hei hej ↦ ?_
    induction edge using Sym2.ind with
    | _ u v =>
      exact hdisj i j hij u v ((k4CIST i).mem_edgeSet.mp hei) ((k4CIST j).mem_edgeSet.mp hej)
  · have hdeg : ∀ x : Fin 4, ∀ i j : Fin 2,
        1 < (k4CIST i).degree x → 1 < (k4CIST j).degree x → i = j := by decide
    exact fun x i hi j hj ↦ hdeg x i j hi hj

/-- The four-cycle `cycleGraph 4` does not admit `2` completely independent spanning trees since
`|E(C₄)| = 4 < 6 = 2 * (4 - 1)`. -/
theorem not_hasCIST_cycleGraph_four_two : ¬ HasCIST (cycleGraph 4) 2 := by
  intro h
  have hle := h.mul_pred_card_le_ncard_edgeSet
  have hcard : (cycleGraph 4).edgeSet.ncard = 4 := by
    rw [← (cycleGraph 4).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  rw [Fintype.card_fin, hcard] at hle
  omega

end BasicProperties

/-! ### 6. Spanning-Tree Synthesis from Pairwise Separated Connected Dominating Cores -/

section CoreAugmentation

variable {V : Type*}

/-- The set of edges of `G` with one endpoint in `A` and the other endpoint in `B`. -/
@[expose] def bipartiteEdges (G : SimpleGraph V) (A B : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ x ∈ A, ∃ y ∈ B, e = s(x, y)}

theorem bipartiteEdges_def (G : SimpleGraph V) (A B : Set V) :
    bipartiteEdges G A B = {e ∈ G.edgeSet | ∃ x ∈ A, ∃ y ∈ B, e = s(x, y)} :=
  rfl

@[grind =]
theorem mem_bipartiteEdges_iff {G : SimpleGraph V} {A B : Set V} {e : Sym2 V} :
    e ∈ bipartiteEdges G A B ↔ e ∈ G.edgeSet ∧ ∃ x ∈ A, ∃ y ∈ B, e = s(x, y) :=
  Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.bipartiteEdges` in the two vertex sets `A` and `B`. -/
theorem bipartiteEdges_comm (G : SimpleGraph V) (A B : Set V) :
    bipartiteEdges G A B = bipartiteEdges G B A := by
  ext e
  simp only [mem_bipartiteEdges_iff]
  exact and_congr_right'
    ⟨fun ⟨x, hx, y, hy, he⟩ ↦ ⟨y, hy, x, hx, he.trans Sym2.eq_swap⟩,
      fun ⟨y, hy, x, hx, he⟩ ↦ ⟨x, hx, y, hy, he.trans Sym2.eq_swap⟩⟩

/-- Every bipartite edge between `A` and `B` belongs to `G.edgeSet`. -/
theorem bipartiteEdges_subset_edgeSet (G : SimpleGraph V) (A B : Set V) :
    bipartiteEdges G A B ⊆ G.edgeSet :=
  fun _ h ↦ h.1

/-- Two vertex sets `A, B ⊆ V` admit an *edge-disjoint bipartite bi-cover* in `G` if there exist
disjoint subsets `F₁, F₂ ⊆ bipartiteEdges G A B` such that `F₁` covers every vertex of `B` from `A`
and `F₂` covers every vertex of `A` from `B`. -/
def HasDisjointBicover (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ F₁ F₂ : Set (Sym2 V),
    F₁ ⊆ bipartiteEdges G A B ∧
      F₂ ⊆ bipartiteEdges G A B ∧
      Disjoint F₁ F₂ ∧
      (∀ y ∈ B, ∃ x ∈ A, s(x, y) ∈ F₁) ∧
      (∀ x ∈ A, ∃ y ∈ B, s(x, y) ∈ F₂)

theorem hasDisjointBicover_def (G : SimpleGraph V) (A B : Set V) :
    HasDisjointBicover G A B ↔
      ∃ F₁ F₂ : Set (Sym2 V),
        F₁ ⊆ bipartiteEdges G A B ∧
          F₂ ⊆ bipartiteEdges G A B ∧
          Disjoint F₁ F₂ ∧
          (∀ y ∈ B, ∃ x ∈ A, s(x, y) ∈ F₁) ∧
          (∀ x ∈ A, ∃ y ∈ B, s(x, y) ∈ F₂) :=
  Iff.rfl

@[grind =]
theorem hasDisjointBicover_iff {G : SimpleGraph V} {A B : Set V} :
    HasDisjointBicover G A B ↔
      ∃ F₁ F₂ : Set (Sym2 V),
        F₁ ⊆ bipartiteEdges G A B ∧
          F₂ ⊆ bipartiteEdges G A B ∧
          Disjoint F₁ F₂ ∧
          (∀ y ∈ B, ∃ x ∈ A, s(x, y) ∈ F₁) ∧
          (∀ x ∈ A, ∃ y ∈ B, s(x, y) ∈ F₂) :=
  Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.HasDisjointBicover` under swapping `A` and `B`. -/
theorem HasDisjointBicover.symm {G : SimpleGraph V} {A B : Set V}
    (h : HasDisjointBicover G A B) : HasDisjointBicover G B A := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hdisj, hcovB, hcovA⟩ := h
  refine ⟨F₂, F₁, bipartiteEdges_comm G A B ▸ hF₂, bipartiteEdges_comm G A B ▸ hF₁, hdisj.symm,
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, hmem⟩ := hcovA x hx
    exact ⟨y, hy, Sym2.eq_swap ▸ hmem⟩
  · obtain ⟨x, hx, hmem⟩ := hcovB y hy
    exact ⟨x, hx, Sym2.eq_swap ▸ hmem⟩

/-- Commutativity of `PaperLib.SimpleGraph.HasDisjointBicover`. -/
theorem hasDisjointBicover_comm {G : SimpleGraph V} {A B : Set V} :
    HasDisjointBicover G A B ↔ HasDisjointBicover G B A :=
  ⟨.symm, .symm⟩

/-- Symmetrize upper-triangular bicover witnesses `i < j` to all ordered pairs `i ≠ j`. -/
private lemma exists_symm_bicover_family {G : SimpleGraph V} {k : ℕ} {D : Fin k → Set V}
    (hsep : ∀ ⦃i j : Fin k⦄, i < j → HasDisjointBicover G (D i) (D j)) :
    ∃ F : Fin k → Fin k → Set (Sym2 V),
      (∀ ⦃i j⦄, i ≠ j → F i j ⊆ bipartiteEdges G (D i) (D j)) ∧
        (∀ ⦃i j⦄, i ≠ j → Disjoint (F i j) (F j i)) ∧
        (∀ ⦃i j⦄, i ≠ j → ∀ y ∈ D j, ∃ x ∈ D i, s(x, y) ∈ F i j) := by
  let F₁ : ∀ i j : Fin k, i < j → Set (Sym2 V) :=
    fun i j hij ↦ Classical.choose (hsep hij)
  let F₂ : ∀ i j : Fin k, i < j → Set (Sym2 V) :=
    fun i j hij ↦ Classical.choose (Classical.choose_spec (hsep hij))
  have hspec : ∀ {i j : Fin k} (hij : i < j),
      F₁ i j hij ⊆ bipartiteEdges G (D i) (D j) ∧
        F₂ i j hij ⊆ bipartiteEdges G (D i) (D j) ∧
        Disjoint (F₁ i j hij) (F₂ i j hij) ∧
        (∀ y ∈ D j, ∃ x ∈ D i, s(x, y) ∈ F₁ i j hij) ∧
        (∀ x ∈ D i, ∃ y ∈ D j, s(x, y) ∈ F₂ i j hij) :=
    fun hij ↦ Classical.choose_spec (Classical.choose_spec (hsep hij))
  let F : Fin k → Fin k → Set (Sym2 V) := fun i j ↦
    if hij : i < j then F₁ i j hij
    else if hji : j < i then F₂ j i hji
    else ∅
  refine ⟨F, fun {i j} hne ↦ ?_, fun {i j} hne ↦ ?_, fun {i j} hne y hy ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hij | hji
    · simp only [F, hij, ↓reduceDIte]
      exact (hspec hij).1
    · have hnij : ¬ i < j := asymm hji
      simp only [F, hnij, hji, ↓reduceDIte]
      exact bipartiteEdges_comm G (D j) (D i) ▸ (hspec hji).2.1
  · rcases lt_or_gt_of_ne hne with hij | hji
    · have hnji : ¬ j < i := asymm hij
      simp only [F, hij, hnji, ↓reduceDIte]
      exact (hspec hij).2.2.1
    · have hnij : ¬ i < j := asymm hji
      simp only [F, hnij, hji, ↓reduceDIte]
      exact (hspec hji).2.2.1.symm
  · rcases lt_or_gt_of_ne hne with hij | hji
    · simp only [F, hij, ↓reduceDIte]
      exact (hspec hij).2.2.2.1 y hy
    · have hnij : ¬ i < j := asymm hji
      simp only [F, hnij, hji, ↓reduceDIte]
      obtain ⟨x, hx, hmem⟩ := (hspec hji).2.2.2.2 y hy
      exact ⟨x, hx, Sym2.eq_swap ▸ hmem⟩

/-- Augment a tree `T'` on `S ⊆ V` by attaching every vertex `v ∉ S` as a leaf to a single parent
`p v hv : S`. -/
private def coreAugmentGraph (S : Set V) (T' : SimpleGraph S) (p : ∀ v, v ∉ S → S) :
    SimpleGraph V where
  Adj u v :=
    (∃ (hu : u ∈ S) (hv : v ∈ S), T'.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (∃ hv : v ∉ S, u = (p v hv).1) ∨
      (∃ hu : u ∉ S, v = (p u hu).1)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hv, rfl⟩ | ⟨hu, rfl⟩
    · exact .inl ⟨hv, hu, hadj.symm⟩
    · exact .inr (.inr ⟨hv, rfl⟩)
    · exact .inr (.inl ⟨hu, rfl⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, _, hadj⟩ | ⟨hu, heq⟩ | ⟨hu, heq⟩
    · exact T'.loopless.irrefl ⟨u, hu⟩ hadj
    · exact hu (heq ▸ (p u hu).2)
    · exact hu (heq ▸ (p u hu).2)⟩

private lemma coreAugmentGraph_le {G : SimpleGraph V} {S : Set V} {T' : SimpleGraph S}
    (hT'_le : T' ≤ G.induce S) {p : ∀ v, v ∉ S → S}
    (hp : ∀ v (hv : v ∉ S), G.Adj (p v hv).1 v) :
    coreAugmentGraph S T' p ≤ G := by
  rintro u v (⟨hu, hv, hadj⟩ | ⟨hv, rfl⟩ | ⟨hu, rfl⟩)
  · exact hT'_le hadj
  · exact hp v hv
  · exact (hp u hu).symm

private lemma coreAugmentGraph_adj_of_notMem {S : Set V} {T' : SimpleGraph S}
    {p : ∀ v, v ∉ S → S} {v : V} (hv : v ∉ S) (u : V) :
    (coreAugmentGraph S T' p).Adj v u ↔ u = (p v hv).1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inr (.inr ⟨hv, h⟩)⟩
  rcases h with ⟨hv', _, _⟩ | ⟨hu, heq⟩ | ⟨_, rfl⟩
  · exact absurd hv' hv
  · exact absurd (heq ▸ (p u hu).2) hv
  · rfl

private lemma coreAugmentGraph_isLeafVertex_of_notMem {S : Set V} {T' : SimpleGraph S}
    {p : ∀ v, v ∉ S → S} {v : V} (hv : v ∉ S) :
    IsLeafVertex (coreAugmentGraph S T' p) v := by
  rw [isLeafVertex_iff]
  rintro ⟨u₁, u₂, hne, hu₁, hu₂⟩
  rw [coreAugmentGraph_adj_of_notMem hv] at hu₁ hu₂
  exact hne (hu₁.trans hu₂.symm)

private lemma coreAugmentGraph_isTree [Finite V] {S : Set V} {T' : SimpleGraph S}
    (hT' : T'.IsTree) (p : ∀ v, v ∉ S → S) (r₀ : S) :
    (coreAugmentGraph S T' p).IsTree := by
  let H := coreAugmentGraph S T' p
  let ι : T' →g H := ⟨Subtype.val, fun h ↦ .inl ⟨_, _, h⟩⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨r₀.1, fun v ↦ ?_⟩
    by_cases hv : v ∈ S
    · obtain ⟨w⟩ := hT'.connected.preconnected r₀ ⟨v, hv⟩
      exact ⟨w.map ι⟩
    · obtain ⟨w⟩ := hT'.connected.preconnected r₀ (p v hv)
      exact (w.map ι).reachable.trans ((coreAugmentGraph_adj_of_notMem hv _).mpr rfl).symm.reachable
  · let f₁ : Sym2 S → Sym2 V := Sym2.map Subtype.val
    let f₂ : (Sᶜ : Set V) → Sym2 V := fun v ↦ s((p v.1 v.2).1, v.1)
    have hf₁_inj : Function.Injective f₁ := Sym2.map.injective Subtype.val_injective
    have hf₂_inj : Function.Injective f₂ := by
      intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      apply Subtype.ext
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · dsimp only at h
        exact absurd (h ▸ (p v₁ hv₁).2) hv₂
    have hedges_eq : H.edgeSet = f₁ '' T'.edgeSet ∪ Set.range f₂ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, Set.mem_union, Set.mem_image, Set.mem_range]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨hu, hv, hadj⟩ | ⟨hv, rfl⟩ | ⟨hu, rfl⟩
          · exact .inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩
          · exact .inr ⟨⟨v, hv⟩, rfl⟩
          · exact .inr ⟨⟨u, hu⟩, Sym2.eq_swap⟩
        · rcases h with ⟨e', he', heq⟩ | ⟨⟨w, hw⟩, heq⟩
          · induction e' using Sym2.ind with
            | _ a b =>
              rw [mem_edgeSet] at he'
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact .inl ⟨a.2, b.2, he'⟩
              · exact .inl ⟨b.2, a.2, he'.symm⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inr (.inl ⟨hw, rfl⟩)
            · exact .inr (.inr ⟨hw, rfl⟩)
    have hdisj_edges : Disjoint (f₁ '' T'.edgeSet) (Set.range f₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨e', _, rfl⟩ ⟨⟨w, hw⟩, heq⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rcases Sym2.eq_iff.mp heq.symm with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hw b.2
        · exact hw a.2
    have hncard_H : H.edgeSet.ncard = T'.edgeSet.ncard + Sᶜ.ncard := by
      rw [hedges_eq, Set.ncard_union_eq hdisj_edges, Set.ncard_image_of_injective _ hf₁_inj,
        ← Set.image_univ, Set.ncard_image_of_injective _ hf₂_inj, Set.ncard_univ,
        Nat.card_coe_set_eq]
    have hT'_card : T'.edgeSet.ncard + 1 = S.ncard := by
      have hc := hT'.ncard_edgeSet_add_one
      rwa [Nat.card_coe_set_eq] at hc
    have hpart : S.ncard + Sᶜ.ncard = Nat.card V := by
      rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ]
    rw [Nat.card_coe_set_eq, hncard_H]
    omega

/-- **Spanning-Tree Synthesis from Pairwise Separated Connected Dominating Cores (witness form)**:
given `k ≥ 2` pairwise disjoint connected dominating sets `D i` of a finite simple graph `G` with
pairwise edge-disjoint bipartite bi-covers, `G` admits `k` completely independent spanning trees
`T` such that every vertex outside `D i` is a leaf of `T i`. -/
theorem exists_areCIST_of_pairwise_hasDisjointBicover [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {D : Fin k → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hconn : ∀ i, (G.induce (D i)).Connected)
    (hdom : ∀ i, G.IsDominatingSet (D i))
    (hsep : ∀ ⦃i j : Fin k⦄, i < j → HasDisjointBicover G (D i) (D j)) :
    ∃ T : Fin k → SimpleGraph V,
      AreCIST G T ∧ ∀ i : Fin k, ∀ v ∉ D i, IsLeafVertex (T i) v := by
  classical
  obtain ⟨F, hF_sub, hF_disj, hF_cov⟩ := exists_symm_bicover_family hsep
  let T' : ∀ i : Fin k, SimpleGraph (D i) :=
    fun i ↦ Classical.choose (hconn i).exists_isTree_le
  have hT'_le : ∀ i, T' i ≤ G.induce (D i) :=
    fun i ↦ (Classical.choose_spec (hconn i).exists_isTree_le).1
  have hT'_tree : ∀ i, (T' i).IsTree :=
    fun i ↦ (Classical.choose_spec (hconn i).exists_isTree_le).2
  have hp_ex : ∀ (i : Fin k) (v : V), v ∉ D i →
      ∃ x : D i, G.Adj x.1 v ∧ ∀ j : Fin k, i ≠ j → v ∈ D j → s(x.1, v) ∈ F i j := by
    intro i v hv
    by_cases hex : ∃ j : Fin k, v ∈ D j
    · let j := Classical.choose hex
      have hvj : v ∈ D j := Classical.choose_spec hex
      have hij : i ≠ j := fun h ↦ hv (h ▸ hvj)
      obtain ⟨x, hx, hmem⟩ := hF_cov hij v hvj
      have hadj : G.Adj x v := G.mem_edgeSet.mp ((hF_sub hij hmem).1)
      refine ⟨⟨x, hx⟩, hadj, fun j' _ hvj' ↦ ?_⟩
      have hjj' : j = j' := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hvj hvj'
      exact hjj' ▸ hmem
    · obtain ⟨x, hx, hadj⟩ := (G.isDominatingSet_iff (D i)).mp (hdom i) v hv
      exact ⟨⟨x, hx⟩, hadj.symm, fun j _ hvj ↦ absurd ⟨j, hvj⟩ hex⟩
  let p : ∀ (i : Fin k) (v : V), v ∉ D i → D i :=
    fun i v hv ↦ Classical.choose (hp_ex i v hv)
  have hp_adj : ∀ i v hv, G.Adj (p i v hv).1 v :=
    fun i v hv ↦ (Classical.choose_spec (hp_ex i v hv)).1
  have hp_mem : ∀ {i j : Fin k} (hij : i ≠ j) {v : V} (hv : v ∉ D i) (hvj : v ∈ D j),
      s((p i v hv).1, v) ∈ F i j :=
    fun {i j} hij {v} hv hvj ↦ (Classical.choose_spec (hp_ex i v hv)).2 j hij hvj
  let partner : Fin k → Fin k := fun i ↦
    if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hpartner_ne : ∀ i, i ≠ partner i := by
    intro i h; have hv := congrArg Fin.val h
    by_cases h0 : i.1 = 0
    · simp only [partner, h0, ↓reduceIte] at hv; omega
    · simp only [partner, h0, ↓reduceIte] at hv
  let T : Fin k → SimpleGraph V := fun i ↦ coreAugmentGraph (D i) (T' i) (p i)
  refine ⟨T, ?_, fun i v hv ↦ coreAugmentGraph_isLeafVertex_of_notMem hv⟩
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun x i hi j hj ↦ ?_⟩
  · let w : D (partner i) := Classical.choice (hconn (partner i)).nonempty
    have hw_not_i : w.1 ∉ D i :=
      Set.disjoint_right.mp (hdisj (hpartner_ne i)) w.2
    exact ⟨coreAugmentGraph_le (hT'_le i) (hp_adj i),
      coreAugmentGraph_isTree (hT'_tree i) (p i) (p i w.1 hw_not_i)⟩
  · refine Set.disjoint_left.mpr fun e hei hej ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hei hej
      have hmem_i : u ∈ D i ∨ v ∈ D i := by
        rcases hei with ⟨hu, _, _⟩ | ⟨hv, rfl⟩ | ⟨hu, rfl⟩
        · exact .inl hu
        · exact .inl (p i v hv).2
        · exact .inr (p i u hu).2
      have hcontra : ∀ {a b : V}, (T i).Adj a b → (T j).Adj a b → a ∈ D i → False := by
        intro a b hai haj ha_i
        have ha_not_j : a ∉ D j := Set.disjoint_left.mp (hdisj hij) ha_i
        have hb_eq : b = (p j a ha_not_j).1 :=
          (coreAugmentGraph_adj_of_notMem ha_not_j b).mp haj
        have hb_j : b ∈ D j := hb_eq ▸ (p j a ha_not_j).2
        have hb_not_i : b ∉ D i := Set.disjoint_right.mp (hdisj hij) hb_j
        have ha_eq : a = (p i b hb_not_i).1 :=
          (coreAugmentGraph_adj_of_notMem hb_not_i a).mp hai.symm
        have h1 : s(a, b) ∈ F i j := by
          rw [ha_eq]
          exact hp_mem hij hb_not_i hb_j
        have h2 : s(a, b) ∈ F j i := by
          rw [Sym2.eq_swap, hb_eq]
          exact hp_mem hij.symm ha_not_j ha_i
        exact Set.disjoint_left.mp (hF_disj hij) h1 h2
      rcases hmem_i with hu | hv
      · exact hcontra hei hej hu
      · exact hcontra hei.symm hej.symm hv
  · have hxi : x ∈ D i := by
      by_contra hxn
      exact coreAugmentGraph_isLeafVertex_of_notMem hxn hi
    have hxj : x ∈ D j := by
      by_contra hxn
      exact coreAugmentGraph_isLeafVertex_of_notMem hxn hj
    by_contra hij
    exact Set.disjoint_left.mp (hdisj hij) hxi hxj

/-- **Spanning-Tree Synthesis from Pairwise Separated Connected Dominating Cores**: if a finite
simple graph `G` possesses `k ≥ 2` pairwise disjoint connected dominating sets `D i` such that
every pair `(D i, D j)` with `i < j` admits an edge-disjoint bipartite bi-cover in `G`, then `G`
admits `k` completely independent spanning trees. -/
theorem hasCIST_of_pairwise_hasDisjointBicover [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {D : Fin k → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hconn : ∀ i, (G.induce (D i)).Connected)
    (hdom : ∀ i, G.IsDominatingSet (D i))
    (hsep : ∀ ⦃i j : Fin k⦄, i < j → HasDisjointBicover G (D i) (D j)) :
    HasCIST G k := by
  obtain ⟨T, hT, _⟩ := exists_areCIST_of_pairwise_hasDisjointBicover hk hdisj hconn hdom hsep
  exact ⟨T, hT⟩

/-- Any two disjoint vertex sets `A` and `B`, each containing at least two distinct vertices and
completely joined by edges in `G`, admit an edge-disjoint bipartite bi-cover in `G`. -/
theorem hasDisjointBicover_of_completeBetween {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (hA : ∃ x₁ ∈ A, ∃ x₂ ∈ A, x₁ ≠ x₂)
    (hB : ∃ y₁ ∈ B, ∃ y₂ ∈ B, y₁ ≠ y₂) (hadj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    HasDisjointBicover G A B := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := hA
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := hB
  let F₁ : Set (Sym2 V) := {s(x₁, y₁)} ∪ {e | ∃ y ∈ B, y ≠ y₁ ∧ e = s(x₂, y)}
  let F₂ : Set (Sym2 V) := {s(x₂, y₁)} ∪ {e | ∃ x ∈ A, x ≠ x₂ ∧ e = s(x, y₂)}
  have hinj : ∀ {a a' b b' : V}, a ∈ A → a' ∈ A → b ∈ B → b' ∈ B →
      s(a, b) = s(a', b') → a = a' ∧ b = b' := by
    intro a a' b b' ha ha' hb hb' heq
    rcases Sym2.eq_iff.mp heq with h | ⟨rfl, _⟩
    · exact h
    · exact absurd hb' (Set.disjoint_left.mp hdisj ha)
  refine ⟨F₁, F₂, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e (rfl | ⟨y, hy, _, rfl⟩)
    · exact ⟨G.mem_edgeSet.mpr (hadj x₁ hx₁ y₁ hy₁), x₁, hx₁, y₁, hy₁, rfl⟩
    · exact ⟨G.mem_edgeSet.mpr (hadj x₂ hx₂ y hy), x₂, hx₂, y, hy, rfl⟩
  · rintro e (rfl | ⟨x, hx, _, rfl⟩)
    · exact ⟨G.mem_edgeSet.mpr (hadj x₂ hx₂ y₁ hy₁), x₂, hx₂, y₁, hy₁, rfl⟩
    · exact ⟨G.mem_edgeSet.mpr (hadj x hx y₂ hy₂), x, hx, y₂, hy₂, rfl⟩
  · rw [Set.disjoint_left]
    rintro e (rfl | ⟨y, hy, hy_ne, rfl⟩) (he2 | ⟨x, hx, hx_ne, he2⟩)
    · exact hx12 (hinj hx₁ hx₂ hy₁ hy₁ he2).1
    · exact hy12 (hinj hx₁ hx hy₁ hy₂ he2).2
    · exact hy_ne (hinj hx₂ hx₂ hy hy₁ he2).2
    · exact hx_ne (hinj hx₂ hx hy hy₂ he2).1.symm
  · intro y hy
    by_cases hy_eq : y = y₁
    · exact ⟨x₁, hx₁, .inl (hy_eq ▸ rfl)⟩
    · exact ⟨x₂, hx₂, .inr ⟨y, hy, hy_eq, rfl⟩⟩
  · intro x hx
    by_cases hx_eq : x = x₂
    · exact ⟨y₁, hy₁, .inl (hx_eq ▸ rfl)⟩
    · exact ⟨y₂, hy₂, .inr ⟨x, hx, hx_eq, rfl⟩⟩

/-- Finite cardinality form of `PaperLib.SimpleGraph.hasDisjointBicover_of_completeBetween`: on a
finite vertex type `V`, disjoint sets `A` and `B` with `2 ≤ A.ncard`, `2 ≤ B.ncard`, and all cross
edges present admit an edge-disjoint bipartite bi-cover in `G`. -/
theorem hasDisjointBicover_of_ncard_ge_two_of_completeBetween [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hA : 2 ≤ A.ncard) (hB : 2 ≤ B.ncard)
    (hadj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : HasDisjointBicover G A B := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := (Set.one_lt_ncard (Set.toFinite A)).mp (by omega)
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := (Set.one_lt_ncard (Set.toFinite B)).mp (by omega)
  exact hasDisjointBicover_of_completeBetween hdisj ⟨x₁, hx₁, x₂, hx₂, hx12⟩
    ⟨y₁, hy₁, y₂, hy₂, hy12⟩ hadj

end CoreAugmentation

end PaperLib.SimpleGraph
