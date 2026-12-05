module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Subcubic Tree Layouts, Routed-Edge Congestion, and Steiner Pruning

Building on `PaperLib.Combinatorics.StructuralDecomposition.RankLayout` and
`PaperLib.Combinatorics.SimpleGraph.RootedTree`, this module develops subcubic tree layouts and
routed-edge vertex congestion on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Subcubic tree layouts, tree-path supports, and tree vertex congestion
   (`def:gm_tl_tree_layout`, `prop:gm_tl_basic_properties`)**:
   - Reusing `SimpleGraph.IsSubcubicTree` and `SimpleGraph.treeEdgeSide`, defines
     `SimpleGraph.IsTreeLayout`, `SimpleGraph.treePathSupport`, `SimpleGraph.routedEdgesAt`,
     `SimpleGraph.IsTreeLayoutOfCongestionLe`, `SimpleGraph.HasTreeVertexCongestionLe`, and
     `SimpleGraph.treeVertexCongestion`.
   - Establishes path-support symmetry (`SimpleGraph.mem_treePathSupport_comm`), triangle inclusion
     (`SimpleGraph.mem_treePathSupport_triangle`), tree-edge cut separation
     (`SimpleGraph.IsTree.mem_treePathSupport_of_mem_treeEdgeSide`), unique tree medians
     (`SimpleGraph.IsTree.exists_median_treePathSupport`), path-graph realization on finite vertex
     types (`SimpleGraph.hasTreeVertexCongestionLe_ncard_edgeSet`), spanning-subgraph monotonicity,
     isomorphism invariance, and the universal degree lower bound
     `G.maxDegree ≤ G.treeVertexCongestion` (`SimpleGraph.maxDegree_le_treeVertexCongestion`).
2. **Compact pruned subcubic tree layouts (`thm:gm_tl_pruned_layout`)**:
   - `SimpleGraph.HasTreeVertexCongestionLe.exists_card_le_two_mul_sub_two`,
     `SimpleGraph.HasTreeVertexCongestionLe.exists_card_le_two_mul`, and
     `SimpleGraph.exists_isTreeLayout_treeVertexCongestion_card_le_two_mul`: Steiner leaf deletion
     and degree-`2` series suppression compress any finite subcubic tree layout of congestion at
     most `c` onto at most `max 1 (2 * Fintype.card V - 2) ≤ max 1 (2 * Fintype.card V)` tree
     nodes without increasing congestion.

## Main declarations

* `SimpleGraph.IsTreeLayout`, `SimpleGraph.treePathSupport`, `SimpleGraph.routedEdgesAt`,
  `SimpleGraph.IsTreeLayoutOfCongestionLe`, `SimpleGraph.HasTreeVertexCongestionLe`,
  `SimpleGraph.treeVertexCongestion`.
* `SimpleGraph.mem_treePathSupport_comm`, `SimpleGraph.mem_treePathSupport_triangle`,
  `SimpleGraph.IsTree.mem_treePathSupport_of_mem_treeEdgeSide`,
  `SimpleGraph.IsTree.exists_median_treePathSupport`,
  `SimpleGraph.maxDegree_le_treeVertexCongestion`.
* `SimpleGraph.HasTreeVertexCongestionLe.exists_card_le_two_mul_sub_two`,
  `SimpleGraph.HasTreeVertexCongestionLe.exists_card_le_two_mul`,
  `SimpleGraph.exists_isTreeLayout_treeVertexCongestion_card_le_two_mul`.
-/

public section

namespace SimpleGraph

/-! ### 1. Subcubic Tree Layouts, Tree-Path Supports, and Routed-Edge Congestion -/

section LayoutsAndCongestion

variable {V W I J : Type*}

/-- The vertex type of a subcubic tree is finite. -/
theorem IsSubcubicTree.finite {T : SimpleGraph I} (h : T.IsSubcubicTree) : Finite I :=
  (isSubcubicTree_iff.mp h).1

/-- Every subcubic tree is a tree. -/
theorem IsSubcubicTree.isTree {T : SimpleGraph I} (h : T.IsSubcubicTree) : T.IsTree :=
  (isSubcubicTree_iff.mp h).2.1

/-- Every vertex in a subcubic tree has at most `3` neighbors. -/
theorem IsSubcubicTree.ncard_neighborSet_le_three {T : SimpleGraph I} (h : T.IsSubcubicTree)
    (i : I) : (T.neighborSet i).ncard ≤ 3 :=
  (isSubcubicTree_iff.mp h).2.2 i

/-- Every vertex in a locally finite subcubic tree has degree at most `3`. -/
theorem IsSubcubicTree.degree_le_three {T : SimpleGraph I} [T.LocallyFinite]
    (h : T.IsSubcubicTree) (i : I) : T.degree i ≤ 3 := by
  rw [← ncard_neighborSet]; exact h.ncard_neighborSet_le_three i

private lemma Iso.isSubcubicTree_imp {T : SimpleGraph I} {T' : SimpleGraph J} (e : T ≃g T') :
    T.IsSubcubicTree → T'.IsSubcubicTree := by
  rw [isSubcubicTree_iff, isSubcubicTree_iff]
  rintro ⟨hfin, hT, hdeg⟩
  refine ⟨Finite.of_equiv I e.toEquiv, e.isTree_iff.mp hT, fun j ↦ ?_⟩
  have himg : T'.neighborSet j = e '' T.neighborSet (e.symm j) := by
    ext x; simp only [mem_neighborSet, Set.mem_image]
    refine ⟨fun hadj ↦ ⟨e.symm x, by simpa using e.symm.map_adj_iff.mpr hadj,
      e.apply_symm_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; simpa [e.apply_symm_apply] using e.map_adj_iff.mpr hy
  rw [himg, Set.ncard_image_of_injective _ e.injective]; exact hdeg (e.symm j)

/-- Graph isomorphism invariance of `SimpleGraph.IsSubcubicTree`. -/
theorem Iso.isSubcubicTree_iff {T : SimpleGraph I} {T' : SimpleGraph J} (e : T ≃g T') :
    T.IsSubcubicTree ↔ T'.IsSubcubicTree :=
  ⟨e.isSubcubicTree_imp, e.symm.isSubcubicTree_imp⟩

private lemma ncard_neighborSet_pathGraph_le_two (n : ℕ) (i : Fin (n + 1)) :
    ((pathGraph (n + 1)).neighborSet i).ncard ≤ 2 := by
  let a : Fin (n + 1) := ⟨min n (i.val + 1), by omega⟩
  let b : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have hsub : (pathGraph (n + 1)).neighborSet i ⊆ {a, b} := fun j hj ↦ by
    rw [mem_neighborSet, pathGraph_adj] at hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hj with h1 | h2
    · left; ext; simp [a]; omega
    · right; ext; simp [b]; omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le a {b}).trans (by simp))

/-- Every nonempty path graph `pathGraph (n + 1)` is a subcubic tree. -/
theorem isSubcubicTree_pathGraph_add_one (n : ℕ) : (pathGraph (n + 1)).IsSubcubicTree :=
  isSubcubicTree_iff.mpr ⟨inferInstance, isTree_pathGraph_add_one n, fun i ↦
    (ncard_neighborSet_pathGraph_le_two n i).trans (by omega)⟩

/-- `(T, η)` is a *subcubic tree layout* of `G` if `T` is a subcubic tree and `η : V → I` is
injective. -/
@[nolint unusedArguments]
def IsTreeLayout (_G : SimpleGraph V) (T : SimpleGraph I) (η : V → I) : Prop :=
  T.IsSubcubicTree ∧ Function.Injective η

/-- Characterization of `SimpleGraph.IsTreeLayout` by subcubic treehood and injectivity. -/
@[simp, grind =]
theorem isTreeLayout_iff {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I} :
    G.IsTreeLayout T η ↔ T.IsSubcubicTree ∧ Function.Injective η := by
  unfold IsTreeLayout; rfl

/-- Definitional expansion of `SimpleGraph.IsTreeLayout`. -/
@[nolint unusedArguments]
lemma isTreeLayout_def (G : SimpleGraph V) (T : SimpleGraph I) (η : V → I) :
    G.IsTreeLayout T η = (T.IsSubcubicTree ∧ Function.Injective η) :=
  propext isTreeLayout_iff

/-- The host tree of any tree layout is a subcubic tree. -/
theorem IsTreeLayout.isSubcubicTree {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    (h : G.IsTreeLayout T η) : T.IsSubcubicTree := (isTreeLayout_iff.mp h).1

/-- The host tree of any tree layout is a tree. -/
theorem IsTreeLayout.isTree {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    (h : G.IsTreeLayout T η) : T.IsTree := h.isSubcubicTree.isTree

/-- The vertex placement map `η` of any tree layout is injective. -/
theorem IsTreeLayout.injective {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    (h : G.IsTreeLayout T η) : Function.Injective η := (isTreeLayout_iff.mp h).2

/-- The host index type `I` of any tree layout is finite. -/
theorem IsTreeLayout.finite_index {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    (h : G.IsTreeLayout T η) : Finite I := h.isSubcubicTree.finite

/-- Any graph admitting a subcubic tree layout has a finite vertex type. -/
theorem IsTreeLayout.finite_verts {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    (h : G.IsTreeLayout T η) : Finite V :=
  let _ : Finite I := h.finite_index; Finite.of_injective η h.injective

/-- The vertex support `{w : I | w ∈ (hT.uniquePath u v).support}` of the unique simple path
between `u` and `v` in a tree `T`. -/
def treePathSupport {T : SimpleGraph I} (hT : T.IsTree) (u v : I) : Set I :=
  {w : I | w ∈ (hT.uniquePath u v).support}

/-- Membership characterization for `SimpleGraph.treePathSupport`. -/
@[simp, grind =]
theorem mem_treePathSupport_iff {T : SimpleGraph I} {hT : T.IsTree} {u v w : I} :
    w ∈ treePathSupport hT u v ↔ w ∈ (hT.uniquePath u v).support := by
  unfold treePathSupport; rfl

/-- Definitional expansion of `SimpleGraph.treePathSupport`. -/
lemma treePathSupport_def {T : SimpleGraph I} (hT : T.IsTree) (u v : I) :
    treePathSupport hT u v = {w : I | w ∈ (hT.uniquePath u v).support} :=
  Set.ext fun _ ↦ mem_treePathSupport_iff

/-- The starting vertex `u` belongs to `treePathSupport hT u v`. -/
theorem start_mem_treePathSupport {T : SimpleGraph I} (hT : T.IsTree) (u v : I) :
    u ∈ treePathSupport hT u v :=
  mem_treePathSupport_iff.mpr (hT.uniquePath u v).start_mem_support

/-- The ending vertex `v` belongs to `treePathSupport hT u v`. -/
theorem end_mem_treePathSupport {T : SimpleGraph I} (hT : T.IsTree) (u v : I) :
    v ∈ treePathSupport hT u v :=
  mem_treePathSupport_iff.mpr (hT.uniquePath u v).end_mem_support

/-- The tree-path support between `u` and itself is `{u}`. -/
@[simp]
theorem treePathSupport_self {T : SimpleGraph I} (hT : T.IsTree) (u : I) :
    treePathSupport hT u u = {u} := by ext w; simp

/-- Symmetry of membership in `SimpleGraph.treePathSupport`. -/
theorem mem_treePathSupport_comm {T : SimpleGraph I} (hT : T.IsTree) {u v w : I} :
    w ∈ treePathSupport hT u v ↔ w ∈ treePathSupport hT v u := by
  rw [mem_treePathSupport_iff, mem_treePathSupport_iff, ← hT.uniquePath_reverse u v,
    Walk.support_reverse, List.mem_reverse]

/-- Symmetry of `SimpleGraph.treePathSupport` in its endpoints. -/
theorem treePathSupport_comm {T : SimpleGraph I} (hT : T.IsTree) (u v : I) :
    treePathSupport hT u v = treePathSupport hT v u :=
  Set.ext fun _ ↦ mem_treePathSupport_comm hT

/-- Triangle inclusion for unique tree-path supports: every vertex on the unique path between `u`
and `v` lies on the unique path between `u` and `z` or on the unique path between `z` and `v`. -/
theorem mem_treePathSupport_triangle {T : SimpleGraph I} (hT : T.IsTree) (z : I) {u v w : I}
    (hw : w ∈ treePathSupport hT u v) :
    w ∈ treePathSupport hT u z ∨ w ∈ treePathSupport hT z v := by
  classical
  let q : T.Walk u v := (hT.uniquePath u z).append (hT.uniquePath z v)
  have hq : q.toPath.1 = hT.uniquePath u v := hT.uniquePath_eq_of_isPath q.toPath.2
  have hmem : w ∈ q.support :=
    Walk.support_toPath_subset_support q (by rw [hq]; exact mem_treePathSupport_iff.mp hw)
  rw [mem_treePathSupport_iff, mem_treePathSupport_iff, ← Walk.mem_support_append_iff]
  exact hmem

/-- If `{s, t}` is an edge of a tree `T` separating `u ∈ T.treeEdgeSide s t` from
`v ∈ T.treeEdgeSide t s`, then both `s` and `t` lie on the unique path between `u` and `v`. -/
theorem IsTree.mem_treePathSupport_of_mem_treeEdgeSide {T : SimpleGraph I} (hT : T.IsTree)
    {s t u v : I} (hadj : T.Adj s t) (hu : u ∈ T.treeEdgeSide s t)
    (hv : v ∈ T.treeEdgeSide t s) :
    s ∈ treePathSupport hT u v ∧ t ∈ treePathSupport hT u v := by
  have hnot : ¬ (T.deleteEdges {s(s, t)}).Reachable u v := fun huv ↦
    Set.disjoint_left.mp (hT.disjoint_treeEdgeSide hadj) (hu.trans huv) hv
  have hedges : s(s, t) ∈ (hT.uniquePath u v).edges :=
    (hT.uniquePath u v).mem_edges_of_not_reachable_deleteEdges hnot
  exact ⟨mem_treePathSupport_iff.mpr ((hT.uniquePath u v).fst_mem_support_of_mem_edges hedges),
    mem_treePathSupport_iff.mpr ((hT.uniquePath u v).snd_mem_support_of_mem_edges hedges)⟩

private lemma exists_max_nat_on_nonempty_list {α : Type*} (f : α → ℕ) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun y hy ↦ by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_max_nat_on_nonempty_list f (List.cons_ne_nil b rest)
    by_cases hle : f m ≤ f a
    · exact ⟨a, List.mem_cons_self, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact (hm_max y hy').trans hle⟩
    · exact ⟨m, List.mem_cons_of_mem a hm_mem, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hm_max y hy'⟩

/-- Every triple of vertices `a, b, d` in a tree `T` admits a median vertex `m` lying
simultaneously on the unique paths between `(a, b)`, `(b, d)`, and `(a, d)`. -/
theorem IsTree.exists_median_treePathSupport {T : SimpleGraph I} (hT : T.IsTree) (a b d : I) :
    ∃ m : I, m ∈ treePathSupport hT a b ∧ m ∈ treePathSupport hT b d ∧
      m ∈ treePathSupport hT a d := by
  classical
  let l : List I := (hT.uniquePath a b).support.filter (· ∈ (hT.uniquePath a d).support)
  have ha_mem : a ∈ l :=
    List.mem_filter.mpr ⟨(hT.uniquePath a b).start_mem_support,
      by simp [(hT.uniquePath a d).start_mem_support]⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    exists_max_nat_on_nonempty_list (T.dist a) (List.ne_nil_of_mem ha_mem)
  obtain ⟨hm_ab, hm_ad'⟩ := List.mem_filter.mp hm_mem
  have hm_ad : m ∈ (hT.uniquePath a d).support := by simpa using hm_ad'
  refine ⟨m, mem_treePathSupport_iff.mpr hm_ab, ?_, mem_treePathSupport_iff.mpr hm_ad⟩
  have hinter : ∀ w : I, w ∈ (hT.uniquePath m b).support →
      w ∈ (hT.uniquePath m d).support → w = m := by
    intro w hwb hwd
    have hw_ab : w ∈ (hT.uniquePath a b).support := by
      rw [← hT.uniquePath_append_of_mem_support hm_ab, Walk.mem_support_append_iff]
      exact .inr hwb
    have hw_ad : w ∈ (hT.uniquePath a d).support := by
      rw [← hT.uniquePath_append_of_mem_support hm_ad, Walk.mem_support_append_iff]
      exact .inr hwd
    have hw_l : w ∈ l := List.mem_filter.mpr ⟨hw_ab, by simpa using hw_ad⟩
    have hm_aw : m ∈ (hT.uniquePath a w).support := by
      have hp_aw : ((hT.uniquePath a m).append (hT.uniquePath m w)).IsPath := by
        have hsub :
            ((hT.uniquePath a m).append (hT.uniquePath m w)).append (hT.uniquePath w b) =
              hT.uniquePath a b := by
          rw [← Walk.append_assoc, hT.uniquePath_append_of_mem_support hwb,
            hT.uniquePath_append_of_mem_support hm_ab]
        exact Walk.IsPath.of_append_left (by rw [hsub]; exact hT.uniquePath_isPath a b)
      rw [← hT.uniquePath_eq_of_isPath hp_aw, Walk.mem_support_append_iff]
      exact .inl (hT.uniquePath a m).end_mem_support
    have hdist_eq := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_aw
    have hdist_le := hm_max w hw_l
    have hzero : T.dist m w = 0 := by omega
    exact ((hT.connected m w).dist_eq_zero_iff.mp hzero).symm
  have hp_bd : ((hT.uniquePath b m).append (hT.uniquePath m d)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.Nodup.append (hT.uniquePath_isPath b m).support_nodup
      (hT.uniquePath_isPath m d).support_nodup.tail fun x hx_bm hx_md ↦ ?_
    have hx_mb : x ∈ (hT.uniquePath m b).support := by
      rwa [← hT.uniquePath_reverse b m, Walk.support_reverse, List.mem_reverse]
    have hx_eq : x = m := hinter x hx_mb (List.mem_of_mem_tail hx_md)
    have hnodup := (hT.uniquePath_isPath m d).support_nodup
    cases hp_md : hT.uniquePath m d with
    | nil => rw [hp_md] at hx_md; simp at hx_md
    | cons _ _ =>
      rw [hp_md] at hnodup hx_md
      exact (List.nodup_cons.mp hnodup).1 (hx_eq ▸ hx_md)
  rw [mem_treePathSupport_iff, ← hT.uniquePath_eq_of_isPath hp_bd, Walk.mem_support_append_iff]
  exact .inl (hT.uniquePath b m).end_mem_support

/-- The set of edges `e ∈ G.edgeSet` whose endpoints' images under `η` are joined in `T` by a
unique path passing through `t`. -/
def routedEdgesAt (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree) (η : V → I) (t : I) :
    Set (Sym2 V) :=
  {e : Sym2 V | ∃ u v : V, G.Adj u v ∧ e = s(u, v) ∧ t ∈ treePathSupport hT (η u) (η v)}

/-- Membership characterization for `SimpleGraph.routedEdgesAt`. -/
@[simp, grind =]
theorem mem_routedEdgesAt_iff {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree} {η : V → I}
    {t : I} {e : Sym2 V} :
    e ∈ G.routedEdgesAt hT η t ↔
      ∃ u v : V, G.Adj u v ∧ e = s(u, v) ∧ t ∈ treePathSupport hT (η u) (η v) := by
  unfold routedEdgesAt; rfl

/-- Definitional expansion of `SimpleGraph.routedEdgesAt`. -/
lemma routedEdgesAt_def (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree) (η : V → I)
    (t : I) :
    G.routedEdgesAt hT η t =
      {e : Sym2 V | ∃ u v : V, G.Adj u v ∧ e = s(u, v) ∧ t ∈ treePathSupport hT (η u) (η v)} :=
  Set.ext fun _ ↦ mem_routedEdgesAt_iff

/-- Unordered pair membership characterization for `SimpleGraph.routedEdgesAt`. -/
theorem mk_mem_routedEdgesAt_iff {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree}
    {η : V → I} {t : I} {u v : V} :
    s(u, v) ∈ G.routedEdgesAt hT η t ↔ G.Adj u v ∧ t ∈ treePathSupport hT (η u) (η v) := by
  rw [mem_routedEdgesAt_iff]
  refine ⟨fun ⟨u', v', hadj, heq, ht⟩ ↦ ?_, fun ⟨hadj, ht⟩ ↦ ⟨u, v, hadj, rfl, ht⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hadj, ht⟩
  · exact ⟨hadj.symm, (mem_treePathSupport_comm hT).mp ht⟩

/-- Every routed edge at `t` belongs to `G.edgeSet`. -/
theorem routedEdgesAt_subset_edgeSet (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (η : V → I) (t : I) : G.routedEdgesAt hT η t ⊆ G.edgeSet := by
  intro e he; obtain ⟨u, v, hadj, rfl, -⟩ := mem_routedEdgesAt_iff.mp he; exact hadj

/-- Every edge of `G` incident to `v` is routed through `η v`. -/
theorem incidenceSet_subset_routedEdgesAt (G : SimpleGraph V) {T : SimpleGraph I} (hT : T.IsTree)
    (η : V → I) (v : V) : G.incidenceSet v ⊆ G.routedEdgesAt hT η (η v) := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  rcases G.mk'_mem_incidenceSet_iff.mp he with ⟨hadj, hva | hvb⟩
  · rw [hva]; exact mk_mem_routedEdgesAt_iff.mpr ⟨hadj, start_mem_treePathSupport hT (η a) (η b)⟩
  · rw [hvb]; exact mk_mem_routedEdgesAt_iff.mpr ⟨hadj, end_mem_treePathSupport hT (η a) (η b)⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.routedEdgesAt`. -/
theorem routedEdgesAt_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {T : SimpleGraph I}
    (hT : T.IsTree) (η : V → I) (t : I) :
    G₁.routedEdgesAt hT η t ⊆ G₂.routedEdgesAt hT η t := by
  intro e he
  obtain ⟨u, v, hadj, rfl, ht⟩ := mem_routedEdgesAt_iff.mp he
  exact mk_mem_routedEdgesAt_iff.mpr ⟨hle hadj, ht⟩

/-- The edgeless graph `⊥` routes no edges through any tree node. -/
@[simp]
theorem routedEdgesAt_bot {T : SimpleGraph I} (hT : T.IsTree) (η : V → I) (t : I) :
    (⊥ : SimpleGraph V).routedEdgesAt hT η t = ∅ := by ext e; simp

/-- In any subcubic tree layout `(T, η)` of `G`, the routed-edge set at every node `t : I` is
finite because `V` embeds injectively into the finite index type `I`. -/
theorem IsTreeLayout.finite_routedEdgesAt {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    (h : G.IsTreeLayout T η) (t : I) : (G.routedEdgesAt h.isTree η t).Finite := by
  have : Finite V := h.finite_verts; exact Set.toFinite _

/-- `(T, η)` is a *subcubic tree layout of congestion at most `c`* for `G` if `G.IsTreeLayout T η`
and at every node `t : I` the routed-edge set has cardinality at most `c`. -/
def IsTreeLayoutOfCongestionLe (G : SimpleGraph V) (T : SimpleGraph I) (η : V → I) (c : ℕ) :
    Prop :=
  ∃ h : G.IsTreeLayout T η, ∀ t : I, (G.routedEdgesAt h.isTree η t).ncard ≤ c

/-- Characterization of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
@[simp, grind =]
theorem isTreeLayoutOfCongestionLe_iff {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    {c : ℕ} :
    G.IsTreeLayoutOfCongestionLe T η c ↔
      ∃ h : G.IsTreeLayout T η, ∀ t : I, (G.routedEdgesAt h.isTree η t).ncard ≤ c := by
  unfold IsTreeLayoutOfCongestionLe; rfl

/-- Definitional expansion of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
lemma isTreeLayoutOfCongestionLe_def (G : SimpleGraph V) (T : SimpleGraph I) (η : V → I)
    (c : ℕ) :
    G.IsTreeLayoutOfCongestionLe T η c =
      (∃ h : G.IsTreeLayout T η, ∀ t : I, (G.routedEdgesAt h.isTree η t).ncard ≤ c) :=
  propext isTreeLayoutOfCongestionLe_iff

/-- Underlying subcubic tree layout of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
theorem IsTreeLayoutOfCongestionLe.isTreeLayout {G : SimpleGraph V} {T : SimpleGraph I}
    {η : V → I} {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) : G.IsTreeLayout T η :=
  (isTreeLayoutOfCongestionLe_iff.mp h).1

/-- Underlying subcubic tree of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
theorem IsTreeLayoutOfCongestionLe.isSubcubicTree {G : SimpleGraph V} {T : SimpleGraph I}
    {η : V → I} {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) : T.IsSubcubicTree :=
  h.isTreeLayout.isSubcubicTree

/-- Underlying tree of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
theorem IsTreeLayoutOfCongestionLe.isTree {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) : T.IsTree :=
  h.isTreeLayout.isTree

/-- Injectivity of the placement map in `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
theorem IsTreeLayoutOfCongestionLe.injective {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) : Function.Injective η :=
  h.isTreeLayout.injective

/-- Finiteness of `routedEdgesAt` at every tree node. -/
theorem IsTreeLayoutOfCongestionLe.finite_routedEdgesAt {G : SimpleGraph V} {T : SimpleGraph I}
    {η : V → I} {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) (t : I) :
    (G.routedEdgesAt h.isTree η t).Finite :=
  h.isTreeLayout.finite_routedEdgesAt t

/-- Cardinality bound on `routedEdgesAt` at every tree node. -/
theorem IsTreeLayoutOfCongestionLe.ncard_routedEdgesAt_le {G : SimpleGraph V} {T : SimpleGraph I}
    {η : V → I} {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) (t : I) :
    (G.routedEdgesAt h.isTree η t).ncard ≤ c :=
  (isTreeLayoutOfCongestionLe_iff.mp h).2 t

/-- Congestion-parameter monotonicity of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
theorem IsTreeLayoutOfCongestionLe.mono {G : SimpleGraph V} {T : SimpleGraph I} {η : V → I}
    {c₁ c₂ : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c₁) (hle : c₁ ≤ c₂) :
    G.IsTreeLayoutOfCongestionLe T η c₂ :=
  isTreeLayoutOfCongestionLe_iff.mpr
    ⟨h.isTreeLayout, fun t ↦ (h.ncard_routedEdgesAt_le t).trans hle⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsTreeLayoutOfCongestionLe`. -/
theorem IsTreeLayoutOfCongestionLe.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {T : SimpleGraph I} {η : V → I} {c : ℕ} (h : G₂.IsTreeLayoutOfCongestionLe T η c) :
    G₁.IsTreeLayoutOfCongestionLe T η c := by
  have hL₁ : G₁.IsTreeLayout T η := isTreeLayout_iff.mpr ⟨h.isSubcubicTree, h.injective⟩
  exact isTreeLayoutOfCongestionLe_iff.mpr ⟨hL₁, fun t ↦
    (Set.ncard_le_ncard (routedEdgesAt_mono hle h.isTree η t)
      (h.finite_routedEdgesAt t)).trans (h.ncard_routedEdgesAt_le t)⟩

/-- Reindexing the host tree of a bounded-congestion layout along a graph isomorphism
`e : T' ≃g T`. -/
theorem IsTreeLayoutOfCongestionLe.comap_treeIso {G : SimpleGraph V} {T : SimpleGraph I}
    {T' : SimpleGraph J} {η : V → I} {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c)
    (e : T' ≃g T) : G.IsTreeLayoutOfCongestionLe T' (e.symm ∘ η) c := by
  have hL' : G.IsTreeLayout T' (e.symm ∘ η) :=
    isTreeLayout_iff.mpr
      ⟨e.symm.isSubcubicTree_iff.mp h.isSubcubicTree, e.symm.injective.comp h.injective⟩
  refine isTreeLayoutOfCongestionLe_iff.mpr ⟨hL', fun t ↦ ?_⟩
  have hreq : G.routedEdgesAt hL'.isTree (e.symm ∘ η) t = G.routedEdgesAt h.isTree η (e t) := by
    ext ed
    simp only [mem_routedEdgesAt_iff, mem_treePathSupport_iff, Function.comp_apply]
    refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    let p := ((hL'.isTree).uniquePath (e.symm (η u)) (e.symm (η v))).map e.toHom
    let p' : T.Walk (η u) (η v) := p.copy (e.apply_symm_apply _) (e.apply_symm_apply _)
    have hp_path : p.IsPath :=
      ((hL'.isTree).uniquePath_isPath (e.symm (η u)) (e.symm (η v))).map
        (f := e.toHom) e.injective
    have hp'_path : p'.IsPath :=
      (Walk.isPath_def _).mpr (by rw [Walk.support_copy]; exact hp_path.support_nodup)
    rw [← h.isTree.uniquePath_eq_of_isPath hp'_path, Walk.support_copy]
    simp [p, Walk.support_map, e.injective.eq_iff]
  rw [hreq]
  exact h.ncard_routedEdgesAt_le (e t)

/-- `G` *has tree vertex congestion at most `c`* if it admits a subcubic tree layout of congestion
at most `c` on `Fin m` for some `m : ℕ`. -/
def HasTreeVertexCongestionLe (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (η : V → Fin m), G.IsTreeLayoutOfCongestionLe T η c

/-- Characterization of `SimpleGraph.HasTreeVertexCongestionLe`. -/
@[simp, grind =]
theorem hasTreeVertexCongestionLe_iff {G : SimpleGraph V} {c : ℕ} :
    G.HasTreeVertexCongestionLe c ↔
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (η : V → Fin m),
        G.IsTreeLayoutOfCongestionLe T η c := by
  unfold HasTreeVertexCongestionLe
  rfl

/-- Definitional expansion of `SimpleGraph.HasTreeVertexCongestionLe`. -/
lemma hasTreeVertexCongestionLe_def (G : SimpleGraph V) (c : ℕ) :
    G.HasTreeVertexCongestionLe c =
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (η : V → Fin m),
        G.IsTreeLayoutOfCongestionLe T η c :=
  propext hasTreeVertexCongestionLe_iff

/-- Any bounded-congestion layout on an arbitrary host index type `I` (which is finite by
`IsSubcubicTree`) witnesses `G.HasTreeVertexCongestionLe c`. -/
theorem HasTreeVertexCongestionLe.of_finite {G : SimpleGraph V} {T : SimpleGraph I}
    {η : V → I} {c : ℕ} (h : G.IsTreeLayoutOfCongestionLe T η c) :
    G.HasTreeVertexCongestionLe c := by
  have : Finite I := h.isTreeLayout.finite_index
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact hasTreeVertexCongestionLe_iff.mpr ⟨Fintype.card I, T.comap e, e.symm ∘ η,
    h.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

/-- Congestion-parameter monotonicity of `SimpleGraph.HasTreeVertexCongestionLe`. -/
theorem HasTreeVertexCongestionLe.mono {G : SimpleGraph V} {c₁ c₂ : ℕ}
    (h : G.HasTreeVertexCongestionLe c₁) (hle : c₁ ≤ c₂) : G.HasTreeVertexCongestionLe c₂ := by
  obtain ⟨m, T, η, hL⟩ := hasTreeVertexCongestionLe_iff.mp h
  exact hasTreeVertexCongestionLe_iff.mpr ⟨m, T, η, hL.mono hle⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasTreeVertexCongestionLe`. -/
theorem HasTreeVertexCongestionLe.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {c : ℕ}
    (h : G₂.HasTreeVertexCongestionLe c) : G₁.HasTreeVertexCongestionLe c := by
  obtain ⟨m, T, η, hL⟩ := hasTreeVertexCongestionLe_iff.mp h
  exact hasTreeVertexCongestionLe_iff.mpr ⟨m, T, η, hL.anti hle⟩

private lemma Iso.hasTreeVertexCongestionLe_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {c : ℕ} : G.HasTreeVertexCongestionLe c → H.HasTreeVertexCongestionLe c := by
  rw [hasTreeVertexCongestionLe_iff, hasTreeVertexCongestionLe_iff]
  rintro ⟨m, T, η, hL⟩
  have hLH : H.IsTreeLayout T (η ∘ e.symm) :=
    isTreeLayout_iff.mpr ⟨hL.isSubcubicTree, hL.injective.comp e.symm.injective⟩
  refine ⟨m, T, η ∘ e.symm, isTreeLayoutOfCongestionLe_iff.mpr ⟨hLH, fun t ↦ ?_⟩⟩
  have himg : H.routedEdgesAt hLH.isTree (η ∘ e.symm) t =
      Sym2.map e '' G.routedEdgesAt hL.isTree η t := by
    ext ed
    simp only [mem_routedEdgesAt_iff, Function.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨u, v, hadj, rfl, ht⟩
      refine ⟨s(e.symm u, e.symm v),
        ⟨e.symm u, e.symm v, e.symm.map_adj_iff.mpr hadj, rfl, ht⟩, ?_⟩
      simp [e.apply_symm_apply]
    · rintro ⟨_, ⟨u, v, hadj, rfl, ht⟩, rfl⟩
      refine ⟨e u, e v, e.map_adj_iff.mpr hadj, by simp, ?_⟩
      simpa [e.symm_apply_apply] using ht
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  exact hL.ncard_routedEdgesAt_le t

/-- Graph isomorphism invariance of `SimpleGraph.HasTreeVertexCongestionLe`. -/
theorem Iso.hasTreeVertexCongestionLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {c : ℕ} : G.HasTreeVertexCongestionLe c ↔ H.HasTreeVertexCongestionLe c :=
  ⟨e.hasTreeVertexCongestionLe_imp, e.symm.hasTreeVertexCongestionLe_imp⟩

/-- Every simple graph `G` on a finite vertex type `V` admits a path-graph layout of congestion at
most `G.edgeSet.ncard`. -/
theorem hasTreeVertexCongestionLe_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    G.HasTreeVertexCongestionLe G.edgeSet.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let m : ℕ := Fintype.card V - 1
    have hm : m + 1 = Fintype.card V := Nat.sub_add_cancel hpos
    let e : V ≃ Fin (m + 1) := (Fintype.equivFin V).trans (finCongr hm.symm)
    have hL : G.IsTreeLayout (pathGraph (m + 1)) e :=
      isTreeLayout_iff.mpr ⟨isSubcubicTree_pathGraph_add_one m, e.injective⟩
    exact hasTreeVertexCongestionLe_iff.mpr ⟨m + 1, pathGraph (m + 1), e,
      isTreeLayoutOfCongestionLe_iff.mpr ⟨hL, fun t ↦
        Set.ncard_le_ncard (G.routedEdgesAt_subset_edgeSet _ e t) (Set.toFinite _)⟩⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hL : G.IsTreeLayout (pathGraph 1) (IsEmpty.elim ‹_›) :=
      isTreeLayout_iff.mpr ⟨isSubcubicTree_pathGraph_add_one 0, fun v ↦ IsEmpty.elim ‹_› v⟩
    exact hasTreeVertexCongestionLe_iff.mpr ⟨1, pathGraph 1, IsEmpty.elim ‹_›,
      isTreeLayoutOfCongestionLe_iff.mpr ⟨hL, fun t ↦
        Set.ncard_le_ncard (G.routedEdgesAt_subset_edgeSet _ _ t) (Set.toFinite _)⟩⟩

/-- The *tree vertex congestion* `G.treeVertexCongestion` of a simple graph `G` is
`sInf {c : ℕ | G.HasTreeVertexCongestionLe c}` (for finite `G`, the minimum congestion over all
subcubic tree layouts of `G`). -/
noncomputable def treeVertexCongestion (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | G.HasTreeVertexCongestionLe c}

/-- Definitional expansion of `SimpleGraph.treeVertexCongestion`. -/
lemma treeVertexCongestion_def (G : SimpleGraph V) :
    G.treeVertexCongestion = sInf {c : ℕ | G.HasTreeVertexCongestionLe c} := by
  unfold treeVertexCongestion
  rfl

/-- Every finite simple graph `G` achieves a subcubic tree layout of congestion at most
`G.treeVertexCongestion`. -/
theorem hasTreeVertexCongestionLe_treeVertexCongestion [Finite V] (G : SimpleGraph V) :
    G.HasTreeVertexCongestionLe G.treeVertexCongestion := by
  rw [treeVertexCongestion_def]
  exact Nat.sInf_mem (s := {c : ℕ | G.HasTreeVertexCongestionLe c})
    ⟨G.edgeSet.ncard, G.hasTreeVertexCongestionLe_ncard_edgeSet⟩

/-- On a finite vertex type, `G.treeVertexCongestion ≤ c` iff `G.HasTreeVertexCongestionLe c`. -/
@[simp, grind =]
theorem treeVertexCongestion_le_iff [Finite V] {G : SimpleGraph V} {c : ℕ} :
    G.treeVertexCongestion ≤ c ↔ G.HasTreeVertexCongestionLe c :=
  ⟨G.hasTreeVertexCongestionLe_treeVertexCongestion.mono,
    fun hc ↦ treeVertexCongestion_def G ▸ Nat.sInf_le hc⟩

/-- On a finite vertex type, `G.treeVertexCongestion ≤ G.edgeSet.ncard`. -/
theorem treeVertexCongestion_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    G.treeVertexCongestion ≤ G.edgeSet.ncard :=
  treeVertexCongestion_le_iff.mpr G.hasTreeVertexCongestionLe_ncard_edgeSet

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then
`G₁.treeVertexCongestion ≤ G₂.treeVertexCongestion`. -/
theorem treeVertexCongestion_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.treeVertexCongestion ≤ G₂.treeVertexCongestion :=
  treeVertexCongestion_le_iff.mpr (G₂.hasTreeVertexCongestionLe_treeVertexCongestion.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.treeVertexCongestion`. -/
theorem Iso.treeVertexCongestion_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.treeVertexCongestion = H.treeVertexCongestion :=
  le_antisymm
    (treeVertexCongestion_le_iff.mpr
      (e.hasTreeVertexCongestionLe_iff.mpr H.hasTreeVertexCongestionLe_treeVertexCongestion))
    (treeVertexCongestion_le_iff.mpr
      (e.hasTreeVertexCongestionLe_iff.mp G.hasTreeVertexCongestionLe_treeVertexCongestion))

private lemma incidenceSet_eq_image_neighborSet (G : SimpleGraph V) (v : V) :
    G.incidenceSet v = (fun w ↦ s(v, w)) '' G.neighborSet v := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [G.mk'_mem_incidenceSet_iff, Set.mem_image, mem_neighborSet, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hadj, rfl | rfl⟩
    · exact ⟨b, hadj, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, hadj.symm, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨w, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, .inl rfl⟩
    · exact ⟨hadj.symm, .inr rfl⟩

private lemma sym2_mk_left_injective (v : V) : Function.Injective (fun w : V ↦ s(v, w)) := by
  intro w₁ w₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨rfl, rfl⟩
  · exact h
  · rfl

/-- If `G.HasTreeVertexCongestionLe c`, every vertex `v : V` has a finite neighborhood of
cardinality at most `c`. -/
theorem HasTreeVertexCongestionLe.ncard_neighborSet_le {G : SimpleGraph V} {c : ℕ}
    (h : G.HasTreeVertexCongestionLe c) (v : V) :
    (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ c := by
  obtain ⟨m, T, η, hL⟩ := hasTreeVertexCongestionLe_iff.mp h
  have : Finite V := hL.isTreeLayout.finite_verts
  refine ⟨Set.toFinite _, ?_⟩
  have hinc : (G.neighborSet v).ncard = (G.incidenceSet v).ncard := by
    rw [G.incidenceSet_eq_image_neighborSet v,
      Set.ncard_image_of_injective _ (sym2_mk_left_injective v)]
  rw [hinc]
  exact (Set.ncard_le_ncard (G.incidenceSet_subset_routedEdgesAt hL.isTree η v)
    (hL.finite_routedEdgesAt (η v))).trans (hL.ncard_routedEdgesAt_le (η v))

/-- If `G.HasTreeVertexCongestionLe c` on a locally finite graph `G`, every vertex has degree at
most `c`. -/
theorem HasTreeVertexCongestionLe.degree_le {G : SimpleGraph V} [G.LocallyFinite] {c : ℕ}
    (h : G.HasTreeVertexCongestionLe c) (v : V) : G.degree v ≤ c := by
  rw [← ncard_neighborSet]
  exact (h.ncard_neighborSet_le v).2

/-- Every vertex of a locally finite graph on `[Finite V]` satisfies
`G.degree v ≤ G.treeVertexCongestion`. -/
theorem degree_le_treeVertexCongestion [Finite V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    G.degree v ≤ G.treeVertexCongestion :=
  G.hasTreeVertexCongestionLe_treeVertexCongestion.degree_le v

/-- For every finite simple graph `G`, `G.maxDegree ≤ G.treeVertexCongestion`. -/
theorem maxDegree_le_treeVertexCongestion [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.treeVertexCongestion :=
  G.maxDegree_le_of_forall_degree_le _ G.degree_le_treeVertexCongestion

end LayoutsAndCongestion

/-! ### 2. Compact Subcubic Tree Layouts via Steiner Pruning -/

section SteinerPruning

variable {V : Type*}

private lemma prune_degree_one_step {G : SimpleGraph V} {m : ℕ} {T : SimpleGraph (Fin m)}
    [T.LocallyFinite] {η : V → Fin m} {c : ℕ} (hL : G.IsTreeLayoutOfCongestionLe T η c)
    {z : Fin m} (hz_not : z ∉ Set.range η) (hdeg : T.degree z = 1) :
    ∃ (T' : SimpleGraph (Fin (m - 1))) (η' : V → Fin (m - 1)),
      G.IsTreeLayoutOfCongestionLe T' η' c := by
  classical
  let S : Set (Fin m) := {z}ᶜ
  let T₀ : SimpleGraph S := T.induce S
  let η₀ : V → S := fun v ↦ ⟨η v, fun hv ↦ hz_not ⟨v, hv⟩⟩
  have hT₀_conn : T₀.Connected := hL.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg
  have hT₀_acyc : T₀.IsAcyclic := by
    intro x p hp
    let ι : T₀ →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
    exact hL.isTree.isAcyclic (p.map ι) (hp.map Subtype.val_injective)
  have hT₀_tree : T₀.IsTree := ⟨hT₀_conn, hT₀_acyc⟩
  have hT₀_sub : T₀.IsSubcubicTree := by
    refine isSubcubicTree_iff.mpr ⟨inferInstance, hT₀_tree, fun x ↦ ?_⟩
    have himg : Subtype.val '' T₀.neighborSet x ⊆ T.neighborSet x.1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans
      (hL.isSubcubicTree.ncard_neighborSet_le_three x.1)
  have hη₀_inj : Function.Injective η₀ := fun u w h ↦ hL.injective (congrArg Subtype.val h)
  have hL₀ : G.IsTreeLayoutOfCongestionLe T₀ η₀ c := by
    refine isTreeLayoutOfCongestionLe_iff.mpr
      ⟨isTreeLayout_iff.mpr ⟨hT₀_sub, hη₀_inj⟩, fun t ↦ ?_⟩
    have hsub : G.routedEdgesAt hT₀_tree η₀ t ⊆ G.routedEdgesAt hL.isTree η t.1 := by
      intro ed hed
      obtain ⟨u, w, hadj, rfl, ht⟩ := mem_routedEdgesAt_iff.mp hed
      refine mk_mem_routedEdgesAt_iff.mpr ⟨hadj, ?_⟩
      let ι : T₀ →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
      have hp : ((hT₀_tree.uniquePath (η₀ u) (η₀ w)).map ι).IsPath :=
        (hT₀_tree.uniquePath_isPath (η₀ u) (η₀ w)).map (f := ι) Subtype.val_injective
      have heq_path : (hT₀_tree.uniquePath (η₀ u) (η₀ w)).map ι =
          hL.isTree.uniquePath (η u) (η w) := hL.isTree.uniquePath_eq_of_isPath hp
      rw [mem_treePathSupport_iff, ← heq_path, Walk.support_map]
      exact List.mem_map_of_mem (mem_treePathSupport_iff.mp ht)
    exact (Set.ncard_le_ncard hsub (hL.finite_routedEdgesAt t.1)).trans
      (hL.ncard_routedEdgesAt_le t.1)
  have hcard : Fintype.card S = m - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_fin]; simp
  let e : Fin (m - 1) ≃ S := (finCongr hcard.symm).trans (Fintype.equivFin S).symm
  exact ⟨T₀.comap e, e.symm ∘ η₀, hL₀.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

private lemma suppress_deg2_lift_walk {m : ℕ} {T : SimpleGraph (Fin m)} {z a b : Fin m}
    (haz : a ≠ z) (hbz : b ≠ z) (hN : ∀ w : Fin m, T.Adj z w ↔ w = a ∨ w = b) :
    ∀ {u v : Fin m} (p : T.Walk u v) (hu : u ≠ z) (hv : v ≠ z),
      ∃ q : (T.induce ({z}ᶜ : Set (Fin m)) ⊔
          SimpleGraph.fromEdgeSet {s((⟨a, haz⟩ : ({z}ᶜ : Set (Fin m))), ⟨b, hbz⟩)}).Walk
          ⟨u, hu⟩ ⟨v, hv⟩,
        ∀ w : ({z}ᶜ : Set (Fin m)), w ∈ q.support → w.1 ∈ p.support
  | u, _, .nil, hu, _ => ⟨.nil, fun w hw ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hw; subst w; simp⟩
  | u, v, .cons (v := y) h1 p', hu, hv => by
    rcases eq_or_ne y z with rfl | hy
    · cases p' with
      | nil => exact (hv rfl).elim
      | @cons _ w _ h2 p'' =>
        have hw : w ≠ y := h2.ne.symm
        obtain ⟨q'', hq''⟩ := suppress_deg2_lift_walk haz hbz hN p'' hw hv
        rcases eq_or_ne u w with rfl | huw
        · exact ⟨q'', fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hq'' x hx))⟩
        · have hadj_uw : (T.induce ({y}ᶜ : Set (Fin m)) ⊔
              SimpleGraph.fromEdgeSet {s((⟨a, haz⟩ : ({y}ᶜ : Set (Fin m))), ⟨b, hbz⟩)}).Adj
              ⟨u, hu⟩ ⟨w, hw⟩ := by
            right; rw [fromEdgeSet_adj]
            refine ⟨?_, fun h ↦ huw (congrArg Subtype.val h)⟩
            simp only [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff]
            rcases (hN u).mp h1.symm with rfl | rfl <;> rcases (hN w).mp h2 with rfl | rfl
            · exact (huw rfl).elim
            · exact .inl ⟨rfl, rfl⟩
            · exact .inr ⟨rfl, rfl⟩
            · exact (huw rfl).elim
          refine ⟨.cons hadj_uw q'', fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hq'' x hx'))
    · obtain ⟨q', hq'⟩ := suppress_deg2_lift_walk haz hbz hN p' hy hv
      have hadj_uy : (T.induce ({z}ᶜ : Set (Fin m)) ⊔
          SimpleGraph.fromEdgeSet {s((⟨a, haz⟩ : ({z}ᶜ : Set (Fin m))), ⟨b, hbz⟩)}).Adj
          ⟨u, hu⟩ ⟨y, hy⟩ := .inl h1
      refine ⟨.cons hadj_uy q', fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · exact List.mem_cons_of_mem _ (hq' x hx')

private lemma prune_degree_two_step {G : SimpleGraph V} {m : ℕ} {T : SimpleGraph (Fin m)}
    [T.LocallyFinite] {η : V → Fin m} {c : ℕ} (hL : G.IsTreeLayoutOfCongestionLe T η c)
    {z : Fin m} (hz_not : z ∉ Set.range η) (hdeg : T.degree z = 2) :
    ∃ (T' : SimpleGraph (Fin (m - 1))) (η' : V → Fin (m - 1)),
      G.IsTreeLayoutOfCongestionLe T' η' c := by
  classical
  have hcardN : (T.neighborFinset z).card = 2 := by simpa using hdeg
  obtain ⟨a, b, hab_ne, hNfin⟩ := Finset.card_eq_two.mp hcardN
  have hN : ∀ w : Fin m, T.Adj z w ↔ w = a ∨ w = b := fun w ↦ by
    rw [← mem_neighborFinset, hNfin, Finset.mem_insert, Finset.mem_singleton]
  have hza : T.Adj z a := (hN a).mpr (.inl rfl)
  have hzb : T.Adj z b := (hN b).mpr (.inr rfl)
  have haz : a ≠ z := hza.ne.symm
  have hbz : b ≠ z := hzb.ne.symm
  have hnot_ab : ¬ T.Adj a b := fun hab ↦ by
    have hcl : T.IsClique ({z, a, b} : Set (Fin m)) := by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hza
      · exact hzb
      · exact hza.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hzb.symm
      · exact hab.symm
      · exact (hxy rfl).elim
    have hcard3 : ({z, a, b} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab_ne]; simp [haz.symm, hbz.symm]
    exact hL.isTree.isAcyclic.cliqueFree_three ({z, a, b} : Finset (Fin m))
      ⟨by simpa using hcl, hcard3⟩
  let S : Set (Fin m) := {z}ᶜ
  let a' : S := ⟨a, haz⟩
  let b' : S := ⟨b, hbz⟩
  have hab'_ne : a' ≠ b' := fun h ↦ hab_ne (congrArg Subtype.val h)
  let T₀ : SimpleGraph S := T.induce S ⊔ SimpleGraph.fromEdgeSet {s(a', b')}
  let η₀ : V → S := fun v ↦ ⟨η v, fun hv ↦ hz_not ⟨v, hv⟩⟩
  have hT₀_conn : T₀.Connected := by
    have : Nonempty S := ⟨a'⟩
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, inferInstance⟩
    obtain ⟨p⟩ := hL.isTree.connected x.1 y.1
    obtain ⟨q, -⟩ := suppress_deg2_lift_walk haz hbz hN p x.2 y.2; exact ⟨q⟩
  have hcardS_fin : Fintype.card S = m - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_fin]; simp
  have hT₀_edges : Nat.card T₀.edgeSet + 1 = Nat.card S := by
    have hbij : Sym2.map Subtype.val '' (T.induce S).edgeSet = T.edgeSet \ T.incidenceSet z := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_image, mem_edgeSet, Set.mem_sdiff, mk'_mem_incidenceSet_iff, not_and,
        not_or]
      constructor
      · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ x' y' =>
        change s(x'.1, y'.1) = s(x, y) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he', fun _ ↦ ⟨Ne.symm x'.2, Ne.symm y'.2⟩⟩
        · exact ⟨he'.symm, fun _ ↦ ⟨Ne.symm y'.2, Ne.symm x'.2⟩⟩
      · rintro ⟨hxy, hnotz⟩; obtain ⟨hxz, hyz⟩ := hnotz hxy
        exact ⟨s(⟨x, Ne.symm hxz⟩, ⟨y, Ne.symm hyz⟩), hxy, rfl⟩
    have hind_ncard : (T.induce S).edgeSet.ncard + 2 = T.edgeSet.ncard := by
      have h1 : (T.induce S).edgeSet.ncard = (T.edgeSet \ T.incidenceSet z).ncard := by
        rw [← hbij, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      have h2 := Set.ncard_sdiff_add_ncard_of_subset (T.incidenceSet_subset z) (Set.toFinite _)
      have h3 : (T.incidenceSet z).ncard = 2 := by rw [T.ncard_incidenceSet z, hdeg]
      omega
    have hT₀_eq : T₀.edgeSet = insert s(a', b') (T.induce S).edgeSet := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [T₀, edgeSet_sup, Set.mem_union, mem_edgeSet, fromEdgeSet_adj,
        Set.mem_singleton_iff, Set.mem_insert_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h1 | ⟨heq, -⟩
        · exact .inr h1
        · exact .inl heq
      · rcases h with h1 | h2
        · refine .inr ⟨h1, fun hxy ↦ ?_⟩; subst x
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact hab'_ne h
          · exact hab'_ne h.symm
        · exact .inl h2
    have hnot_mem : s(a', b') ∉ (T.induce S).edgeSet := hnot_ab
    have hT₀_ncard : T₀.edgeSet.ncard = (T.induce S).edgeSet.ncard + 1 := by
      rw [hT₀_eq, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _)]
    have hT_ncard := hL.isTree.ncard_edgeSet_add_one
    have hcardS : Nat.card S = m - 1 := by rw [Nat.card_eq_fintype_card, hcardS_fin]
    have hcardFin : Nat.card (Fin m) = m := Nat.card_fin m
    have hm3 : 3 ≤ m := by
      have hle := Finset.card_le_univ ({z, a, b} : Finset (Fin m))
      rw [Fintype.card_fin, Finset.card_insert_of_notMem, Finset.card_pair hab_ne] at hle
      · exact hle
      · simp [haz.symm, hbz.symm]
    have hnat_eq : Nat.card T₀.edgeSet = T₀.edgeSet.ncard := rfl
    omega
  have hT₀_tree : T₀.IsTree := isTree_iff_connected_and_card.mpr ⟨hT₀_conn, hT₀_edges⟩
  have hT₀_sub : T₀.IsSubcubicTree := by
    refine isSubcubicTree_iff.mpr ⟨inferInstance, hT₀_tree, fun x ↦ ?_⟩
    by_cases hxa : x = a'
    · subst hxa
      have hsub : Subtype.val '' T₀.neighborSet a' ⊆ insert b (T.neighborSet a \ {z}) := by
        rintro _ ⟨y, hy, rfl⟩
        rcases hy with hy1 | hy2
        · exact .inr ⟨hy1, y.2⟩
        · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy2
          rcases hy2.1 with ⟨-, rfl⟩ | ⟨hy_eq, -⟩
          · exact .inl rfl
          · exact (hab'_ne hy_eq).elim
      have hza_mem : z ∈ T.neighborSet a := (T.mem_neighborSet a z).mpr hza.symm
      have hdiff := Set.ncard_sdiff_singleton_add_one hza_mem (Set.toFinite _)
      have hle1 : (T₀.neighborSet a').ncard ≤ (insert b (T.neighborSet a \ {z})).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 := Set.ncard_insert_le b (T.neighborSet a \ {z})
      have hle3 := hL.isSubcubicTree.ncard_neighborSet_le_three a; omega
    · by_cases hxb : x = b'
      · subst hxb
        have hsub : Subtype.val '' T₀.neighborSet b' ⊆ insert a (T.neighborSet b \ {z}) := by
          rintro _ ⟨y, hy, rfl⟩
          rcases hy with hy1 | hy2
          · exact .inr ⟨hy1, y.2⟩
          · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy2
            rcases hy2.1 with ⟨hy_eq, -⟩ | ⟨-, rfl⟩
            · exact (hab'_ne hy_eq.symm).elim
            · exact .inl rfl
        have hzb_mem : z ∈ T.neighborSet b := (T.mem_neighborSet b z).mpr hzb.symm
        have hdiff := Set.ncard_sdiff_singleton_add_one hzb_mem (Set.toFinite _)
        have hle1 : (T₀.neighborSet b').ncard ≤ (insert a (T.neighborSet b \ {z})).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hle2 := Set.ncard_insert_le a (T.neighborSet b \ {z})
        have hle3 := hL.isSubcubicTree.ncard_neighborSet_le_three b; omega
      · have hsub : Subtype.val '' T₀.neighborSet x ⊆ T.neighborSet x.1 := by
          rintro _ ⟨y, hy, rfl⟩
          rcases hy with hy1 | hy2
          · exact hy1
          · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy2
            rcases hy2.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact (hxa rfl).elim
            · exact (hxb rfl).elim
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (hL.isSubcubicTree.ncard_neighborSet_le_three x.1)
  have hη₀_inj : Function.Injective η₀ := fun u w h ↦ hL.injective (congrArg Subtype.val h)
  have hL₀ : G.IsTreeLayoutOfCongestionLe T₀ η₀ c := by
    refine isTreeLayoutOfCongestionLe_iff.mpr
      ⟨isTreeLayout_iff.mpr ⟨hT₀_sub, hη₀_inj⟩, fun t ↦ ?_⟩
    have hsub : G.routedEdgesAt hT₀_tree η₀ t ⊆ G.routedEdgesAt hL.isTree η t.1 := by
      intro ed hed
      obtain ⟨u, w, hadj, rfl, ht⟩ := mem_routedEdgesAt_iff.mp hed
      refine mk_mem_routedEdgesAt_iff.mpr ⟨hadj, ?_⟩
      obtain ⟨q, hq⟩ := suppress_deg2_lift_walk haz hbz hN
        (hL.isTree.uniquePath (η u) (η w)) (η₀ u).2 (η₀ w).2
      have hpath_eq : q.toPath.1 = hT₀_tree.uniquePath (η₀ u) (η₀ w) :=
        hT₀_tree.uniquePath_eq_of_isPath q.toPath.2
      have ht_q : t ∈ q.support :=
        Walk.support_toPath_subset_support q (by rw [hpath_eq]; exact mem_treePathSupport_iff.mp ht)
      exact mem_treePathSupport_iff.mpr (hq t ht_q)
    exact (Set.ncard_le_ncard hsub (hL.finite_routedEdgesAt t.1)).trans
      (hL.ncard_routedEdgesAt_le t.1)
  let e : Fin (m - 1) ≃ S := (finCongr hcardS_fin.symm).trans (Fintype.equivFin S).symm
  exact ⟨T₀.comap e, e.symm ∘ η₀, hL₀.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }⟩

/-- Steiner pruning bound: every finite graph `G` with `G.HasTreeVertexCongestionLe c` admits a
subcubic tree layout of congestion at most `c` on `Fin m` with
`m ≤ max 1 (2 * Fintype.card V - 2)`. -/
theorem HasTreeVertexCongestionLe.exists_card_le_two_mul_sub_two [Fintype V] {G : SimpleGraph V}
    {c : ℕ} (h : G.HasTreeVertexCongestionLe c) :
    ∃ m : ℕ, m ≤ max 1 (2 * Fintype.card V - 2) ∧
      ∃ (T : SimpleGraph (Fin m)) (η : V → Fin m), G.IsTreeLayoutOfCongestionLe T η c := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ (T : SimpleGraph (Fin m)) (η : V → Fin m), G.IsTreeLayoutOfCongestionLe T η c
  obtain ⟨m₀, T₀, η₀, hL₀⟩ := hasTreeVertexCongestionLe_iff.mp h
  let m : ℕ := sInf {k : ℕ | P k}
  obtain ⟨T, η, hL⟩ : P m := Nat.sInf_mem (s := {k : ℕ | P k}) ⟨m₀, T₀, η₀, hL₀⟩
  refine ⟨m, ?_, T, η, hL⟩
  have hm_pos : 1 ≤ m := by
    obtain ⟨x⟩ := hL.isTree.connected.nonempty
    exact x.pos
  by_cases hm1 : m ≤ 1
  · omega
  · have hm2 : 2 ≤ m := by omega
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm2
    have hmin_pos : 0 < T.minDegree := hL.isTree.connected.preconnected.minDegree_pos_of_nontrivial
    have hdeg_pos : ∀ x : Fin m, 1 ≤ T.degree x :=
      fun x ↦ hmin_pos.trans_le (T.minDegree_le_degree x)
    have hdeg_steiner : ∀ z : Fin m, z ∉ Set.range η → 3 ≤ T.degree z := by
      intro z hz
      have h1 := hdeg_pos z
      have h3 := hL.isSubcubicTree.degree_le_three z
      by_cases hd1 : T.degree z = 1
      · obtain ⟨T', η', hL'⟩ := prune_degree_one_step hL hz hd1
        have hle : m ≤ m - 1 := Nat.sInf_le (s := {k : ℕ | P k}) ⟨T', η', hL'⟩; omega
      · by_cases hd2 : T.degree z = 2
        · obtain ⟨T', η', hL'⟩ := prune_degree_two_step hL hz hd2
          have hle : m ≤ m - 1 := Nat.sInf_le (s := {k : ℕ | P k}) ⟨T', η', hL'⟩; omega
        · omega
    let R : Finset (Fin m) := Finset.univ.image η
    have hR_card : R.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ hL.injective, Finset.card_univ]
    have hRc_card : Rᶜ.card = m - Fintype.card V := by
      rw [Finset.card_compl, Fintype.card_fin, hR_card]
    have hR_le_m : Fintype.card V ≤ m :=
      hR_card.symm.trans_le (R.card_le_univ.trans_eq (Fintype.card_fin m))
    have hsum_R : R.card ≤ ∑ x ∈ R, T.degree x :=
      (by simp : R.card = ∑ _x ∈ R, 1).trans_le (Finset.sum_le_sum fun x _ ↦ hdeg_pos x)
    have hsum_Rc : 3 * Rᶜ.card ≤ ∑ z ∈ Rᶜ, T.degree z := by
      refine (by simp [mul_comm] : 3 * Rᶜ.card = ∑ _z ∈ Rᶜ, 3).trans_le
        (Finset.sum_le_sum fun z hz ↦ hdeg_steiner z ?_)
      rw [Finset.mem_compl, Finset.mem_image] at hz
      rintro ⟨v, rfl⟩; exact hz ⟨v, Finset.mem_univ v, rfl⟩
    have hpart := Finset.sum_add_sum_compl R (T.degree ·)
    have hshake := T.sum_degrees_eq_twice_card_edges
    have hedges : T.edgeFinset.card + 1 = m := by simpa using hL.isTree.card_edgeFinset
    omega

/-- Every finite graph `G` with `G.HasTreeVertexCongestionLe c` admits a subcubic tree layout of
congestion at most `c` on `Fin m` with `m ≤ max 1 (2 * Fintype.card V)`. -/
theorem HasTreeVertexCongestionLe.exists_card_le_two_mul [Fintype V] {G : SimpleGraph V} {c : ℕ}
    (h : G.HasTreeVertexCongestionLe c) :
    ∃ m : ℕ, m ≤ max 1 (2 * Fintype.card V) ∧
      ∃ (T : SimpleGraph (Fin m)) (η : V → Fin m), G.IsTreeLayoutOfCongestionLe T η c := by
  obtain ⟨m, hm, hex⟩ := h.exists_card_le_two_mul_sub_two
  exact ⟨m, hm.trans (by omega), hex⟩

/-- Every finite simple graph `G` admits an optimal subcubic tree layout achieving congestion
`G.treeVertexCongestion` on `Fin m` with `m ≤ max 1 (2 * Fintype.card V)`. -/
theorem exists_isTreeLayout_treeVertexCongestion_card_le_two_mul [Fintype V] (G : SimpleGraph V) :
    ∃ m : ℕ, m ≤ max 1 (2 * Fintype.card V) ∧
      ∃ (T : SimpleGraph (Fin m)) (η : V → Fin m),
        G.IsTreeLayoutOfCongestionLe T η G.treeVertexCongestion :=
  G.hasTreeVertexCongestionLe_treeVertexCongestion.exists_card_le_two_mul

end SteinerPruning

end SimpleGraph
