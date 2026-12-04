module

public import PaperLib.Combinatorics.SimpleGraph.TopologicalTree.Basic

/-!
# Most Recent Common Ancestors, Leaf-Induced Subtrees, and Branch Decomposition

This module develops most recent common ancestors (MRCAs) and subtree-hull characterizations on
rooted trees, leaf-induced topological subtrees and their canonical isomorphism-type enumeration on
finite rooted trees, the recursive branch decomposition theorem, the universal leaf-cardinality
lower bound, and the exact star-graph evaluation (with a concrete strict-inequality witness), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.IsTree.mrca`
- `PaperLib.SimpleGraph.IsTree.leafInducedSubtree`, `PaperLib.SimpleGraph.IsTree.leafInducedRoot`,
  `PaperLib.SimpleGraph.leafInducedSubtreeRootedLeavesEquiv`,
  `PaperLib.SimpleGraph.IsTree.leafInducedCanon`
- `PaperLib.SimpleGraph.IsTree.leafInducedIsoSetoid`,
  `PaperLib.SimpleGraph.IsTree.leafInducedCount`,
  `PaperLib.SimpleGraph.IsTree.leafInducedCanonFinset`,
  `PaperLib.SimpleGraph.IsTree.leafInducedQuotientEquivCanonFinset`
- `PaperLib.SimpleGraph.asymClawStar`

## Main results

- `PaperLib.SimpleGraph.IsTree.isInduced_of_isSubtree`,
  `PaperLib.SimpleGraph.IsTree.existsUnique_mrca`,
  `PaperLib.SimpleGraph.IsTree.isAncestor_mrca_iff`,
  `PaperLib.SimpleGraph.IsTree.verts_subtreeHull_eq`,
  `PaperLib.SimpleGraph.IsTree.isChild_coe_subtreeHull_iff`,
  `PaperLib.SimpleGraph.IsTree.image_val_rootedLeaves_coe_subtreeHull`
- `PaperLib.SimpleGraph.isTree_leafInducedSubtree`,
  `PaperLib.SimpleGraph.isTopologicalTree_leafInducedSubtree`,
  `PaperLib.SimpleGraph.leafInducedCanon_eq_iff_nonempty_rootedTreeIso`,
  `PaperLib.SimpleGraph.leafCount_leafInducedCanon`,
  `PaperLib.SimpleGraph.IsTree.leafInducedCount_eq_card_leafInducedCanonFinset`,
  `PaperLib.SimpleGraph.RootedTreeIso.leafInducedCanonFinset_eq`,
  `PaperLib.SimpleGraph.RootedTreeIso.leafInducedCount_eq`
- `PaperLib.SimpleGraph.IsTree.leafInducedCanonFinset_eq_of_children_empty`,
  `PaperLib.SimpleGraph.IsTree.mem_leafInducedCanonFinset_iff_of_children_nonempty`,
  `PaperLib.SimpleGraph.IsTree.exists_mem_leafInducedCanonFinset_leafCount_eq`,
  `PaperLib.SimpleGraph.IsTree.ncard_rootedLeaves_le_leafInducedCount`,
  `PaperLib.SimpleGraph.leafInducedCount_starGraph_eq`,
  `PaperLib.SimpleGraph.ncard_rootedLeaves_lt_leafInducedCount_asymClawStar`

## References

- R. Otter, *The Number of Trees*, The Annals of Mathematics, 1948, `doi:10.2307/1969046`.
- F. Harary and G. Prins, *The number of homeomorphically irreducible trees, and other species*,
  Acta Mathematica, 1959, `doi:10.1007/bf02559543`.
- J.-P. Serre, *Trees*, Springer, 1980, `doi:10.1007/978-3-642-61856-7`.
- M. O. Albertson, D. M. Berman, J. P. Hutchinson, and C. Thomassen, *Graphs with homeomorphically
  irreducible spanning trees*, Journal of Graph Theory, 1990, `doi:10.1002/jgt.3190140212`.
- R. P. Stanley and S. Fomin, *Enumerative Combinatorics, Volume 2*, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511609589`.

## Tags

simple graph, rooted tree, most recent common ancestor, leaf-induced subtree, branch decomposition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Most Recent Common Ancestor (MRCA) and Leaf Subtree Hulls -/

section MRCAAndSubtreeHull

variable {V V₁ V₂ : Type*} {T : SimpleGraph V} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Every subtree `H` of a tree `T` is an induced subgraph of `T`. -/
theorem IsTree.isInduced_of_isSubtree (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree) :
    H.IsInduced := by
  intro u hu v hv huv
  have hle := hT.pathSubgraph_le_of_isSubtree hH hu hv
  rw [← hT.toSubgraph_eq_pathSubgraph (Walk.IsPath.of_adj huv), Adj.toSubgraph_toWalk] at hle
  exact hle.2 (by simp)

private lemma coe_adj_iff_of_isSubtree (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {u v : H.verts} : H.coe.Adj u v ↔ T.Adj u.1 v.1 :=
  ⟨fun h ↦ H.adj_sub h, fun h ↦ IsTree.isInduced_of_isSubtree hT hH u.2 v.2 h⟩

private lemma coe_dist_eq_of_isSubtree (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    (u v : H.verts) : H.coe.dist u v = T.dist u.1 v.1 := by
  have heq := hT.uniquePath_eq_of_isPath ((hH.isTree.uniquePath_isPath u v).map H.hom_injective)
  change _ = T.dist (H.hom u) (H.hom v)
  rw [← hH.isTree.uniquePath_length_eq_dist, ← hT.uniquePath_length_eq_dist, ← heq, Walk.length_map]

private lemma isSubtree_induce_sector (hT : T.IsTree) (r v : V) :
    ((⊤ : T.Subgraph).induce (hT.sector r v)).IsSubtree := by
  rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]; exact hT.isTree_subtreeGraph r v

private lemma isAncestor_of_mem_verts_forall_dist_le (hT : T.IsTree) {r m v : V}
    {H : T.Subgraph} (hH : H.IsSubtree) (hm : m ∈ H.verts)
    (hmin : ∀ w ∈ H.verts, T.dist r m ≤ T.dist r w) (hv : v ∈ H.verts) :
    hT.IsAncestor r m v := by
  by_cases hmr : m = r
  · subst hmr; exact hT.isAncestor_root m v
  · let p := hT.treeParent r m
    have hchild : hT.IsChild r p m := hT.isChild_treeParent hmr
    have hp_dist : T.dist r m = T.dist r p + 1 := hchild.vertexLength_eq
    have hconcat : hT.uniquePath r m = (hT.uniquePath r p).concat hchild.adj :=
      hT.isAcyclic.path_concat (hT.uniquePath_isPath r p) (hT.uniquePath_isPath r m)
        hchild.adj hchild.isAncestor
    have hdisj : ∀ a ∈ (hT.uniquePath r p).support, ∀ b ∈ (hT.uniquePath m v).support, a ≠ b := by
      intro z hz₁ _ hz₂ hzeq; subst hzeq
      have hrz := hT.dist_add_dist_eq_of_mem_uniquePath_support hz₁
      let q : T.Walk z m := (hT.uniquePath z p).concat hchild.adj
      have hq_len : q.length = T.dist z m := by
        have htri : T.dist r m ≤ T.dist r z + T.dist z m := hT.connected.dist_triangle
        have hlen : q.length = T.dist z p + 1 := by
          rw [Walk.length_concat, hT.uniquePath_length_eq_dist]
        have hle : T.dist z m ≤ q.length := T.dist_le q
        omega
      have hq_eq : q = hT.uniquePath z m :=
        hT.uniquePath_eq_of_isPath (q.isPath_of_length_eq_dist hq_len)
      have hp_zm : p ∈ (hT.uniquePath m z).support := by
        rw [← hT.uniquePath_reverse z m, Walk.support_reverse, List.mem_reverse, ← hq_eq,
          Walk.support_concat, List.mem_append]
        exact Or.inl (hT.uniquePath z p).end_mem_support
      have hp_mv : p ∈ (hT.uniquePath m v).support := by
        rw [← hT.uniquePath_append_of_mem_support hz₂, Walk.mem_support_append_iff]
        exact Or.inl hp_zm
      have hle_p := hmin p
        ((hT.pathSubgraph_le_of_isSubtree hH hm hv).1 ((hT.mem_verts_pathSubgraph_iff).mpr hp_mv))
      omega
    let w : T.Walk r v := (hT.uniquePath r m).append (hT.uniquePath m v)
    have hw_supp : w.support = (hT.uniquePath r p).support ++ (hT.uniquePath m v).support := by
      dsimp only [w]; rw [hconcat, Walk.support_append, Walk.support_concat, List.append_assoc]
      congr 1; cases hT.uniquePath m v <;> rfl
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, hw_supp]
      exact List.nodup_append.mpr ⟨(hT.uniquePath_isPath r p).support_nodup,
        (hT.uniquePath_isPath m v).support_nodup, hdisj⟩
    rw [IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath hw_path, Walk.mem_support_append_iff]
    exact Or.inl (hT.uniquePath r m).end_mem_support

/-- Every subtree `H` of a tree `T` contains a unique vertex minimizing `T.dist r ·`. -/
theorem IsTree.existsUnique_mem_verts_forall_dist_le (hT : T.IsTree) (r : V) {H : T.Subgraph}
    (hH : H.IsSubtree) :
    ∃! m : V, m ∈ H.verts ∧ ∀ w ∈ H.verts, T.dist r m ≤ T.dist r w := by
  obtain ⟨m, hm, hm_eq⟩ := Nat.sInf_mem (hH.nonempty_verts.image (T.dist r))
  have hmin : ∀ w ∈ H.verts, T.dist r m ≤ T.dist r w := fun w hw ↦
    hm_eq ▸ Nat.sInf_le ⟨w, hw, rfl⟩
  exact ⟨m, ⟨hm, hmin⟩, fun m' ⟨hm', hmin'⟩ ↦ hT.isAncestor_antisymm
    (isAncestor_of_mem_verts_forall_dist_le hT hH hm' hmin' hm)
    (isAncestor_of_mem_verts_forall_dist_le hT hH hm hmin hm')⟩

/-- For any nonempty subset `S ⊆ V` in a rooted tree `(T, r)`, there exists a unique vertex in
`(T.subtreeHull S).verts` minimizing `T.dist r ·`. -/
theorem IsTree.existsUnique_mrca (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    ∃! m : V, m ∈ (T.subtreeHull S).verts ∧
      ∀ w ∈ (T.subtreeHull S).verts, T.dist r m ≤ T.dist r w :=
  IsTree.existsUnique_mem_verts_forall_dist_le hT r (hT.isSubtree_subtreeHull hS)

/-- The *most recent common ancestor* (MRCA) of a nonempty vertex set `S` in `(T, r)`: the unique
vertex in `(T.subtreeHull S).verts` minimizing `T.dist r ·`. -/
@[expose] noncomputable def IsTree.mrca (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) : V :=
  Classical.choose (IsTree.existsUnique_mrca hT r S hS)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.mrca`. -/
theorem IsTree.mrca_def (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    IsTree.mrca hT r S hS = Classical.choose (IsTree.existsUnique_mrca hT r S hS) := rfl

/-- Specification of `IsTree.mrca`: membership in `(T.subtreeHull S).verts` and minimal distance to
`r`. -/
theorem IsTree.mrca_spec (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    IsTree.mrca hT r S hS ∈ (T.subtreeHull S).verts ∧
      ∀ w ∈ (T.subtreeHull S).verts, T.dist r (IsTree.mrca hT r S hS) ≤ T.dist r w :=
  (Classical.choose_spec (IsTree.existsUnique_mrca hT r S hS)).1

/-- `IsTree.mrca hT r S hS` belongs to `(T.subtreeHull S).verts`. -/
theorem IsTree.mrca_mem_verts_subtreeHull (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    IsTree.mrca hT r S hS ∈ (T.subtreeHull S).verts :=
  (IsTree.mrca_spec hT r S hS).1

/-- `IsTree.mrca hT r S hS` minimizes `T.dist r ·` across `(T.subtreeHull S).verts`. -/
theorem IsTree.dist_mrca_le_of_mem_verts_subtreeHull (hT : T.IsTree) (r : V) {S : Set V}
    (hS : S.Nonempty) {v : V} (hv : v ∈ (T.subtreeHull S).verts) :
    T.dist r (IsTree.mrca hT r S hS) ≤ T.dist r v :=
  (IsTree.mrca_spec hT r S hS).2 v hv

/-- Uniqueness characterization of `IsTree.mrca hT r S hS`. -/
theorem IsTree.mrca_eq_iff (hT : T.IsTree) {r : V} {S : Set V} (hS : S.Nonempty) {m : V} :
    IsTree.mrca hT r S hS = m ↔
      m ∈ (T.subtreeHull S).verts ∧ ∀ w ∈ (T.subtreeHull S).verts, T.dist r m ≤ T.dist r w :=
  ⟨fun h ↦ h ▸ IsTree.mrca_spec hT r S hS,
    fun hm ↦ ((Classical.choose_spec (IsTree.existsUnique_mrca hT r S hS)).2 m hm).symm⟩

/-- Every vertex in `(T.subtreeHull S).verts` has `IsTree.mrca hT r S hS` as an ancestor. -/
theorem IsTree.isAncestor_mrca_of_mem_verts_subtreeHull (hT : T.IsTree) (r : V) {S : Set V}
    (hS : S.Nonempty) {v : V} (hv : v ∈ (T.subtreeHull S).verts) :
    hT.IsAncestor r (IsTree.mrca hT r S hS) v :=
  isAncestor_of_mem_verts_forall_dist_le hT (hT.isSubtree_subtreeHull hS)
    (IsTree.mrca_mem_verts_subtreeHull hT r S hS) (IsTree.mrca_spec hT r S hS).2 hv

/-- Every vertex `s ∈ S` has `IsTree.mrca hT r S hS` as an ancestor in `(T, r)`. -/
theorem IsTree.isAncestor_mrca_of_mem (hT : T.IsTree) (r : V) {S : Set V} (hS : S.Nonempty)
    {s : V} (hs : s ∈ S) : hT.IsAncestor r (IsTree.mrca hT r S hS) s :=
  IsTree.isAncestor_mrca_of_mem_verts_subtreeHull hT r hS (T.subset_verts_subtreeHull S hs)

/-- Universal property of `IsTree.mrca`: `v` is an ancestor of `IsTree.mrca hT r S hS` in `(T, r)`
if and only if `v` is an ancestor of every `s ∈ S`. -/
theorem IsTree.isAncestor_mrca_iff (hT : T.IsTree) {r v : V} {S : Set V} (hS : S.Nonempty) :
    hT.IsAncestor r v (IsTree.mrca hT r S hS) ↔ ∀ s ∈ S, hT.IsAncestor r v s :=
  ⟨fun hvm _ hs ↦ hT.isAncestor_trans hvm (IsTree.isAncestor_mrca_of_mem hT r hS hs), fun hall ↦
    (subtreeHull_le_of_isSubtree (isSubtree_induce_sector hT r v) hall).1
      (IsTree.mrca_mem_verts_subtreeHull hT r S hS)⟩

/-- The MRCA of a singleton `{u}` is `u`. -/
@[simp]
theorem IsTree.mrca_singleton (hT : T.IsTree) (r u : V)
    (h : ({u} : Set V).Nonempty := Set.singleton_nonempty u) :
    IsTree.mrca hT r {u} h = u := by
  have hmem := IsTree.mrca_mem_verts_subtreeHull hT r {u} h
  rwa [verts_subtreeHull_singleton, Set.mem_singleton_iff] at hmem

/-- If `S` meets the sectors of at least two distinct children `c₁ ≠ c₂` of `r`, then
`IsTree.mrca hT r S hS = r`. -/
theorem IsTree.mrca_eq_root_of_nontrivial_children (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) {c₁ c₂ : V} (hc₁ : c₁ ∈ hT.children r r) (hc₂ : c₂ ∈ hT.children r r)
    (hne : c₁ ≠ c₂) (h₁ : (hT.sector r c₁ ∩ S).Nonempty)
    (h₂ : (hT.sector r c₂ ∩ S).Nonempty) :
    IsTree.mrca hT r S hS = r := by
  obtain ⟨s₁, hs₁c, hs₁S⟩ := h₁; obtain ⟨s₂, hs₂c, hs₂S⟩ := h₂
  by_contra hmr
  obtain ⟨c, ⟨hrc, hmc⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := IsTree.mrca hT r S hS)).mp
      ⟨hT.isAncestor_root r _, hmr⟩
  have hc_eq₁ : c = c₁ := by
    by_contra hne₁
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hrc hc₁ hne₁)
      (hT.isAncestor_trans hmc (IsTree.isAncestor_mrca_of_mem hT r hS hs₁S)) hs₁c
  have hc_eq₂ : c = c₂ := by
    by_contra hne₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hrc hc₂ hne₂)
      (hT.isAncestor_trans hmc (IsTree.isAncestor_mrca_of_mem hT r hS hs₂S)) hs₂c
  exact hne (hc_eq₁.symm.trans hc_eq₂)

/-- Explicit vertex-set description of `T.subtreeHull S` in terms of `IsTree.mrca hT r S hS`: a
vertex `v` belongs to `(T.subtreeHull S).verts` iff `IsTree.mrca hT r S hS` is an ancestor of `v`
and the sector `hT.sector r v` meets `S`. -/
theorem IsTree.verts_subtreeHull_eq (hT : T.IsTree) (r : V) {S : Set V} (hS : S.Nonempty) :
    (T.subtreeHull S).verts =
      {v : V | hT.IsAncestor r (IsTree.mrca hT r S hS) v ∧ (hT.sector r v ∩ S).Nonempty} := by
  set m := IsTree.mrca hT r S hS
  set A : Set V := {v : V | hT.IsAncestor r m v ∧ (hT.sector r v ∩ S).Nonempty}
  refine Set.Subset.antisymm ?_ ?_
  · let H_A : T.Subgraph := (⊤ : T.Subgraph).induce A
    have hmA : m ∈ A :=
      let ⟨s₀, hs₀⟩ := hS
      ⟨hT.isAncestor_refl r m, ⟨s₀, IsTree.isAncestor_mrca_of_mem hT r hS hs₀, hs₀⟩⟩
    have hconn : H_A.Connected := by
      rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
      refine ⟨⟨m, hmA⟩, fun ⟨v, hvA⟩ ↦ ?_⟩
      have hsupp : ∀ w ∈ (hT.uniquePath m v).support, w ∈ A := fun w hw ↦ by
        have hrm := hT.isAncestor_iff_dist_add_dist_eq.mp hvA.1
        have hmw := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
        have htri₁ : T.dist r w ≤ T.dist r m + T.dist m w := hT.connected.dist_triangle
        have htri₂ : T.dist r v ≤ T.dist r w + T.dist w v := hT.connected.dist_triangle
        obtain ⟨s, hsv, hsS⟩ := hvA.2
        exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega),
          ⟨s, hT.isAncestor_trans (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)) hsv, hsS⟩⟩
      rw [← induce_eq_coe_induce_top]; exact ⟨(hT.uniquePath m v).induce A hsupp⟩
    exact (subtreeHull_le_of_isSubtree
      ((Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic H_A).mpr hconn)
      (fun s hs ↦ ⟨IsTree.isAncestor_mrca_of_mem hT r hS hs, ⟨s, hT.self_mem_sector r s, hs⟩⟩)).1
  · rintro v ⟨hmv, ⟨s, hvs, hsS⟩⟩
    have hrm := hT.isAncestor_iff_dist_add_dist_eq.mp hmv
    have hrv := hT.isAncestor_iff_dist_add_dist_eq.mp hvs
    have hrms := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hmv hvs)
    have hms : hT.IsAncestor m v s := hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact (hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_subtreeHull hS)
      (IsTree.mrca_mem_verts_subtreeHull hT r S hS) (T.subset_verts_subtreeHull S hsS)).1
      ((hT.mem_verts_pathSubgraph_iff).mpr hms)

/-- Membership characterization for `(T.subtreeHull S).verts` relative to root `r`. -/
theorem IsTree.mem_verts_subtreeHull_iff (hT : T.IsTree) (r : V) {S : Set V} (hS : S.Nonempty)
    {v : V} :
    v ∈ (T.subtreeHull S).verts ↔
      hT.IsAncestor r (IsTree.mrca hT r S hS) v ∧ (hT.sector r v ∩ S).Nonempty := by
  rw [IsTree.verts_subtreeHull_eq hT r hS]; rfl

/-- Ancestor relation in `(T.subtreeHull S).coe` rooted at `IsTree.mrca hT r S hS` agrees with
`hT.IsAncestor r` in `(T, r)`. -/
theorem IsTree.isAncestor_coe_subtreeHull_iff (hT : T.IsTree) (r : V) {S : Set V}
    (hS : S.Nonempty) (u v : (T.subtreeHull S).verts) :
    (hT.isSubtree_subtreeHull hS).isTree.IsAncestor
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ u v ↔
      hT.IsAncestor r u.1 v.1 := by
  have hH := hT.isSubtree_subtreeHull hS
  let m₀ : (T.subtreeHull S).verts :=
    ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩
  rw [hH.isTree.isAncestor_iff_dist_add_dist_eq, hT.isAncestor_iff_dist_add_dist_eq,
    coe_dist_eq_of_isSubtree hT hH m₀ u, coe_dist_eq_of_isSubtree hT hH u v,
    coe_dist_eq_of_isSubtree hT hH m₀ v]
  dsimp only [m₀]
  have hmu := hT.isAncestor_iff_dist_add_dist_eq.mp
    (IsTree.isAncestor_mrca_of_mem_verts_subtreeHull hT r hS u.2)
  have hmv := hT.isAncestor_iff_dist_add_dist_eq.mp
    (IsTree.isAncestor_mrca_of_mem_verts_subtreeHull hT r hS v.2)
  omega

/-- Child relation in `(T.subtreeHull S).coe` rooted at `IsTree.mrca hT r S hS` agrees with
`hT.IsChild r` in `(T, r)`. -/
theorem IsTree.isChild_coe_subtreeHull_iff (hT : T.IsTree) (r : V) {S : Set V} (hS : S.Nonempty)
    (u v : (T.subtreeHull S).verts) :
    (hT.isSubtree_subtreeHull hS).isTree.IsChild
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ u v ↔
      hT.IsChild r u.1 v.1 := by
  have hH := hT.isSubtree_subtreeHull hS
  rw [hH.isTree.isChild_def, hT.isChild_def, coe_adj_iff_of_isSubtree hT hH,
    IsTree.isAncestor_coe_subtreeHull_iff hT r hS u v]

/-- When `S ⊆ IsTree.rootedLeaves hT r`, a vertex `u : (T.subtreeHull S).verts` is a rooted leaf of
`(T.subtreeHull S).coe` rooted at `IsTree.mrca hT r S hS` if and only if `u.1 ∈ S`. -/
theorem IsTree.isRootedLeaf_coe_subtreeHull_iff (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r) (u : (T.subtreeHull S).verts) :
    IsTree.IsRootedLeaf (hT.isSubtree_subtreeHull hS).isTree
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ u ↔
      u.1 ∈ S := by
  rw [IsTree.isRootedLeaf_iff_forall_not_isChild]
  refine ⟨fun hno ↦ ?_, fun huS w hchild ↦ ?_⟩
  · obtain ⟨hmu, ⟨s, hus, hsS⟩⟩ := (IsTree.mem_verts_subtreeHull_iff hT r hS).mp u.2
    by_contra hu_not_S
    obtain ⟨c, ⟨huc, hsc⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u.1) (v := s)).mp
        ⟨hus, fun heq ↦ hu_not_S (heq ▸ hsS)⟩
    have hc_mem : c ∈ (T.subtreeHull S).verts := (IsTree.mem_verts_subtreeHull_iff hT r hS).mpr
      ⟨hT.isAncestor_trans hmu huc.isAncestor, ⟨s, hsc, hsS⟩⟩
    exact hno ⟨c, hc_mem⟩ ((IsTree.isChild_coe_subtreeHull_iff hT r hS u ⟨c, hc_mem⟩).mpr huc)
  · exact (IsTree.isRootedLeaf_iff_forall_not_isChild.mp (hS_sub huS)) w.1
      ((IsTree.isChild_coe_subtreeHull_iff hT r hS u w).mp hchild)

/-- When `S ⊆ IsTree.rootedLeaves hT r`, `Subtype.val` maps the rooted leaves of
`(T.subtreeHull S).coe` (rooted at `IsTree.mrca hT r S hS`) bijectively onto `S`. -/
theorem IsTree.image_val_rootedLeaves_coe_subtreeHull (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r) :
    Subtype.val ''
      IsTree.rootedLeaves (hT.isSubtree_subtreeHull hS).isTree
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ = S := by
  ext v
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (IsTree.isRootedLeaf_coe_subtreeHull_iff hT hS hS_sub u).mp hu,
    fun hv ↦ ⟨⟨v, T.subset_verts_subtreeHull S hv⟩,
      (IsTree.isRootedLeaf_coe_subtreeHull_iff hT hS hS_sub _).mpr hv, rfl⟩⟩

/-- When `S ⊆ IsTree.rootedLeaves hT r`, the MRCA `⟨IsTree.mrca hT r S hS, ...⟩` never has
outdegree `1` in `(T.subtreeHull S).coe`, so it belongs to `IsTree.keptVerts`. -/
theorem IsTree.mrca_mem_keptVerts_subtreeHull (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r) :
    (⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ :
        (T.subtreeHull S).verts) ∈
      IsTree.keptVerts (hT.isSubtree_subtreeHull hS).isTree
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ := by
  set hH := (hT.isSubtree_subtreeHull hS).isTree
  set m₀ : (T.subtreeHull S).verts :=
    ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩
  rw [IsTree.mem_keptVerts_iff]; intro hcard1
  obtain ⟨c₀, hc₀_eq⟩ := Set.ncard_eq_one.mp hcard1
  have hc₀ : hH.IsChild m₀ m₀ c₀ := Set.singleton_subset_iff.mp hc₀_eq.symm.subset
  have hc₀_T : hT.IsChild r m₀.1 c₀.1 := (IsTree.isChild_coe_subtreeHull_iff hT r hS m₀ c₀).mp hc₀
  have hall : ∀ s ∈ S, hT.IsAncestor r c₀.1 s := fun s hs ↦ by
    let s₀ : (T.subtreeHull S).verts := ⟨s, T.subset_verts_subtreeHull S hs⟩
    have hs_ne : s₀ ≠ m₀ := fun heq ↦
      (IsTree.isRootedLeaf_iff_forall_not_isChild.mp (hS_sub (heq ▸ hs))) c₀.1 hc₀_T
    obtain ⟨c', ⟨hmc', hsc'⟩, -⟩ :=
      (hH.mem_sector_ne_iff_existsUnique_child (o := m₀) (u := m₀) (v := s₀)).mp
        ⟨hH.isAncestor_root m₀ s₀, hs_ne⟩
    have hc'_eq : c' = c₀ :=
      Set.mem_singleton_iff.mp (hc₀_eq ▸ show c' ∈ hH.children m₀ m₀ from hmc')
    exact (IsTree.isAncestor_coe_subtreeHull_iff hT r hS c₀ s₀).mp (hc'_eq ▸ hsc')
  exact hT.notMem_sector_of_isChild hc₀_T ((IsTree.isAncestor_mrca_iff hT hS).mpr hall)

private lemma mrca_anc_of_root (hT : T.IsTree) {r : V} {S : Set V} {hS : S.Nonempty}
    (hmr : IsTree.mrca hT r S hS = r) (w : V) : hT.IsAncestor r (IsTree.mrca hT r S hS) w := by
  rw [hmr]; exact hT.isAncestor_root r w

private lemma RootedTreeIso.isAncestor_iff {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso T₁ r₁ T₂ r₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {u v : V₁} :
    hT₂.IsAncestor r₂ (φ u) (φ v) ↔ hT₁.IsAncestor r₁ u v := by
  rw [hT₂.isAncestor_iff_dist_add_dist_eq, hT₁.isAncestor_iff_dist_add_dist_eq]
  have hd1 : T₂.dist r₂ (φ u) = T₁.dist r₁ u := by simpa [φ.map_root] using φ.1.dist_eq r₁ u
  have hd2 : T₂.dist (φ u) (φ v) = T₁.dist u v := φ.1.dist_eq u v
  have hd3 : T₂.dist r₂ (φ v) = T₁.dist r₁ v := by simpa [φ.map_root] using φ.1.dist_eq r₁ v
  rw [hd1, hd2, hd3]

private lemma RootedTreeIso.mrca_image {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso T₁ r₁ T₂ r₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {S : Set V₁} (hS : S.Nonempty) :
    IsTree.mrca hT₂ r₂ (φ '' S) (hS.image φ) = φ (IsTree.mrca hT₁ r₁ S hS) := by
  set m₁ := IsTree.mrca hT₁ r₁ S hS; set m₂ := IsTree.mrca hT₂ r₂ (φ '' S) (hS.image φ)
  have hle₁ : hT₂.IsAncestor r₂ (φ m₁) m₂ := by
    rw [IsTree.isAncestor_mrca_iff hT₂ (hS.image φ)]; rintro _ ⟨s, hs, rfl⟩
    exact (RootedTreeIso.isAncestor_iff φ hT₁ hT₂).mpr (IsTree.isAncestor_mrca_of_mem hT₁ r₁ hS hs)
  have hm₂ : ∀ s ∈ S, hT₁.IsAncestor r₁ (φ.symm m₂) s := by
    intro s hs
    have hanc := (RootedTreeIso.isAncestor_iff φ.symm hT₂ hT₁).mpr
      (IsTree.isAncestor_mrca_of_mem hT₂ r₂ (hS.image φ) ⟨s, hs, rfl⟩)
    rwa [φ.symm_apply_apply] at hanc
  have hle₂ : hT₂.IsAncestor r₂ m₂ (φ m₁) := by
    simpa [φ.apply_symm_apply] using
      (RootedTreeIso.isAncestor_iff φ hT₁ hT₂).mpr ((IsTree.isAncestor_mrca_iff hT₁ hS).mpr hm₂)
  exact hT₂.isAncestor_antisymm hle₂ hle₁

private lemma RootedTreeIso.mem_verts_subtreeHull_image_iff {r₁ : V₁} {r₂ : V₂}
    (φ : RootedTreeIso T₁ r₁ T₂ r₂) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {S : Set V₁}
    (hS : S.Nonempty) (v : V₁) :
    φ v ∈ (T₂.subtreeHull (φ '' S)).verts ↔ v ∈ (T₁.subtreeHull S).verts := by
  rw [IsTree.mem_verts_subtreeHull_iff hT₂ r₂ (hS.image φ),
    IsTree.mem_verts_subtreeHull_iff hT₁ r₁ hS,
    RootedTreeIso.mrca_image φ hT₁ hT₂ hS, RootedTreeIso.isAncestor_iff φ hT₁ hT₂]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, ⟨hanc, s, hsS, h⟩⟩ ↦
        ⟨s, (RootedTreeIso.isAncestor_iff φ hT₁ hT₂).mp (h ▸ hanc), hsS⟩,
      fun ⟨s, hanc, hsS⟩ ↦
        ⟨φ s, (RootedTreeIso.isAncestor_iff φ hT₁ hT₂).mpr hanc, ⟨s, hsS, rfl⟩⟩⟩

private lemma isRootedLeaf_subtreeGraph_iff (hT : T.IsTree) (r v : V)
    (x : subtreeVerts T hT r v) :
    IsTree.IsRootedLeaf (hT.isTree_subtreeGraph r v) ⟨v, self_mem_subtreeVerts hT r v⟩ x ↔
      IsTree.IsRootedLeaf hT r x.1 := by
  rw [IsTree.isRootedLeaf_iff_forall_not_isChild, IsTree.isRootedLeaf_iff_forall_not_isChild]
  exact ⟨fun h w hxw ↦ h ⟨w, hT.mem_subtreeVerts_of_isChild x.2 hxw⟩
      ((hT.isChild_subtreeGraph_iff r v x _).mpr hxw),
    fun h y hxy ↦ h y.1 ((hT.isChild_subtreeGraph_iff r v x y).mp hxy)⟩

private lemma isAncestor_subtreeGraph_iff (hT : T.IsTree) (r v : V)
    (x y : subtreeVerts T hT r v) :
    (hT.isTree_subtreeGraph r v).IsAncestor ⟨v, self_mem_subtreeVerts hT r v⟩ x y ↔
      hT.IsAncestor r x.1 y.1 := by
  have hS := hT.isTree_subtreeGraph r v
  let v₀ : subtreeVerts T hT r v := ⟨v, self_mem_subtreeVerts hT r v⟩
  have hdist : ∀ a b : subtreeVerts T hT r v,
      (subtreeGraph T hT r v).dist a b = T.dist a.1 b.1 := by
    intro a b
    have heq := hT.uniquePath_eq_of_isPath
      (((hS.uniquePath_isPath a b).map (f := (Embedding.induce (G := T) _).toHom)
        Subtype.val_injective))
    change _ = T.dist ((Embedding.induce (G := T) (subtreeVerts T hT r v)).toHom a)
      ((Embedding.induce (G := T) (subtreeVerts T hT r v)).toHom b)
    rw [← hS.uniquePath_length_eq_dist, ← hT.uniquePath_length_eq_dist, ← heq, Walk.length_map]
  rw [hS.isAncestor_iff_dist_add_dist_eq, hT.isAncestor_iff_dist_add_dist_eq,
    hdist v₀ x, hdist x y, hdist v₀ y]
  dsimp only [v₀]
  have hvx := hT.isAncestor_iff_dist_add_dist_eq.mp x.2
  have hvy := hT.isAncestor_iff_dist_add_dist_eq.mp y.2
  omega

end MRCAAndSubtreeHull

/-! ### 2. Leaf-Induced Subtrees and Isomorphism Counting -/

section LeafInducedSubtree

variable {V V₁ V₂ : Type*} [Finite V] [Finite V₁] [Finite V₂]
  {T : SimpleGraph V} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- The *leaf-induced topological subtree* of `(T, r)` spanned by a nonempty vertex subset `S`:
obtained by taking the subtree hull `T.subtreeHull S` rooted at `IsTree.mrca hT r S hS` and
suppressing all outdegree-`1` vertices via `PaperLib.SimpleGraph.suppressedTree`. -/
@[expose] noncomputable def IsTree.leafInducedSubtree (hT : T.IsTree) (r : V) (S : Set V)
    (hS : S.Nonempty) :
    SimpleGraph (IsTree.keptVerts (hT.isSubtree_subtreeHull hS).isTree
      ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩) :=
  suppressedTree (T.subtreeHull S).coe (hT.isSubtree_subtreeHull hS).isTree
    ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.leafInducedSubtree`. -/
theorem IsTree.leafInducedSubtree_def (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    IsTree.leafInducedSubtree hT r S hS =
      suppressedTree (T.subtreeHull S).coe (hT.isSubtree_subtreeHull hS).isTree
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ := rfl

/-- The root vertex of `IsTree.leafInducedSubtree hT r S hS`. -/
@[expose] noncomputable def IsTree.leafInducedRoot (hT : T.IsTree) (r : V) (S : Set V)
    (hS : S.Nonempty) :
    IsTree.keptVerts (hT.isSubtree_subtreeHull hS).isTree
      ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩ :=
  ⟨IsTree.suppressedRoot (hT.isSubtree_subtreeHull hS).isTree
      ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩,
    IsTree.suppressedRoot_mem_keptVerts (hT.isSubtree_subtreeHull hS).isTree
      ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.leafInducedRoot`. -/
theorem IsTree.leafInducedRoot_def (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    IsTree.leafInducedRoot hT r S hS =
      ⟨IsTree.suppressedRoot (hT.isSubtree_subtreeHull hS).isTree
          ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩,
        IsTree.suppressedRoot_mem_keptVerts (hT.isSubtree_subtreeHull hS).isTree
          ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩⟩ := rfl

/-- When `S ⊆ IsTree.rootedLeaves hT r`, the underlying ambient vertex of
`IsTree.leafInducedRoot hT r S hS` is `IsTree.mrca hT r S hS`. -/
theorem IsTree.leafInducedRoot_val_eq_mrca (hT : T.IsTree) {r : V} {S : Set V} (hS : S.Nonempty)
    (hS_sub : S ⊆ IsTree.rootedLeaves hT r) :
    (IsTree.leafInducedRoot hT r S hS).1.1 = IsTree.mrca hT r S hS := by
  have hm := IsTree.mrca_mem_keptVerts_subtreeHull hT hS hS_sub
  change ((IsTree.collapseMap (hT.isSubtree_subtreeHull hS).isTree _ _).1).1 = _
  rw [IsTree.collapseMap_of_mem_keptVerts (hT.isSubtree_subtreeHull hS).isTree hm]

/-- Every leaf-induced subtree `IsTree.leafInducedSubtree hT r S hS` is a tree. -/
theorem isTree_leafInducedSubtree (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    (IsTree.leafInducedSubtree hT r S hS).IsTree :=
  isTree_suppressedTree _ _ _

/-- Every leaf-induced subtree `IsTree.leafInducedSubtree hT r S hS` rooted at
`IsTree.leafInducedRoot hT r S hS` is a topological tree. -/
theorem isTopologicalTree_leafInducedSubtree (hT : T.IsTree) (r : V) (S : Set V)
    (hS : S.Nonempty) :
    IsTopologicalTree (IsTree.leafInducedSubtree hT r S hS) (IsTree.leafInducedRoot hT r S hS) :=
  isTopologicalTree_suppressedTree _ _ _

/-- Canonical bijection via `Subtype.val` between the rooted leaves of
`IsTree.leafInducedSubtree hT r S hS` and `S` when `S ⊆ IsTree.rootedLeaves hT r`. -/
@[expose] noncomputable def leafInducedSubtreeRootedLeavesEquiv (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r) :
    IsTree.rootedLeaves (isTree_leafInducedSubtree hT r S hS)
      (IsTree.leafInducedRoot hT r S hS) ≃ S where
  toFun u := ⟨u.1.1.1, (IsTree.isRootedLeaf_coe_subtreeHull_iff hT hS hS_sub u.1.1).mp
    ((suppressedTreeRootedLeavesEquiv _ _ _ u).2)⟩
  invFun s :=
    (suppressedTreeRootedLeavesEquiv (T.subtreeHull S).coe
      (hT.isSubtree_subtreeHull hS).isTree
      ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩).symm
      ⟨⟨s.1, T.subset_verts_subtreeHull S s.2⟩,
        (IsTree.isRootedLeaf_coe_subtreeHull_iff hT hS hS_sub _).mpr s.2⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl

@[simp]
theorem leafInducedSubtreeRootedLeavesEquiv_apply_val (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r)
    (u : IsTree.rootedLeaves (isTree_leafInducedSubtree hT r S hS)
      (IsTree.leafInducedRoot hT r S hS)) :
    (leafInducedSubtreeRootedLeavesEquiv hT hS hS_sub u).1 = u.1.1.1 := rfl

@[simp]
theorem leafInducedSubtreeRootedLeavesEquiv_symm_apply_val (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r) (s : S) :
    ((leafInducedSubtreeRootedLeavesEquiv hT hS hS_sub).symm s).1.1.1 = s.1 := rfl

/-- When `S ⊆ IsTree.rootedLeaves hT r`, the number of rooted leaves of
`IsTree.leafInducedSubtree hT r S hS` equals `S.ncard`. -/
theorem ncard_rootedLeaves_leafInducedSubtree (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hS_sub : S ⊆ IsTree.rootedLeaves hT r) :
    (IsTree.rootedLeaves (isTree_leafInducedSubtree hT r S hS)
      (IsTree.leafInducedRoot hT r S hS)).ncard = S.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (leafInducedSubtreeRootedLeavesEquiv hT hS hS_sub)

/-- Edmonds' canonical `CanonTree` label of the leaf-induced topological subtree
`(IsTree.leafInducedSubtree hT r S hS, IsTree.leafInducedRoot hT r S hS)`. -/
@[expose] noncomputable def IsTree.leafInducedCanon (hT : T.IsTree) (r : V) (S : Set V)
    (hS : S.Nonempty) : CanonTree :=
  canonLabel (IsTree.leafInducedSubtree hT r S hS) (isTree_leafInducedSubtree hT r S hS)
    (IsTree.leafInducedRoot hT r S hS) (IsTree.leafInducedRoot hT r S hS)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.leafInducedCanon`. -/
theorem IsTree.leafInducedCanon_def (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    IsTree.leafInducedCanon hT r S hS =
      canonLabel (IsTree.leafInducedSubtree hT r S hS) (isTree_leafInducedSubtree hT r S hS)
        (IsTree.leafInducedRoot hT r S hS) (IsTree.leafInducedRoot hT r S hS) := rfl

/-- `IsTree.leafInducedCanon hT r S hS` equals `CanonTree.suppress` applied to the root canonical
label of `(T.subtreeHull S).coe` at `IsTree.mrca hT r S hS`. -/
theorem IsTree.leafInducedCanon_eq_suppress_canonLabel_subtreeHull (hT : T.IsTree) (r : V)
    (S : Set V) (hS : S.Nonempty) :
    IsTree.leafInducedCanon hT r S hS =
      CanonTree.suppress (canonLabel (T.subtreeHull S).coe (hT.isSubtree_subtreeHull hS).isTree
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩
        ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩) :=
  canonLabel_suppressedTree _ _ _

/-- Every `IsTree.leafInducedCanon hT r S hS` satisfies `CanonTree.IsCanon`. -/
theorem isCanon_leafInducedCanon (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    (IsTree.leafInducedCanon hT r S hS).IsCanon :=
  isCanon_canonLabel _ _ _ _

/-- Every `IsTree.leafInducedCanon hT r S hS` satisfies `CanonTree.IsTopological`. -/
theorem isTopological_leafInducedCanon (hT : T.IsTree) (r : V) (S : Set V) (hS : S.Nonempty) :
    CanonTree.IsTopological (IsTree.leafInducedCanon hT r S hS) :=
  (isTopologicalTree_iff_isTopological_canonLabel _ _ _).mp
    (isTopologicalTree_leafInducedSubtree hT r S hS)

/-- Two leaf-induced subtrees have equal `leafInducedCanon` if and only if they are
`RootedTreeIso`-isomorphic. -/
theorem leafInducedCanon_eq_iff_nonempty_rootedTreeIso (hT₁ : T₁.IsTree) {r₁ : V₁} {S₁ : Set V₁}
    (hS₁ : S₁.Nonempty) (hT₂ : T₂.IsTree) {r₂ : V₂} {S₂ : Set V₂} (hS₂ : S₂.Nonempty) :
    IsTree.leafInducedCanon hT₁ r₁ S₁ hS₁ = IsTree.leafInducedCanon hT₂ r₂ S₂ hS₂ ↔
      Nonempty (RootedTreeIso
        (IsTree.leafInducedSubtree hT₁ r₁ S₁ hS₁) (IsTree.leafInducedRoot hT₁ r₁ S₁ hS₁)
        (IsTree.leafInducedSubtree hT₂ r₂ S₂ hS₂) (IsTree.leafInducedRoot hT₂ r₂ S₂ hS₂)) :=
  canonLabel_eq_iff_nonempty_rootedTreeIso
    (isTree_leafInducedSubtree hT₁ r₁ S₁ hS₁) (isTree_leafInducedSubtree hT₂ r₂ S₂ hS₂)

/-- When `S ⊆ IsTree.rootedLeaves hT r`,
`CanonTree.leafCount (IsTree.leafInducedCanon hT r S hS) = S.ncard`. -/
theorem leafCount_leafInducedCanon (hT : T.IsTree) {r : V} {S : Set V} (hS : S.Nonempty)
    (hS_sub : S ⊆ IsTree.rootedLeaves hT r) :
    CanonTree.leafCount (IsTree.leafInducedCanon hT r S hS) = S.ncard := by
  rw [IsTree.leafInducedCanon_def, canonLabel_leafCount_eq_ncard_rootedLeaves,
    ncard_rootedLeaves_leafInducedSubtree hT hS hS_sub]

/-- The leaf-induced canonical shape of any singleton `{u}` is `CanonTree.node []`. -/
@[simp]
theorem leafInducedCanon_singleton (hT : T.IsTree) (r u : V)
    (h : ({u} : Set V).Nonempty := Set.singleton_nonempty u) :
    IsTree.leafInducedCanon hT r {u} h = CanonTree.node [] := by
  classical
  have _ := Fintype.ofFinite V
  have hsub : Subsingleton (T.subtreeHull ({u} : Set V)).verts :=
    ⟨fun a b ↦ Subtype.ext <|
      (Set.mem_singleton_iff.mp ((verts_subtreeHull_singleton T u).subset a.2)).trans
      (Set.mem_singleton_iff.mp ((verts_subtreeHull_singleton T u).subset b.2)).symm⟩
  rw [IsTree.leafInducedCanon_def, canonLabel_eq_node_sort]
  have hempty : ((isTree_leafInducedSubtree hT r {u} h).children
      (IsTree.leafInducedRoot hT r {u} h) (IsTree.leafInducedRoot hT r {u} h)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hc ↦ hc.ne (Subsingleton.elim _ w)
  have hfin : ((isTree_leafInducedSubtree hT r {u} h).children
      (IsTree.leafInducedRoot hT r {u} h) (IsTree.leafInducedRoot hT r {u} h)).toFinset = ∅ := by
    ext x; simp [hempty]
  simp [hfin]

/-- Equivalence relation on nonempty subsets of `IsTree.rootedLeaves hT r` identifying subsets
whose leaf-induced topological subtrees are rooted-isomorphic. -/
@[expose] def IsTree.leafInducedIsoSetoid (hT : T.IsTree) (r : V) :
    Setoid {S : Finset V // S.Nonempty ∧ (S : Set V) ⊆ IsTree.rootedLeaves hT r} where
  r S₁ S₂ :=
    Nonempty (RootedTreeIso
      (IsTree.leafInducedSubtree hT r (S₁.1 : Set V) (Finset.coe_nonempty.mpr S₁.2.1))
      (IsTree.leafInducedRoot hT r (S₁.1 : Set V) (Finset.coe_nonempty.mpr S₁.2.1))
      (IsTree.leafInducedSubtree hT r (S₂.1 : Set V) (Finset.coe_nonempty.mpr S₂.2.1))
      (IsTree.leafInducedRoot hT r (S₂.1 : Set V) (Finset.coe_nonempty.mpr S₂.2.1)))
  iseqv :=
    { refl := fun _ ↦ ⟨RootedTreeIso.refl _ _⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- Relation characterization for `PaperLib.SimpleGraph.IsTree.leafInducedIsoSetoid`. -/
theorem IsTree.leafInducedIsoSetoid_rel_iff (hT : T.IsTree) (r : V)
    (S₁ S₂ : {S : Finset V // S.Nonempty ∧ (S : Set V) ⊆ IsTree.rootedLeaves hT r}) :
    (IsTree.leafInducedIsoSetoid hT r).r S₁ S₂ ↔
      Nonempty (RootedTreeIso
        (IsTree.leafInducedSubtree hT r (S₁.1 : Set V) (Finset.coe_nonempty.mpr S₁.2.1))
        (IsTree.leafInducedRoot hT r (S₁.1 : Set V) (Finset.coe_nonempty.mpr S₁.2.1))
        (IsTree.leafInducedSubtree hT r (S₂.1 : Set V) (Finset.coe_nonempty.mpr S₂.2.1))
        (IsTree.leafInducedRoot hT r (S₂.1 : Set V) (Finset.coe_nonempty.mpr S₂.2.1))) := Iff.rfl

/-- Number of rooted isomorphism classes of leaf-induced topological subtrees of `(T, r)`. -/
@[expose] noncomputable def IsTree.leafInducedCount (hT : T.IsTree) (r : V) : ℕ :=
  Nat.card (Quotient (IsTree.leafInducedIsoSetoid hT r))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.leafInducedCount`. -/
theorem IsTree.leafInducedCount_def (hT : T.IsTree) (r : V) :
    IsTree.leafInducedCount hT r = Nat.card (Quotient (IsTree.leafInducedIsoSetoid hT r)) := rfl

/-- The `Finset` of canonical tree shapes `IsTree.leafInducedCanon hT r S hS` realized by nonempty
subsets `S` of `IsTree.rootedLeafFinset hT r`. -/
@[expose] noncomputable def IsTree.leafInducedCanonFinset (hT : T.IsTree) (r : V) :
    Finset CanonTree :=
  (((IsTree.rootedLeafFinset hT r).powerset.subtype fun S : Finset V ↦ S.Nonempty).image fun S ↦
    IsTree.leafInducedCanon hT r (S.1 : Set V) (Finset.coe_nonempty.mpr S.2))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.leafInducedCanonFinset`. -/
theorem IsTree.leafInducedCanonFinset_def (hT : T.IsTree) (r : V) :
    IsTree.leafInducedCanonFinset hT r =
      (((IsTree.rootedLeafFinset hT r).powerset.subtype fun S : Finset V ↦ S.Nonempty).image
        fun S ↦ IsTree.leafInducedCanon hT r (S.1 : Set V) (Finset.coe_nonempty.mpr S.2)) := rfl

private lemma leafInducedCanon_congr (hT : T.IsTree) (r : V) {S₁ S₂ : Set V} (h : S₁ = S₂)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    IsTree.leafInducedCanon hT r S₁ hS₁ = IsTree.leafInducedCanon hT r S₂ hS₂ := by
  subst h; rfl

/-- `Finset`-level membership characterization of `IsTree.leafInducedCanonFinset hT r`. -/
theorem IsTree.mem_leafInducedCanonFinset_iff_finset {hT : T.IsTree} {r : V} {t : CanonTree} :
    t ∈ IsTree.leafInducedCanonFinset hT r ↔
      ∃ (S : Finset V) (hS : S.Nonempty),
        S ⊆ IsTree.rootedLeafFinset hT r ∧
          IsTree.leafInducedCanon hT r (S : Set V) (Finset.coe_nonempty.mpr hS) = t := by
  rw [IsTree.leafInducedCanonFinset_def, Finset.mem_image]
  exact ⟨fun ⟨⟨S, hSne⟩, hmem, hcanon⟩ ↦
      ⟨S, hSne, Finset.mem_powerset.mp (Finset.mem_subtype.mp hmem), hcanon⟩,
    fun ⟨S, hSne, hsub, hcanon⟩ ↦
      ⟨⟨S, hSne⟩, Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hsub), hcanon⟩⟩

@[grind =]
theorem IsTree.mem_leafInducedCanonFinset_iff {hT : T.IsTree} {r : V} {t : CanonTree} :
    t ∈ IsTree.leafInducedCanonFinset hT r ↔
      ∃ (S : Set V) (hS : S.Nonempty),
        S ⊆ IsTree.rootedLeaves hT r ∧ IsTree.leafInducedCanon hT r S hS = t := by
  rw [IsTree.mem_leafInducedCanonFinset_iff_finset]
  refine ⟨fun ⟨S, hSne, hsub, hcanon⟩ ↦ ⟨(S : Set V), Finset.coe_nonempty.mpr hSne,
      (Finset.coe_subset.mpr hsub).trans (IsTree.coe_rootedLeafFinset hT r).subset, hcanon⟩, ?_⟩
  rintro ⟨S, hSne, hsub, hcanon⟩
  let Sf : Finset V := (Set.toFinite S).toFinset
  have hcoe : (Sf : Set V) = S := Set.Finite.coe_toFinset _
  have hSf_ne : Sf.Nonempty := Finset.coe_nonempty.mp (hcoe.symm ▸ hSne)
  refine ⟨Sf, hSf_ne, ?_, (leafInducedCanon_congr hT r hcoe _ hSne).trans hcanon⟩
  rw [← Finset.coe_subset, hcoe, IsTree.coe_rootedLeafFinset]; exact hsub

/-- Every tree shape in `IsTree.leafInducedCanonFinset hT r` satisfies `CanonTree.IsCanon`. -/
theorem mem_leafInducedCanonFinset_isCanon {hT : T.IsTree} {r : V} {t : CanonTree}
    (ht : t ∈ IsTree.leafInducedCanonFinset hT r) : t.IsCanon := by
  obtain ⟨S, hS, -, rfl⟩ := IsTree.mem_leafInducedCanonFinset_iff.mp ht
  exact isCanon_leafInducedCanon hT r S hS

/-- Every tree shape in `IsTree.leafInducedCanonFinset hT r` satisfies
`CanonTree.IsTopological`. -/
theorem mem_leafInducedCanonFinset_isTopological {hT : T.IsTree} {r : V} {t : CanonTree}
    (ht : t ∈ IsTree.leafInducedCanonFinset hT r) : CanonTree.IsTopological t := by
  obtain ⟨S, hS, -, rfl⟩ := IsTree.mem_leafInducedCanonFinset_iff.mp ht
  exact isTopological_leafInducedCanon hT r S hS

/-- Canonical bijection between the isomorphism quotient
`Quotient (IsTree.leafInducedIsoSetoid hT r)` and `IsTree.leafInducedCanonFinset hT r`. -/
@[expose] noncomputable def IsTree.leafInducedQuotientEquivCanonFinset (hT : T.IsTree) (r : V) :
    Quotient (IsTree.leafInducedIsoSetoid hT r) ≃ IsTree.leafInducedCanonFinset hT r :=
  Equiv.ofBijective
    (Quotient.lift
      (fun S : {S : Finset V // S.Nonempty ∧ (S : Set V) ⊆ IsTree.rootedLeaves hT r} ↦
        ⟨IsTree.leafInducedCanon hT r (S.1 : Set V) (Finset.coe_nonempty.mpr S.2.1),
          IsTree.mem_leafInducedCanonFinset_iff.mpr
            ⟨(S.1 : Set V), Finset.coe_nonempty.mpr S.2.1, S.2.2, rfl⟩⟩)
      fun _ _ hrel ↦ Subtype.ext <|
        (leafInducedCanon_eq_iff_nonempty_rootedTreeIso hT _ hT _).mpr hrel)
    ⟨Quotient.ind₂ fun _ _ heq ↦ Quotient.sound <|
        (leafInducedCanon_eq_iff_nonempty_rootedTreeIso hT _ hT _).mp (congrArg Subtype.val heq),
      fun ⟨_, ht⟩ ↦ by
        obtain ⟨S, hSne, hsub, hcanon⟩ := IsTree.mem_leafInducedCanonFinset_iff_finset.mp ht
        exact ⟨Quotient.mk (IsTree.leafInducedIsoSetoid hT r) ⟨S, hSne,
          (Finset.coe_subset.mpr hsub).trans (IsTree.coe_rootedLeafFinset hT r).subset⟩,
          Subtype.ext hcanon⟩⟩

@[simp]
theorem IsTree.leafInducedQuotientEquivCanonFinset_mk_val (hT : T.IsTree) (r : V)
    (S : {S : Finset V // S.Nonempty ∧ (S : Set V) ⊆ IsTree.rootedLeaves hT r}) :
    (IsTree.leafInducedQuotientEquivCanonFinset hT r (Quotient.mk _ S)).1 =
      IsTree.leafInducedCanon hT r (S.1 : Set V) (Finset.coe_nonempty.mpr S.2.1) := rfl

/-- The number of leaf-induced isomorphism classes `IsTree.leafInducedCount hT r` equals the
cardinality of `IsTree.leafInducedCanonFinset hT r`. -/
theorem IsTree.leafInducedCount_eq_card_leafInducedCanonFinset (hT : T.IsTree) (r : V) :
    IsTree.leafInducedCount hT r = (IsTree.leafInducedCanonFinset hT r).card := by
  rw [IsTree.leafInducedCount_def, Nat.card_congr (IsTree.leafInducedQuotientEquivCanonFinset hT r),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Rooted tree isomorphisms preserve `IsTree.leafInducedCanon`. -/
theorem RootedTreeIso.leafInducedCanon_image {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso T₁ r₁ T₂ r₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {S : Set V₁} (hS : S.Nonempty) :
    IsTree.leafInducedCanon hT₂ r₂ (φ '' S) (hS.image φ) =
      IsTree.leafInducedCanon hT₁ r₁ S hS := by
  have hH₁ := hT₁.isSubtree_subtreeHull hS
  have hH₂ := hT₂.isSubtree_subtreeHull (hS.image φ)
  let e : (T₁.subtreeHull S).verts ≃ (T₂.subtreeHull (φ '' S)).verts :=
    { toFun := fun x ↦
        ⟨φ x.1, (RootedTreeIso.mem_verts_subtreeHull_image_iff φ hT₁ hT₂ hS x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1,
        (RootedTreeIso.mem_verts_subtreeHull_image_iff φ hT₁ hT₂ hS _).mp
          (by rw [φ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  let ψ : RootedTreeIso (T₁.subtreeHull S).coe
      ⟨IsTree.mrca hT₁ r₁ S hS, IsTree.mrca_mem_verts_subtreeHull hT₁ r₁ S hS⟩
      (T₂.subtreeHull (φ '' S)).coe
      ⟨IsTree.mrca hT₂ r₂ (φ '' S) (hS.image φ),
        IsTree.mrca_mem_verts_subtreeHull hT₂ r₂ (φ '' S) (hS.image φ)⟩ :=
    ⟨⟨e, fun {x y} ↦ by
      rw [coe_adj_iff_of_isSubtree hT₂ hH₂, coe_adj_iff_of_isSubtree hT₁ hH₁]
      exact φ.map_adj_iff x.1 y.1⟩, Subtype.ext (RootedTreeIso.mrca_image φ hT₁ hT₂ hS).symm⟩
  symm
  exact (leafInducedCanon_eq_iff_nonempty_rootedTreeIso hT₁ hS hT₂ (hS.image φ)).mpr
    (nonempty_rootedTreeIso_suppressedTree hH₁.isTree hH₂.isTree ⟨ψ⟩)

/-- Rooted-isomorphic finite trees have identical `leafInducedCanonFinset`. -/
theorem RootedTreeIso.leafInducedCanonFinset_eq {r₁ : V₁} {r₂ : V₂}
    (φ : RootedTreeIso T₁ r₁ T₂ r₂) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) :
    IsTree.leafInducedCanonFinset hT₁ r₁ = IsTree.leafInducedCanonFinset hT₂ r₂ := by
  ext t; simp only [IsTree.mem_leafInducedCanonFinset_iff]
  exact ⟨fun ⟨S, hS, hsub, h⟩ ↦ ⟨φ '' S, hS.image φ,
      RootedTreeIso.image_rootedLeaves φ hT₁ hT₂ ▸ Set.image_mono hsub,
      (RootedTreeIso.leafInducedCanon_image φ hT₁ hT₂ hS).trans h⟩,
    fun ⟨S, hS, hsub, h⟩ ↦ ⟨φ.symm '' S, hS.image φ.symm,
      RootedTreeIso.image_rootedLeaves φ.symm hT₂ hT₁ ▸ Set.image_mono hsub,
      (RootedTreeIso.leafInducedCanon_image φ.symm hT₂ hT₁ hS).trans h⟩⟩

/-- Rooted-isomorphic finite trees have equal `leafInducedCount`. -/
theorem RootedTreeIso.leafInducedCount_eq {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso T₁ r₁ T₂ r₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) :
    IsTree.leafInducedCount hT₁ r₁ = IsTree.leafInducedCount hT₂ r₂ := by
  rw [IsTree.leafInducedCount_eq_card_leafInducedCanonFinset,
    IsTree.leafInducedCount_eq_card_leafInducedCanonFinset,
    RootedTreeIso.leafInducedCanonFinset_eq φ hT₁ hT₂]

end LeafInducedSubtree

/-! ### 3. Branch Decomposition, Universal Lower Bound, and Star Evaluation -/

section BranchDecomposition

variable {V : Type*} [Finite V] {T : SimpleGraph V}

/-- When the root `r` has no children (`hT.children r r = ∅`), `IsTree.leafInducedCanonFinset hT r`
consists solely of `CanonTree.node []`. -/
theorem IsTree.leafInducedCanonFinset_eq_of_children_empty (hT : T.IsTree) {r : V}
    (hempty : hT.children r r = ∅) :
    IsTree.leafInducedCanonFinset hT r = {CanonTree.node []} := by
  have hsub : Subsingleton V := (IsTree.isRootedLeaf_root_iff hT r).mp hempty
  have hleaves : IsTree.rootedLeaves hT r = {r} :=
    (IsTree.rootedLeaves_eq_singleton_root_iff hT r).mpr hsub
  ext t; rw [IsTree.mem_leafInducedCanonFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨S, hS, hS_sub, ht⟩ ↦ ?_, fun ht ↦ ht ▸
    ⟨{r}, Set.singleton_nonempty r, hleaves.symm.subset, leafInducedCanon_singleton hT r r⟩⟩
  have hSr : S = {r} := Set.Subset.antisymm (hS_sub.trans hleaves.subset)
    (Set.singleton_subset_iff.mpr (by obtain ⟨x, hx⟩ := hS; rwa [Subsingleton.elim r x]))
  subst hSr; exact ht.symm.trans (leafInducedCanon_singleton hT r r hS)

/-- When `hT.children r r = ∅`, `IsTree.leafInducedCount hT r = 1`. -/
theorem IsTree.leafInducedCount_eq_one_of_children_empty (hT : T.IsTree) {r : V}
    (hempty : hT.children r r = ∅) :
    IsTree.leafInducedCount hT r = 1 := by
  rw [IsTree.leafInducedCount_eq_card_leafInducedCanonFinset,
    IsTree.leafInducedCanonFinset_eq_of_children_empty hT hempty, Finset.card_singleton]

private lemma leafInducedCanon_subtreeGraph_eq (hT : T.IsTree) (r v : V)
    {S : Set (subtreeVerts T hT r v)} (hS : S.Nonempty) :
    IsTree.leafInducedCanon (hT.isTree_subtreeGraph r v) ⟨v, self_mem_subtreeVerts hT r v⟩ S hS =
      IsTree.leafInducedCanon hT r (Subtype.val '' S) (hS.image Subtype.val) := by
  set T_v := subtreeGraph T hT r v
  set hT_v := hT.isTree_subtreeGraph r v
  set v₀ : subtreeVerts T hT r v := ⟨v, self_mem_subtreeVerts hT r v⟩
  set S' : Set V := Subtype.val '' S
  have hS' : S'.Nonempty := hS.image Subtype.val
  have hm_eq : (IsTree.mrca hT_v v₀ S hS).1 = IsTree.mrca hT r S' hS' := by
    have hm₁ : hT.IsAncestor r (IsTree.mrca hT_v v₀ S hS).1 (IsTree.mrca hT r S' hS') :=
      (IsTree.isAncestor_mrca_iff hT hS').mpr fun _ ⟨s, hs, hval⟩ ↦ hval ▸
        (isAncestor_subtreeGraph_iff hT r v _ s).mp (IsTree.isAncestor_mrca_of_mem hT_v v₀ hS hs)
    have hm_in_v : IsTree.mrca hT r S' hS' ∈ subtreeVerts T hT r v := by
      rw [subtreeVerts_eq_sector, IsTree.mem_sector_iff, IsTree.isAncestor_mrca_iff hT hS']
      rintro _ ⟨s, _, rfl⟩; exact s.2
    let m' : subtreeVerts T hT r v := ⟨IsTree.mrca hT r S' hS', hm_in_v⟩
    have hm₂ : hT_v.IsAncestor v₀ m' (IsTree.mrca hT_v v₀ S hS) :=
      (IsTree.isAncestor_mrca_iff hT_v hS).mpr fun s hs ↦
        (isAncestor_subtreeGraph_iff hT r v m' s).mpr
          (IsTree.isAncestor_mrca_of_mem hT r hS' ⟨s, hs, rfl⟩)
    exact hT.isAncestor_antisymm hm₁ ((isAncestor_subtreeGraph_iff hT r v m' _).mp hm₂)
  have hmem_iff : ∀ x : subtreeVerts T hT r v,
      x ∈ (T_v.subtreeHull S).verts ↔ x.1 ∈ (T.subtreeHull S').verts := fun x ↦ by
    rw [IsTree.mem_verts_subtreeHull_iff hT_v v₀ hS, IsTree.mem_verts_subtreeHull_iff hT r hS',
      isAncestor_subtreeGraph_iff hT r v, hm_eq]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨y, hyx, hyS⟩ ↦ ⟨y.1, (isAncestor_subtreeGraph_iff hT r v x y).mp hyx, ⟨y, hyS, rfl⟩⟩,
        fun ⟨_, hxw, y, hyS, hyeq⟩ ↦ ⟨y, (isAncestor_subtreeGraph_iff hT r v x y).mpr (hyeq ▸ hxw),
          hyS⟩⟩
  have hsub_v : (T.subtreeHull S').verts ⊆ subtreeVerts T hT r v := fun w hw ↦
    hT.isAncestor_trans (IsTree.mrca hT_v v₀ S hS).2
      (hm_eq.symm ▸ ((IsTree.mem_verts_subtreeHull_iff hT r hS').mp hw).1)
  have hH₁ := hT_v.isSubtree_subtreeHull hS
  have hH₂ := hT.isSubtree_subtreeHull hS'
  let e : (T_v.subtreeHull S).verts ≃ (T.subtreeHull S').verts :=
    { toFun := fun x ↦ ⟨x.1.1, (hmem_iff x).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hsub_v y.2⟩, (hmem_iff ⟨y.1, hsub_v y.2⟩).mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let ψ : RootedTreeIso (T_v.subtreeHull S).coe
      ⟨IsTree.mrca hT_v v₀ S hS, IsTree.mrca_mem_verts_subtreeHull hT_v v₀ S hS⟩
      (T.subtreeHull S').coe
      ⟨IsTree.mrca hT r S' hS', IsTree.mrca_mem_verts_subtreeHull hT r S' hS'⟩ :=
    ⟨⟨e, fun {x y} ↦ by
      rw [coe_adj_iff_of_isSubtree hT hH₂, coe_adj_iff_of_isSubtree hT_v hH₁]; rfl⟩,
      Subtype.ext hm_eq⟩
  exact (leafInducedCanon_eq_iff_nonempty_rootedTreeIso hT_v hS hT hS').mpr
    (nonempty_rootedTreeIso_suppressedTree hH₁.isTree hH₂.isTree ⟨ψ⟩)

private lemma mem_leafInducedCanonFinset_subtreeGraph_iff (hT : T.IsTree) (r v : V)
    {t : CanonTree} :
    t ∈ IsTree.leafInducedCanonFinset (hT.isTree_subtreeGraph r v)
        ⟨v, self_mem_subtreeVerts hT r v⟩ ↔
      ∃ (S : Set V) (hS : S.Nonempty),
        S ⊆ hT.sector r v ∧ S ⊆ IsTree.rootedLeaves hT r ∧
          IsTree.leafInducedCanon hT r S hS = t := by
  rw [IsTree.mem_leafInducedCanonFinset_iff]
  refine ⟨fun ⟨S, hS, hsub, ht⟩ ↦ ⟨Subtype.val '' S, hS.image Subtype.val,
      fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2,
      fun _ ⟨x, hx, hval⟩ ↦ hval ▸ (isRootedLeaf_subtreeGraph_iff hT r v x).mp (hsub hx),
      (leafInducedCanon_subtreeGraph_eq hT r v hS).symm.trans ht⟩, ?_⟩
  rintro ⟨S, hS, hsec, hleaf, rfl⟩
  let S₀ : Set (subtreeVerts T hT r v) := Subtype.val ⁻¹' S
  have himg : Subtype.val '' S₀ = S := Set.image_preimage_eq_iff.mpr
    (hsec.trans (by rw [← subtreeVerts_eq_sector, Subtype.range_coe]))
  have ⟨s₀, hs₀⟩ := hS
  have hS₀ : S₀.Nonempty := ⟨⟨s₀, hsec hs₀⟩, hs₀⟩
  exact ⟨S₀, hS₀, fun x hx ↦ (isRootedLeaf_subtreeGraph_iff hT r v x).mpr (hleaf hx),
    (leafInducedCanon_subtreeGraph_eq hT r v hS₀).trans (leafInducedCanon_congr hT r himg _ hS)⟩

private lemma suppress_canonLabel_subtreeHull_child_eq (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hmr : IsTree.mrca hT r S hS = r) {c : V}
    (hSc : (hT.sector r c ∩ S).Nonempty) :
    CanonTree.suppress (canonLabel (T.subtreeHull S).coe (hT.isSubtree_subtreeHull hS).isTree
      ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩
      ⟨c, (IsTree.mem_verts_subtreeHull_iff hT r hS).mpr
        ⟨mrca_anc_of_root hT hmr c, hSc⟩⟩) =
      IsTree.leafInducedCanon hT r (hT.sector r c ∩ S) hSc := by
  classical
  have _ := Fintype.ofFinite V
  set H := T.subtreeHull S
  set hH := (hT.isSubtree_subtreeHull hS).isTree
  set r₀ : H.verts := ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩
  set Sc := hT.sector r c ∩ S
  set mc := IsTree.mrca hT r Sc hSc
  have hcm : hT.IsAncestor r c mc := (IsTree.isAncestor_mrca_iff hT hSc).mpr fun _ hs ↦ hs.1
  have hinter_eq : ∀ w : V, hT.IsAncestor r c w → hT.sector r w ∩ S = hT.sector r w ∩ Sc :=
    fun w hcw ↦ Set.ext fun x ↦ ⟨fun ⟨hwx, hxS⟩ ↦ ⟨hwx, ⟨hT.isAncestor_trans hcw hwx, hxS⟩⟩,
      fun ⟨hwx, _, hxS⟩ ↦ ⟨hwx, hxS⟩⟩
  have hmc_H : mc ∈ H.verts := (IsTree.mem_verts_subtreeHull_iff hT r hS).mpr
    ⟨mrca_anc_of_root hT hmr mc, by
      rw [hinter_eq mc hcm]; have ⟨s₀, hs₀⟩ := hSc
      exact ⟨s₀, IsTree.isAncestor_mrca_of_mem hT r hSc hs₀, hs₀⟩⟩
  have hstep : ∀ (n : ℕ) (w : V), hT.IsAncestor r c w → hT.IsAncestor r w mc →
      ∀ (hwH : w ∈ H.verts), T.dist w mc ≤ n →
      CanonTree.suppress (canonLabel H.coe hH r₀ ⟨w, hwH⟩) =
        CanonTree.suppress (canonLabel H.coe hH r₀ ⟨mc, hmc_H⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hcw hwm hwH hdist
      by_cases hweq : w = mc
      · subst hweq; rfl
      · obtain ⟨u₀, ⟨hwu₀, hmcu₀⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := w) (v := mc)).mp
            ⟨hwm, Ne.symm hweq⟩
        have hcu₀ : hT.IsAncestor r c u₀ := hT.isAncestor_trans hcw hwu₀.isAncestor
        have hu₀H : u₀ ∈ H.verts := (IsTree.mem_verts_subtreeHull_iff hT r hS).mpr
          ⟨mrca_anc_of_root hT hmr u₀, by
            rw [hinter_eq u₀ hcu₀]; have ⟨s₀, hs₀⟩ := hSc
            exact ⟨s₀, hT.isAncestor_trans hmcu₀ (IsTree.isAncestor_mrca_of_mem hT r hSc hs₀),
              hs₀⟩⟩
        have hchildren_eq : hH.children r₀ ⟨w, hwH⟩ = {⟨u₀, hu₀H⟩} := by
          ext ⟨y, hyH⟩
          rw [IsTree.mem_children_iff, IsTree.isChild_coe_subtreeHull_iff hT r hS,
            Set.mem_singleton_iff, Subtype.mk.injEq]
          refine ⟨fun hwy ↦ ?_, fun hy ↦ by subst hy; exact hwu₀⟩
          obtain ⟨-, hyS⟩ := (IsTree.mem_verts_subtreeHull_iff hT r hS).mp hyH
          rw [hinter_eq y (hT.isAncestor_trans hcw hwy.isAncestor)] at hyS
          obtain ⟨s, hys, hsSc⟩ := hyS
          by_contra hne_u
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hwy hwu₀ hne_u) hys
            (hT.isAncestor_trans hmcu₀ (IsTree.isAncestor_mrca_of_mem hT r hSc hsSc))
        have htoFinset : (hH.children r₀ ⟨w, hwH⟩).toFinset = {⟨u₀, hu₀H⟩} := by
          ext z; simp [hchildren_eq]
        rw [canonLabel_eq_node_sort H.coe hH r₀ ⟨w, hwH⟩, htoFinset]
        simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.sort_singleton,
          CanonTree.suppress_node_singleton]
        have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp hwm
        have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp hmcu₀
        have hd3 := hwu₀.vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at hd3
        exact ih (T.dist u₀ mc) (by omega) u₀ hcu₀ hmcu₀ hu₀H le_rfl
  rw [hstep (T.dist c mc) c (hT.isAncestor_refl r c) hcm _ le_rfl,
    IsTree.leafInducedCanon_eq_suppress_canonLabel_subtreeHull hT r Sc hSc]
  congr 1
  have hmem_iff : ∀ v : V,
      (v ∈ H.verts ∧ hT.IsAncestor r mc v) ↔ v ∈ (T.subtreeHull Sc).verts := fun v ↦ by
    rw [IsTree.mem_verts_subtreeHull_iff hT r hS, IsTree.mem_verts_subtreeHull_iff hT r hSc]
    exact ⟨fun ⟨⟨_, hvS⟩, hmcv⟩ ↦ ⟨hmcv, hinter_eq v (hT.isAncestor_trans hcm hmcv) ▸ hvS⟩,
      fun ⟨hmcv, hvSc⟩ ↦ ⟨⟨mrca_anc_of_root hT hmr v,
        (hinter_eq v (hT.isAncestor_trans hcm hmcv)).symm ▸ hvSc⟩, hmcv⟩⟩
  let e : subtreeVerts H.coe hH r₀ ⟨mc, hmc_H⟩ ≃ (T.subtreeHull Sc).verts :=
    { toFun := fun x ↦ ⟨x.1.1, (hmem_iff x.1.1).mp
        ⟨x.1.2, (IsTree.isAncestor_coe_subtreeHull_iff hT r hS ⟨mc, hmc_H⟩ x.1).mp x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, ((hmem_iff y.1).mpr y.2).1⟩,
        (IsTree.isAncestor_coe_subtreeHull_iff hT r hS ⟨mc, hmc_H⟩ _).mpr
          ((hmem_iff y.1).mpr y.2).2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let ψ : RootedTreeIso (subtreeGraph H.coe hH r₀ ⟨mc, hmc_H⟩)
      ⟨⟨mc, hmc_H⟩, self_mem_subtreeVerts hH r₀ ⟨mc, hmc_H⟩⟩
      (T.subtreeHull Sc).coe ⟨mc, IsTree.mrca_mem_verts_subtreeHull hT r Sc hSc⟩ :=
    ⟨⟨e, fun {x y} ↦ by
      rw [coe_adj_iff_of_isSubtree hT (hT.isSubtree_subtreeHull hSc)]
      exact (coe_adj_iff_of_isSubtree hT (hT.isSubtree_subtreeHull hS)).symm⟩, Subtype.ext rfl⟩
  rw [← canonLabel_subtreeGraph H.coe hH r₀ ⟨mc, hmc_H⟩
    ⟨⟨mc, hmc_H⟩, self_mem_subtreeVerts hH r₀ ⟨mc, hmc_H⟩⟩]
  exact (canonLabel_eq_iff_nonempty_rootedTreeIso
    (hH.isTree_subtreeGraph r₀ ⟨mc, hmc_H⟩) (hT.isSubtree_subtreeHull hSc).isTree).mpr ⟨ψ⟩

private lemma leafInducedCanon_eq_node_of_mrca_eq_root (hT : T.IsTree) {r : V} {S : Set V}
    (hS : S.Nonempty) (hmr : IsTree.mrca hT r S hS = r)
    (I : Finset (T.neighborSet r)) (hcard2 : 2 ≤ I.card)
    (hI_iff : ∀ c : T.neighborSet r, c ∈ I ↔ (hT.sector r c.1 ∩ S).Nonempty)
    (f : (c : T.neighborSet r) → c ∈ I → CanonTree)
    (hf_eq : ∀ (c : T.neighborSet r) (hc : c ∈ I),
      f c hc = IsTree.leafInducedCanon hT r (hT.sector r c.1 ∩ S) ((hI_iff c).mp hc)) :
    IsTree.leafInducedCanon hT r S hS =
      CanonTree.node ((I.attach.toList.map fun c ↦ f c.1 c.2).mergeSort (· ≤ ·)) := by
  classical
  have _ := Fintype.ofFinite V
  set H := T.subtreeHull S
  set hH := (hT.isSubtree_subtreeHull hS).isTree
  set r₀ : H.verts := ⟨IsTree.mrca hT r S hS, IsTree.mrca_mem_verts_subtreeHull hT r S hS⟩
  have hr₀_val : r₀.1 = r := hmr
  rw [IsTree.leafInducedCanon_eq_suppress_canonLabel_subtreeHull hT r S hS,
    canonLabel_eq_node_sort H.coe hH r₀ r₀]
  set sH := (hH.children r₀ r₀).toFinset
  set csH := Multiset.sort (sH.val.map (canonLabel H.coe hH r₀)) (· ≤ ·)
  have hchild_iff : ∀ y : H.verts, y ∈ hH.children r₀ r₀ ↔ ∃ c ∈ I, y.1 = c.1 := fun y ↦ by
    rw [IsTree.mem_children_iff, IsTree.isChild_coe_subtreeHull_iff hT r hS, hr₀_val,
      hT.isChild_root_iff_mem_neighborSet]
    exact ⟨fun hy ↦ ⟨⟨y.1, hy⟩, (hI_iff ⟨y.1, hy⟩).mpr
        ((IsTree.mem_verts_subtreeHull_iff hT r hS).mp y.2).2, rfl⟩,
      fun ⟨c, _, hyc⟩ ↦ hyc ▸ c.2⟩
  have hbij : sH.card = I.card := by
    refine Finset.card_bij (fun y hy ↦ ⟨y.1, by
        obtain ⟨c, _, hyc⟩ := (hchild_iff y).mp (Set.mem_toFinset.mp hy); exact hyc ▸ c.2⟩)
      (fun y hy ↦ by
        obtain ⟨c, hcI, hyc⟩ := (hchild_iff y).mp (Set.mem_toFinset.mp hy)
        rwa [show (⟨y.1, _⟩ : T.neighborSet r) = c from Subtype.ext hyc])
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T.neighborSet r → V) h))
      fun c hcI ↦ ⟨⟨c.1, (IsTree.mem_verts_subtreeHull_iff hT r hS).mpr
        ⟨mrca_anc_of_root hT hmr c.1, (hI_iff c).mp hcI⟩⟩,
        Set.mem_toFinset.mpr ((hchild_iff _).mpr ⟨c, hcI, rfl⟩), Subtype.ext rfl⟩
  have hlen : csH.length ≠ 1 := by
    rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def, hbij]; omega
  rw [CanonTree.suppress_node_of_length_ne_one hlen]; congr 1
  refine (List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) _)
    (List.pairwise_mergeSort' (· ≤ ·) _)) ?_
  rw [← Multiset.coe_eq_coe, Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _),
    Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)]
  change Multiset.map CanonTree.suppress (csH : Multiset CanonTree) =
    Multiset.map (fun c : {x // x ∈ I} ↦ f c.1 c.2) (I.attach.toList : Multiset _)
  rw [Multiset.sort_eq, Multiset.map_map, Finset.coe_toList]
  ext x; simp only [Multiset.count_map]
  change (sH.filter (fun y ↦ x = CanonTree.suppress (canonLabel H.coe hH r₀ y))).card =
    (I.attach.filter (fun c ↦ x = f c.1 c.2)).card
  symm
  refine Finset.card_bij
    (fun c _ ↦ ⟨c.1.1, (IsTree.mem_verts_subtreeHull_iff hT r hS).mpr
      ⟨mrca_anc_of_root hT hmr c.1.1, (hI_iff c.1).mp c.2⟩⟩)
    (fun c hc_filt ↦ by
      obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hc_filt
      refine Finset.mem_filter.mpr
        ⟨Set.mem_toFinset.mpr ((hchild_iff _).mpr ⟨c.1, c.2, rfl⟩), ?_⟩
      rw [suppress_canonLabel_subtreeHull_child_eq hT hS hmr ((hI_iff c.1).mp c.2), hf_eq c.1 c.2])
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : H.verts → V) h)))
    fun y hy_filt ↦ by
      obtain ⟨hy_mem, rfl⟩ := Finset.mem_filter.mp hy_filt
      obtain ⟨c, hcI, hyc⟩ := (hchild_iff y).mp (Set.mem_toFinset.mp hy_mem)
      refine ⟨⟨c, hcI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Subtype.ext hyc.symm⟩
      have hy_eq : y = ⟨c.1, hyc ▸ y.2⟩ := Subtype.ext hyc
      rw [hy_eq, suppress_canonLabel_subtreeHull_child_eq hT hS hmr ((hI_iff c).mp hcI),
        hf_eq c hcI]

/-- **Branch Decomposition Theorem**: when `(hT.children r r).Nonempty`, a canonical tree `t`
belongs to `IsTree.leafInducedCanonFinset hT r` if and only if either `t` belongs to the
`leafInducedCanonFinset` of a single child subtree `subtreeGraph T hT r c`, or `t` is obtained by
selecting at least two root children `I` (`2 ≤ I.card`), choosing a leaf-induced canonical tree in
each branch `c ∈ I`, and sorting the resulting list under `CanonTree.node`. -/
theorem IsTree.mem_leafInducedCanonFinset_iff_of_children_nonempty (hT : T.IsTree) {r : V}
    (hchild : (hT.children r r).Nonempty) {t : CanonTree} :
    t ∈ IsTree.leafInducedCanonFinset hT r ↔
      (∃ c ∈ hT.children r r,
        t ∈ IsTree.leafInducedCanonFinset (hT.isTree_subtreeGraph r c)
          ⟨c, self_mem_subtreeVerts hT r c⟩) ∨
      (∃ I : Finset (T.neighborSet r), 2 ≤ I.card ∧
        ∃ f : (c : T.neighborSet r) → c ∈ I → CanonTree,
          (∀ c hc, f c hc ∈ IsTree.leafInducedCanonFinset (hT.isTree_subtreeGraph r c.1)
            ⟨c.1, self_mem_subtreeVerts hT r c.1⟩) ∧
          t = CanonTree.node ((I.attach.toList.map fun c ↦ f c.1 c.2).mergeSort (· ≤ ·))) := by
  classical
  have _ := Fintype.ofFinite V
  refine ⟨?_, ?_⟩
  · intro ht
    obtain ⟨S, hS, hS_leaf, rfl⟩ := IsTree.mem_leafInducedCanonFinset_iff.mp ht
    have hr_not_S : r ∉ S := fun hrS ↦ by
      obtain ⟨c₀, hc₀⟩ := hchild; have hempty : hT.children r r = ∅ := hS_leaf hrS
      rw [hempty] at hc₀; exact hc₀
    set I : Finset (T.neighborSet r) :=
      Finset.univ.filter fun c : T.neighborSet r ↦ (hT.sector r c.1 ∩ S).Nonempty
    have hI_iff : ∀ c : T.neighborSet r, c ∈ I ↔ (hT.sector r c.1 ∩ S).Nonempty :=
      fun c ↦ by simp [I]
    have hI_mem_of_mem : ∀ s ∈ S, ∃ c ∈ I, s ∈ hT.sector r c.1 := fun s hs ↦ by
      obtain ⟨c, ⟨hc, hsc⟩, -⟩ := hT.existsUnique_child_mem_subtreeVerts
        (fun heq : s = r ↦ hr_not_S (heq ▸ hs))
      exact ⟨⟨c, hc⟩, (hI_iff ⟨c, hc⟩).mpr ⟨s, hsc, hs⟩, hsc⟩
    have hI_nonempty : I.Nonempty :=
      let ⟨s₀, hs₀⟩ := hS; let ⟨c, hcI, _⟩ := hI_mem_of_mem s₀ hs₀; ⟨c, hcI⟩
    by_cases hcard2 : 2 ≤ I.card
    · right
      obtain ⟨c₁, c₂, hc₁I, hc₂I, hne12⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < I.card)
      have hmr : IsTree.mrca hT r S hS = r :=
        IsTree.mrca_eq_root_of_nontrivial_children hT hS
          ((hT.isChild_root_iff_mem_neighborSet).mpr c₁.2)
          ((hT.isChild_root_iff_mem_neighborSet).mpr c₂.2)
          (fun h ↦ hne12 (Subtype.ext h)) ((hI_iff c₁).mp hc₁I) ((hI_iff c₂).mp hc₂I)
      let f : (c : T.neighborSet r) → c ∈ I → CanonTree := fun c hcI ↦
        IsTree.leafInducedCanon hT r (hT.sector r c.1 ∩ S) ((hI_iff c).mp hcI)
      refine ⟨I, hcard2, f, fun c hcI ↦ ?_,
        leafInducedCanon_eq_node_of_mrca_eq_root hT hS hmr I hcard2 hI_iff f fun _ _ ↦ rfl⟩
      rw [mem_leafInducedCanonFinset_subtreeGraph_iff]
      exact ⟨hT.sector r c.1 ∩ S, (hI_iff c).mp hcI, Set.inter_subset_left,
        Set.inter_subset_right.trans hS_leaf, rfl⟩
    · left
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr hI_nonempty
      have hle1 : I.card ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hcard2)
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 hpos)
      have hS_sec : S ⊆ hT.sector r c.1 := fun s hs ↦ by
        obtain ⟨c', hc'I, hsc'⟩ := hI_mem_of_mem s hs
        rw [hc_eq, Finset.mem_singleton] at hc'I; rwa [hc'I] at hsc'
      refine ⟨c.1, (hT.isChild_root_iff_mem_neighborSet).mpr c.2, ?_⟩
      rw [mem_leafInducedCanonFinset_subtreeGraph_iff]
      exact ⟨S, hS, hS_sec, hS_leaf, rfl⟩
  · rintro (⟨c, _, ht⟩ | ⟨I, hcard2, f, hf, rfl⟩)
    · obtain ⟨S, hS, _, hleaf, rfl⟩ := (mem_leafInducedCanonFinset_subtreeGraph_iff hT r c).mp ht
      exact IsTree.mem_leafInducedCanonFinset_iff.mpr ⟨S, hS, hleaf, rfl⟩
    · have hex : ∀ c : {x // x ∈ I}, ∃ S : Set V,
          S.Nonempty ∧ S ⊆ hT.sector r c.1.1 ∧ S ⊆ IsTree.rootedLeaves hT r ∧
          (∀ hS : S.Nonempty, IsTree.leafInducedCanon hT r S hS = f c.1 c.2) := fun c ↦ by
        obtain ⟨S, hS, hsec, hleaf, hcanon⟩ :=
          (mem_leafInducedCanonFinset_subtreeGraph_iff hT r c.1.1).mp (hf c.1 c.2)
        exact ⟨S, hS, hsec, hleaf, fun _ ↦ hcanon⟩
      choose S_fam hS_ne hS_sec hS_leaf hS_canon using hex
      let S : Set V := ⋃ c : {x // x ∈ I}, S_fam c
      obtain ⟨c₁, c₂, hc₁I, hc₂I, hne12⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < I.card)
      have hS : S.Nonempty :=
        let ⟨s₀, hs₀⟩ := hS_ne ⟨c₁, hc₁I⟩; ⟨s₀, Set.mem_iUnion.mpr ⟨⟨c₁, hc₁I⟩, hs₀⟩⟩
      have hinter_c : ∀ c : {x // x ∈ I}, hT.sector r c.1.1 ∩ S = S_fam c := fun c ↦ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, S]
        refine ⟨fun ⟨hxc, c', hxc'⟩ ↦ ?_, fun hx ↦ ⟨hS_sec c hx, c, hx⟩⟩
        by_cases hce : c' = c
        · rwa [← hce]
        · exact False.elim <| Set.disjoint_left.mp
            (hT.disjoint_subtreeVerts_neighborSet c.1.2 c'.1.2
              fun h ↦ hce (Subtype.ext (Subtype.ext h)).symm)
            hxc (hS_sec c' hxc')
      have hI_iff : ∀ c : T.neighborSet r, c ∈ I ↔ (hT.sector r c.1 ∩ S).Nonempty := fun c ↦ by
        refine ⟨fun hcI ↦ by rw [hinter_c ⟨c, hcI⟩]; exact hS_ne ⟨c, hcI⟩, ?_⟩
        rintro ⟨x, hxc, hxS⟩; obtain ⟨c', hxc'⟩ := Set.mem_iUnion.mp hxS
        have hce : c = c'.1 := by
          by_contra hne
          exact Set.disjoint_left.mp
            (hT.disjoint_subtreeVerts_neighborSet c.2 c'.1.2 fun h ↦ hne (Subtype.ext h))
            hxc (hS_sec c' hxc')
        exact hce ▸ c'.2
      have hmr : IsTree.mrca hT r S hS = r :=
        IsTree.mrca_eq_root_of_nontrivial_children hT hS
          ((hT.isChild_root_iff_mem_neighborSet).mpr c₁.2)
          ((hT.isChild_root_iff_mem_neighborSet).mpr c₂.2)
          (fun h ↦ hne12 (Subtype.ext h)) ((hI_iff c₁).mp hc₁I) ((hI_iff c₂).mp hc₂I)
      refine IsTree.mem_leafInducedCanonFinset_iff.mpr
        ⟨S, hS, Set.iUnion_subset fun c ↦ hS_leaf c, ?_⟩
      exact leafInducedCanon_eq_node_of_mrca_eq_root hT hS hmr I hcard2 hI_iff f fun c hcI ↦
        ((hS_canon ⟨c, hcI⟩ (hS_ne ⟨c, hcI⟩)).symm.trans
          (leafInducedCanon_congr hT r (hinter_c ⟨c, hcI⟩).symm _ _))

/-- Every leaf count `k` with `1 ≤ k ≤ (IsTree.rootedLeaves hT r).ncard` is realized by some
canonical tree `t ∈ IsTree.leafInducedCanonFinset hT r`. -/
theorem IsTree.exists_mem_leafInducedCanonFinset_leafCount_eq (hT : T.IsTree) (r : V) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ (IsTree.rootedLeaves hT r).ncard) :
    ∃ t ∈ IsTree.leafInducedCanonFinset hT r, CanonTree.leafCount t = k := by
  rw [← IsTree.card_rootedLeafFinset hT r] at hk₂
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk₂
  have hS_ne : (S : Set V).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hS_leaves : (S : Set V) ⊆ IsTree.rootedLeaves hT r :=
    (Finset.coe_subset.mpr hS_sub).trans (IsTree.coe_rootedLeafFinset hT r).subset
  refine ⟨IsTree.leafInducedCanon hT r (S : Set V) hS_ne,
    IsTree.mem_leafInducedCanonFinset_iff.mpr ⟨(S : Set V), hS_ne, hS_leaves, rfl⟩, ?_⟩
  rw [leafCount_leafInducedCanon hT hS_ne hS_leaves, Set.ncard_coe_finset, hS_card]

/-- **Universal Lower Bound**: on any finite rooted tree `(T, r)`, the number of rooted leaves is at
most the number of isomorphism classes of leaf-induced topological subtrees:
`(IsTree.rootedLeaves hT r).ncard ≤ IsTree.leafInducedCount hT r`. -/
theorem IsTree.ncard_rootedLeaves_le_leafInducedCount (hT : T.IsTree) (r : V) :
    (IsTree.rootedLeaves hT r).ncard ≤ IsTree.leafInducedCount hT r := by
  rw [IsTree.leafInducedCount_eq_card_leafInducedCanonFinset]
  have hsub : Finset.Icc 1 (IsTree.rootedLeaves hT r).ncard ⊆
      (IsTree.leafInducedCanonFinset hT r).image CanonTree.leafCount := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    obtain ⟨t, ht, hcount⟩ :=
      IsTree.exists_mem_leafInducedCanonFinset_leafCount_eq hT r hk.1 hk.2
    exact Finset.mem_image.mpr ⟨t, ht, hcount⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at hcard

end BranchDecomposition

section StarAndSharpness

/-- On the `1`-vertex star `starGraph (none : Option (Fin 0))`, `leafInducedCount = 1`. -/
theorem leafInducedCount_starGraph_zero :
    IsTree.leafInducedCount (isTree_starGraph (none : Option (Fin 0))) none = 1 := by
  refine IsTree.leafInducedCount_eq_one_of_children_empty
    (isTree_starGraph (none : Option (Fin 0))) ?_
  rw [children_starGraph_center]
  ext x; cases x with | none => simp | some i => exact i.elim0

/-- For `1 ≤ n`, the rooted `n`-ray star `starGraph (none : Option (Fin n))` rooted at its center
`none` has `leafInducedCount = n`. -/
theorem leafInducedCount_starGraph {n : ℕ} (hn : 1 ≤ n) :
    IsTree.leafInducedCount (isTree_starGraph (none : Option (Fin n))) none = n := by
  classical
  set G := starGraph (none : Option (Fin n))
  set hT := isTree_starGraph (none : Option (Fin n))
  have hleaves : IsTree.rootedLeaves hT none = {none}ᶜ := by
    ext x; cases x with
    | none =>
      simp only [IsTree.mem_rootedLeaves_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        not_true_eq_false, iff_false, IsTree.isRootedLeaf_iff, children_starGraph_center]
      intro hempty
      have hmem : (some ⟨0, by omega⟩ : Option (Fin n)) ∈ ({none}ᶜ : Set (Option (Fin n))) :=
        by simp
      rw [hempty] at hmem; exact hmem
    | some _ =>
      simp [IsTree.isRootedLeaf_iff, children_starGraph_of_ne (by simp : some _ ≠ none)]
  have hncard_leaves : (IsTree.rootedLeaves hT none).ncard = n := by
    rw [hleaves]
    have hadd := Set.ncard_add_ncard_compl ({none} : Set (Option (Fin n)))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_fin] at hadd
    omega
  have hlow := IsTree.ncard_rootedLeaves_le_leafInducedCount hT none; rw [hncard_leaves] at hlow
  have hchild_ne : (hT.children none none).Nonempty := by
    rw [children_starGraph_center]; exact ⟨some ⟨0, by omega⟩, by simp⟩
  have hleaf_sub : ∀ {c : Option (Fin n)}, c ≠ none →
      IsTree.leafInducedCanonFinset (hT.isTree_subtreeGraph none c)
        ⟨c, self_mem_subtreeVerts hT none c⟩ = {CanonTree.node []} := fun hc_ne ↦ by
    refine IsTree.leafInducedCanonFinset_eq_of_children_empty (hT.isTree_subtreeGraph none _) ?_
    ext y; rw [IsTree.mem_children_iff, hT.isChild_subtreeGraph_iff]
    change y.1 ∈ hT.children none _ ↔ False; rw [children_starGraph_of_ne hc_ne]; simp
  let starShape : ℕ → CanonTree := fun k ↦
    if k ≤ 1 then CanonTree.node [] else CanonTree.node (List.replicate k (CanonTree.node []))
  have hsub : IsTree.leafInducedCanonFinset hT none ⊆ (Finset.Icc 1 n).image starShape := by
    intro t ht
    rw [IsTree.mem_leafInducedCanonFinset_iff_of_children_nonempty hT hchild_ne] at ht
    rcases ht with ⟨c, hc, htc⟩ | ⟨I, hI2, f, hf, rfl⟩
    · rw [children_starGraph_center] at hc; rw [hleaf_sub hc, Finset.mem_singleton] at htc
      subst htc
      exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simp [starShape]⟩
    · have hf_eq : ∀ c hc, f c hc = CanonTree.node [] := fun c hc ↦
        by simpa [hleaf_sub (starGraph_adj_center_iff.mp c.2).symm] using hf c hc
      have hmap : (I.attach.toList.map fun c ↦ f c.1 c.2) =
          List.replicate I.card (CanonTree.node []) := by
        rw [List.map_congr_left fun c _ ↦ hf_eq c.1 c.2, List.map_const',
          Finset.length_toList, Finset.card_attach]
      have hsort : (List.replicate I.card (CanonTree.node [])).mergeSort (· ≤ ·) =
          List.replicate I.card (CanonTree.node []) :=
        (List.mergeSort_perm (List.replicate I.card (CanonTree.node [])) (· ≤ ·)).eq_of_pairwise'
          (List.pairwise_mergeSort' (· ≤ ·) _) (List.pairwise_replicate.mpr (Or.inr le_rfl))
      let e : Fin n ≃ G.neighborSet none :=
        { toFun := fun i ↦ ⟨some i, by simp [G]⟩
          invFun := fun x ↦ match x with
            | ⟨none, hx⟩ => absurd rfl (starGraph_adj_center_iff.mp hx)
            | ⟨some i, _⟩ => i
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨x, hx⟩ ↦ by
            cases x with
            | none => exact absurd rfl (starGraph_adj_center_iff.mp hx)
            | some _ => rfl }
      have hI_le : I.card ≤ n := (Finset.card_le_univ I).trans
        ((Fintype.card_congr e).symm.trans (Fintype.card_fin n)).le
      refine Finset.mem_image.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨by omega, hI_le⟩, ?_⟩
      have hnot1 : ¬ I.card ≤ 1 := by omega
      simp [starShape, hnot1, hmap, hsort]
  have hup : IsTree.leafInducedCount hT none ≤ n := by
    rw [IsTree.leafInducedCount_eq_card_leafInducedCanonFinset]
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hle
  omega

/-- Closed-form `leafInducedCount` for `starGraph (none : Option (Fin n))` across all `n : ℕ`. -/
theorem leafInducedCount_starGraph_eq (n : ℕ) :
    IsTree.leafInducedCount (isTree_starGraph (none : Option (Fin n))) none = max 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using leafInducedCount_starGraph_zero
  · rw [leafInducedCount_starGraph hn, Nat.max_eq_right hn]

/-- The `6`-vertex asymmetric claw-star tree on `Fin 6` rooted at `0`, with edges `0-1`, `0-2`,
`2-3`, `2-4`, `2-5`: root `0` has leaf child `1` and `3`-star child `2`. -/
@[expose] def asymClawStar : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.asymClawStar`. -/
theorem asymClawStar_def (u v : Fin 6) :
    asymClawStar.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
        (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5))) := rfl

@[simp, grind =]
theorem asymClawStar_adj (u v : Fin 6) :
    asymClawStar.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
        (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) := Iff.rfl

instance instDecidableRelAsymClawStarAdj : DecidableRel asymClawStar.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
      (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5)))

/-- `asymClawStar` is a tree. -/
theorem isTree_asymClawStar : asymClawStar.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have r : ∀ a b : Fin 6, asymClawStar.Adj a b → asymClawStar.Reachable a b :=
      fun _ _ h ↦ h.reachable
    have h0 : ∀ w : Fin 6, asymClawStar.Reachable 0 w
      | 0 => .refl 0 | 1 => r 0 1 (by decide) | 2 => r 0 2 (by decide)
      | 3 => (r 0 2 (by decide)).trans (r 2 3 (by decide))
      | 4 => (r 0 2 (by decide)).trans (r 2 4 (by decide))
      | 5 => (r 0 2 (by decide)).trans (r 2 5 (by decide))
    exact (h0 u).symm.trans (h0 v)
  · have hedge : asymClawStar.edgeFinset.card = 5 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]; rfl

/-- Sharpness witness for `IsTree.ncard_rootedLeaves_le_leafInducedCount`: on `(asymClawStar, 0)`,
`(IsTree.rootedLeaves isTree_asymClawStar 0).ncard = 4 < 5 ≤ IsTree.leafInducedCount ... 0`
because `{3, 4, 5}` induces a `3`-star (`4` vertices) whereas `{1, 3, 4}` induces a `3`-leaf binary
tree (`5` vertices). -/
theorem ncard_rootedLeaves_lt_leafInducedCount_asymClawStar :
    (IsTree.rootedLeaves isTree_asymClawStar 0).ncard <
      IsTree.leafInducedCount isTree_asymClawStar 0 := by
  set hA := isTree_asymClawStar
  let Lf : Finset (Fin 6) := {1, 3, 4, 5}
  have hleaves_eq : IsTree.rootedLeaves hA 0 = (Lf : Set (Fin 6)) := by
    rw [IsTree.rootedLeaves_eq_leafSet_diff_singleton hA 0 (by simp [Nat.card_eq_fintype_card])]
    ext x
    simp only [Set.mem_sdiff, mem_leafSet_iff, isLeaf_iff_degree_eq_one, Set.mem_singleton_iff,
      Finset.mem_coe]
    fin_cases x <;> decide
  have hncard4 : (IsTree.rootedLeaves hA 0).ncard = 4 := by
    rw [hleaves_eq, Set.ncard_coe_finset]; decide
  rw [hncard4, IsTree.leafInducedCount_eq_card_leafInducedCanonFinset]
  obtain ⟨t₁, ht₁, hc₁⟩ := IsTree.exists_mem_leafInducedCanonFinset_leafCount_eq hA 0
    le_rfl (by omega : 1 ≤ _)
  obtain ⟨t₂, ht₂, hc₂⟩ := IsTree.exists_mem_leafInducedCanonFinset_leafCount_eq hA 0
    (by omega : 1 ≤ 2) (by omega)
  obtain ⟨t₄, ht₄, hc₄⟩ := IsTree.exists_mem_leafInducedCanonFinset_leafCount_eq hA 0
    (by omega : 1 ≤ 4) (by omega)
  let F₃a : Finset (Fin 6) := {3, 4, 5}; let F₃b : Finset (Fin 6) := {1, 3, 4}
  have hS₃a_ne : (F₃a : Set (Fin 6)).Nonempty := ⟨3, by decide⟩
  have hS₃b_ne : (F₃b : Set (Fin 6)).Nonempty := ⟨1, by decide⟩
  have hS₃a_sub : (F₃a : Set (Fin 6)) ⊆ IsTree.rootedLeaves hA 0 := by
    rw [hleaves_eq, Finset.coe_subset]; decide
  have hS₃b_sub : (F₃b : Set (Fin 6)) ⊆ IsTree.rootedLeaves hA 0 := by
    rw [hleaves_eq, Finset.coe_subset]; decide
  let t₃a := IsTree.leafInducedCanon hA 0 (F₃a : Set (Fin 6)) hS₃a_ne
  let t₃b := IsTree.leafInducedCanon hA 0 (F₃b : Set (Fin 6)) hS₃b_ne
  have ht₃a : t₃a ∈ IsTree.leafInducedCanonFinset hA 0 :=
    IsTree.mem_leafInducedCanonFinset_iff.mpr ⟨_, hS₃a_ne, hS₃a_sub, rfl⟩
  have ht₃b : t₃b ∈ IsTree.leafInducedCanonFinset hA 0 :=
    IsTree.mem_leafInducedCanonFinset_iff.mpr ⟨_, hS₃b_ne, hS₃b_sub, rfl⟩
  have hc₃a : CanonTree.leafCount t₃a = 3 := by
    rw [leafCount_leafInducedCanon hA hS₃a_ne hS₃a_sub, Set.ncard_coe_finset]; decide
  have hc₃b : CanonTree.leafCount t₃b = 3 := by
    rw [leafCount_leafInducedCanon hA hS₃b_ne hS₃b_sub, Set.ncard_coe_finset]; decide
  have hne3 : t₃a ≠ t₃b := by
    intro heq
    obtain ⟨φ⟩ := (leafInducedCanon_eq_iff_nonempty_rootedTreeIso hA hS₃a_ne hA hS₃b_ne).mp heq
    have hcard_eq := Nat.card_congr φ.1.toEquiv
    have ha_le : Nat.card (IsTree.keptVerts (hA.isSubtree_subtreeHull hS₃a_ne).isTree
        ⟨IsTree.mrca hA 0 (F₃a : Set (Fin 6)) hS₃a_ne,
          IsTree.mrca_mem_verts_subtreeHull hA 0 (F₃a : Set (Fin 6)) hS₃a_ne⟩) ≤ 4 := by
      let A : Finset (Fin 6) := {2, 3, 4, 5}
      let HA : asymClawStar.Subgraph := (⊤ : asymClawStar.Subgraph).induce (A : Set (Fin 6))
      have h2A : (2 : Fin 6) ∈ (A : Set (Fin 6)) := by rw [Finset.mem_coe]; decide
      have hHA_sub : HA.IsSubtree := by
        rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hA.isAcyclic,
          Subgraph.connected_iff', connected_iff_exists_forall_reachable]
        refine ⟨⟨2, h2A⟩, fun ⟨w, hw⟩ ↦ ?_⟩
        have hwA : w ∈ A := Finset.mem_coe.mp hw
        by_cases hw2 : w = 2
        · subst hw2; exact .refl _
        · have hadj : asymClawStar.Adj 2 w := by
            fin_cases w <;>
              first | exact absurd hwA (by decide) | exact absurd rfl hw2 | decide
          exact Adj.reachable (show HA.coe.Adj ⟨2, h2A⟩ ⟨w, hw⟩ from ⟨h2A, hw, hadj⟩)
      have hle_hull : asymClawStar.subtreeHull (F₃a : Set (Fin 6)) ≤ HA :=
        subtreeHull_le_of_isSubtree hHA_sub
          (by change (F₃a : Set (Fin 6)) ⊆ (A : Set (Fin 6)); rw [Finset.coe_subset]; decide)
      let f_inj : IsTree.keptVerts (hA.isSubtree_subtreeHull hS₃a_ne).isTree
          ⟨IsTree.mrca hA 0 (F₃a : Set (Fin 6)) hS₃a_ne,
            IsTree.mrca_mem_verts_subtreeHull hA 0 _ hS₃a_ne⟩ → A :=
        fun u ↦ ⟨u.1.1, hle_hull.1 u.1.2⟩
      have hinj : Function.Injective f_inj :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → Fin 6) h))
      have _ := Fintype.ofFinite
        (IsTree.keptVerts (hA.isSubtree_subtreeHull hS₃a_ne).isTree
          ⟨IsTree.mrca hA 0 (F₃a : Set (Fin 6)) hS₃a_ne,
            IsTree.mrca_mem_verts_subtreeHull hA 0 _ hS₃a_ne⟩)
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_injective f_inj hinj).trans (by rw [Fintype.card_coe]; decide)
    have hb_ge : 5 ≤ Nat.card (IsTree.keptVerts (hA.isSubtree_subtreeHull hS₃b_ne).isTree
        ⟨IsTree.mrca hA 0 (F₃b : Set (Fin 6)) hS₃b_ne,
          IsTree.mrca_mem_verts_subtreeHull hA 0 (F₃b : Set (Fin 6)) hS₃b_ne⟩) := by
      set Hb := asymClawStar.subtreeHull (F₃b : Set (Fin 6))
      set hHb := (hA.isSubtree_subtreeHull hS₃b_ne).isTree
      set mb : Hb.verts := ⟨IsTree.mrca hA 0 (F₃b : Set (Fin 6)) hS₃b_ne,
        IsTree.mrca_mem_verts_subtreeHull hA 0 _ hS₃b_ne⟩
      have h1 : (1 : Fin 6) ∈ Hb.verts := asymClawStar.subset_verts_subtreeHull _ (by decide)
      have h3 : (3 : Fin 6) ∈ Hb.verts := asymClawStar.subset_verts_subtreeHull _ (by decide)
      have h4 : (4 : Fin 6) ∈ Hb.verts := asymClawStar.subset_verts_subtreeHull _ (by decide)
      have h2 : (2 : Fin 6) ∈ Hb.verts :=
        (hA.pathSubgraph_le_of_isSubtree (hA.isSubtree_subtreeHull hS₃b_ne) h3 h4).1
          (hA.verts_pathSubgraph_of_adj_common_neighbor
            (v₀ := 2) (by decide) (by decide) (by decide : (3 : Fin 6) ≠ 4) ▸ by simp)
      have h0 : (0 : Fin 6) ∈ Hb.verts :=
        (hA.pathSubgraph_le_of_isSubtree (hA.isSubtree_subtreeHull hS₃b_ne) h1 h2).1
          (hA.verts_pathSubgraph_of_adj_common_neighbor
            (v₀ := 0) (by decide) (by decide) (by decide : (1 : Fin 6) ≠ 2) ▸ by simp)
      have hmb0 : mb.1 = 0 := (IsTree.mrca_eq_iff hA hS₃b_ne).mpr ⟨h0, fun _ _ ↦ by simp⟩
      have hk0 : (⟨0, h0⟩ : Hb.verts) ∈ IsTree.keptVerts hHb mb := by
        convert IsTree.mrca_mem_keptVerts_subtreeHull hA hS₃b_ne hS₃b_sub using 1
        exact Subtype.ext hmb0.symm
      have hk_leaf : ∀ x, x ∈ (F₃b : Set (Fin 6)) → ∀ (hxH : x ∈ Hb.verts),
          (⟨x, hxH⟩ : Hb.verts) ∈ IsTree.keptVerts hHb mb := fun x hx hxH ↦
        IsTree.rootedLeaves_subset_keptVerts hHb mb
          ((IsTree.isRootedLeaf_coe_subtreeHull_iff hA hS₃b_ne hS₃b_sub ⟨x, hxH⟩).mpr hx)
      have hchild2 : ∀ (x : Fin 6) (hxH : x ∈ Hb.verts), asymClawStar.Adj 2 x →
          ¬ asymClawStar.Adj 0 x → x ≠ 0 → (⟨x, hxH⟩ : Hb.verts) ∈ hHb.children mb ⟨2, h2⟩ := by
        intro x hxH hadj hnot0 hx0
        rw [IsTree.mem_children_iff, IsTree.isChild_coe_subtreeHull_iff hA 0 hS₃b_ne,
          hA.isChild_iff_adj_and_dist_eq]
        dsimp only
        refine ⟨hadj, ?_⟩
        have hd2 : asymClawStar.dist 0 2 = 1 := dist_eq_one_iff_adj.mpr (by decide)
        have hle : asymClawStar.dist 0 x ≤
            (Walk.cons (by decide : asymClawStar.Adj 0 2) (Walk.cons hadj Walk.nil)).length :=
          asymClawStar.dist_le _
        have hpos : 0 < asymClawStar.dist 0 x := hA.connected.pos_dist_of_ne hx0.symm
        have hne1 : asymClawStar.dist 0 x ≠ 1 := mt dist_eq_one_iff_adj.mp hnot0
        change asymClawStar.dist 0 x ≤ 2 at hle; omega
      have hk2 : (⟨2, h2⟩ : Hb.verts) ∈ IsTree.keptVerts hHb mb := by
        rw [IsTree.mem_keptVerts_iff]
        have hpair : ({(⟨3, h3⟩ : Hb.verts), ⟨4, h4⟩} : Set Hb.verts).ncard = 2 :=
          Set.ncard_pair fun h ↦ by have := congrArg Subtype.val h; simp at this
        have h2_le : 2 ≤ (hHb.children mb ⟨2, h2⟩).ncard := hpair ▸ Set.ncard_le_ncard
          (Set.insert_subset (hchild2 3 h3 (by decide) (by decide) (by decide))
            (Set.singleton_subset_iff.mpr (hchild2 4 h4 (by decide) (by decide) (by decide))))
        omega
      let g : Fin 5 → IsTree.keptVerts hHb mb
        | 0 => ⟨⟨0, h0⟩, hk0⟩ | 1 => ⟨⟨1, h1⟩, hk_leaf 1 (by decide) h1⟩
        | 2 => ⟨⟨2, h2⟩, hk2⟩ | 3 => ⟨⟨3, h3⟩, hk_leaf 3 (by decide) h3⟩
        | 4 => ⟨⟨4, h4⟩, hk_leaf 4 (by decide) h4⟩
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        have hv := congrArg (fun u : IsTree.keptVerts hHb mb ↦ u.1.1) hij
        fin_cases i <;> fin_cases j <;> simp [g] at hv ⊢
      have _ := Fintype.ofFinite (IsTree.keptVerts hHb mb)
      rw [Nat.card_eq_fintype_card]
      exact (by decide : 5 ≤ Fintype.card (Fin 5)).trans (Fintype.card_le_of_injective g hg_inj)
    omega
  let W : Finset CanonTree := {t₁, t₂, t₃a, t₃b, t₄}
  have hW_sub : W ⊆ IsTree.leafInducedCanonFinset hA 0 := by
    intro x hx; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hne_lc : ∀ {a b : CanonTree}, CanonTree.leafCount a ≠ CanonTree.leafCount b → a ≠ b :=
    fun h heq ↦ h (congrArg CanonTree.leafCount heq)
  have hW_card : W.card = 5 := by
    simp [W, hne_lc (by omega : CanonTree.leafCount t₁ ≠ CanonTree.leafCount t₂),
      hne_lc (by omega : CanonTree.leafCount t₁ ≠ CanonTree.leafCount t₃a),
      hne_lc (by omega : CanonTree.leafCount t₁ ≠ CanonTree.leafCount t₃b),
      hne_lc (by omega : CanonTree.leafCount t₁ ≠ CanonTree.leafCount t₄),
      hne_lc (by omega : CanonTree.leafCount t₂ ≠ CanonTree.leafCount t₃a),
      hne_lc (by omega : CanonTree.leafCount t₂ ≠ CanonTree.leafCount t₃b),
      hne_lc (by omega : CanonTree.leafCount t₂ ≠ CanonTree.leafCount t₄),
      hne_lc (by omega : CanonTree.leafCount t₃a ≠ CanonTree.leafCount t₄),
      hne_lc (by omega : CanonTree.leafCount t₃b ≠ CanonTree.leafCount t₄), hne3]
  have hle5 := Finset.card_le_card hW_sub
  omega

end StarAndSharpness

end PaperLib.SimpleGraph
