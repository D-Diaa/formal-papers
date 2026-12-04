module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Child-Branch Decomposition of Rooted Subtrees

This module defines branch subgraphs `SimpleGraph.IsTree.branchGraph` on vertex sectors of a
rooted tree and establishes the recursive child-branch decomposition of rooted subtree counts,
total subtree orders, and local mean subtree excess.

## Main declarations

- `SimpleGraph.IsTree.branchGraph`, `SimpleGraph.IsTree.branchGraph_def`,
  `SimpleGraph.IsTree.branchGraph_adj`, `SimpleGraph.IsTree.isTree_branchGraph`
- `SimpleGraph.IsTree.dist_treeParent_eq`, `SimpleGraph.IsTree.branchGraph_isChild_iff`,
  `SimpleGraph.IsTree.branchGraph_treeParent_val`,
  `SimpleGraph.IsTree.branchGraphIso`,
  `SimpleGraph.IsTree.branchGraphIso_root`
- `SimpleGraph.IsTree.IsParentClosed`, `SimpleGraph.IsTree.rootedSubtreeEquivParentClosed`,
  `SimpleGraph.IsTree.BranchParentClosed`, `SimpleGraph.IsTree.parentClosedEquivBranchChoice`,
  `SimpleGraph.IsTree.BranchRootedSubtree`, `SimpleGraph.IsTree.optBranchVerts`,
  `SimpleGraph.IsTree.rootedSubtreeEquivBranchChoice`,
  `SimpleGraph.IsTree.rootedSubtreeEquivBranchChoice_card_verts`
- `SimpleGraph.IsTree.rootedSubtreeCount_eq_prod_children`,
  `SimpleGraph.IsTree.localMeanSubtreeExcess_eq_sum_children`,
  `SimpleGraph.IsTree.rootedSubtreeTotalOrder_eq_mul_children`
-/

public section

namespace SimpleGraph

section ChildBranchRecursion

variable {V : Type*} {T : SimpleGraph V}

/-- The induced subgraph on the sector `hT.sector r c` below `c` in the rooted tree `(T, r)`. -/
@[expose] def IsTree.branchGraph (hT : T.IsTree) (r c : V) : SimpleGraph (hT.sector r c) :=
  T.induce (hT.sector r c)

/-- Definitional characterization of `IsTree.branchGraph`. -/
theorem IsTree.branchGraph_def (hT : T.IsTree) (r c : V) :
    hT.branchGraph r c = T.induce (hT.sector r c) := rfl

/-- Adjacency characterization in a branch subgraph `hT.branchGraph r c`. -/
@[simp, grind =]
theorem IsTree.branchGraph_adj (hT : T.IsTree) (r c : V) (x y : hT.sector r c) :
    (hT.branchGraph r c).Adj x y ↔ T.Adj x.1 y.1 := Iff.rfl

private theorem tree_dist_triangle (hT : T.IsTree) (u v w : V) :
    T.dist u w ≤ T.dist u v + T.dist v w :=
  calc T.dist u w ≤ ((hT.uniquePath u v).append (hT.uniquePath v w)).length := SimpleGraph.dist_le _
    _ = T.dist u v + T.dist v w := by
      rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]

private theorem mem_sector_of_mem_uniquePath {hT : T.IsTree} {r c x z : V}
    (hx : x ∈ hT.sector r c) (hz : z ∈ (hT.uniquePath c x).support) : z ∈ hT.sector r c := by
  have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hx
  have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have h3 := tree_dist_triangle hT r z x; have h4 := tree_dist_triangle hT r c z
  rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]; omega

/-- Every branch subgraph `hT.branchGraph r c` of a tree `T` is itself a tree. -/
theorem IsTree.isTree_branchGraph (hT : T.IsTree) (r c : V) : (hT.branchGraph r c).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨⟨c, hT.self_mem_sector r c⟩⟩⟩,
    hT.isAcyclic.induce (hT.sector r c)⟩
  have hreach : ∀ x : hT.sector r c, (hT.branchGraph r c).Reachable ⟨c, hT.self_mem_sector r c⟩ x :=
    fun x ↦ ⟨(hT.uniquePath c x.1).induce (hT.sector r c) fun z hz ↦
      mem_sector_of_mem_uniquePath x.2 hz⟩
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

/-- Stepping from a non-root vertex `v` at distance `n + 1` to its parent reduces the distance
to `n`. -/
theorem IsTree.dist_treeParent_eq {hT : T.IsTree} {r v : V} {n : ℕ}
    (hv : T.dist r v = n + 1) (hvr : v ≠ r) : T.dist r (hT.treeParent r v) = n := by
  have hlen := hT.vertexLength_treeParent_add_one hvr
  rw [vertexLength_def, vertexLength_def] at hlen; omega

/-- Child relation in the branch subgraph `hT.branchGraph r c` rooted at `c` agrees with the
ambient child relation in `T` rooted at `r`. -/
theorem IsTree.branchGraph_isChild_iff (hT : T.IsTree) (r c : V) (x y : hT.sector r c) :
    (hT.isTree_branchGraph r c).IsChild ⟨c, hT.self_mem_sector r c⟩ x y ↔ hT.IsChild r x.1 y.1 := by
  let hTc := hT.isTree_branchGraph r c; let rc : hT.sector r c := ⟨c, hT.self_mem_sector r c⟩
  rw [IsTree.isChild_def, IsTree.isChild_def, IsTree.branchGraph_adj]
  refine and_congr_right fun hadj ↦ ?_
  let emb : hT.branchGraph r c →g T := ⟨Subtype.val, fun h ↦ h⟩
  have hpath_eq : (hTc.uniquePath rc y).map emb = hT.uniquePath c y.1 :=
    hT.uniquePath_eq_of_isPath
      (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h) (hTc.uniquePath_isPath rc y))
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def,
    ← hT.uniquePath_append_of_mem_support y.2, Walk.mem_support_append_iff, ← hpath_eq]
  change x ∈ (hTc.uniquePath rc y).support ↔
    x.1 ∈ (hT.uniquePath r c).support ∨ x.1 ∈ ((hTc.uniquePath rc y).map emb).support
  have hmem_map :
      x.1 ∈ ((hTc.uniquePath rc y).map emb).support ↔ x ∈ (hTc.uniquePath rc y).support := by
    rw [Walk.support_map]; simp only [List.mem_map]
    exact ⟨fun ⟨a, hmem, hax⟩ ↦ (Subtype.ext hax) ▸ hmem, fun hmem ↦ ⟨x, hmem, rfl⟩⟩
  rw [hmem_map]; refine ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hrcx ↦ ?_) id⟩
  rw [show x = rc from
    Subtype.ext (hT.isAncestor_antisymm (o := r) (x.2 : hT.IsAncestor r c x.1) hrcx).symm]
  exact hTc.isAncestor_root rc y

/-- Parent pointer in `hT.branchGraph r c` rooted at `c` agrees with `hT.treeParent r` for every
vertex `x ≠ c` in `hT.sector r c`. -/
theorem IsTree.branchGraph_treeParent_val (hT : T.IsTree) (r c : V)
    (x : hT.sector r c) (hx : x.1 ≠ c) :
    ((hT.isTree_branchGraph r c).treeParent ⟨c, hT.self_mem_sector r c⟩ x).1 =
      hT.treeParent r x.1 := by
  have hch := (hT.isTree_branchGraph r c).isChild_treeParent
    (fun h ↦ hx (congrArg Subtype.val h) : x ≠ ⟨c, hT.self_mem_sector r c⟩)
  rw [hT.branchGraph_isChild_iff r c] at hch
  exact (hT.isAncestor_treeParent_of_isChild hch).symm

/-- Iterated branch isomorphism: taking the branch at `b` inside `hT.branchGraph r a` is
isomorphic to `hT.branchGraph r b`. -/
def IsTree.branchGraphIso (hT : T.IsTree) {r a b : V} (hab : hT.IsAncestor r a b) :
    (hT.isTree_branchGraph r a).branchGraph ⟨a, hT.self_mem_sector r a⟩
      ⟨b, hT.mem_sector_iff.mpr hab⟩ ≃g hT.branchGraph r b where
  toFun z := ⟨z.1.1, by
    let hBa := hT.isTree_branchGraph r a
    let ra : hT.sector r a := ⟨a, hT.self_mem_sector r a⟩
    have hpath : ((hBa.uniquePath ra z.1).map ⟨Subtype.val, fun h ↦ h⟩) =
        hT.uniquePath a z.1.1 :=
      hT.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
        (hBa.uniquePath_isPath ra z.1))
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_def,
      ← hT.uniquePath_append_of_mem_support (hT.mem_sector_iff.mp z.1.2),
      Walk.mem_support_append_iff, ← hpath, Walk.support_map, List.mem_map]
    exact Or.inr ⟨⟨b, hT.mem_sector_iff.mpr hab⟩, z.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, hT.mem_sector_iff.mpr (hT.isAncestor_trans hab (hT.mem_sector_iff.mp y.2))⟩, by
    let hBa := hT.isTree_branchGraph r a
    let ra : hT.sector r a := ⟨a, hT.self_mem_sector r a⟩
    let y' : hT.sector r a :=
      ⟨y.1, hT.mem_sector_iff.mpr (hT.isAncestor_trans hab (hT.mem_sector_iff.mp y.2))⟩
    have hpath : ((hBa.uniquePath ra y').map ⟨Subtype.val, fun h ↦ h⟩) = hT.uniquePath a y.1 :=
      hT.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
        (hBa.uniquePath_isPath ra y'))
    have hmem : b ∈ (hT.uniquePath r y.1).support := hT.mem_sector_iff.mp y.2
    rw [← hT.uniquePath_append_of_mem_support (hT.mem_sector_iff.mp y'.2),
      Walk.mem_support_append_iff, ← hpath, Walk.support_map, List.mem_map] at hmem
    rcases hmem with h1 | ⟨z, hz, hzc⟩
    · have heq : b = a := hT.isAncestor_antisymm (o := r) h1 hab
      have hy'_eq : ⟨b, hT.mem_sector_iff.mpr hab⟩ = ra := Subtype.ext heq
      rw [hy'_eq]; exact hBa.isAncestor_root ra y'
    · have hz_eq : z = ⟨b, hT.mem_sector_iff.mpr hab⟩ := Subtype.ext hzc
      rw [← hz_eq]; exact hz⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- `IsTree.branchGraphIso` sends the canonical root `⟨b, _⟩` to `⟨b, _⟩`. -/
theorem IsTree.branchGraphIso_root (hT : T.IsTree) {r a b : V}
    (hab : hT.IsAncestor r a b) :
    (hT.branchGraphIso hab)
      ⟨⟨b, hT.mem_sector_iff.mpr hab⟩,
        (hT.isTree_branchGraph r a).self_mem_sector ⟨a, hT.self_mem_sector r a⟩
          ⟨b, hT.mem_sector_iff.mpr hab⟩⟩ =
      ⟨b, hT.self_mem_sector r b⟩ :=
  Subtype.ext rfl

/-- A vertex subset `S` of a rooted tree `(T, r)` is parent-closed if `r ∈ S` and `S` contains the
parent of every non-root vertex in `S`. -/
def IsTree.IsParentClosed (hT : T.IsTree) (r : V) (S : Set V) : Prop :=
  r ∈ S ∧ ∀ v ∈ S, v ≠ r → hT.treeParent r v ∈ S

private theorem IsTree.IsParentClosed.reachable_in_induce {hT : T.IsTree} {r : V} {S : Set V}
    (hS : hT.IsParentClosed r S) (x : S) :
    ((⊤ : T.Subgraph).induce S).coe.Reachable ⟨r, hS.1⟩ x := by
  obtain ⟨x, hx⟩ := x; change x ∈ S at hx
  induction hn : T.dist r x generalizing x with
  | zero =>
    have hxr : x = r := (hT.connected.dist_eq_zero_iff.mp hn).symm; subst hxr; exact Reachable.rfl
  | succ n ih =>
    have hxr : x ≠ r := by rintro rfl; simp at hn
    have hadj : ((⊤ : T.Subgraph).induce S).coe.Adj ⟨hT.treeParent r x, hS.2 x hx hxr⟩ ⟨x, hx⟩ :=
      by change ((⊤ : T.Subgraph).induce S).Adj _ _; simp [hS.2 x hx hxr, hx, hT.adj_treeParent hxr]
    exact (ih (hT.treeParent r x) (hS.2 x hx hxr) (hT.dist_treeParent_eq hn hxr)).trans
      hadj.reachable

private theorem IsTree.IsParentClosed.mem_of_isAncestor {hT : T.IsTree} {r : V} {S : Set V}
    (hS : hT.IsParentClosed r S) {u v : V} (hv : v ∈ S) (huv : hT.IsAncestor r u v) : u ∈ S := by
  induction hn : T.dist r v generalizing v with
  | zero =>
    have hvr : v = r := (hT.connected.dist_eq_zero_iff.mp hn).symm
    subst hvr; rw [hT.isAncestor_root_iff.mp huv]; exact hv
  | succ n ih =>
    have hvr : v ≠ r := by rintro rfl; simp at hn
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv with rfl | hup
    · exact hv
    · exact ih (hS.2 v hv hvr) hup (hT.dist_treeParent_eq hn hvr)

/-- Equivalence between subtrees of `T` containing `r` and parent-closed vertex subsets. -/
noncomputable def IsTree.rootedSubtreeEquivParentClosed (hT : T.IsTree) (r : V) :
    {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} ≃ {S : Set V // hT.IsParentClosed r S} where
  toFun H := ⟨H.1.verts, H.2.2, fun v hv hvr ↦
    (hT.pathSubgraph_le_of_isSubtree H.2.1 H.2.2 hv).1
      (hT.mem_verts_pathSubgraph_iff.mpr (hT.treeParent_isAncestor hvr))⟩
  invFun S := ⟨(⊤ : T.Subgraph).induce S.1,
    (Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic _).mpr
      (by rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
          exact ⟨⟨r, S.2.1⟩, S.2.reachable_in_induce⟩),
    by simp [S.2.1]⟩
  left_inv H := by
    ext u v
    · simp
    · simp only [Subgraph.induce_adj, Subgraph.top_adj]
      refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ?_,
        fun hadj ↦ ⟨H.1.edge_vert hadj, H.1.edge_vert hadj.symm, H.1.adj_sub hadj⟩⟩
      have hle := hT.pathSubgraph_le_of_isSubtree H.2.1 hu hv
      rw [← hT.toSubgraph_eq_pathSubgraph (Walk.IsPath.of_adj hadj), Adj.toSubgraph_toWalk] at hle
      exact hle.2 (by simp)
  right_inv S := by ext x; simp

/-- Parent-closed subsets of `hT.branchGraph r c` containing `c`. -/
abbrev IsTree.BranchParentClosed (hT : T.IsTree) (r c : V) :=
  {K : Set (hT.sector r c) //
    (hT.isTree_branchGraph r c).IsParentClosed ⟨c, hT.self_mem_sector r c⟩ K}

/-- Subtrees of `hT.branchGraph r c` containing the branch root `c`. -/
abbrev IsTree.BranchRootedSubtree (hT : T.IsTree) (r c : V) :=
  {K : (hT.branchGraph r c).Subgraph // K.IsSubtree ∧ ⟨c, hT.self_mem_sector r c⟩ ∈ K.verts}

private theorem branch_parent_mem_of_mem {hT : T.IsTree} {r : V} {S : Set V}
    (hS : hT.IsParentClosed r S) (c : hT.children r r)
    (x : hT.sector r c.1) (hx : x.1 ∈ S) (hxr : x ≠ ⟨c.1, hT.self_mem_sector r c.1⟩) :
    ((hT.isTree_branchGraph r c.1).treeParent ⟨c.1, hT.self_mem_sector r c.1⟩ x).1 ∈ S := by
  have hxc : x.1 ≠ c.1 := fun h ↦ hxr (Subtype.ext h)
  have hxr_T : x.1 ≠ r := fun h ↦ c.2.ne_root
    ((hT.isAncestor_root_iff (o := r)).mp (by simpa [h] using (x.2 : hT.IsAncestor r c.1 x.1)))
  rw [hT.branchGraph_treeParent_val r c.1 x hxc]; exact hS.2 x.1 hx hxr_T

private def branchUnion (hT : T.IsTree) (r : V)
    (f : ∀ c : hT.children r r, Option (hT.BranchParentClosed r c.1)) : Set V :=
  insert r (⋃ (c : hT.children r r) (K : hT.BranchParentClosed r c.1)
    (_ : f c = some K), Subtype.val '' K.1)

private theorem mem_branchUnion_sector_iff (hT : T.IsTree) (r : V)
    (f : ∀ c : hT.children r r, Option (hT.BranchParentClosed r c.1))
    (c : hT.children r r) (x : hT.sector r c.1) :
    x.1 ∈ branchUnion hT r f ↔ ∃ K, f c = some K ∧ x ∈ K.1 := by
  simp only [branchUnion, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image]
  refine ⟨?_, fun ⟨K, hfc, hxK⟩ ↦ Or.inr ⟨c, K, hfc, x, hxK, rfl⟩⟩
  rintro (hxr | ⟨c', K', hfc', y, hyK', hyx⟩)
  · have hx2 : hT.IsAncestor r c.1 r := by simpa [hxr] using x.2
    exact (c.2.ne_root ((hT.isAncestor_root_iff (o := r)).mp hx2)).elim
  · have hcc' : c' = c := Subtype.ext (by
      by_contra hne
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne c'.2 c.2 hne)
        (hyx ▸ y.2) x.2)
    subst hcc'; exact ⟨K', hfc', by cases Subtype.ext hyx; exact hyK'⟩

/-- Equivalence between parent-closed subsets of `(T, r)` and independent branch choices. -/
noncomputable def IsTree.parentClosedEquivBranchChoice (hT : T.IsTree) (r : V) :
    {S : Set V // hT.IsParentClosed r S} ≃
      ∀ c : hT.children r r, Option (hT.BranchParentClosed r c.1) where
  toFun S c := by
    classical
    exact if hc : c.1 ∈ S.1 then
      some ⟨{x : hT.sector r c.1 | x.1 ∈ S.1}, hc,
        fun x hx hxr ↦ branch_parent_mem_of_mem S.2 c x hx hxr⟩
    else none
  invFun f := ⟨branchUnion hT r f, Set.mem_insert r _, fun v hv hvr ↦ by
    rcases Set.mem_insert_iff.mp hv with rfl | hvu
    · exact (hvr rfl).elim
    · simp only [Set.mem_iUnion, Set.mem_image] at hvu
      obtain ⟨c, K, hfc, x, hxK, rfl⟩ := hvu
      by_cases hxc : x.1 = c.1
      · rw [hxc, hT.isAncestor_treeParent_of_isChild c.2]; exact Set.mem_insert r _
      · refine Set.mem_insert_of_mem r ?_; simp only [Set.mem_iUnion, Set.mem_image]
        have hx_ne : x ≠ ⟨c.1, hT.self_mem_sector r c.1⟩ := fun h ↦ hxc (congrArg Subtype.val h)
        exact ⟨c, K, hfc, _, K.2.2 x hxK hx_ne, hT.branchGraph_treeParent_val r c.1 x hxc⟩⟩
  left_inv S := by
    classical
    ext v; simp only [branchUnion, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image]
    refine ⟨?_, fun hvS ↦ ?_⟩
    · rintro (rfl | ⟨c, K, hfc, x, hxK, rfl⟩)
      · exact S.2.1
      · split_ifs at hfc; cases hfc; exact hxK
    · by_cases hvr : v = r
      · exact Or.inl hvr
      · right
        obtain ⟨c, ⟨hrc, hvc⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨by simp, hvr⟩
        have hcS : c ∈ S.1 := S.2.mem_of_isAncestor hvS hvc
        exact ⟨⟨c, hrc⟩, ⟨{x : hT.sector r c | x.1 ∈ S.1}, hcS,
          fun x hx hxr ↦ branch_parent_mem_of_mem S.2 ⟨c, hrc⟩ x hx hxr⟩,
          by simp [hcS], ⟨v, hvc⟩, hvS, rfl⟩
  right_inv f := by
    classical
    ext c : 1; dsimp only
    have hc_iff : c.1 ∈ branchUnion hT r f ↔ (f c).isSome := by
      rw [mem_branchUnion_sector_iff hT r f c ⟨c.1, hT.self_mem_sector r c.1⟩]
      exact ⟨fun ⟨K, hfc, _⟩ ↦ by simp [hfc], fun h ↦ by
        obtain ⟨K, hfc⟩ := Option.isSome_iff_exists.mp h; exact ⟨K, hfc, K.2.1⟩⟩
    split_ifs with hmem
    · obtain ⟨K, hfc⟩ := Option.isSome_iff_exists.mp (hc_iff.mp hmem)
      rw [hfc]; congr 1; ext x; exact mem_branchUnion_sector_iff hT r f c x |>.trans
        ⟨fun ⟨K', hfc', hx⟩ ↦ by rw [hfc] at hfc'; cases hfc'; exact hx, fun hx ↦ ⟨K, hfc, hx⟩⟩
    · cases hfc : f c with
      | none => rfl | some K => exact (hmem (hc_iff.mpr (by simp [hfc]))).elim

/-- Bijection between subtrees of `T` containing `r` and independent choices, for each child `c`
of `r`, of either `none` or a rooted subtree of `hT.branchGraph r c`. -/
noncomputable def IsTree.rootedSubtreeEquivBranchChoice (hT : T.IsTree) (r : V) :
    {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} ≃
      ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1) :=
  (hT.rootedSubtreeEquivParentClosed r).trans
    ((hT.parentClosedEquivBranchChoice r).trans
      (Equiv.piCongrRight fun c ↦
        Equiv.optionCongr ((hT.isTree_branchGraph r c.1).rootedSubtreeEquivParentClosed
          ⟨c.1, hT.self_mem_sector r c.1⟩).symm))

/-- A child branch is selected (`isSome`) under `IsTree.rootedSubtreeEquivBranchChoice` if and
only if that child belongs to the subtree. -/
@[simp]
theorem IsTree.rootedSubtreeEquivBranchChoice_apply_isSome (hT : T.IsTree) (r : V)
    (H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts}) (c : hT.children r r) :
    (hT.rootedSubtreeEquivBranchChoice r H c).isSome ↔ c.1 ∈ H.1.verts := by
  classical
  dsimp [IsTree.rootedSubtreeEquivBranchChoice, IsTree.parentClosedEquivBranchChoice,
    IsTree.rootedSubtreeEquivParentClosed]
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.optionCongr_apply, Option.isSome_map]
  split_ifs with hc <;> simp [hc]

private def branchPieceSet (hT : T.IsTree) (r : V)
    (f : ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1))
    (c : hT.children r r) : Set V :=
  match f c with | none => ∅ | some K => Subtype.val '' K.1.verts

private theorem branchPieceSet_subset_sector (hT : T.IsTree) (r : V)
    (f : ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1)) (c : hT.children r r) :
    branchPieceSet hT r f c ⊆ hT.sector r c.1 := by
  dsimp [branchPieceSet]
  cases f c with | none => exact Set.empty_subset _ | some K => rintro _ ⟨x, _, rfl⟩; exact x.2

private theorem card_branchPieceSet (hT : T.IsTree) (r : V)
    (f : ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1)) (c : hT.children r r) :
    Nat.card (branchPieceSet hT r f c) =
      match f c with | none => 0 | some K => Nat.card K.1.verts := by
  dsimp [branchPieceSet]
  cases f c with
  | none => simp
  | some K => exact Nat.card_image_of_injective Subtype.val_injective _

/-- Vertex cardinality contributed by an optional child-branch subtree (`0` for `none`). -/
@[expose] noncomputable def IsTree.optBranchVerts {hT : T.IsTree} {r c : V}
    (x : Option (hT.BranchRootedSubtree r c)) : ℕ :=
  match x with | none => 0 | some K => Nat.card K.1.verts

@[simp]
theorem IsTree.optBranchVerts_none {hT : T.IsTree} {r c : V} :
    IsTree.optBranchVerts (none : Option (hT.BranchRootedSubtree r c)) = 0 := rfl

@[simp]
theorem IsTree.optBranchVerts_some {hT : T.IsTree} {r c : V}
    (K : hT.BranchRootedSubtree r c) :
    IsTree.optBranchVerts (some K) = Nat.card K.1.verts := rfl

/-- Decomposition of the vertex cardinality of a rooted subtree `H` at `r` into `1` plus the
vertex cardinalities of its restrictions to each child branch. -/
theorem IsTree.rootedSubtreeEquivBranchChoice_card_verts [Finite V] (hT : T.IsTree) (r : V)
    [Fintype (hT.children r r)] (H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts}) :
    Nat.card H.1.verts =
      1 + ∑ c : hT.children r r,
        IsTree.optBranchVerts (hT.rootedSubtreeEquivBranchChoice r H c) := by
  classical
  let f := hT.rootedSubtreeEquivBranchChoice r H
  let g := parentClosedEquivBranchChoice hT r (rootedSubtreeEquivParentClosed hT r H)
  have hH_verts : H.1.verts = branchUnion hT r g :=
    congrArg (fun X : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} ↦ X.1.verts)
      (by simp [g] : H = (rootedSubtreeEquivParentClosed hT r).symm
        ((parentClosedEquivBranchChoice hT r).symm g))
  have hverts : H.1.verts = insert r (⋃ c ∈ (Finset.univ : Finset (hT.children r r)),
      branchPieceSet hT r f c) := by
    rw [hH_verts]; ext v; simp only [branchUnion, Set.mem_insert_iff, Set.mem_iUnion,
      Finset.mem_univ, exists_true_left]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨c, K, hfc, x, hxK, rfl⟩
      refine ⟨c, ?_⟩; dsimp [branchPieceSet, f, IsTree.rootedSubtreeEquivBranchChoice]
      change x.1 ∈ match Option.map _ (g c) with
        | none => ∅ | some (K' : hT.BranchRootedSubtree r c.1) => Subtype.val '' K'.1.verts
      rw [hfc]; exact ⟨x, hxK, rfl⟩
    · rintro ⟨c, hmem⟩; dsimp [branchPieceSet, f, IsTree.rootedSubtreeEquivBranchChoice] at hmem
      change v ∈ match Option.map _ (g c) with
        | none => ∅ | some (K' : hT.BranchRootedSubtree r c.1) => Subtype.val '' K'.1.verts
        at hmem
      cases hgc : g c with
      | none => rw [hgc] at hmem; exact hmem.elim
      | some K => rw [hgc] at hmem; obtain ⟨x, hxK, rfl⟩ := hmem; exact ⟨c, K, hgc, x, hxK, rfl⟩
  have hnot_r : r ∉ ⋃ c ∈ (Finset.univ : Finset (hT.children r r)), branchPieceSet hT r f c := by
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_exists]
    exact fun c hr ↦
      c.2.ne_root ((hT.isAncestor_root_iff (o := r)).mp (branchPieceSet_subset_sector hT r f c hr))
  have hunion_ncard : ∀ s : Finset (hT.children r r),
      (⋃ c ∈ s, branchPieceSet hT r f c).ncard =
        ∑ c ∈ s, (branchPieceSet hT r f c).ncard := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hbi : (⋃ c ∈ insert a s, branchPieceSet hT r f c) =
          branchPieceSet hT r f a ∪ ⋃ c ∈ s, branchPieceSet hT r f c := by ext x; simp
      have hdisj : Disjoint (branchPieceSet hT r f a) (⋃ c ∈ s, branchPieceSet hT r f c) := by
        rw [Set.disjoint_iUnion_right]; intro c; rw [Set.disjoint_iUnion_right]; intro hc
        exact (hT.disjoint_sector_of_isChild_ne a.2 c.2
          (Subtype.coe_ne_coe.mpr fun h ↦ ha (h ▸ hc))).mono
          (branchPieceSet_subset_sector hT r f a) (branchPieceSet_subset_sector hT r f c)
      rw [hbi, Finset.sum_insert ha,
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ih]
  rw [Nat.card_coe_set_eq, hverts,
    Set.ncard_insert_of_notMem hnot_r (Set.toFinite _), add_comm, hunion_ncard]
  simp only [← Nat.card_coe_set_eq, card_branchPieceSet]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [IsTree.optBranchVerts]
  cases hfc : (hT.rootedSubtreeEquivBranchChoice r) H c <;> simp [f, hfc]

/-- Recursive product formula for the number of subtrees of a finite tree `T` containing `r`,
factored over the child branches `hT.branchGraph r c` (`c ∈ hT.children r r`). -/
theorem IsTree.rootedSubtreeCount_eq_prod_children [Finite V] (hT : T.IsTree) (r : V) :
    T.rootedSubtreeCount r =
      ∏ c ∈ (Set.toFinite (hT.children r r)).toFinset,
        (1 + (hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩) := by
  classical
  let _ : Fintype (hT.children r r) := Fintype.ofFinite _
  have hopt : ∀ c : hT.children r r, Nat.card (Option (hT.BranchRootedSubtree r c.1)) =
      1 + (hT.branchGraph r c.1).rootedSubtreeCount ⟨c.1, hT.self_mem_sector r c.1⟩ := fun c ↦ by
    let _ : Fintype (hT.BranchRootedSubtree r c.1) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, add_comm 1, rootedSubtreeCount_def,
      Nat.card_eq_fintype_card]
  rw [rootedSubtreeCount_def, Nat.card_congr (hT.rootedSubtreeEquivBranchChoice r), Nat.card_pi]
  simp only [hopt]
  exact (Finset.prod_subtype (Set.toFinite (hT.children r r)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _)
    (fun c ↦ 1 + (hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩)).symm

/-- Recursive sum formula for the local mean subtree excess of a finite tree `T` at `r`,
expressed in terms of the child branches `hT.branchGraph r c` (`c ∈ hT.children r r`). -/
theorem IsTree.localMeanSubtreeExcess_eq_sum_children [Finite V] (hT : T.IsTree) (r : V) :
    T.localMeanSubtreeExcess r =
      ∑ c ∈ (Set.toFinite (hT.children r r)).toFinset,
        (((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ) /
          (1 + ((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ))) *
        (1 + (hT.branchGraph r c).localMeanSubtreeExcess ⟨c, hT.self_mem_sector r c⟩) := by
  classical
  let _ : Fintype (hT.children r r) := Fintype.ofFinite _
  let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} := Fintype.ofFinite _
  let _ : Fintype (∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1)) :=
    Fintype.ofFinite _
  let e := hT.rootedSubtreeEquivBranchChoice r
  have htot : T.rootedSubtreeTotalOrder r = T.rootedSubtreeCount r +
      ∑ c : hT.children r r, ∑ f : ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1),
        IsTree.optBranchVerts (f c) := by
    rw [rootedSubtreeTotalOrder_eq_sum,
      Finset.sum_congr rfl fun H _ ↦ hT.rootedSubtreeEquivBranchChoice_card_verts r H,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, ← rootedSubtreeCount_def, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hterm : ∀ c₀ : hT.children r r,
      ((∑ f : ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1),
        IsTree.optBranchVerts (f c₀) : ℕ) : ℝ) / (T.rootedSubtreeCount r : ℝ) =
      (((hT.branchGraph r c₀.1).rootedSubtreeCount ⟨c₀.1, hT.self_mem_sector r c₀.1⟩ : ℝ) /
        (1 + ((hT.branchGraph r c₀.1).rootedSubtreeCount
          ⟨c₀.1, hT.self_mem_sector r c₀.1⟩ : ℝ))) *
      (1 + (hT.branchGraph r c₀.1).localMeanSubtreeExcess ⟨c₀.1, hT.self_mem_sector r c₀.1⟩) :=
    fun c₀ ↦ by
      let _ : Fintype (hT.BranchRootedSubtree r c₀.1) := Fintype.ofFinite _
      let _ : Fintype (∀ j : {j : hT.children r r // j ≠ c₀},
          Option (hT.BranchRootedSubtree r j.1.1)) := Fintype.ofFinite _
      let split :=
        Equiv.piSplitAt c₀ (fun c : hT.children r r ↦ Option (hT.BranchRootedSubtree r c.1))
      have hsplit_sum :
          (∑ f : ∀ c : hT.children r r, Option (hT.BranchRootedSubtree r c.1),
            IsTree.optBranchVerts (f c₀)) =
            ((hT.branchGraph r c₀.1).rootedSubtreeTotalOrder ⟨c₀.1, hT.self_mem_sector r c₀.1⟩) *
              Nat.card (∀ c : {c : hT.children r r // c ≠ c₀},
                Option (hT.BranchRootedSubtree r c.1.1)) := by
        rw [Fintype.sum_equiv split (fun f ↦ IsTree.optBranchVerts (f c₀))
            (fun p ↦ IsTree.optBranchVerts p.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
        rw [← Finset.mul_sum, mul_comm]; congr 1
        simp [IsTree.optBranchVerts, rootedSubtreeTotalOrder_eq_sum]
      have hsplit_card : T.rootedSubtreeCount r =
          (1 + (hT.branchGraph r c₀.1).rootedSubtreeCount ⟨c₀.1, hT.self_mem_sector r c₀.1⟩) *
            Nat.card (∀ c : {c : hT.children r r // c ≠ c₀},
              Option (hT.BranchRootedSubtree r c.1.1)) := by
        rw [rootedSubtreeCount_def, Nat.card_congr e, Nat.card_congr split, Nat.card_prod]
        congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_option, add_comm 1,
          rootedSubtreeCount_def, Nat.card_eq_fintype_card]
      have hN_pos : (0 : ℝ) <
          (hT.branchGraph r c₀.1).rootedSubtreeCount ⟨c₀.1, hT.self_mem_sector r c₀.1⟩ :=
        Nat.cast_pos.mpr ((hT.isTree_branchGraph r c₀.1).one_le_rootedSubtreeCount _)
      have hR_pos : (0 : ℝ) < Nat.card (∀ c : {c : hT.children r r // c ≠ c₀},
          Option (hT.BranchRootedSubtree r c.1.1)) := by
        rw [Nat.cast_pos, Nat.card_pos_iff]; exact ⟨⟨fun _ ↦ none⟩, inferInstance⟩
      rw [hsplit_sum, hsplit_card, localMeanSubtreeExcess_def, localMeanSubtreeOrder_def]; push_cast
      have h1N : (1 : ℝ) + (hT.branchGraph r c₀.1).rootedSubtreeCount
          ⟨c₀.1, hT.self_mem_sector r c₀.1⟩ ≠ 0 := by linarith
      field_simp [h1N, hN_pos.ne', hR_pos.ne']; ring
  have hT_pos : (0 : ℝ) < T.rootedSubtreeCount r :=
    Nat.cast_pos.mpr (hT.one_le_rootedSubtreeCount r)
  rw [localMeanSubtreeExcess_def, localMeanSubtreeOrder_def, htot]; push_cast
  rw [add_div, div_self hT_pos.ne', add_sub_cancel_left, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← Nat.cast_sum, ← div_eq_mul_inv, hterm]
  exact (Finset.sum_subtype (Set.toFinite (hT.children r r)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _)
    (fun c ↦ (((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ) /
      (1 + ((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ))) *
      (1 + (hT.branchGraph r c).localMeanSubtreeExcess ⟨c, hT.self_mem_sector r c⟩))).symm

/-- Recursive formula expressing `T.rootedSubtreeTotalOrder r` as `T.rootedSubtreeCount r` times
`1` plus the sum of branch contributions `S(T_c; c) / (1 + N(T_c; c))` over children `c` of `r`.
-/
theorem IsTree.rootedSubtreeTotalOrder_eq_mul_children [Finite V] (hT : T.IsTree) (r : V) :
    (T.rootedSubtreeTotalOrder r : ℝ) = (T.rootedSubtreeCount r : ℝ) *
      (1 + ∑ c ∈ (Set.toFinite (hT.children r r)).toFinset,
        ((hT.branchGraph r c).rootedSubtreeTotalOrder ⟨c, hT.self_mem_sector r c⟩ : ℝ) /
          (1 + ((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ))) := by
  have hE := hT.localMeanSubtreeExcess_eq_sum_children r
  have hterm : ∀ c ∈ (Set.toFinite (hT.children r r)).toFinset,
      (((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ) /
        (1 + ((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ))) *
      (1 + (hT.branchGraph r c).localMeanSubtreeExcess ⟨c, hT.self_mem_sector r c⟩) =
      ((hT.branchGraph r c).rootedSubtreeTotalOrder ⟨c, hT.self_mem_sector r c⟩ : ℝ) /
        (1 + ((hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ : ℝ)) := by
    intro c _
    have hN : (0 : ℝ) < (hT.branchGraph r c).rootedSubtreeCount ⟨c, hT.self_mem_sector r c⟩ :=
      Nat.cast_pos.mpr ((hT.isTree_branchGraph r c).one_le_rootedSubtreeCount _)
    rw [localMeanSubtreeExcess_def, localMeanSubtreeOrder_def]
    field_simp [show (1 : ℝ) + (hT.branchGraph r c).rootedSubtreeCount
      ⟨c, hT.self_mem_sector r c⟩ ≠ 0 by linarith, hN.ne']
    ring
  rw [Finset.sum_congr rfl hterm, localMeanSubtreeExcess_def, localMeanSubtreeOrder_def] at hE
  have hN : (T.rootedSubtreeCount r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hT.one_le_rootedSubtreeCount r))
  rw [div_sub_one hN, div_eq_iff hN] at hE; linarith

end ChildBranchRecursion

end SimpleGraph
