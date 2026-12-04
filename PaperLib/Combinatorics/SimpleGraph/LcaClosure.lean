module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Lowest Common Ancestors, LCA-Closure, and Boundary Decomposition in Trees and Forests

This module develops lowest common ancestors (`PaperLib.SimpleGraph.treeLca`), LCA-closed sets
(`PaperLib.SimpleGraph.IsLcaClosed`), LCA-closures (`PaperLib.SimpleGraph.lcaClosure`), and the
Fomin–Lokshtanov–Misra–Saurabh LCA-closure bounds and component-boundary classifications on
arbitrary (possibly infinite) trees and forests under standard Lean axioms:

1. **Lowest common ancestor (`treeLca`)**: deepest common ancestor of `x` and `y` in `(T, o)` with
   universal property, semilattice algebra (`comm`, `self`, `root`, `assoc`), geodesic membership,
   and strict child-sector separation.
2. **LCA-closed sets and LCA-closure (`IsLcaClosed`, `lcaClosure`)**: lattice and closure API,
   single-step pairwise-LCA image formula, and `finite_lcaClosure`.
3. **Cardinality bounds and component boundaries (`componentBoundary`)**:
   `(lcaClosure hT o A).ncard + 1 ≤ 2 * A.ncard`, root-augmented bound `≤ 2 * A.ncard`, complement
   boundary bound `≤ 2`, and Type 1 / Type 2 boundary classification when `o ∈ S`.
4. **Forest extension (`forestLcaClosure`)**: componentwise LCA-closure with `≤ 2 * A.ncard` bound
   and `0`/`1`/`2` component-boundary classification.

## Main definitions

* `PaperLib.SimpleGraph.treeLca`, `PaperLib.SimpleGraph.IsLcaClosed`,
  `PaperLib.SimpleGraph.lcaClosure`
* `PaperLib.SimpleGraph.componentBoundary`, `PaperLib.SimpleGraph.forestLcaClosure`

## Main results

* `PaperLib.SimpleGraph.isAncestor_treeLca_iff`,
  `PaperLib.SimpleGraph.treeLca_mem_uniquePath_support`,
  `PaperLib.SimpleGraph.lcaClosure_eq_image_treeLca`, `PaperLib.SimpleGraph.finite_lcaClosure`
* `PaperLib.SimpleGraph.ncard_lcaClosure_add_one_le`, `PaperLib.SimpleGraph.ncard_lcaClosure_le`,
  `PaperLib.SimpleGraph.ncard_lcaClosure_insert_root_le`
* `PaperLib.SimpleGraph.IsLcaClosed.ncard_componentBoundary_le_two`,
  `PaperLib.SimpleGraph.IsLcaClosed.componentBoundary_classification_of_mem`
* `PaperLib.SimpleGraph.ncard_forestLcaClosure_add_ncard_image_le`,
  `PaperLib.SimpleGraph.ncard_forestLcaClosure_le`,
  `PaperLib.SimpleGraph.ncard_componentBoundary_forestLcaClosure_le_two`,
  `PaperLib.SimpleGraph.componentBoundary_forestLcaClosure_classification`

## References

* F. V. Fomin, D. Lokshtanov, N. Misra, and S. Saurabh, *Planar F-Deletion: Approximation,
  Kernelization and Optimal FPT Algorithms*, Proc. 53rd Annual IEEE Symposium on Foundations of
  Computer Science (FOCS 2012), 470–479, `doi:10.1109/FOCS.2012.62`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Ancestor Linearity and Lowest Common Ancestor -/

section LCA

variable {V : Type*} {T : SimpleGraph V}

/-- Among two ancestors of `v`, the one with smaller `vertexLength` is an ancestor of the other. -/
theorem isAncestor_of_isAncestor_of_vertexLength_le (hT : T.IsTree) {o u₁ u₂ v : V}
    (h₁ : hT.IsAncestor o u₁ v) (h₂ : hT.IsAncestor o u₂ v)
    (hle : T.vertexLength o u₁ ≤ T.vertexLength o u₂) : hT.IsAncestor o u₁ u₂ := by
  have hlen₁ : (hT.uniquePath o u₁).length = T.vertexLength o u₁ := by
    rw [hT.uniquePath_length_eq_dist, vertexLength_def]
  have hlen₂ : (hT.uniquePath o u₂).length = T.vertexLength o u₂ := by
    rw [hT.uniquePath_length_eq_dist, vertexLength_def]
  have hget₁ : (hT.uniquePath o v).getVert (T.vertexLength o u₁) = u₁ := by
    rw [← hT.uniquePath_append_of_mem_support h₁, Walk.getVert_append]; simp [hlen₁]
  have hget₂ : (hT.uniquePath o v).getVert (T.vertexLength o u₁) =
      (hT.uniquePath o u₂).getVert (T.vertexLength o u₁) := by
    rw [← hT.uniquePath_append_of_mem_support h₂, Walk.getVert_append]
    simp only [hlen₂]; split_ifs with hlt
    · rfl
    · have heq : T.vertexLength o u₁ = T.vertexLength o u₂ := by omega
      simp [heq, ← hlen₂]
  rw [hT.isAncestor_def, ← hget₁, hget₂]; exact (hT.uniquePath o u₂).getVert_mem_support _

/-- Any two ancestors of a common vertex in a rooted tree are comparable under `IsAncestor`. -/
theorem isAncestor_linear_of_isAncestor (hT : T.IsTree) {o u₁ u₂ v : V}
    (h₁ : hT.IsAncestor o u₁ v) (h₂ : hT.IsAncestor o u₂ v) :
    hT.IsAncestor o u₁ u₂ ∨ hT.IsAncestor o u₂ u₁ :=
  (le_total (T.vertexLength o u₁) (T.vertexLength o u₂)).imp
    (isAncestor_of_isAncestor_of_vertexLength_le hT h₁ h₂)
    (isAncestor_of_isAncestor_of_vertexLength_le hT h₂ h₁)

/-- Two ancestors of a common vertex having equal `vertexLength` coincide. -/
theorem eq_of_isAncestor_of_vertexLength_eq (hT : T.IsTree) {o u₁ u₂ v : V}
    (h₁ : hT.IsAncestor o u₁ v) (h₂ : hT.IsAncestor o u₂ v)
    (hlen : T.vertexLength o u₁ = T.vertexLength o u₂) : u₁ = u₂ :=
  hT.isAncestor_antisymm (isAncestor_of_isAncestor_of_vertexLength_le hT h₁ h₂ hlen.le)
    (isAncestor_of_isAncestor_of_vertexLength_le hT h₂ h₁ hlen.ge)

/-- If `x` is an ancestor of `y` and `y` is an ancestor of `z`, then `y` lies on `x ↝ z`. -/
theorem mem_uniquePath_support_of_isAncestor_of_isAncestor (hT : T.IsTree) {o x y z : V}
    (hxy : hT.IsAncestor o x y) (hyz : hT.IsAncestor o y z) :
    y ∈ (hT.uniquePath x z).support := by
  have hd₁ := hT.isAncestor_iff_dist_add_dist_eq.mp hxy
  have hd₂ := hT.isAncestor_iff_dist_add_dist_eq.mp hyz
  have hd₃ := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hxy hyz)
  let w : T.Walk x z := (hT.uniquePath x y).append (hT.uniquePath y z)
  have hlen : w.length = T.dist x z := by
    rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]; omega
  rw [← hT.uniquePath_eq_of_isPath (w.isPath_of_length_eq_dist hlen)]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath x y).end_mem_support)

/-- If `x` is an ancestor of `y`, every vertex `z` on `x ↝ y` lies between `x` and `y`. -/
theorem isAncestor_of_mem_uniquePath_support_of_isAncestor (hT : T.IsTree) {o x y z : V}
    (hxy : hT.IsAncestor o x y) (hz : z ∈ (hT.uniquePath x y).support) :
    hT.IsAncestor o x z ∧ hT.IsAncestor o z y := by
  have hzy : hT.IsAncestor o z y := by
    rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hxy]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hd₁ := hT.isAncestor_iff_dist_add_dist_eq.mp hxy
  have hd₂ := hT.isAncestor_iff_dist_add_dist_eq.mp hzy
  have hd₃ := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega), hzy⟩

/-- Existence and uniqueness of the deepest common ancestor of `x` and `y` in `(T, o)`. -/
theorem existsUnique_treeLca (hT : T.IsTree) (o x y : V) :
    ∃! w : V, w ∈ (hT.uniquePath o x).support ∧ hT.IsAncestor o w y ∧
      ∀ u ∈ (hT.uniquePath o x).support, hT.IsAncestor o u y →
        T.vertexLength o u ≤ T.vertexLength o w := by
  classical
  let s : Finset V := (hT.ancestorFinset o x).filter (fun u ↦ hT.IsAncestor o u y)
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s (T.vertexLength o)
    ⟨o, by simp [s, hT.mem_ancestorFinset_iff]⟩
  have hwx : w ∈ (hT.uniquePath o x).support := by
    rw [← hT.isAncestor_def, ← hT.mem_ancestorFinset_iff]; exact (Finset.mem_filter.mp hw).1
  refine ⟨w, ⟨hwx, (Finset.mem_filter.mp hw).2, fun u hux huy ↦ hmax u
    (Finset.mem_filter.mpr ⟨hT.mem_ancestorFinset_iff.mpr hux, huy⟩)⟩, ?_⟩
  rintro w' ⟨hw'x, hw'y, hmax'⟩
  have hle₁ := hmax w' (Finset.mem_filter.mpr ⟨hT.mem_ancestorFinset_iff.mpr hw'x, hw'y⟩)
  exact eq_of_isAncestor_of_vertexLength_eq hT hw'x hwx
    (le_antisymm hle₁ (hmax' w hwx (Finset.mem_filter.mp hw).2))

/-- The lowest common ancestor `treeLca hT o x y` of `x` and `y` in `(T, o)`. -/
noncomputable def treeLca (hT : T.IsTree) (o x y : V) : V :=
  Classical.choose (existsUnique_treeLca hT o x y)

/-- Specification of `treeLca hT o x y` as the deepest common ancestor of `x` and `y`. -/
theorem treeLca_spec (hT : T.IsTree) (o x y : V) :
    treeLca hT o x y ∈ (hT.uniquePath o x).support ∧ hT.IsAncestor o (treeLca hT o x y) y ∧
      ∀ u ∈ (hT.uniquePath o x).support, hT.IsAncestor o u y →
        T.vertexLength o u ≤ T.vertexLength o (treeLca hT o x y) :=
  (Classical.choose_spec (existsUnique_treeLca hT o x y)).1

/-- The lowest common ancestor of `x` and `y` is an ancestor of `x`. -/
theorem isAncestor_treeLca_left (hT : T.IsTree) (o x y : V) :
    hT.IsAncestor o (treeLca hT o x y) x := (treeLca_spec hT o x y).1

/-- The lowest common ancestor of `x` and `y` is an ancestor of `y`. -/
theorem isAncestor_treeLca_right (hT : T.IsTree) (o x y : V) :
    hT.IsAncestor o (treeLca hT o x y) y := (treeLca_spec hT o x y).2.1

/-- Universal property of `treeLca hT o x y`. -/
theorem isAncestor_treeLca_iff (hT : T.IsTree) {o w x y : V} :
    hT.IsAncestor o w (treeLca hT o x y) ↔ hT.IsAncestor o w x ∧ hT.IsAncestor o w y :=
  ⟨fun hw ↦ ⟨hT.isAncestor_trans hw (isAncestor_treeLca_left hT o x y),
      hT.isAncestor_trans hw (isAncestor_treeLca_right hT o x y)⟩,
   fun ⟨hwx, hwy⟩ ↦ isAncestor_of_isAncestor_of_vertexLength_le hT hwx
      (isAncestor_treeLca_left hT o x y) ((treeLca_spec hT o x y).2.2 w hwx hwy)⟩

/-- Characterization of `treeLca hT o x y = w` by common ancestry and depth maximality. -/
theorem treeLca_eq_iff (hT : T.IsTree) {o x y w : V} :
    treeLca hT o x y = w ↔ (hT.IsAncestor o w x ∧ hT.IsAncestor o w y) ∧
      ∀ u : V, hT.IsAncestor o u x → hT.IsAncestor o u y →
        T.vertexLength o u ≤ T.vertexLength o w :=
  ⟨by rintro rfl; exact ⟨⟨isAncestor_treeLca_left hT o x y, isAncestor_treeLca_right hT o x y⟩,
      fun u hux huy ↦ (treeLca_spec hT o x y).2.2 u hux huy⟩,
   fun ⟨⟨hwx, hwy⟩, hmax⟩ ↦ ((Classical.choose_spec (existsUnique_treeLca hT o x y)).2 w
      ⟨hwx, hwy, fun u hux huy ↦ hmax u hux huy⟩).symm⟩

/-- Characterization of `treeLca hT o x y = w` via the ancestor universal property. -/
theorem treeLca_eq_of_forall (hT : T.IsTree) {o x y w : V}
    (hw : ∀ u : V, hT.IsAncestor o u w ↔ hT.IsAncestor o u x ∧ hT.IsAncestor o u y) :
    treeLca hT o x y = w :=
  hT.isAncestor_antisymm
    ((hw (treeLca hT o x y)).mpr ⟨isAncestor_treeLca_left hT o x y,
      isAncestor_treeLca_right hT o x y⟩)
    ((isAncestor_treeLca_iff hT).mpr ((hw w).mp (hT.isAncestor_refl o w)))

/-- Symmetry of the lowest common ancestor. -/
theorem treeLca_comm (hT : T.IsTree) (o x y : V) : treeLca hT o x y = treeLca hT o y x :=
  treeLca_eq_of_forall hT fun _ ↦ by rw [isAncestor_treeLca_iff, and_comm]

/-- Idempotence of the lowest common ancestor. -/
@[simp] theorem treeLca_self (hT : T.IsTree) (o x : V) : treeLca hT o x x = x :=
  treeLca_eq_of_forall hT fun _ ↦ by simp

/-- Left root absorption of the lowest common ancestor. -/
@[simp] theorem treeLca_root_left (hT : T.IsTree) (o x : V) : treeLca hT o o x = o :=
  treeLca_eq_of_forall hT fun _ ↦ by
    simp only [hT.isAncestor_root_iff]; exact ⟨fun h ↦ ⟨h, h ▸ hT.isAncestor_root o x⟩, fun h ↦ h.1⟩

/-- Right root absorption of the lowest common ancestor. -/
@[simp] theorem treeLca_root_right (hT : T.IsTree) (o x : V) : treeLca hT o x o = o := by
  rw [treeLca_comm, treeLca_root_left]

/-- `treeLca hT o x y = x` iff `x` is an ancestor of `y`. -/
theorem treeLca_eq_left_iff (hT : T.IsTree) {o x y : V} :
    treeLca hT o x y = x ↔ hT.IsAncestor o x y :=
  ⟨fun h ↦ h ▸ isAncestor_treeLca_right hT o x y, fun hxy ↦ treeLca_eq_of_forall hT fun _ ↦
    ⟨fun hux ↦ ⟨hux, hT.isAncestor_trans hux hxy⟩, fun h ↦ h.1⟩⟩

/-- `treeLca hT o x y = y` iff `y` is an ancestor of `x`. -/
theorem treeLca_eq_right_iff (hT : T.IsTree) {o x y : V} :
    treeLca hT o x y = y ↔ hT.IsAncestor o y x := by rw [treeLca_comm, treeLca_eq_left_iff]

/-- Associativity of the lowest common ancestor. -/
theorem treeLca_assoc (hT : T.IsTree) (o x y z : V) :
    treeLca hT o (treeLca hT o x y) z = treeLca hT o x (treeLca hT o y z) :=
  treeLca_eq_of_forall hT fun _ ↦ by simp [isAncestor_treeLca_iff, and_assoc]

private lemma walk_support_eq_cons_tail {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) : p.support = u :: p.support.tail := by cases p <;> rfl

/-- `treeLca hT o x y` lies on the unique path between `x` and `y`. -/
theorem treeLca_mem_uniquePath_support (hT : T.IsTree) (o x y : V) :
    treeLca hT o x y ∈ (hT.uniquePath x y).support := by
  let w := treeLca hT o x y
  let p₁ : T.Walk x w := hT.uniquePath x w
  let p₂ : T.Walk w y := hT.uniquePath w y
  have hpath : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnodup₂ := (hT.uniquePath_isPath w y).support_nodup
    have hsupp₂ := walk_support_eq_cons_tail p₂
    rw [hsupp₂, List.nodup_cons] at hnodup₂
    refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath x w).support_nodup, hnodup₂.2, ?_⟩
    intro z hz₁ z' hz₂ hzz'
    subst hzz'
    have hz_wx : z ∈ (hT.uniquePath w x).support := by
      rw [← hT.uniquePath_reverse x w, Walk.support_reverse, List.mem_reverse]; exact hz₁
    have hz_wy : z ∈ p₂.support := by rw [hsupp₂]; exact List.mem_cons_of_mem w hz₂
    obtain ⟨hwz, hzx⟩ :=
      isAncestor_of_mem_uniquePath_support_of_isAncestor hT (isAncestor_treeLca_left hT o x y) hz_wx
    obtain ⟨_, hzy⟩ :=
      isAncestor_of_mem_uniquePath_support_of_isAncestor hT
        (isAncestor_treeLca_right hT o x y) hz_wy
    have hzw : z = w := hT.isAncestor_antisymm ((isAncestor_treeLca_iff hT).mpr ⟨hzx, hzy⟩) hwz
    exact hnodup₂.1 (hzw ▸ hz₂)
  rw [← hT.uniquePath_eq_of_isPath hpath]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl p₁.end_mem_support)

/-- Graph distance in a tree splits additively through `treeLca hT o x y`. -/
theorem dist_eq_dist_treeLca_add (hT : T.IsTree) (o x y : V) :
    T.dist x y = T.dist x (treeLca hT o x y) + T.dist (treeLca hT o x y) y :=
  (hT.dist_add_dist_eq_of_mem_uniquePath_support (treeLca_mem_uniquePath_support hT o x y)).symm

/-- If `w = treeLca hT o x y` differs from both `x` and `y`, then `x` and `y` lie in the sectors of
two distinct unique children of `w`. -/
theorem exists_unique_children_of_treeLca_ne (hT : T.IsTree) {o x y w : V}
    (hw : w = treeLca hT o x y) (hx : w ≠ x) (hy : w ≠ y) :
    ∃ c₁ c₂ : V, hT.IsChild o w c₁ ∧ hT.IsChild o w c₂ ∧ c₁ ≠ c₂ ∧
      x ∈ hT.sector o c₁ ∧ y ∈ hT.sector o c₂ ∧
      (∀ c : V, hT.IsChild o w c → x ∈ hT.sector o c → c = c₁) ∧
      (∀ c : V, hT.IsChild o w c → y ∈ hT.sector o c → c = c₂) := by
  obtain ⟨c₁, ⟨hc₁, hxc₁⟩, huniq₁⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
    ⟨hw ▸ isAncestor_treeLca_left hT o x y, hx.symm⟩
  obtain ⟨c₂, ⟨hc₂, hyc₂⟩, huniq₂⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
    ⟨hw ▸ isAncestor_treeLca_right hT o x y, hy.symm⟩
  have hcne : c₁ ≠ c₂ := by
    rintro rfl
    have hmem : w ∈ hT.sector o c₁ := by
      rw [hT.mem_sector_iff, hw, isAncestor_treeLca_iff]
      exact ⟨hT.mem_sector_iff.mp hxc₁, hT.mem_sector_iff.mp hyc₂⟩
    exact hT.notMem_sector_of_isChild hc₁ hmem
  exact ⟨c₁, c₂, hc₁, hc₂, hcne, hxc₁, hyc₂, fun c hc hxc ↦ huniq₁ c ⟨hc, hxc⟩,
    fun c hc hyc ↦ huniq₂ c ⟨hc, hyc⟩⟩

/-- Replacing `a` by its parent preserves `treeLca hT o x ·` when `a` is not an ancestor of `x`. -/
theorem treeLca_eq_treeLca_treeParent_of_not_isAncestor (hT : T.IsTree) {o a x : V} (ha : a ≠ o)
    (hnot : ¬hT.IsAncestor o a x) : treeLca hT o x a = treeLca hT o x (hT.treeParent o a) := by
  refine treeLca_eq_of_forall hT fun u ↦ ?_
  rw [isAncestor_treeLca_iff]
  exact ⟨fun ⟨hux, hup⟩ ↦
      ⟨hux, (hT.isAncestor_iff_eq_or_isAncestor_treeParent ha).mpr (Or.inr hup)⟩,
    fun ⟨hux, hua⟩ ↦ ⟨hux, ((hT.isAncestor_iff_eq_or_isAncestor_treeParent ha).mp
      hua).resolve_left fun heq ↦ hnot (heq ▸ hux)⟩⟩

/-- Four-point LCA identity: `treeLca hT o (treeLca hT o x₁ y₁) (treeLca hT o x₂ y₂)` equals one
of `treeLca hT o x₁ y₁`, `treeLca hT o x₂ y₂`, or `treeLca hT o x₁ x₂`. -/
theorem treeLca_treeLca_eq_or_eq_or_eq (hT : T.IsTree) (o x₁ y₁ x₂ y₂ : V) :
    treeLca hT o (treeLca hT o x₁ y₁) (treeLca hT o x₂ y₂) = treeLca hT o x₁ y₁ ∨
      treeLca hT o (treeLca hT o x₁ y₁) (treeLca hT o x₂ y₂) = treeLca hT o x₂ y₂ ∨
      treeLca hT o (treeLca hT o x₁ y₁) (treeLca hT o x₂ y₂) = treeLca hT o x₁ x₂ := by
  let w₁ := treeLca hT o x₁ y₁; let w₂ := treeLca hT o x₂ y₂
  have hwu : hT.IsAncestor o (treeLca hT o w₁ w₂) (treeLca hT o x₁ x₂) :=
    (isAncestor_treeLca_iff hT).mpr
      ⟨hT.isAncestor_trans (isAncestor_treeLca_left hT o w₁ w₂)
        (isAncestor_treeLca_left hT o x₁ y₁),
       hT.isAncestor_trans (isAncestor_treeLca_right hT o w₁ w₂)
        (isAncestor_treeLca_left hT o x₂ y₂)⟩
  rcases isAncestor_linear_of_isAncestor hT
      (isAncestor_treeLca_left hT o x₁ x₂) (isAncestor_treeLca_left hT o x₁ y₁) with huw₁ | hw₁u <;>
    rcases isAncestor_linear_of_isAncestor hT
      (isAncestor_treeLca_right hT o x₁ x₂) (isAncestor_treeLca_left hT o x₂ y₂) with huw₂ | hw₂u
  · exact Or.inr (Or.inr (hT.isAncestor_antisymm
      ((isAncestor_treeLca_iff hT).mpr ⟨huw₁, huw₂⟩) hwu).symm)
  · exact Or.inr (Or.inl ((treeLca_eq_right_iff hT).mpr (hT.isAncestor_trans hw₂u huw₁)))
  · exact Or.inl ((treeLca_eq_left_iff hT).mpr (hT.isAncestor_trans hw₁u huw₂))
  · rcases isAncestor_linear_of_isAncestor hT hw₁u hw₂u with h₁₂ | h₂₁
    · exact Or.inl ((treeLca_eq_left_iff hT).mpr h₁₂)
    · exact Or.inr (Or.inl ((treeLca_eq_right_iff hT).mpr h₂₁))

end LCA

/-! ### LCA-Closed Sets and LCA-Closure -/

section LcaClosure

variable {V : Type*} {T : SimpleGraph V}

/-- A set `S : Set V` is *LCA-closed* in `(T, o)` if it contains `treeLca hT o x y` for all
`x, y ∈ S`. -/
def IsLcaClosed (hT : T.IsTree) (o : V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, treeLca hT o x y ∈ S

/-- Logical characterization of `IsLcaClosed`. -/
theorem isLcaClosed_iff (hT : T.IsTree) {o : V} {S : Set V} :
    IsLcaClosed hT o S ↔ ∀ x ∈ S, ∀ y ∈ S, treeLca hT o x y ∈ S := Iff.rfl

/-- The empty set is LCA-closed. -/
theorem isLcaClosed_empty (hT : T.IsTree) (o : V) : IsLcaClosed hT o ∅ :=
  fun _ hx ↦ absurd hx (Set.notMem_empty _)

/-- The universal set is LCA-closed. -/
theorem isLcaClosed_univ (hT : T.IsTree) (o : V) : IsLcaClosed hT o Set.univ :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two LCA-closed sets is LCA-closed. -/
theorem isLcaClosed_inter (hT : T.IsTree) {o : V} {S U : Set V}
    (hS : IsLcaClosed hT o S) (hU : IsLcaClosed hT o U) : IsLcaClosed hT o (S ∩ U) :=
  fun x hx y hy ↦ ⟨hS x hx.1 y hy.1, hU x hx.2 y hy.2⟩

/-- Any intersection of LCA-closed sets is LCA-closed. -/
theorem isLcaClosed_sInter (hT : T.IsTree) {o : V} {𝒮 : Set (Set V)}
    (h𝒮 : ∀ S ∈ 𝒮, IsLcaClosed hT o S) : IsLcaClosed hT o (⋂₀ 𝒮) :=
  fun x hx y hy S hS ↦ h𝒮 S hS x (hx S hS) y (hy S hS)

/-- Any indexed intersection of LCA-closed sets is LCA-closed. -/
theorem isLcaClosed_iInter (hT : T.IsTree) {o : V} {ι : Type*} {S : ι → Set V}
    (hS : ∀ i, IsLcaClosed hT o (S i)) : IsLcaClosed hT o (⋂ i, S i) :=
  fun x hx y hy ↦ Set.mem_iInter.mpr fun i ↦
    hS i x (Set.mem_iInter.mp hx i) y (Set.mem_iInter.mp hy i)

/-- The *LCA-closure* of `A : Set V` in `(T, o)`: the smallest LCA-closed superset of `A`. -/
def lcaClosure (hT : T.IsTree) (o : V) (A : Set V) : Set V :=
  ⋂₀ {S : Set V | A ⊆ S ∧ IsLcaClosed hT o S}

/-- `A` is contained in its LCA-closure. -/
theorem subset_lcaClosure (hT : T.IsTree) (o : V) (A : Set V) :
    A ⊆ lcaClosure hT o A := fun _ hx _ hS ↦ hS.1 hx

/-- The LCA-closure of any set is LCA-closed. -/
theorem isLcaClosed_lcaClosure (hT : T.IsTree) (o : V) (A : Set V) :
    IsLcaClosed hT o (lcaClosure hT o A) := isLcaClosed_sInter hT fun _ hS ↦ hS.2

/-- Any LCA-closed superset of `A` contains `lcaClosure hT o A`. -/
theorem lcaClosure_minimal (hT : T.IsTree) {o : V} {A S : Set V}
    (hAS : A ⊆ S) (hS : IsLcaClosed hT o S) : lcaClosure hT o A ⊆ S :=
  Set.sInter_subset_of_mem ⟨hAS, hS⟩

/-- Monotonicity of LCA-closure. -/
theorem lcaClosure_mono (hT : T.IsTree) {o : V} {A B : Set V} (hAB : A ⊆ B) :
    lcaClosure hT o A ⊆ lcaClosure hT o B :=
  lcaClosure_minimal hT (hAB.trans (subset_lcaClosure hT o B)) (isLcaClosed_lcaClosure hT o B)

/-- Idempotence of LCA-closure. -/
@[simp] theorem lcaClosure_idempotent (hT : T.IsTree) (o : V) (A : Set V) :
    lcaClosure hT o (lcaClosure hT o A) = lcaClosure hT o A :=
  Set.Subset.antisymm (lcaClosure_minimal hT Set.Subset.rfl (isLcaClosed_lcaClosure hT o A))
    (subset_lcaClosure hT o (lcaClosure hT o A))

/-- An LCA-closed set coincides with its own LCA-closure. -/
theorem IsLcaClosed.lcaClosure_eq {hT : T.IsTree} {o : V} {S : Set V}
    (hS : IsLcaClosed hT o S) : lcaClosure hT o S = S :=
  Set.Subset.antisymm (lcaClosure_minimal hT Set.Subset.rfl hS) (subset_lcaClosure hT o S)

/-- The LCA-closure of `∅` is `∅`. -/
@[simp] theorem lcaClosure_empty (hT : T.IsTree) (o : V) : lcaClosure hT o ∅ = ∅ :=
  (isLcaClosed_empty hT o).lcaClosure_eq

/-- The LCA-closure of a singleton `{x}` is `{x}`. -/
@[simp] theorem lcaClosure_singleton (hT : T.IsTree) (o x : V) :
    lcaClosure hT o {x} = {x} :=
  IsLcaClosed.lcaClosure_eq fun _ hu _ hv ↦ by
    rw [Set.mem_singleton_iff] at hu hv ⊢; simp [hu, hv]

/-- Inserting the root into an LCA-closed set preserves `IsLcaClosed`. -/
theorem IsLcaClosed.insert_root {hT : T.IsTree} {o : V} {S : Set V} (hS : IsLcaClosed hT o S) :
    IsLcaClosed hT o (insert o S) := by
  intro x hx y hy
  rcases Set.mem_insert_iff.mp hx with rfl | hxS
  · simp
  · rcases Set.mem_insert_iff.mp hy with rfl | hyS
    · simp
    · exact Set.mem_insert_of_mem o (hS x hxS y hyS)

/-- Inserting the root commutes with LCA-closure. -/
theorem lcaClosure_insert_root (hT : T.IsTree) (o : V) (A : Set V) :
    lcaClosure hT o (insert o A) = insert o (lcaClosure hT o A) := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset
    (subset_lcaClosure hT o (insert o A) (Set.mem_insert o A))
    (lcaClosure_mono hT (Set.subset_insert o A)))
  exact lcaClosure_minimal hT (Set.insert_subset_insert (subset_lcaClosure hT o A))
    (isLcaClosed_lcaClosure hT o A).insert_root

/-- Pairwise-LCA characterization: `lcaClosure hT o A = {treeLca hT o x y | x ∈ A, y ∈ A}`. -/
theorem lcaClosure_eq_image_treeLca (hT : T.IsTree) (o : V) (A : Set V) :
    lcaClosure hT o A = {w : V | ∃ x ∈ A, ∃ y ∈ A, treeLca hT o x y = w} := by
  have hSclosed : IsLcaClosed hT o {w : V | ∃ x ∈ A, ∃ y ∈ A, treeLca hT o x y = w} := by
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    rcases treeLca_treeLca_eq_or_eq_or_eq hT o x₁ y₁ x₂ y₂ with h | h | h
    · exact ⟨x₁, hx₁, y₁, hy₁, h.symm⟩
    · exact ⟨x₂, hx₂, y₂, hy₂, h.symm⟩
    · exact ⟨x₁, hx₁, x₂, hx₂, h.symm⟩
  refine Set.Subset.antisymm
    (lcaClosure_minimal hT (fun x hx ↦ ⟨x, hx, x, hx, treeLca_self hT o x⟩) hSclosed) ?_
  rintro w ⟨x, hx, y, hy, rfl⟩
  exact isLcaClosed_lcaClosure hT o A x (subset_lcaClosure hT o A hx) y
    (subset_lcaClosure hT o A hy)

/-- The LCA-closure of any finite set is finite (on arbitrary, possibly infinite trees). -/
theorem finite_lcaClosure (hT : T.IsTree) (o : V) {A : Set V} (hA : A.Finite) :
    (lcaClosure hT o A).Finite := by
  rw [lcaClosure_eq_image_treeLca]; simpa [Set.image2] using hA.image2 (treeLca hT o) hA

end LcaClosure

/-! ### Fomin–Lokshtanov–Misra–Saurabh Cardinality Bounds -/

section CardinalityBounds

variable {V : Type*} {T : SimpleGraph V}

private lemma subsingleton_treeLca_sdiff_of_isLcaClosed (hT : T.IsTree) {o x : V}
    {B S : Set V} (hBS : B ⊆ S) (hS : IsLcaClosed hT o S) :
    ({w : V | ∃ b ∈ B, treeLca hT o x b = w} \ S).Subsingleton := by
  have haux : ∀ {b₁ b₂ : V}, b₁ ∈ B → b₂ ∈ B → treeLca hT o x b₁ ∉ S → treeLca hT o x b₂ ∉ S →
      hT.IsAncestor o (treeLca hT o x b₁) (treeLca hT o x b₂) →
      treeLca hT o x b₁ = treeLca hT o x b₂ := by
    intro b₁ b₂ hb₁ hb₂ hw₁S _ hanc
    let w' := treeLca hT o b₁ b₂
    rcases isAncestor_linear_of_isAncestor hT
        (isAncestor_treeLca_right hT o b₁ b₂) (isAncestor_treeLca_right hT o x b₂) with hlin | hlin
    · have hw₁w' := (isAncestor_treeLca_iff hT).mpr ⟨isAncestor_treeLca_right hT o x b₁,
        hT.isAncestor_trans hanc (isAncestor_treeLca_right hT o x b₂)⟩
      have hw'w₁ := (isAncestor_treeLca_iff hT).mpr
        ⟨hT.isAncestor_trans hlin (isAncestor_treeLca_left hT o x b₂),
          isAncestor_treeLca_left hT o b₁ b₂⟩
      exact absurd (hT.isAncestor_antisymm hw₁w' hw'w₁ ▸ hS b₁ (hBS hb₁) b₂ (hBS hb₂)) hw₁S
    · exact hT.isAncestor_antisymm hanc ((isAncestor_treeLca_iff hT).mpr
        ⟨isAncestor_treeLca_left hT o x b₂,
          hT.isAncestor_trans hlin (isAncestor_treeLca_left hT o b₁ b₂)⟩)
  intro w₁ ⟨⟨b₁, hb₁, hw₁⟩, hw₁S⟩ w₂ ⟨⟨b₂, hb₂, hw₂⟩, hw₂S⟩
  subst hw₁ hw₂
  rcases isAncestor_linear_of_isAncestor hT
      (isAncestor_treeLca_left hT o x b₁) (isAncestor_treeLca_left hT o x b₂) with h₁₂ | h₂₁
  · exact haux hb₁ hb₂ hw₁S hw₂S h₁₂
  · exact (haux hb₂ hb₁ hw₂S hw₁S h₂₁).symm

/-- Adding one vertex to a finite set increases the size of its LCA-closure by at most `2`. -/
theorem ncard_lcaClosure_insert_le (hT : T.IsTree) (o x : V) {B : Set V}
    (hB : B.Finite) :
    (lcaClosure hT o (insert x B)).ncard ≤ (lcaClosure hT o B).ncard + 2 := by
  let R := {w : V | ∃ b ∈ B, treeLca hT o x b = w} \ lcaClosure hT o B
  have hSfin : (lcaClosure hT o B).Finite := finite_lcaClosure hT o hB
  have hRsub := subsingleton_treeLca_sdiff_of_isLcaClosed hT (x := x)
    (subset_lcaClosure hT o B) (isLcaClosed_lcaClosure hT o B)
  have hRfin : R.Finite := hRsub.finite
  have hRcard : R.ncard ≤ 1 := (Set.ncard_le_one hRfin).mpr fun _ ha _ hb ↦ hRsub ha hb
  have hsub : lcaClosure hT o (insert x B) ⊆ insert x (lcaClosure hT o B ∪ R) := by
    rw [lcaClosure_eq_image_treeLca]
    rintro w ⟨u, hu, v, hv, rfl⟩
    rcases Set.mem_insert_iff.mp hu with rfl | huB <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvB
    · rw [treeLca_self]; exact Set.mem_insert _ _
    · by_cases hmem : treeLca hT o u v ∈ lcaClosure hT o B
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hmem)
      · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨⟨v, hvB, rfl⟩, hmem⟩)
    · rw [treeLca_comm]
      by_cases hmem : treeLca hT o v u ∈ lcaClosure hT o B
      · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hmem)
      · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨⟨u, huB, rfl⟩, hmem⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_union_left _
        (isLcaClosed_lcaClosure hT o B u (subset_lcaClosure hT o B huB) v
          (subset_lcaClosure hT o B hvB)))
  have hle₁ := Set.ncard_le_ncard hsub ((hSfin.union hRfin).insert x)
  have hle₂ := Set.ncard_insert_le x (lcaClosure hT o B ∪ R)
  have hle₃ := Set.ncard_union_le (lcaClosure hT o B) R
  omega

/-- Fomin–Lokshtanov–Misra–Saurabh LCA-closure cardinality bound (strong form): for any finite
nonempty `A : Set V` (even on an infinite tree), `(lcaClosure hT o A).ncard + 1 ≤ 2 * A.ncard`. -/
theorem ncard_lcaClosure_add_one_le (hT : T.IsTree) (o : V) {A : Set V}
    (hA : A.Finite) (hAne : A.Nonempty) :
    (lcaClosure hT o A).ncard + 1 ≤ 2 * A.ncard := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact absurd hAne Set.not_nonempty_empty
  | @insert x B hxB hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp
    · have hih := ih hBne; have hstep := ncard_lcaClosure_insert_le hT o x hB
      rw [Set.ncard_insert_of_notMem hxB hB]; omega

/-- Unconditional LCA-closure cardinality bound for any finite `A : Set V`. -/
theorem ncard_lcaClosure_le (hT : T.IsTree) (o : V) {A : Set V} (hA : A.Finite) :
    (lcaClosure hT o A).ncard ≤ 2 * A.ncard := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · have h := ncard_lcaClosure_add_one_le hT o hA hAne; omega

/-- Root-augmented LCA-closure cardinality bound: if `A` is finite and nonempty,
`(lcaClosure hT o (insert o A)).ncard ≤ 2 * A.ncard`. -/
theorem ncard_lcaClosure_insert_root_le (hT : T.IsTree) (o : V) {A : Set V}
    (hA : A.Finite) (hAne : A.Nonempty) :
    (lcaClosure hT o (insert o A)).ncard ≤ 2 * A.ncard := by
  rw [lcaClosure_insert_root]
  have h1 := Set.ncard_insert_le o (lcaClosure hT o A)
  have h2 := ncard_lcaClosure_add_one_le hT o hA hAne
  omega

end CardinalityBounds

/-! ### Component Boundary Classification in Trees -/

section ComponentBoundary

variable {V : Type*}

/-- The boundary in `S` of a connected component `D` of `G.induce Sᶜ`: the vertices of `S`
adjacent in `G` to at least one vertex of `D`. -/
def componentBoundary (G : SimpleGraph V) (S : Set V)
    (D : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  {a ∈ S | ∃ d ∈ D.supp, G.Adj a d.1}

/-- Membership characterization for `componentBoundary`. -/
theorem mem_componentBoundary_iff (G : SimpleGraph V) {S : Set V}
    {D : (G.induce Sᶜ).ConnectedComponent} {a : V} :
    a ∈ componentBoundary G S D ↔ a ∈ S ∧ ∃ d ∈ D.supp, G.Adj a d.1 := Iff.rfl

/-- The component boundary is always contained in `S`. -/
theorem componentBoundary_subset (G : SimpleGraph V) (S : Set V)
    (D : (G.induce Sᶜ).ConnectedComponent) : componentBoundary G S D ⊆ S := fun _ ha ↦ ha.1

private lemma walk_mem_supp {W : Type*} {H : SimpleGraph W} {D : H.ConnectedComponent}
    {a b : W} (ha : a ∈ D.supp) (q : H.Walk a b) : ∀ z ∈ q.support, z ∈ D.supp := by
  intro z hz
  induction q with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons x y w hxy q' ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih ((D.mem_supp_congr_adj hxy).mp ha) hz'

private lemma walk_exists_boundary_of_mem {W : Type*} {G : SimpleGraph W} {S : Set W}
    {u v : W} (hu : u ∈ Sᶜ) (p : G.Walk u v) (hv : ∃ w ∈ p.support, w ∈ S) :
    ∃ (d : ↥Sᶜ) (a : W), (G.induce Sᶜ).Reachable ⟨u, hu⟩ d ∧ a ∈ S ∧ G.Adj a d.1 ∧
      a ∈ p.support := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwS⟩ := hv
    rw [Walk.support_nil, List.mem_singleton] at hw; exact absurd (hw ▸ hwS) hu
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact ⟨⟨x, hu⟩, y, Reachable.refl _, hy, hxy.symm, by simp⟩
    · obtain ⟨w, hw, hwS⟩ := hv
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hwq
      · exact absurd hwS hu
      · obtain ⟨d, a, hreach, haS, hadj, haq⟩ := ih hy ⟨w, hwq, hwS⟩
        exact ⟨d, a, Reachable.trans (Adj.reachable (by simpa using hxy)) hreach,
          haS, hadj, Walk.support_subset_support_cons q hxy haq⟩

private lemma walk_exists_componentBoundary {W : Type*} {G : SimpleGraph W} {S : Set W}
    {D : (G.induce Sᶜ).ConnectedComponent} {u : ↥Sᶜ} (hu : u ∈ D.supp) {v : W}
    (hv : v ∉ Subtype.val '' D.supp) (p : G.Walk u.1 v) :
    ∃ a ∈ componentBoundary G S D, a ∈ p.support := by
  have hhit : ∃ w ∈ p.support, w ∈ S := by
    by_contra hno; push Not at hno
    have hv' : v ∈ Sᶜ := hno v p.end_mem_support
    have hvD : (⟨v, hv'⟩ : ↥Sᶜ) ∈ D.supp := by
      rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff D u).mp hu]
      exact (ConnectedComponent.eq.mpr (p.induce Sᶜ fun w hw ↦ hno w hw).reachable).symm
    exact hv ⟨⟨v, hv'⟩, hvD, rfl⟩
  obtain ⟨d, a, hreach, haS, hadj, hap⟩ := walk_exists_boundary_of_mem u.2 p hhit
  have hdD : d ∈ D.supp := by
    rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff D u).mp hu]
    exact (ConnectedComponent.eq.mpr hreach).symm
  exact ⟨a, ⟨haS, d, hdD, hadj⟩, hap⟩

/-- In a connected graph, any component of the complement of a nonempty set `S` has nonempty
boundary in `S`. -/
theorem nonempty_componentBoundary_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {S : Set V} (hS : S.Nonempty) (D : (G.induce Sᶜ).ConnectedComponent) :
    (componentBoundary G S D).Nonempty := by
  obtain ⟨d₀, hd₀⟩ := D.nonempty_supp; obtain ⟨s, hs⟩ := hS
  have hsD : s ∉ Subtype.val '' D.supp := by rintro ⟨d, -, rfl⟩; exact d.2 hs
  obtain ⟨p⟩ := hG d₀.1 s
  exact ⟨_, (walk_exists_componentBoundary hd₀ hsD p).choose_spec.1⟩

variable {T : SimpleGraph V}

/-- Every vertex on the unique `T`-path between two vertices of `D` belongs to `D`. -/
theorem uniquePath_subset_supp_of_mem_supp (hT : T.IsTree) {S : Set V}
    {D : (T.induce Sᶜ).ConnectedComponent} {u v : ↥Sᶜ} (hu : u ∈ D.supp) (hv : v ∈ D.supp) :
    ∀ w ∈ (hT.uniquePath u.1 v.1).support, ∃ z ∈ D.supp, z.1 = w := by
  intro w hw
  obtain ⟨p, hp⟩ := (ConnectedComponent.reachable_of_mem_supp D hu hv).exists_isPath
  have hq : (p.map (SimpleGraph.Embedding.induce (G := T) Sᶜ).toHom).IsPath :=
    hp.map (SimpleGraph.Embedding.induce (G := T) Sᶜ).injective
  have hw' : w ∈ (p.map (SimpleGraph.Embedding.induce (G := T) Sᶜ).toHom).support :=
    (hT.uniquePath_eq_of_isPath hq).symm ▸ hw
  rw [Walk.support_map, List.mem_map] at hw'
  obtain ⟨z, hz, hzw⟩ := hw'; exact ⟨z, walk_mem_supp hu p z hz, hzw⟩

/-- Every connected component `D` of `T.induce Sᶜ` has a unique ancestor-minimum `d_min ∈ D.supp`
that is an ancestor of every vertex in `D`. -/
theorem existsUnique_ancestor_min_supp (hT : T.IsTree) (o : V) {S : Set V}
    (D : (T.induce Sᶜ).ConnectedComponent) :
    ∃! d_min ∈ D.supp, ∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1 := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ d ∈ D.supp, T.vertexLength o d.1 = n
  obtain ⟨d₀, hd₀⟩ := D.nonempty_supp
  obtain ⟨d_min, hd_min, hd_len⟩ := Nat.find_spec (⟨T.vertexLength o d₀.1, d₀, hd₀, rfl⟩ : ∃ n, P n)
  have hanc_of_min : ∀ d' ∈ D.supp,
      (∀ d ∈ D.supp, T.vertexLength o d'.1 ≤ T.vertexLength o d.1) →
        ∀ d ∈ D.supp, hT.IsAncestor o d'.1 d.1 := fun d' hd' hmin' d hd ↦ by
    obtain ⟨z, hz, hzc⟩ := uniquePath_subset_supp_of_mem_supp hT hd' hd (treeLca hT o d'.1 d.1)
      (treeLca_mem_uniquePath_support hT o d'.1 d.1)
    have hceq : treeLca hT o d'.1 d.1 = d'.1 := eq_of_isAncestor_of_vertexLength_eq hT
      (isAncestor_treeLca_left hT o d'.1 d.1) (hT.isAncestor_refl o d'.1)
      (le_antisymm (hT.vertexLength_le_of_isAncestor (isAncestor_treeLca_left hT o d'.1 d.1))
        (hzc ▸ hmin' z hz))
    exact hceq ▸ isAncestor_treeLca_right hT o d'.1 d.1
  have hmin_all : ∀ d ∈ D.supp, T.vertexLength o d_min.1 ≤ T.vertexLength o d.1 :=
    fun d hd ↦ hd_len ▸ Nat.find_min' ⟨T.vertexLength o d₀.1, d₀, hd₀, rfl⟩ ⟨d, hd, rfl⟩
  exact ⟨d_min, ⟨hd_min, hanc_of_min d_min hd_min hmin_all⟩, fun d' ⟨hd', hd'anc⟩ ↦ Subtype.ext
    (hT.isAncestor_antisymm (hd'anc d_min hd_min) (hanc_of_min d_min hd_min hmin_all d' hd'))⟩

private lemma isChild_parent_of_mem_componentBoundary (hT : T.IsTree) {o : V} {S : Set V}
    {D : (T.induce Sᶜ).ConnectedComponent} {d_min : ↥Sᶜ} (hd_min : d_min ∈ D.supp)
    (hmin : ∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1)
    {a : V} (haS : a ∈ S) {d : ↥Sᶜ} (hd : d ∈ D.supp)
    (hchild : hT.IsChild o a d.1) : d = d_min ∧ hT.IsChild o a d_min.1 := by
  by_cases hdd : d = d_min
  · exact ⟨hdd, hdd ▸ hchild⟩
  · exfalso
    have hanc_par : hT.IsAncestor o d_min.1 (hT.treeParent o d.1) :=
      ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root).mp (hmin d hd)).resolve_left
        fun heq ↦ hdd (Subtype.ext heq.symm)
    rw [hT.isAncestor_treeParent_of_isChild hchild] at hanc_par
    obtain ⟨z, -, hza⟩ := uniquePath_subset_supp_of_mem_supp hT hd_min hd a
      (mem_uniquePath_support_of_isAncestor_of_isAncestor hT hanc_par hchild.isAncestor)
    exact z.2 (hza.symm ▸ haS)

private lemma eq_of_mem_componentBoundary_isChild (hT : T.IsTree) {o : V} {S : Set V}
    (hS : IsLcaClosed hT o S) {D : (T.induce Sᶜ).ConnectedComponent} {d_min : ↥Sᶜ}
    (hd_min : d_min ∈ D.supp) (hmin : ∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) {d₁ d₂ : ↥Sᶜ} (hd₁ : d₁ ∈ D.supp)
    (hd₂ : d₂ ∈ D.supp) (hc₁ : hT.IsChild o d₁.1 a₁) (hc₂ : hT.IsChild o d₂.1 a₂) :
    a₁ = a₂ := by
  have hnot_anc : ∀ {a : V} {d d' : ↥Sᶜ}, a ∈ S → d ∈ D.supp → d' ∈ D.supp →
      hT.IsChild o d.1 a → ¬hT.IsAncestor o a d'.1 := fun {a d d'} haS hd hd' hc hanc ↦ by
    obtain ⟨z, -, hza⟩ := uniquePath_subset_supp_of_mem_supp hT hd_min hd' a
      (mem_uniquePath_support_of_isAncestor_of_isAncestor hT
        (hT.isAncestor_trans (hmin d hd) hc.isAncestor) hanc)
    exact z.2 (hza.symm ▸ haS)
  by_contra hne
  have hnot₁₂ : ¬hT.IsAncestor o a₁ a₂ := fun h12 ↦
    ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₂.ne_root).mp h12).elim hne fun hpar ↦
      hnot_anc ha₁ hd₁ hd₂ hc₁ (hT.isAncestor_treeParent_of_isChild hc₂ ▸ hpar)
  have hnot₂₁ : ¬hT.IsAncestor o a₂ a₁ := fun h21 ↦
    ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₁.ne_root).mp h21).elim (Ne.symm hne)
      fun hpar ↦ hnot_anc ha₂ hd₂ hd₁ hc₂ (hT.isAncestor_treeParent_of_isChild hc₁ ▸ hpar)
  let w := treeLca hT o a₁ a₂
  have hwd₁ : hT.IsAncestor o w d₁.1 := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₁.ne_root).mp
        (isAncestor_treeLca_left hT o a₁ a₂) with h | hpar
    · exact absurd h (fun h' ↦ hnot₁₂ (h' ▸ isAncestor_treeLca_right hT o a₁ a₂))
    · rwa [hT.isAncestor_treeParent_of_isChild hc₁] at hpar
  have hwd₂ : hT.IsAncestor o w d₂.1 := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₂.ne_root).mp
        (isAncestor_treeLca_right hT o a₁ a₂) with h | hpar
    · exact absurd h (fun h' ↦ hnot₂₁ (h' ▸ isAncestor_treeLca_left hT o a₁ a₂))
    · rwa [hT.isAncestor_treeParent_of_isChild hc₂] at hpar
  have hweq : w = treeLca hT o d₁.1 d₂.1 := hT.isAncestor_antisymm
    ((isAncestor_treeLca_iff hT).mpr ⟨hwd₁, hwd₂⟩)
    ((isAncestor_treeLca_iff hT).mpr
      ⟨hT.isAncestor_trans (isAncestor_treeLca_left hT o d₁.1 d₂.1) hc₁.isAncestor,
        hT.isAncestor_trans (isAncestor_treeLca_right hT o d₁.1 d₂.1) hc₂.isAncestor⟩)
  obtain ⟨z, -, hzw⟩ := uniquePath_subset_supp_of_mem_supp hT hd₁ hd₂ w
    (hweq ▸ treeLca_mem_uniquePath_support hT o d₁.1 d₂.1)
  exact z.2 (hzw.symm ▸ hS a₁ ha₁ a₂ ha₂)

private theorem IsLcaClosed.componentBoundary_structure (hT : T.IsTree) {o : V} {S : Set V}
    (hS : IsLcaClosed hT o S) {D : (T.induce Sᶜ).ConnectedComponent} {d_min : ↥Sᶜ}
    (hd_min : d_min ∈ D.supp) (hmin : ∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1) :
    (∀ a ∈ componentBoundary T S D, a = hT.treeParent o d_min.1 ∧ d_min.1 ≠ o) ∨
      ∃ a₂ ∈ componentBoundary T S D, (∃ d₂ ∈ D.supp, hT.IsChild o d₂.1 a₂) ∧
        (∀ a ∈ componentBoundary T S D,
          (a = hT.treeParent o d_min.1 ∧ d_min.1 ≠ o) ∨ a = a₂) := by
  by_cases hdown : ∃ a₂ ∈ componentBoundary T S D, ∃ d₂ ∈ D.supp, hT.IsChild o d₂.1 a₂
  · obtain ⟨a₂, ha₂, d₂, hd₂, hc₂⟩ := hdown
    refine Or.inr ⟨a₂, ha₂, ⟨d₂, hd₂, hc₂⟩, fun a ⟨haS, d, hd, hadj⟩ ↦ ?_⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
    · obtain ⟨rfl, hcm⟩ := isChild_parent_of_mem_componentBoundary hT hd_min hmin haS hd hc
      exact Or.inl ⟨(hT.isAncestor_treeParent_of_isChild hcm).symm, hcm.ne_root⟩
    · exact Or.inr (eq_of_mem_componentBoundary_isChild hT hS hd_min hmin haS ha₂.1 hd hd₂ hc hc₂)
  · refine Or.inl fun a ha ↦ ?_
    have ⟨haS, d, hd, hadj⟩ := ha
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
    · obtain ⟨rfl, hcm⟩ := isChild_parent_of_mem_componentBoundary hT hd_min hmin haS hd hc
      exact ⟨(hT.isAncestor_treeParent_of_isChild hcm).symm, hcm.ne_root⟩
    · exact absurd ⟨a, ha, d, hd, hc⟩ hdown

/-- The boundary in an LCA-closed set `S` of any complement connected component is finite. -/
theorem IsLcaClosed.finite_componentBoundary {hT : T.IsTree} {o : V} {S : Set V}
    (hS : IsLcaClosed hT o S) (D : (T.induce Sᶜ).ConnectedComponent) :
    (componentBoundary T S D).Finite := by
  obtain ⟨d_min, ⟨hd_min, hmin⟩, -⟩ := existsUnique_ancestor_min_supp hT o D
  rcases hS.componentBoundary_structure hT hd_min hmin with honly | ⟨a₂, -, -, hboth⟩
  · exact (Set.finite_singleton (hT.treeParent o d_min.1)).subset fun a ha ↦ (honly a ha).1
  · exact ((Set.finite_singleton a₂).insert (hT.treeParent o d_min.1)).subset fun a ha ↦ by
      rcases hboth a ha with ⟨rfl, _⟩ | rfl <;> simp

/-- Fomin–Lokshtanov–Misra–Saurabh component boundary bound: every connected component `D` of
`T.induce Sᶜ` for an LCA-closed set `S` has at most `2` neighbors in `S`. -/
theorem IsLcaClosed.ncard_componentBoundary_le_two {hT : T.IsTree} {o : V} {S : Set V}
    (hS : IsLcaClosed hT o S) (D : (T.induce Sᶜ).ConnectedComponent) :
    (componentBoundary T S D).ncard ≤ 2 := by
  obtain ⟨d_min, ⟨hd_min, hmin⟩, -⟩ := existsUnique_ancestor_min_supp hT o D
  rcases hS.componentBoundary_structure hT hd_min hmin with honly | ⟨a₂, -, -, hboth⟩
  · exact (Set.ncard_le_ncard (fun a ha ↦ (honly a ha).1) (Set.finite_singleton _)).trans (by simp)
  · have hsub : componentBoundary T S D ⊆ {hT.treeParent o d_min.1, a₂} := fun a ha ↦ by
      rcases hboth a ha with ⟨rfl, _⟩ | rfl <;> simp
    exact (Set.ncard_le_ncard hsub ((Set.finite_singleton a₂).insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))

/-- Every connected component of `T.induce (lcaClosure hT o A)ᶜ` has boundary size at most `2`. -/
theorem ncard_componentBoundary_lcaClosure_le_two (hT : T.IsTree) (o : V) (A : Set V)
    (D : (T.induce (lcaClosure hT o A)ᶜ).ConnectedComponent) :
    (componentBoundary T (lcaClosure hT o A) D).ncard ≤ 2 :=
  (isLcaClosed_lcaClosure hT o A).ncard_componentBoundary_le_two D

private lemma treeParent_mem_componentBoundary_of_mem (hT : T.IsTree) {o : V} {S : Set V}
    (ho : o ∈ S) {D : (T.induce Sᶜ).ConnectedComponent} {d_min : ↥Sᶜ}
    (hd_min : d_min ∈ D.supp) (hmin : ∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1) :
    hT.treeParent o d_min.1 ∈ componentBoundary T S D ∧ d_min.1 ≠ o := by
  have hne : d_min.1 ≠ o := fun h ↦ d_min.2 (h ▸ ho)
  have hadj : T.Adj (hT.treeParent o d_min.1) d_min.1 := hT.adj_treeParent hne
  have hparS : hT.treeParent o d_min.1 ∈ S := by
    by_contra hparC
    have hadj_ind : (T.induce Sᶜ).Adj d_min ⟨hT.treeParent o d_min.1, hparC⟩ := hadj.symm
    have hmem := (D.mem_supp_congr_adj hadj_ind).mp hd_min
    have hle := hT.vertexLength_le_of_isAncestor (hmin _ hmem); dsimp only at hle
    have hstep := hT.vertexLength_treeParent_add_one hne; omega
  exact ⟨⟨hparS, d_min, hd_min, hadj⟩, hne⟩

private lemma supp_eq_of_componentBoundary_pair_aux (hT : T.IsTree) {o : V} {S : Set V}
    {D : (T.induce Sᶜ).ConnectedComponent} {d_min d₂ : ↥Sᶜ} (hd_min : d_min ∈ D.supp)
    (hd₂ : d₂ ∈ D.supp) (hmin : ∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha₁_child : hT.IsChild o a₁ d_min.1)
    (hc₂ : hT.IsChild o d₂.1 a₂) (hanc : hT.IsAncestor o a₁ a₂)
    (hbound : componentBoundary T S D = {a₁, a₂}) :
    (∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1 ∧ a₁ ≠ d.1 ∧ ¬hT.IsAncestor o a₂ d.1) ∧
      (∃ hpar : hT.treeParent o a₂ ∈ Sᶜ, (⟨hT.treeParent o a₂, hpar⟩ : ↥Sᶜ) ∈ D.supp) ∧
      Subtype.val '' D.supp =
        {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂} ∪
          ⋃ t ∈ {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂},
            ⋃ c ∈ {c : V | hT.IsChild o t c ∧ ¬hT.IsAncestor o c a₂}, hT.sector o c := by
  have hpar_a₂ : hT.treeParent o a₂ = d₂.1 := hT.isAncestor_treeParent_of_isChild hc₂
  have hforall : ∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1 ∧ a₁ ≠ d.1 ∧ ¬hT.IsAncestor o a₂ d.1 :=
    fun d hd ↦ ⟨hT.isAncestor_trans ha₁_child.isAncestor (hmin d hd), fun h ↦ d.2 (h ▸ ha₁),
      fun hanc_a₂ ↦ by
        obtain ⟨z, -, hza₂⟩ := uniquePath_subset_supp_of_mem_supp hT hd₂ hd a₂
          (mem_uniquePath_support_of_isAncestor_of_isAncestor hT hc₂.isAncestor hanc_a₂)
        exact z.2 (hza₂.symm ▸ ha₂)⟩
  have hpar_mem_C : hT.treeParent o a₂ ∈ Sᶜ := hpar_a₂.symm ▸ d₂.2
  refine ⟨hforall, ⟨hpar_mem_C,
    (Subtype.ext hpar_a₂ : (⟨hT.treeParent o a₂, hpar_mem_C⟩ : ↥Sᶜ) = d₂) ▸ hd₂⟩, ?_⟩
  let I : Set V := {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂}
  have hI_sub : I ⊆ Subtype.val '' D.supp := by
    intro t ⟨ht_supp, ht₁, ht₂⟩
    have hp1 := hT.uniquePath_append_of_mem_support
      (mem_uniquePath_support_of_isAncestor_of_isAncestor hT (hmin d₂ hd₂) hc₂.isAncestor)
    have hp2 := hT.uniquePath_append_of_mem_support
      (mem_uniquePath_support_of_isAncestor_of_isAncestor hT ha₁_child.isAncestor
        (hT.isAncestor_trans (hmin d₂ hd₂) hc₂.isAncestor))
    rw [← hp2, ← hp1, Walk.mem_support_append_iff, Walk.mem_support_append_iff] at ht_supp
    rcases ht_supp with ht_left | ht_mid | ht_end
    · rw [(hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj ha₁_child.adj)).symm] at ht_left
      rcases (by simpa using ht_left : t = a₁ ∨ t = d_min.1) with rfl | rfl
      exacts [absurd rfl ht₁, ⟨d_min, hd_min, rfl⟩]
    · exact uniquePath_subset_supp_of_mem_supp hT hd_min hd₂ t ht_mid
    · rw [(hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hc₂.adj)).symm] at ht_end
      rcases (by simpa using ht_end : t = d₂.1 ∨ t = a₂) with rfl | rfl
      exacts [⟨d₂, hd₂, rfl⟩, absurd rfl ht₂]
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    let t := treeLca hT o d.1 a₂
    have htd₂ : t = treeLca hT o d.1 d₂.1 := by
      dsimp only [t]
      rw [treeLca_eq_treeLca_treeParent_of_not_isAncestor hT hc₂.ne_root (hforall d hd).2.2,
        hpar_a₂]
    obtain ⟨zt, -, hzt_eq⟩ := htd₂ ▸ uniquePath_subset_supp_of_mem_supp hT hd hd₂
      (treeLca hT o d.1 d₂.1) (treeLca_mem_uniquePath_support hT o d.1 d₂.1)
    have htI : t ∈ I := ⟨mem_uniquePath_support_of_isAncestor_of_isAncestor hT
        ((isAncestor_treeLca_iff hT).mpr ⟨(hforall d hd).1, hanc⟩)
        (isAncestor_treeLca_right hT o d.1 a₂),
      fun heq ↦ zt.2 (hzt_eq.symm ▸ heq ▸ ha₁), fun heq ↦ zt.2 (hzt_eq.symm ▸ heq ▸ ha₂)⟩
    by_cases hxt : d.1 = t
    · exact Set.mem_union_left _ (hxt ▸ htI)
    · obtain ⟨c, ⟨hct, hxc⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨isAncestor_treeLca_left hT o d.1 a₂, hxt⟩
      have hnot_ca₂ : ¬hT.IsAncestor o c a₂ := fun hca₂ ↦ hT.notMem_sector_of_isChild hct
        ((isAncestor_treeLca_iff hT).mpr ⟨hT.mem_sector_iff.mp hxc, hca₂⟩)
      exact Set.mem_union_right _ (Set.mem_biUnion htI (Set.mem_biUnion ⟨hct, hnot_ca₂⟩ hxc))
  · intro hx
    have htx : ∃ t ∈ I, treeLca hT o x a₂ = t := by
      rcases hx with hxI | hxU
      · exact ⟨x, hxI, (treeLca_eq_left_iff hT).mpr
          (isAncestor_of_mem_uniquePath_support_of_isAncestor hT hanc hxI.1).2⟩
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hT.mem_sector_iff] at hxU
        obtain ⟨t, htI, c, ⟨hct, hnot_ca₂⟩, hcx⟩ := hxU
        have hta₂ := (isAncestor_of_mem_uniquePath_support_of_isAncestor hT hanc htI.1).2
        refine ⟨t, htI, hT.isAncestor_antisymm ?_
          ((isAncestor_treeLca_iff hT).mpr ⟨hT.isAncestor_trans hct.isAncestor hcx, hta₂⟩)⟩
        by_contra hwne
        obtain ⟨c', ⟨hc't, hwc'⟩, -⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨(isAncestor_treeLca_iff hT).mpr ⟨hT.isAncestor_trans hct.isAncestor hcx, hta₂⟩,
            fun h ↦ hwne (h ▸ hT.isAncestor_refl o t)⟩
        obtain ⟨_, -, huniq⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hT.isAncestor_trans hct.isAncestor hcx,
            fun h ↦ hT.notMem_sector_of_isChild hct (h ▸ hcx)⟩
        have hc_eq : c' = c := (huniq c' ⟨hc't, hT.isAncestor_trans hwc'
          (isAncestor_treeLca_left hT o x a₂)⟩).trans (huniq c ⟨hct, hcx⟩).symm
        exact hnot_ca₂ (hT.isAncestor_trans (hc_eq ▸ hwc') (isAncestor_treeLca_right hT o x a₂))
    obtain ⟨t, htI, hlca_t⟩ := htx; obtain ⟨dt, hdt, hdt_eq⟩ := hI_sub htI
    by_contra hxD
    obtain ⟨a, ha_bound, ha_supp⟩ := walk_exists_componentBoundary hdt hxD (hT.uniquePath dt.1 x)
    rw [hdt_eq] at ha_supp
    have hta := isAncestor_of_mem_uniquePath_support_of_isAncestor hT
      (hlca_t ▸ isAncestor_treeLca_left hT o x a₂) ha_supp
    rw [hbound] at ha_bound
    rcases ha_bound with rfl | rfl
    · exact htI.2.1 (hT.isAncestor_antisymm hta.1
        (isAncestor_of_mem_uniquePath_support_of_isAncestor hT hanc htI.1).1)
    · exact htI.2.2 (hT.isAncestor_antisymm
        (isAncestor_of_mem_uniquePath_support_of_isAncestor hT hanc htI.1).2
        (by rw [← hlca_t, isAncestor_treeLca_iff]; exact ⟨hta.2, hT.isAncestor_refl o a⟩))

/-- Complete Type 2 comb-splitting characterization: if `a₁, a₂ ∈ S` (`a₁ ≠ a₂`) form the boundary
of `D` with `hT.IsAncestor o a₁ a₂`, then every vertex of `D` strictly descends from `a₁`, avoids
descending from `a₂`, and `D` decomposes into the internal path `a₁ ↝ a₂` and off-path child
sectors. -/
theorem IsLcaClosed.supp_eq_of_componentBoundary_eq_pair {hT : T.IsTree} {o : V} {S : Set V}
    (hS : IsLcaClosed hT o S) {D : (T.induce Sᶜ).ConnectedComponent} {a₁ a₂ : V}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hanc : hT.IsAncestor o a₁ a₂) (hne : a₁ ≠ a₂)
    (hbound : componentBoundary T S D = {a₁, a₂}) :
    (∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1 ∧ a₁ ≠ d.1 ∧ ¬hT.IsAncestor o a₂ d.1) ∧
      (∃ hpar : hT.treeParent o a₂ ∈ Sᶜ, (⟨hT.treeParent o a₂, hpar⟩ : ↥Sᶜ) ∈ D.supp) ∧
      Subtype.val '' D.supp =
        {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂} ∪
          ⋃ t ∈ {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂},
            ⋃ c ∈ {c : V | hT.IsChild o t c ∧ ¬hT.IsAncestor o c a₂}, hT.sector o c := by
  obtain ⟨d_min, ⟨hd_min, hmin⟩, -⟩ := existsUnique_ancestor_min_supp hT o D
  rcases hS.componentBoundary_structure hT hd_min hmin with honly | ⟨b₂, hb₂, ⟨d₂, hd₂, hc₂⟩, hboth⟩
  · exact absurd ((honly a₁ (hbound.symm ▸ Set.mem_insert _ _)).1.trans
      (honly a₂ (hbound.symm ▸ Set.mem_insert_of_mem _ rfl)).1.symm) hne
  · have hpar_len : T.vertexLength o (hT.treeParent o d_min.1) ≤ T.vertexLength o d_min.1 := by
      by_cases ho : d_min.1 = o
      · simp [ho]
      · have := hT.vertexLength_treeParent_add_one ho; omega
    have hb₂_len : T.vertexLength o d_min.1 < T.vertexLength o b₂ := by
      have h1 := hT.vertexLength_le_of_isAncestor (hmin d₂ hd₂)
      have h2 := hc₂.vertexLength_eq; omega
    have hpar_ne_b₂ : hT.treeParent o d_min.1 ≠ b₂ := fun h ↦ by rw [h] at hpar_len; omega
    have hm₁ : a₁ ∈ componentBoundary T S D := hbound.symm ▸ Set.mem_insert _ _
    have hm₂ : a₂ ∈ componentBoundary T S D := hbound.symm ▸ Set.mem_insert_of_mem _ rfl
    have hpar_mem : hT.treeParent o d_min.1 ∈ componentBoundary T S D := by
      rcases hboth a₁ hm₁ with ⟨h1, _⟩ | rfl
      · exact h1 ▸ hm₁
      · rcases hboth a₂ hm₂ with ⟨h2, _⟩ | rfl
        exacts [h2 ▸ hm₂, absurd rfl hne]
    have hanc_len := hT.vertexLength_lt_of_isAncestor_ne hanc hne
    have hpar_eq : hT.treeParent o d_min.1 = a₁ ∧ b₂ = a₂ := by
      rcases (by simpa [hbound] using hpar_mem :
          hT.treeParent o d_min.1 = a₁ ∨ hT.treeParent o d_min.1 = a₂) with hp1 | hp2 <;>
        rcases (by simpa [hbound] using hb₂ : b₂ = a₁ ∨ b₂ = a₂) with hq1 | hq2
      · exact absurd (hp1.trans hq1.symm) hpar_ne_b₂
      · exact ⟨hp1, hq2⟩
      · rw [hp2] at hpar_len; rw [hq1] at hb₂_len; omega
      · exact absurd (hp2.trans hq2.symm) hpar_ne_b₂
    obtain ⟨hpar_a₁, rfl⟩ := hpar_eq
    have hd_min_ne_o : d_min.1 ≠ o := by
      rcases hboth a₁ hm₁ with ⟨_, hneo⟩ | heq
      exacts [hneo, absurd (hpar_a₁.trans heq) hpar_ne_b₂]
    exact supp_eq_of_componentBoundary_pair_aux hT hd_min hd₂ hmin ha₁ ha₂
      (hpar_a₁ ▸ hT.isChild_treeParent hd_min_ne_o) hc₂ hanc hbound

/-- When `o ∈ S`, every connected component `D` of `T.induce Sᶜ` has boundary size `1` or `2`. -/
theorem IsLcaClosed.ncard_componentBoundary_eq_one_or_two_of_mem {hT : T.IsTree} {o : V}
    {S : Set V} (hS : IsLcaClosed hT o S) (ho : o ∈ S)
    (D : (T.induce Sᶜ).ConnectedComponent) :
    (componentBoundary T S D).ncard = 1 ∨ (componentBoundary T S D).ncard = 2 := by
  have hpos : 0 < (componentBoundary T S D).ncard := (Set.ncard_pos
    (hS.finite_componentBoundary D)).mpr
      (nonempty_componentBoundary_of_connected hT.connected ⟨o, ho⟩ D)
  have hle : (componentBoundary T S D).ncard ≤ 2 := hS.ncard_componentBoundary_le_two D
  omega

/-- Full Type 1 / Type 2 component-boundary classification for an LCA-closed set containing `o`. -/
theorem IsLcaClosed.componentBoundary_classification_of_mem {hT : T.IsTree} {o : V}
    {S : Set V} (hS : IsLcaClosed hT o S) (ho : o ∈ S)
    (D : (T.induce Sᶜ).ConnectedComponent) :
    (∃ a₁ ∈ S, componentBoundary T S D = {a₁} ∧ (∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1) ∧
      ∃ d_min ∈ D.supp, (∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1) ∧
        hT.treeParent o d_min.1 = a₁ ∧ Subtype.val '' D.supp = hT.sector o d_min.1) ∨
    (∃ a₁ a₂ : V, a₁ ∈ S ∧ a₂ ∈ S ∧ hT.IsAncestor o a₁ a₂ ∧ a₁ ≠ a₂ ∧
      componentBoundary T S D = {a₁, a₂} ∧
      (∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1 ∧ a₁ ≠ d.1 ∧ ¬hT.IsAncestor o a₂ d.1) ∧
      (∃ hpar : hT.treeParent o a₂ ∈ Sᶜ, (⟨hT.treeParent o a₂, hpar⟩ : ↥Sᶜ) ∈ D.supp) ∧
      Subtype.val '' D.supp =
        {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂} ∪
          ⋃ t ∈ {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂},
            ⋃ c ∈ {c : V | hT.IsChild o t c ∧ ¬hT.IsAncestor o c a₂}, hT.sector o c) := by
  obtain ⟨d_min, ⟨hd_min, hmin⟩, -⟩ := existsUnique_ancestor_min_supp hT o D
  obtain ⟨hpar_mem, hd_min_ne_o⟩ := treeParent_mem_componentBoundary_of_mem hT ho hd_min hmin
  let a₁ := hT.treeParent o d_min.1
  have ha₁_child : hT.IsChild o a₁ d_min.1 := hT.isChild_treeParent hd_min_ne_o
  rcases hS.componentBoundary_structure hT hd_min hmin with
    honly | ⟨a₂, ha₂_mem, ⟨d₂, hd₂, hc₂⟩, hboth⟩
  · have hbound : componentBoundary T S D = {a₁} := by
      ext a; exact ⟨fun ha ↦ (honly a ha).1, fun ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hpar_mem⟩
    refine Or.inl ⟨a₁, hpar_mem.1, hbound, fun d hd ↦
      hT.isAncestor_trans ha₁_child.isAncestor (hmin d hd), d_min, hd_min, hmin, rfl, ?_⟩
    ext x
    refine ⟨fun ⟨d, hd, hdx⟩ ↦ hdx ▸ hmin d hd, fun hx ↦ ?_⟩
    by_contra hxD
    obtain ⟨a, ha_bound, ha_supp⟩ :=
      walk_exists_componentBoundary hd_min hxD (hT.uniquePath d_min.1 x)
    rw [hbound, Set.mem_singleton_iff] at ha_bound
    subst ha_bound
    exact ha₁_child.ne (hT.isAncestor_antisymm ha₁_child.isAncestor
      (isAncestor_of_mem_uniquePath_support_of_isAncestor hT hx ha_supp).1)
  · have hanc₁₂ : hT.IsAncestor o a₁ a₂ := hT.isAncestor_trans ha₁_child.isAncestor
      (hT.isAncestor_trans (hmin d₂ hd₂) hc₂.isAncestor)
    have hne₁₂ : a₁ ≠ a₂ := fun h ↦ by
      have h1 := ha₁_child.vertexLength_eq
      have h2 := hT.vertexLength_le_of_isAncestor (hmin d₂ hd₂)
      have h3 := hc₂.vertexLength_eq
      rw [h] at h1; omega
    have hbound : componentBoundary T S D = {a₁, a₂} := by
      ext a
      exact ⟨fun ha ↦ (hboth a ha).elim (fun h ↦ Or.inl h.1) Or.inr,
        fun h ↦ h.elim (fun h' ↦ h' ▸ hpar_mem) (fun h' ↦ h' ▸ ha₂_mem)⟩
    obtain ⟨hforall, hpar2, hdecomp⟩ := supp_eq_of_componentBoundary_pair_aux hT hd_min hd₂ hmin
      hpar_mem.1 ha₂_mem.1 ha₁_child hc₂ hanc₁₂ hbound
    exact Or.inr ⟨a₁, a₂, hpar_mem.1, ha₂_mem.1, hanc₁₂, hne₁₂, hbound, hforall, hpar2, hdecomp⟩

/-- If `o ∈ lcaClosure hT o A`, every component of `T.induce (lcaClosure hT o A)ᶜ` has
boundary size `1` or `2`. -/
theorem ncard_componentBoundary_lcaClosure_eq_one_or_two_of_mem (hT : T.IsTree) (o : V)
    (A : Set V) (ho : o ∈ lcaClosure hT o A)
    (D : (T.induce (lcaClosure hT o A)ᶜ).ConnectedComponent) :
    (componentBoundary T (lcaClosure hT o A) D).ncard = 1 ∨
      (componentBoundary T (lcaClosure hT o A) D).ncard = 2 :=
  (isLcaClosed_lcaClosure hT o A).ncard_componentBoundary_eq_one_or_two_of_mem ho D

/-- Type 1 / Type 2 component-boundary classification for `A' := lcaClosure hT o A` when
`o ∈ A'`. -/
theorem componentBoundary_lcaClosure_classification_of_mem (hT : T.IsTree) (o : V)
    (A : Set V) (ho : o ∈ lcaClosure hT o A)
    (D : (T.induce (lcaClosure hT o A)ᶜ).ConnectedComponent) :
    (∃ a₁ ∈ lcaClosure hT o A, componentBoundary T (lcaClosure hT o A) D = {a₁} ∧
      (∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1) ∧
      ∃ d_min ∈ D.supp, (∀ d ∈ D.supp, hT.IsAncestor o d_min.1 d.1) ∧
        hT.treeParent o d_min.1 = a₁ ∧ Subtype.val '' D.supp = hT.sector o d_min.1) ∨
    (∃ a₁ a₂ : V, a₁ ∈ lcaClosure hT o A ∧ a₂ ∈ lcaClosure hT o A ∧
      hT.IsAncestor o a₁ a₂ ∧ a₁ ≠ a₂ ∧
      componentBoundary T (lcaClosure hT o A) D = {a₁, a₂} ∧
      (∀ d ∈ D.supp, hT.IsAncestor o a₁ d.1 ∧ a₁ ≠ d.1 ∧ ¬hT.IsAncestor o a₂ d.1) ∧
      (∃ hpar : hT.treeParent o a₂ ∈ (lcaClosure hT o A)ᶜ,
        (⟨hT.treeParent o a₂, hpar⟩ : ↥(lcaClosure hT o A)ᶜ) ∈ D.supp) ∧
      Subtype.val '' D.supp =
        {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂} ∪
          ⋃ t ∈ {t : V | t ∈ (hT.uniquePath a₁ a₂).support ∧ t ≠ a₁ ∧ t ≠ a₂},
            ⋃ c ∈ {c : V | hT.IsChild o t c ∧ ¬hT.IsAncestor o c a₂}, hT.sector o c) :=
  (isLcaClosed_lcaClosure hT o A).componentBoundary_classification_of_mem ho D

end ComponentBoundary

/-! ### Forest Extension -/

section ForestExtension

variable {V : Type*} {T : SimpleGraph V}

/-- Componentwise LCA-closure on an acyclic graph (forest) `T` with chosen component roots. -/
def forestLcaClosure (hT : T.IsAcyclic) (roots : T.ConnectedComponent → V)
    (hroots : ∀ c, roots c ∈ c.supp) (A : Set V) : Set V :=
  ⋃ c : T.ConnectedComponent,
    Subtype.val '' (lcaClosure (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩
      (Subtype.val ⁻¹' A))

/-- Componentwise membership characterization of `forestLcaClosure`. -/
theorem mem_forestLcaClosure_iff (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp) {A : Set V} {v : V} :
    v ∈ forestLcaClosure hT roots hroots A ↔
      ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ ∈
        lcaClosure (hT.isTree_connectedComponent (T.connectedComponentMk v))
          ⟨roots (T.connectedComponentMk v), hroots _⟩ (Subtype.val ⁻¹' A) := by
  constructor
  · intro hv
    simp only [forestLcaClosure, Set.mem_iUnion, Set.mem_image, Subtype.exists] at hv
    obtain ⟨c, w, hw_supp, hw_mem, rfl⟩ := hv
    have hc : T.connectedComponentMk w = c := (ConnectedComponent.mem_supp_iff c w).mp hw_supp
    subst hc; exact hw_mem
  · intro hv
    simp only [forestLcaClosure, Set.mem_iUnion, Set.mem_image, Subtype.exists]
    exact ⟨T.connectedComponentMk v, v, ConnectedComponent.connectedComponentMk_mem, hv, rfl⟩

/-- `A` is contained in its forest LCA-closure. -/
theorem subset_forestLcaClosure (hT : T.IsAcyclic) (roots : T.ConnectedComponent → V)
    (hroots : ∀ c, roots c ∈ c.supp) (A : Set V) :
    A ⊆ forestLcaClosure hT roots hroots A := fun _ hv ↦
  (mem_forestLcaClosure_iff hT roots hroots).mpr (subset_lcaClosure _ _ _ hv)

/-- The forest LCA-closure of `∅` is `∅`. -/
@[simp]
theorem forestLcaClosure_empty (hT : T.IsAcyclic) (roots : T.ConnectedComponent → V)
    (hroots : ∀ c, roots c ∈ c.supp) :
    forestLcaClosure hT roots hroots ∅ = ∅ := by ext v; simp [mem_forestLcaClosure_iff]

private lemma forestLcaClosure_eq_biUnion (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp) (A : Set V) :
    forestLcaClosure hT roots hroots A =
      ⋃ c ∈ (T.connectedComponentMk '' A),
        Subtype.val '' (lcaClosure (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩
          (Subtype.val ⁻¹' A)) := by
  ext v
  simp only [forestLcaClosure, Set.mem_iUnion, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨c, w, hw, hw_mem, rfl⟩
    have hpre : (Subtype.val ⁻¹' A : Set c).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, lcaClosure_empty] at hw_mem
      exact hw_mem
    obtain ⟨⟨a, ha_supp⟩, haA⟩ := hpre
    exact ⟨c, ⟨a, haA, (ConnectedComponent.mem_supp_iff c a).mp ha_supp⟩, w, hw, hw_mem, rfl⟩
  · rintro ⟨c, -, w, hw, hw_mem, rfl⟩
    exact ⟨c, w, hw, hw_mem, rfl⟩

/-- The forest LCA-closure of any finite set is finite. -/
theorem finite_forestLcaClosure (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp)
    {A : Set V} (hA : A.Finite) :
    (forestLcaClosure hT roots hroots A).Finite := by
  rw [forestLcaClosure_eq_biUnion]
  exact (hA.image T.connectedComponentMk).biUnion fun c _ ↦
    (finite_lcaClosure (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩
      (hA.preimage Subtype.coe_injective.injOn)).image _

/-- Strong forest LCA-closure cardinality bound:
`(forestLcaClosure hT roots hroots A).ncard + (T.connectedComponentMk '' A).ncard ≤ 2 * A.ncard`. -/
theorem ncard_forestLcaClosure_add_ncard_image_le (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp) {A : Set V}
    (hA : A.Finite) :
    (forestLcaClosure hT roots hroots A).ncard + (T.connectedComponentMk '' A).ncard ≤
      2 * A.ncard := by
  classical
  let C : Set T.ConnectedComponent := T.connectedComponentMk '' A
  have hC : C.Finite := hA.image T.connectedComponentMk
  let FC := hC.toFinset
  let piece : T.ConnectedComponent → Set V := fun c ↦ Subtype.val ''
    (lcaClosure (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩ (Subtype.val ⁻¹' A))
  have hpiece_fin : ∀ c : T.ConnectedComponent, (piece c).Finite := fun c ↦
    (finite_lcaClosure (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩
      (hA.preimage Subtype.coe_injective.injOn)).image _
  have hApiece_fin : ∀ c : T.ConnectedComponent, (A ∩ c.supp).Finite := fun c ↦ hA.inter_of_left _
  have hdisj : ∀ f : T.ConnectedComponent → Finset V, (∀ c, (f c : Set V) ⊆ c.supp) →
      (FC : Set T.ConnectedComponent).PairwiseDisjoint f := fun f hf c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp
      (T.pairwise_disjoint_supp_connectedComponent hne) (hf c₁ hv₁) (hf c₂ hv₂)
  have hcard_cl : (forestLcaClosure hT roots hroots A).ncard = ∑ c ∈ FC, (piece c).ncard := by
    have hcl : forestLcaClosure hT roots hroots A =
        ↑(FC.biUnion fun c ↦ (hpiece_fin c).toFinset) := by
      rw [forestLcaClosure_eq_biUnion]; ext v
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset, FC, C]
      rfl
    rw [hcl, Set.ncard_coe_finset, Finset.card_biUnion (hdisj _ fun c v hv ↦ by
      obtain ⟨w, -, rfl⟩ := (Set.Finite.mem_toFinset (hpiece_fin c)).mp hv; exact w.2)]
    exact Finset.sum_congr rfl fun c _ ↦ (Set.ncard_eq_toFinset_card _ (hpiece_fin c)).symm
  have hcard_A : A.ncard = ∑ c ∈ FC, (A ∩ c.supp).ncard := by
    have hAe : A = ↑(FC.biUnion fun c ↦ (hApiece_fin c).toFinset) := by
      ext v; simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
        Set.Finite.mem_toFinset, Set.mem_inter_iff, ConnectedComponent.mem_supp_iff, FC, C,
        Set.mem_image]
      exact ⟨fun hv ↦ ⟨T.connectedComponentMk v, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
    conv_lhs => rw [hAe]
    rw [Set.ncard_coe_finset, Finset.card_biUnion (hdisj _ fun c v hv ↦
      ((Set.Finite.mem_toFinset (hApiece_fin c)).mp hv).2)]
    exact Finset.sum_congr rfl fun c _ ↦ (Set.ncard_eq_toFinset_card _ (hApiece_fin c)).symm
  rw [hcard_cl, hcard_A, Set.ncard_eq_toFinset_card _ hC, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  obtain ⟨a, haA, rfl⟩ := (Set.Finite.mem_toFinset hC).mp hc
  let c₀ := T.connectedComponentMk a
  have hbound := ncard_lcaClosure_add_one_le (hT.isTree_connectedComponent c₀)
    ⟨roots c₀, hroots c₀⟩ (hA.preimage Subtype.coe_injective.injOn)
    ⟨⟨a, ConnectedComponent.connectedComponentMk_mem⟩, haA⟩
  have hpre_ncard : (Subtype.val ⁻¹' A : Set c₀).ncard = (A ∩ c₀.supp).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
    constructor
    · rintro ⟨w, hw, hwA, rfl⟩; exact ⟨hwA, hw⟩
    · rintro ⟨hvA, hv⟩; exact ⟨v, hv, hvA, rfl⟩
  have hpiece_ncard : (piece c₀).ncard = (lcaClosure (hT.isTree_connectedComponent c₀)
      ⟨roots c₀, hroots c₀⟩ (Subtype.val ⁻¹' A)).ncard :=
    Set.ncard_image_of_injective _ Subtype.coe_injective
  rw [hpiece_ncard, ← hpre_ncard]
  exact hbound

/-- Forest LCA-closure cardinality bound:
`(forestLcaClosure hT roots hroots A).ncard ≤ 2 * A.ncard`. -/
theorem ncard_forestLcaClosure_le (hT : T.IsAcyclic) (roots : T.ConnectedComponent → V)
    (hroots : ∀ c, roots c ∈ c.supp) {A : Set V} (hA : A.Finite) :
    (forestLcaClosure hT roots hroots A).ncard ≤ 2 * A.ncard := by
  have h := ncard_forestLcaClosure_add_ncard_image_le hT roots hroots hA; omega

/-- Preimage of `forestLcaClosure` in a single connected component `c` of `T`. -/
theorem preimage_forestLcaClosure (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp) (A : Set V)
    (c : T.ConnectedComponent) :
    (Subtype.val ⁻¹' forestLcaClosure hT roots hroots A : Set c) =
      lcaClosure (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩ (Subtype.val ⁻¹' A) := by
  ext ⟨v, hv⟩; rw [Set.mem_preimage, mem_forestLcaClosure_iff]
  have hc : T.connectedComponentMk v = c := (ConnectedComponent.mem_supp_iff c v).mp hv
  subst hc; rfl

/-- Reduction of a complement connected component in a forest `T \ S` to a complement connected
component in the unique tree component `c` of `T` containing it. -/
theorem forest_component_reduction_of_set (G : SimpleGraph V) (S : Set V)
    (D : (G.induce Sᶜ).ConnectedComponent) :
    ∃ c : G.ConnectedComponent, ∃ D_c : (c.toSimpleGraph.induce
        ((Subtype.val ⁻¹' S : Set c)ᶜ)).ConnectedComponent,
      (∀ d ∈ D.supp, d.1 ∈ c.supp) ∧
      Subtype.val '' D.supp = Subtype.val '' (Subtype.val '' D_c.supp) ∧
      componentBoundary G S D =
        Subtype.val '' (componentBoundary c.toSimpleGraph (Subtype.val ⁻¹' S) D_c) := by
  obtain ⟨d₀, hd₀⟩ := D.nonempty_supp
  let c := G.connectedComponentMk d₀.1
  have hD_sub : ∀ d ∈ D.supp, d.1 ∈ c.supp := fun d hd ↦ by
    obtain ⟨p⟩ := ConnectedComponent.reachable_of_mem_supp D hd₀ hd
    exact (ConnectedComponent.mem_supp_iff c d.1).mpr
      (ConnectedComponent.sound
        (p.map (SimpleGraph.Embedding.induce (G := G) Sᶜ).toHom).reachable.symm)
  let S_c : Set c := Subtype.val ⁻¹' S
  let D_c := (c.toSimpleGraph.induce S_cᶜ).connectedComponentMk
    ⟨⟨d₀.1, ConnectedComponent.connectedComponentMk_mem⟩, d₀.2⟩
  have hd_iff : ∀ (v : c) (hv : v ∈ S_cᶜ), ⟨v, hv⟩ ∈ D_c.supp ↔ ⟨v.1, hv⟩ ∈ D.supp := by
    intro v hv
    rw [ConnectedComponent.mem_supp_iff D_c ⟨v, hv⟩, ConnectedComponent.eq,
      ConnectedComponent.mem_supp_iff D ⟨v.1, hv⟩,
      ← (ConnectedComponent.mem_supp_iff D d₀).mp hd₀, ConnectedComponent.eq]
    constructor
    · rintro ⟨p⟩; exact ⟨(p.map ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun h ↦ h⟩).copy rfl rfl⟩
    · rintro ⟨p⟩
      let q := p.map (SimpleGraph.Embedding.induce (G := G) Sᶜ).toHom
      have hqc : ∀ w ∈ q.support, w ∈ c.supp := fun w hw ↦ by
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        exact hD_sub z (walk_mem_supp hd₀ p.reverse z (by simpa using hz))
      have hq₁s : ∀ w ∈ (q.induce c.supp hqc).support, w ∈ S_cᶜ := fun w hw ↦ by
        rw [Walk.support_induce, List.mem_attachWith, Walk.support_map, List.mem_map] at hw
        obtain ⟨z, _, hzw⟩ := hw
        have hz1 : z.1 = w.1 := hzw
        change w.1 ∉ S
        exact hz1 ▸ z.2
      exact ⟨((q.induce c.supp hqc).induce S_cᶜ hq₁s).copy rfl rfl⟩
  refine ⟨c, D_c, hD_sub, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨⟨y, hyA⟩, hyD, rfl⟩
      have hyc := hD_sub ⟨y, hyA⟩ hyD
      exact ⟨⟨y, hyc⟩, ⟨⟨⟨y, hyc⟩, hyA⟩, (hd_iff ⟨y, hyc⟩ hyA).mpr hyD, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyc⟩, ⟨⟨⟨y', hyc'⟩, hyA⟩, hyDc, hy_eq⟩, rfl⟩
      exact ⟨⟨y', hyA⟩, (hd_iff ⟨y', hyc'⟩ hyA).mp hyDc, congrArg Subtype.val hy_eq⟩
  · ext a; constructor
    · rintro ⟨haA, ⟨d, hdA⟩, hdD, hadj⟩
      have hdc := hD_sub ⟨d, hdA⟩ hdD
      exact ⟨⟨a, c.mem_supp_of_adj_mem_supp hdc hadj.symm⟩,
        ⟨haA, ⟨⟨d, hdc⟩, hdA⟩, (hd_iff ⟨d, hdc⟩ hdA).mpr hdD, hadj⟩, rfl⟩
    · rintro ⟨⟨a', hac⟩, ⟨haA, ⟨⟨d, hdc⟩, hdA⟩, hdD, hadj⟩, rfl⟩
      exact ⟨haA, ⟨d, hdA⟩, (hd_iff ⟨d, hdc⟩ hdA).mp hdD, hadj⟩

/-- Every connected component of `T.induce (forestLcaClosure hT roots hroots A)ᶜ` has boundary
size at most `2`. -/
theorem ncard_componentBoundary_forestLcaClosure_le_two (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp) (A : Set V)
    (D : (T.induce (forestLcaClosure hT roots hroots A)ᶜ).ConnectedComponent) :
    (componentBoundary T (forestLcaClosure hT roots hroots A) D).ncard ≤ 2 := by
  obtain ⟨c, D_c, -, -, hbound_eq⟩ :=
    forest_component_reduction_of_set T (forestLcaClosure hT roots hroots A) D
  have hSc_closed : IsLcaClosed (hT.isTree_connectedComponent c) ⟨roots c, hroots c⟩
      (Subtype.val ⁻¹' forestLcaClosure hT roots hroots A) := by
    rw [preimage_forestLcaClosure hT roots hroots A c]
    exact isLcaClosed_lcaClosure (hT.isTree_connectedComponent c) _ _
  rw [hbound_eq, Set.ncard_image_of_injective _ Subtype.coe_injective]
  exact hSc_closed.ncard_componentBoundary_le_two D_c

/-- Exact `0`/`1`/`2` component-boundary classification for forest LCA-closures. -/
theorem componentBoundary_forestLcaClosure_classification (hT : T.IsAcyclic)
    (roots : T.ConnectedComponent → V) (hroots : ∀ c, roots c ∈ c.supp) (A : Set V)
    (D : (T.induce (forestLcaClosure hT roots hroots A)ᶜ).ConnectedComponent) :
    (componentBoundary T (forestLcaClosure hT roots hroots A) D = ∅ ∧
      ∃ c : T.ConnectedComponent, Subtype.val '' D.supp = c.supp ∧ Disjoint A c.supp) ∨
    (∃ a₁ ∈ forestLcaClosure hT roots hroots A,
      componentBoundary T (forestLcaClosure hT roots hroots A) D = {a₁}) ∨
    (∃ c : T.ConnectedComponent, ∃ a₁ a₂ : c,
      a₁.1 ∈ forestLcaClosure hT roots hroots A ∧ a₂.1 ∈ forestLcaClosure hT roots hroots A ∧
      a₁ ≠ a₂ ∧ (hT.isTree_connectedComponent c).IsAncestor ⟨roots c, hroots c⟩ a₁ a₂ ∧
      componentBoundary T (forestLcaClosure hT roots hroots A) D = {a₁.1, a₂.1}) := by
  let A' := forestLcaClosure hT roots hroots A
  obtain ⟨c, D_c, hD_sub, hsupp_eq, hbound_eq⟩ := forest_component_reduction_of_set T A' D
  let hTc := hT.isTree_connectedComponent c
  let rc : c := ⟨roots c, hroots c⟩; let S_c : Set c := Subtype.val ⁻¹' A'
  have hSc_closed : IsLcaClosed hTc rc S_c := by
    rw [show S_c = lcaClosure hTc rc (Subtype.val ⁻¹' A) from
      preimage_forestLcaClosure hT roots hroots A c]
    exact isLcaClosed_lcaClosure hTc rc _
  obtain ⟨d_min, ⟨hd_min, hmin⟩, -⟩ := existsUnique_ancestor_min_supp hTc rc D_c
  rcases hSc_closed.componentBoundary_structure hTc hd_min hmin with
    honly | ⟨a₂, ha₂, ⟨d₂, hd₂, hc₂⟩, hboth⟩
  · by_cases hne : (componentBoundary c.toSimpleGraph S_c D_c).Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hbound_c : componentBoundary c.toSimpleGraph S_c D_c = {a} := by
        ext x; exact ⟨fun hx ↦ (honly x hx).1.trans (honly a ha).1.symm,
          fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ha⟩
      exact Or.inr (Or.inl ⟨a.1, ha.1, by rw [hbound_eq, hbound_c, Set.image_singleton]⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hSc_empty : S_c = ∅ := by
        by_contra hSc_ne
        obtain ⟨_, ha⟩ := nonempty_componentBoundary_of_connected hTc.connected
          (Set.nonempty_iff_ne_empty.mpr hSc_ne) D_c
        exact hne.subset ha
      refine Or.inl ⟨by rw [hbound_eq, hne, Set.image_empty], c, ?_, Set.disjoint_left.mpr
        fun a haA hac ↦ hSc_empty.subset (subset_forestLcaClosure hT roots hroots A haA :
          (⟨a, hac⟩ : c) ∈ S_c)⟩
      refine Set.Subset.antisymm (fun x ⟨d, hd, hdx⟩ ↦ hdx ▸ hD_sub d hd) fun x hxc ↦ ?_
      have hxA' : x ∈ A'ᶜ := fun hxA' ↦
        Set.notMem_empty (⟨x, hxc⟩ : c) (hSc_empty ▸ (hxA' : (⟨x, hxc⟩ : c) ∈ S_c))
      obtain ⟨p⟩ := hTc.connected ⟨d_min.1.1, d_min.1.2⟩ ⟨x, hxc⟩
      have hreach_Dc : (c.toSimpleGraph.induce S_cᶜ).Reachable d_min ⟨⟨x, hxc⟩, hxA'⟩ :=
        ⟨(p.induce S_cᶜ fun z _ hzs ↦ hSc_empty.subset hzs).copy rfl rfl⟩
      rw [hsupp_eq]
      refine ⟨⟨x, hxc⟩, ⟨⟨⟨x, hxc⟩, hxA'⟩, ?_, rfl⟩, rfl⟩
      rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff D_c d_min).mp hd_min]
      exact (ConnectedComponent.eq.mpr hreach_Dc).symm
  · by_cases hpar_mem : hTc.treeParent rc d_min.1 ∈ componentBoundary c.toSimpleGraph S_c D_c
    · have hd_min_ne_rc : d_min.1 ≠ rc := by
        rcases hboth _ hpar_mem with ⟨_, hne⟩ | h_eq
        · exact hne
        · exfalso
          have hpar_len : c.toSimpleGraph.vertexLength rc (hTc.treeParent rc d_min.1) ≤
              c.toSimpleGraph.vertexLength rc d_min.1 := by
            by_cases ho : d_min.1 = rc
            · simp [ho]
            · have := hTc.vertexLength_treeParent_add_one ho; omega
          have h1 := hTc.vertexLength_le_of_isAncestor (hmin d₂ hd₂)
          have h2 := hc₂.vertexLength_eq
          rw [h_eq] at hpar_len; omega
      let a₁ := hTc.treeParent rc d_min.1
      have ha₁_child := hTc.isChild_treeParent hd_min_ne_rc
      have hne₁₂ : a₁ ≠ a₂ := fun h ↦ by
        have h1 := ha₁_child.vertexLength_eq; have h2 := hTc.vertexLength_le_of_isAncestor
          (hmin d₂ hd₂); have h3 := hc₂.vertexLength_eq
        rw [show hTc.treeParent rc d_min.1 = a₂ from h] at h1; omega
      have hbound_c : componentBoundary c.toSimpleGraph S_c D_c = {a₁, a₂} := by
        ext x; exact ⟨fun hx ↦ (hboth x hx).elim (fun h ↦ Or.inl h.1) Or.inr,
          fun h ↦ h.elim (fun h' ↦ h' ▸ hpar_mem) (fun h' ↦ h' ▸ ha₂)⟩
      exact Or.inr (Or.inr ⟨c, a₁, a₂, hpar_mem.1, ha₂.1, hne₁₂, hTc.isAncestor_trans
        ha₁_child.isAncestor (hTc.isAncestor_trans (hmin d₂ hd₂) hc₂.isAncestor),
        by rw [hbound_eq, hbound_c, Set.image_pair]⟩)
    · have hbound_c : componentBoundary c.toSimpleGraph S_c D_c = {a₂} := by
        ext x; exact ⟨fun hx ↦ (hboth x hx).elim (fun h ↦ absurd (h.1 ▸ hx) hpar_mem) id,
          fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ha₂⟩
      exact Or.inr (Or.inl ⟨a₂.1, ha₂.1, by rw [hbound_eq, hbound_c, Set.image_singleton]⟩)

end ForestExtension

/-! ### Private Tightness Witnesses on a 7-Vertex Binary Tree -/

section Witness

private def binaryTreeSevenParent : Fin 7 → Fin 7
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2

private def binaryTreeSeven : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (binaryTreeSevenParent u = v ∨ binaryTreeSevenParent v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private local instance instDecidableRelBinaryTreeSevenAdj : DecidableRel binaryTreeSeven.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (binaryTreeSevenParent u = v ∨ binaryTreeSevenParent v = u)) Iff.rfl

private lemma binaryTreeSevenParent_lt {v : Fin 7} (hv : v ≠ 0) : binaryTreeSevenParent v < v := by
  fin_cases v <;> simp_all [binaryTreeSevenParent]

private theorem isTree_binaryTreeSeven : binaryTreeSeven.IsTree := by
  refine ⟨connected_of_exists_adj_lt (0 : Fin 7) fun v hv ↦ ?_,
    isAcyclic_of_forall_adj_le_eq (fun i : Fin 7 ↦ i) fun v u w hvu hvw huv hwv ↦ ?_⟩
  · have hlt := binaryTreeSevenParent_lt hv
    exact ⟨binaryTreeSevenParent v, hlt, ⟨hlt.ne, Or.inr rfl⟩⟩
  · have hpar_eq : ∀ {x : Fin 7}, binaryTreeSeven.Adj v x → x ≤ v → x = binaryTreeSevenParent v :=
      fun {x} hadj hxle ↦ hadj.2.elim Eq.symm fun hp ↦ by
        exfalso; by_cases hx0 : x = 0
        · subst hx0; exact hadj.1 (by simpa [binaryTreeSevenParent] using hp.symm)
        · have hlt := binaryTreeSevenParent_lt hx0; omega
    exact (hpar_eq hvu huv).trans (hpar_eq hvw hwv).symm

private lemma binaryTreeSeven_treeParent_eq {v : Fin 7} (hv : v ≠ 0) :
    isTree_binaryTreeSeven.treeParent 0 v = binaryTreeSevenParent v := by
  have hleaf : ∀ {k : Fin 7}, k ≠ 0 →
      (∀ u : Fin 7, binaryTreeSeven.Adj u k → u = binaryTreeSevenParent k) →
      isTree_binaryTreeSeven.treeParent 0 k = binaryTreeSevenParent k :=
    fun hk huniq ↦ huniq _ (isTree_binaryTreeSeven.adj_treeParent hk)
  fin_cases v
  exacts [absurd rfl hv,
    isTree_binaryTreeSeven.isAncestor_treeParent_of_isChild
      ⟨by decide, isTree_binaryTreeSeven.isAncestor_root 0 1⟩,
    isTree_binaryTreeSeven.isAncestor_treeParent_of_isChild
      ⟨by decide, isTree_binaryTreeSeven.isAncestor_root 0 2⟩,
    hleaf (by decide) (fun u hu ↦ by revert hu; fin_cases u <;> decide),
    hleaf (by decide) (fun u hu ↦ by revert hu; fin_cases u <;> decide),
    hleaf (by decide) (fun u hu ↦ by revert hu; fin_cases u <;> decide),
    hleaf (by decide) (fun u hu ↦ by revert hu; fin_cases u <;> decide)]

private lemma binaryTreeSeven_isAncestor_child {v : Fin 7} (hv : v ≠ 0)
    (hp : binaryTreeSevenParent v = 0) (u : Fin 7) :
    isTree_binaryTreeSeven.IsAncestor 0 u v ↔ u = v ∨ u = 0 := by
  rw [isTree_binaryTreeSeven.isAncestor_iff_eq_or_isAncestor_treeParent hv,
    binaryTreeSeven_treeParent_eq hv, hp, isTree_binaryTreeSeven.isAncestor_root_iff]

private lemma binaryTreeSeven_isAncestor_grandchild {v : Fin 7} (hv : v ≠ 0)
    (hp : binaryTreeSevenParent v ≠ 0) (hpp : binaryTreeSevenParent (binaryTreeSevenParent v) = 0)
    (u : Fin 7) :
    isTree_binaryTreeSeven.IsAncestor 0 u v ↔ u = v ∨ u = binaryTreeSevenParent v ∨ u = 0 := by
  rw [isTree_binaryTreeSeven.isAncestor_iff_eq_or_isAncestor_treeParent hv,
    binaryTreeSeven_treeParent_eq hv, binaryTreeSeven_isAncestor_child hp hpp]

private theorem lcaClosure_binaryTreeSeven_eq :
    lcaClosure isTree_binaryTreeSeven 0 ({3, 4, 5} : Set (Fin 7)) = {0, 1, 3, 4, 5} := by
  have hanc1 := binaryTreeSeven_isAncestor_child (v := 1) (by decide) (by decide)
  have hanc3 := binaryTreeSeven_isAncestor_grandchild (v := 3) (by decide) (by decide) (by decide)
  have hanc4 := binaryTreeSeven_isAncestor_grandchild (v := 4) (by decide) (by decide) (by decide)
  have hanc5 := binaryTreeSeven_isAncestor_grandchild (v := 5) (by decide) (by decide) (by decide)
  have h34 : treeLca isTree_binaryTreeSeven 0 3 4 = 1 :=
    treeLca_eq_of_forall isTree_binaryTreeSeven
      fun u ↦ by simp only [hanc1, hanc3, hanc4]; fin_cases u <;> decide
  have h35 : treeLca isTree_binaryTreeSeven 0 3 5 = 0 :=
    treeLca_eq_of_forall isTree_binaryTreeSeven
      fun u ↦ by simp only [hanc3, hanc5, isTree_binaryTreeSeven.isAncestor_root_iff]
                 fin_cases u <;> decide
  have h45 : treeLca isTree_binaryTreeSeven 0 4 5 = 0 :=
    treeLca_eq_of_forall isTree_binaryTreeSeven
      fun u ↦ by simp only [hanc4, hanc5, isTree_binaryTreeSeven.isAncestor_root_iff]
                 fin_cases u <;> decide
  rw [lcaClosure_eq_image_treeLca]
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [treeLca_comm, h34, h35, h45]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨3, Or.inl rfl, 5, Or.inr (Or.inr rfl), h35⟩,
      ⟨3, Or.inl rfl, 4, Or.inr (Or.inl rfl), h34⟩,
      ⟨3, Or.inl rfl, 3, Or.inl rfl, treeLca_self isTree_binaryTreeSeven 0 3⟩,
      ⟨4, Or.inr (Or.inl rfl), 4, Or.inr (Or.inl rfl), treeLca_self isTree_binaryTreeSeven 0 4⟩,
      ⟨5, Or.inr (Or.inr rfl), 5, Or.inr (Or.inr rfl), treeLca_self isTree_binaryTreeSeven 0 5⟩]

private theorem not_isLcaClosed_triple_binaryTreeSeven :
    ¬IsLcaClosed isTree_binaryTreeSeven 0 ({3, 4, 5} : Set (Fin 7)) := by
  intro hclosed
  have h1 : (1 : Fin 7) ∈ ({3, 4, 5} : Set (Fin 7)) := hclosed.lcaClosure_eq ▸
    (lcaClosure_binaryTreeSeven_eq ▸ by simp :
      (1 : Fin 7) ∈ lcaClosure isTree_binaryTreeSeven 0 ({3, 4, 5} : Set (Fin 7)))
  revert h1; decide

private theorem lt_ncard_lcaClosure_insert_root_empty {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : 2 * (∅ : Set V).ncard < (lcaClosure hT o (insert o ∅)).ncard := by
  simp

end Witness

end PaperLib.SimpleGraph
