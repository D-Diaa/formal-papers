/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.TreeMetric.Basic

import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Gupta's Steiner Point Removal Theorem

This module formalizes Gupta's Steiner point removal theorem (A. Gupta, *Steiner points in tree
metrics don't (really) help*, Proc. 12th ACM--SIAM Symp. Discrete Algorithms (SODA), 2001,
pp. 220--227): given a finite tree `T` on `V` with positive symmetric edge weights `w` and a
nonempty terminal subset `P ⊆ V`, there exists a tree `T'` on vertex set `↥P` such that weighting
every edge `{x, y}` of `T'` by the intrinsic weighted tree distance `T.weightedDist w x.val y.val`
yields a positive symmetric edge weight `w'` satisfying
`T.weightedDist w x.val y.val ≤ T'.weightedDist w' x y ≤ 8 * T.weightedDist w x.val y.val`
for all `x, y : ↥P`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Geometry.Metric.TreeMetric.terminalBearingSet`: the terminal-bearing vertex subset
  `V⁺` of vertices whose rooted subtree meets `P`.
- `PaperLib.Geometry.Metric.TreeMetric.closestTerminal`: tie-consistent lexicographically closest
  terminal `f(v) ∈ T_v ∩ P`.
- `PaperLib.Geometry.Metric.TreeMetric.steinerAssignment`: top-down threshold representative
  assignment `φ : V⁺ → P` with threshold factor `3`.
- `PaperLib.Geometry.Metric.TreeMetric.steinerQuotientGraph`: fiber-contraction graph `T'` on `↥P`.
- `PaperLib.Geometry.Metric.TreeMetric.starFourLeaves`,
  `PaperLib.Geometry.Metric.TreeMetric.threeLeafPathGraph`: concrete three-leaf star removal
  construction.

## Main results

- `PaperLib.Geometry.Metric.TreeMetric.isTree_induce_terminalBearingSet`,
  `PaperLib.Geometry.Metric.TreeMetric.weightedDist_induce_terminalBearingSet`: pruning to `V⁺`
  preserves tree structure and weighted distances.
- `PaperLib.Geometry.Metric.TreeMetric.closestTerminal_mem_terminal`,
  `PaperLib.Geometry.Metric.TreeMetric.closestTerminal_eq_of_isAncestor`: consistency of `f`.
- `PaperLib.Geometry.Metric.TreeMetric.steinerAssignment_mem_terminal`,
  `PaperLib.Geometry.Metric.TreeMetric.weightedDist_steinerAssignment_le`,
  `PaperLib.Geometry.Metric.TreeMetric.connected_fiber_steinerAssignment`: fixed terminals,
  `3`-radius bound, and connected fibers of `φ`.
- `PaperLib.Geometry.Metric.TreeMetric.isTree_steinerQuotientGraph`,
  `PaperLib.Geometry.Metric.TreeMetric.isPosEdgeWeight_steinerQuotientGraph`: the quotient graph
  `T'` is a tree with positive symmetric edge weights `d_T`.
- `PaperLib.Geometry.Metric.TreeMetric.weightedDist_steinerQuotientGraph_le_downward`: downward
  subtree distortion bound.
- `PaperLib.Geometry.Metric.TreeMetric.exists_steinerRemoval_tree`: **Gupta's Steiner Point
  Removal Theorem**.
- `PaperLib.Geometry.Metric.TreeMetric.starFour_threeLeafPath_distortion`: concrete three-leaf star
  Steiner-removal verification with distortion `2 ≤ 8`.

## References

- A. Gupta, *Steiner points in tree metrics don't (really) help*, Proc. 12th ACM--SIAM Symposium
  on Discrete Algorithms (SODA), 2001, pp. 220--227.
-/

public section

namespace PaperLib.Geometry.Metric.TreeMetric

open _root_.SimpleGraph

/-! ### 1. Terminal-Bearing Pruning and Closest Terminals -/

section TerminalBearingPruning

variable {V : Type*} {T : SimpleGraph V}

private lemma posWeight_nonneg {W : Type*} {G : SimpleGraph W} {w : W → W → ℝ}
    (hw : G.IsPosEdgeWeight w) : ∀ ⦃x y : W⦄, G.Adj x y → 0 ≤ w x y :=
  fun _ _ h ↦ hw.nonneg h

/-- The terminal-bearing vertex subset relative to root `r` and terminal set `P`: vertices `v`
whose rooted subtree `hT.sector r v` meets `P`. -/
@[expose]
def terminalBearingSet (hT : T.IsTree) (r : V) (P : Set V) : Set V :=
  {v : V | (hT.sector r v ∩ P).Nonempty}

lemma terminalBearingSet_def (hT : T.IsTree) (r : V) (P : Set V) :
    terminalBearingSet hT r P = {v : V | (hT.sector r v ∩ P).Nonempty} := rfl

@[simp]
lemma mem_terminalBearingSet_iff (hT : T.IsTree) {r : V} {P : Set V} {v : V} :
    v ∈ terminalBearingSet hT r P ↔ (hT.sector r v ∩ P).Nonempty := Iff.rfl

/-- Every terminal belongs to `terminalBearingSet hT r P`. -/
theorem subset_terminalBearingSet (hT : T.IsTree) (r : V) (P : Set V) :
    P ⊆ terminalBearingSet hT r P := fun x hx ↦
  ⟨x, hT.self_mem_sector r x, hx⟩

/-- If `r ∈ P`, then `r ∈ terminalBearingSet hT r P`. -/
theorem root_mem_terminalBearingSet (hT : T.IsTree) {r : V} {P : Set V} (hr : r ∈ P) :
    r ∈ terminalBearingSet hT r P :=
  subset_terminalBearingSet hT r P hr

/-- `terminalBearingSet hT r P` is upward-closed under the ancestor relation in `(T, r)`. -/
theorem mem_terminalBearingSet_of_isAncestor (hT : T.IsTree) {r : V} {P : Set V} {u v : V}
    (huv : hT.IsAncestor r u v) (hv : v ∈ terminalBearingSet hT r P) :
    u ∈ terminalBearingSet hT r P := by
  obtain ⟨x, hx_sec, hx_P⟩ := hv
  exact ⟨x, hT.isAncestor_trans huv hx_sec, hx_P⟩

/-- Every non-root vertex in `terminalBearingSet hT r P` has its parent in
`terminalBearingSet hT r P`. -/
theorem treeParent_mem_terminalBearingSet (hT : T.IsTree) {r : V} {P : Set V} {v : V}
    (hv : v ∈ terminalBearingSet hT r P) (hne : v ≠ r) :
    hT.treeParent r v ∈ terminalBearingSet hT r P :=
  mem_terminalBearingSet_of_isAncestor hT (hT.treeParent_isAncestor hne) hv

private lemma isAncestor_iff_isAnc_rooted (hT : T.IsTree) (r x y : V) :
    hT.IsAncestor r x y ↔ (hT.rootedTreeIndex r).IsAnc x y := by
  constructor
  · intro hxy
    have hrec : ∀ n : ℕ, ∀ z : V, T.vertexLength r z = n → hT.IsAncestor r x z →
        (hT.rootedTreeIndex r).IsAnc x z := by
      intro n
      induction n with
      | zero =>
        intro z hz hxz
        have hzr : z = r := hT.vertexLength_eq_zero_iff.mp hz
        rw [hzr] at hxz ⊢
        have hxr : x = r := hT.isAncestor_root_iff.mp hxz
        rw [hxr]
        exact (hT.rootedTreeIndex r).isAnc_refl r
      | succ n ih =>
        intro z hz hxz
        by_cases hxz_eq : x = z
        · rw [hxz_eq]; exact (hT.rootedTreeIndex r).isAnc_refl z
        · have hne : z ≠ r := fun hzr ↦ by
            rw [hzr, vertexLength_self] at hz
            omega
          rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hxz with hzx | hpar
          · exact False.elim (hxz_eq hzx)
          · have hlen := hT.vertexLength_treeParent_add_one hne
            obtain ⟨k, hk⟩ := ih (hT.treeParent r z) (by omega) hpar
            refine (hT.rootedTreeIndex r).isAnc_iff.mpr ⟨k + 1, ?_⟩
            rw [(hT.rootedTreeIndex r).anc_succ_right]
            exact hk
    exact hrec (T.vertexLength r y) y rfl hxy
  · intro hxy
    rw [(hT.rootedTreeIndex r).isAnc_iff] at hxy
    rcases hxy with ⟨k, rfl⟩
    induction k with
    | zero =>
      rw [(hT.rootedTreeIndex r).anc_zero]
      exact hT.isAncestor_refl r y
    | succ k ih =>
      rw [(hT.rootedTreeIndex r).anc_succ]
      set z := (hT.rootedTreeIndex r).anc k y
      by_cases hzr : z = r
      · rw [hzr, IsTree.rootedTreeIndex_parent, hT.treeParent_root]
        exact hT.isAncestor_root r y
      · rw [IsTree.rootedTreeIndex_parent]
        exact hT.isAncestor_trans (hT.treeParent_isAncestor hzr) ih

private lemma isAncestor_both_of_mem_uniquePath (hT : T.IsTree) {r a u z : V}
    (ha : hT.IsAncestor r a u) (hz : z ∈ (hT.uniquePath a u).support) :
    hT.IsAncestor r a z ∧ hT.IsAncestor r z u := by
  have hzu : hT.IsAncestor r z u := by
    rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support ha]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hcat : ((hT.uniquePath r a).append (hT.uniquePath a z)).IsPath := by
    have hsplit := hT.uniquePath_append_of_mem_support hz
    have hfull : ((hT.uniquePath r a).append
        ((hT.uniquePath a z).append (hT.uniquePath z u))).IsPath := by
      rw [hsplit, hT.uniquePath_append_of_mem_support ha]
      exact hT.uniquePath_isPath r u
    rw [Walk.append_assoc] at hfull
    exact hfull.of_append_left
  have haz : hT.IsAncestor r a z := by
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hcat]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath r a).end_mem_support)
  exact ⟨haz, hzu⟩

private lemma walk_support_eq_cons_tail {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (p : G.Walk u v), p.support = u :: p.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma mem_uniquePath_lca (hT : T.IsTree) (r u v : V) :
    (hT.rootedTreeIndex r).lca u v ∈ (hT.uniquePath u v).support := by
  set idx := hT.rootedTreeIndex r
  set a := idx.lca u v
  set d := idx.lcaDepth u v
  have hau_anc : idx.IsAnc a u :=
    idx.isAnc_iff.mpr ⟨idx.depth u - d, by rw [← idx.ancAt_def, ← idx.lca_def]⟩
  have hav_anc : idx.IsAnc a v :=
    idx.isAnc_iff.mpr ⟨idx.depth v - d, by
      rw [← idx.ancAt_def, ← idx.ancAt_lcaDepth u v, ← idx.lca_def]⟩
  have hau := (isAncestor_iff_isAnc_rooted hT r a u).mpr hau_anc
  have hav := (isAncestor_iff_isAnc_rooted hT r a v).mpr hav_anc
  have hcat : ((hT.uniquePath u a).append (hT.uniquePath a v)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath u a).support_nodup,
      (hT.uniquePath_isPath a v).support_nodup.tail, fun z hz₁ z' hz₂ hzz' ↦ ?_⟩
    have hzw : z ∈ (hT.uniquePath a v).support.tail := hzz' ▸ hz₂
    have hzne : z ≠ a := by
      intro hza
      have hnd := (hT.uniquePath_isPath a v).support_nodup
      rw [walk_support_eq_cons_tail (hT.uniquePath a v)] at hnd
      exact (List.nodup_cons.mp hnd).1 (hza ▸ hzw)
    have hz_au : z ∈ (hT.uniquePath a u).support := by
      rw [← hT.uniquePath_reverse u a, Walk.support_reverse, List.mem_reverse]
      exact hz₁
    have hz_av : z ∈ (hT.uniquePath a v).support := List.mem_of_mem_tail hzw
    have h1 := isAncestor_both_of_mem_uniquePath hT hau hz_au
    have h2 := isAncestor_both_of_mem_uniquePath hT hav hz_av
    have hz_u_anc := (isAncestor_iff_isAnc_rooted hT r z u).mp h1.2
    have hz_v_anc := (isAncestor_iff_isAnc_rooted hT r z v).mp h2.2
    have hle_d : idx.depth z ≤ d := by
      refine idx.le_lcaDepth_iff.mpr ⟨hz_u_anc.depth_le, hz_v_anc.depth_le, ?_⟩
      rw [(idx.isAnc_iff_ancAt.mp hz_u_anc).2, (idx.isAnc_iff_ancAt.mp hz_v_anc).2]
    have hda : idx.depth a = d := idx.depth_lca u v
    have hlt := hT.vertexLength_lt_of_isAncestor_ne h1.1 hzne.symm
    change idx.depth a < idx.depth z at hlt
    omega
  rw [← hT.uniquePath_eq_of_isPath hcat]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath u a).end_mem_support)

/-- For any two vertices `u, v ∈ V⁺`, every vertex along the unique simple path `hT.uniquePath u v`
also belongs to `V⁺`. -/
theorem mem_terminalBearingSet_of_mem_uniquePath (hT : T.IsTree) {r : V} {P : Set V}
    {u v z : V} (hu : u ∈ terminalBearingSet hT r P) (hv : v ∈ terminalBearingSet hT r P)
    (hz : z ∈ (hT.uniquePath u v).support) : z ∈ terminalBearingSet hT r P := by
  set a := (hT.rootedTreeIndex r).lca u v
  have ha_supp : a ∈ (hT.uniquePath u v).support := mem_uniquePath_lca hT r u v
  have hau : hT.IsAncestor r a u := (isAncestor_iff_isAnc_rooted hT r a u).mpr
    ((hT.rootedTreeIndex r).isAnc_iff.mpr ⟨(hT.rootedTreeIndex r).depth u -
      (hT.rootedTreeIndex r).lcaDepth u v, by
      rw [← (hT.rootedTreeIndex r).ancAt_def, ← (hT.rootedTreeIndex r).lca_def]⟩)
  have hav : hT.IsAncestor r a v := (isAncestor_iff_isAnc_rooted hT r a v).mpr
    ((hT.rootedTreeIndex r).isAnc_iff.mpr ⟨(hT.rootedTreeIndex r).depth v -
      (hT.rootedTreeIndex r).lcaDepth u v, by
      rw [← (hT.rootedTreeIndex r).ancAt_def,
        ← (hT.rootedTreeIndex r).ancAt_lcaDepth u v,
        ← (hT.rootedTreeIndex r).lca_def]⟩)
  rw [← hT.uniquePath_append_of_mem_support ha_supp, Walk.mem_support_append_iff] at hz
  rcases hz with hz_ua | hz_av
  · rw [← hT.uniquePath_reverse a u, Walk.support_reverse, List.mem_reverse] at hz_ua
    exact mem_terminalBearingSet_of_isAncestor hT
      (isAncestor_both_of_mem_uniquePath hT hau hz_ua).2 hu
  · exact mem_terminalBearingSet_of_isAncestor hT
      (isAncestor_both_of_mem_uniquePath hT hav hz_av).2 hv

private def liftInduceWalk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), (∀ z ∈ p.support, z ∈ S) →
      ∀ (hu : u ∈ S) (hv : v ∈ S), (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => Walk.nil
  | _, _, .cons (v := c) hadj q, hsupp, hu, hv =>
    have hc : c ∈ S := hsupp c (by simp)
    Walk.cons (show (G.induce S).Adj ⟨_, hu⟩ ⟨c, hc⟩ from hadj)
      (liftInduceWalk q (fun z hz ↦ hsupp z (by simp [hz])) hc hv)

private lemma map_liftInduceWalk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hsupp : ∀ z ∈ p.support, z ∈ S)
      (hu : u ∈ S) (hv : v ∈ S),
      (liftInduceWalk p hsupp hu hv).map (Embedding.induce S).toHom = p
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons hadj q, hsupp, hu, hv => by
    dsimp only [liftInduceWalk]
    rw [Walk.map_cons]
    congr 1
    exact map_liftInduceWalk q _ _ _

private lemma liftInduceWalk_weight {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ) :
    ∀ {u v : V} (p : G.Walk u v) (hsupp : ∀ z ∈ p.support, z ∈ S)
      (hu : u ∈ S) (hv : v ∈ S),
      (liftInduceWalk p hsupp hu hv).weight (fun a b : ↥S ↦ w a.val b.val) = p.weight w
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, hsupp, hu, hv => by
    simp only [liftInduceWalk, Walk.weight_cons]
    congr 1
    exact liftInduceWalk_weight w q _ _ _

/-- If `r ∈ P`, then the induced subgraph `T⁺ = T.induce (terminalBearingSet hT r P)` is a
tree. -/
theorem isTree_induce_terminalBearingSet (hT : T.IsTree) {r : V} {P : Set V} (hr : r ∈ P) :
    (T.induce (terminalBearingSet hT r P)).IsTree := by
  refine { connected := { preconnected := fun u v ↦ ?_, nonempty := ?_ }, isAcyclic := ?_ }
  · exact ⟨liftInduceWalk (hT.uniquePath u.val v.val) (fun z hz ↦
      mem_terminalBearingSet_of_mem_uniquePath hT u.property v.property hz) u.property v.property⟩
  · exact ⟨⟨r, root_mem_terminalBearingSet hT hr⟩⟩
  · intro u c hc
    have hc_map : (c.map (Embedding.induce (terminalBearingSet hT r P)).toHom).IsCycle :=
      hc.map (@Embedding.induce V T (terminalBearingSet hT r P)).injective
    exact hT.isAcyclic _ hc_map

/-- On `T⁺`, the induced unique simple path between `u, v ∈ V⁺` maps to
`hT.uniquePath u.val v.val`. -/
theorem map_uniquePath_induce_terminalBearingSet (hT : T.IsTree) {r : V} {P : Set V}
    (hr : r ∈ P) (u v : ↥(terminalBearingSet hT r P)) :
    ((isTree_induce_terminalBearingSet hT hr).uniquePath u v).map
        (Embedding.induce (terminalBearingSet hT r P)).toHom =
      hT.uniquePath u.val v.val := by
  set hTp := isTree_induce_terminalBearingSet hT hr
  set q := liftInduceWalk (hT.uniquePath u.val v.val) (fun z hz ↦
    mem_terminalBearingSet_of_mem_uniquePath hT u.property v.property hz) u.property v.property
  have hmap := map_liftInduceWalk (hT.uniquePath u.val v.val) (fun z hz ↦
    mem_terminalBearingSet_of_mem_uniquePath hT u.property v.property hz) u.property v.property
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hnd : (q.map (Embedding.induce (terminalBearingSet hT r P)).toHom).support.Nodup := by
      rw [hmap]
      exact (hT.uniquePath_isPath u.val v.val).support_nodup
    rw [Walk.support_map] at hnd
    exact List.Nodup.of_map _ hnd
  rw [← hTp.uniquePath_eq_of_isPath hq_path, hmap]

/-- On `T⁺`, the induced weighted tree distance agrees with `T.weightedDist w u.val v.val`. -/
theorem weightedDist_induce_terminalBearingSet (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {r : V} {P : Set V} (hr : r ∈ P)
    (u v : ↥(terminalBearingSet hT r P)) :
    (T.induce (terminalBearingSet hT r P)).weightedDist (fun a b ↦ w a.val b.val) u v =
      T.weightedDist w u.val v.val := by
  set hTp := isTree_induce_terminalBearingSet hT hr
  have hw_p : ∀ ⦃a b : ↥(terminalBearingSet hT r P)⦄,
      (T.induce (terminalBearingSet hT r P)).Adj a b → 0 ≤ w a.val b.val :=
    fun _ _ h ↦ hw.nonneg h
  set q := liftInduceWalk (hT.uniquePath u.val v.val) (fun z hz ↦
    mem_terminalBearingSet_of_mem_uniquePath hT u.property v.property hz) u.property v.property
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hnd : (q.map (Embedding.induce (terminalBearingSet hT r P)).toHom).support.Nodup := by
      rw [map_liftInduceWalk]
      exact (hT.uniquePath_isPath u.val v.val).support_nodup
    rw [Walk.support_map] at hnd
    exact List.Nodup.of_map _ hnd
  rw [hTp.weightedDist_eq_uniquePath_weight hw_p u v, ← hTp.uniquePath_eq_of_isPath hq_path,
    liftInduceWalk_weight w,
    ← hT.weightedDist_eq_uniquePath_weight (posWeight_nonneg hw) u.val v.val]

end TerminalBearingPruning

section ClosestTerminalSelection

variable {V : Type*} {T : SimpleGraph V}

/-- Tie-consistent closest terminal `f(v) ∈ T_v ∩ P`, minimizing `(d_{T, w}(v, x), x)` in the
lexicographic order on `ℝ × (↥P, ≤)`. -/
noncomputable def closestTerminal [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V) (P : Set V)
    [LinearOrder ↥P] (v : ↥(terminalBearingSet hT r P)) : ↥P := by
  classical
  let _ : Fintype ↥P := Fintype.ofFinite ↥P
  let S : Finset ↥P := Finset.univ.filter fun x ↦ x.val ∈ hT.sector r v.val
  have hS : S.Nonempty := by
    obtain ⟨x, hx_sec, hx_P⟩ := v.property
    exact ⟨⟨x, hx_P⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sec⟩⟩
  let dmin : ℝ := (S.image fun x ↦ T.weightedDist w v.val x.val).min' (hS.image _)
  let Tmin : Finset ↥P := S.filter fun x ↦ T.weightedDist w v.val x.val = dmin
  have hTmin : Tmin.Nonempty := by
    obtain ⟨x, hxS, hx_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (S.image fun x ↦ T.weightedDist w v.val x.val)
        (hS.image _))
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hx_eq⟩⟩
  exact Tmin.min' hTmin

private lemma closestTerminal_mem_Tmin [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V)
    (P : Set V) [LinearOrder ↥P] (v : ↥(terminalBearingSet hT r P)) :
    (closestTerminal hT w r P v).val ∈ hT.sector r v.val ∧
    (∀ y : ↥P, y.val ∈ hT.sector r v.val →
      T.weightedDist w v.val (closestTerminal hT w r P v).val ≤ T.weightedDist w v.val y.val) ∧
    (∀ y : ↥P, y.val ∈ hT.sector r v.val →
      T.weightedDist w v.val y.val = T.weightedDist w v.val (closestTerminal hT w r P v).val →
      closestTerminal hT w r P v ≤ y) := by
  classical
  let _ : Fintype ↥P := Fintype.ofFinite ↥P
  let S : Finset ↥P := Finset.univ.filter fun x ↦ x.val ∈ hT.sector r v.val
  have hS : S.Nonempty := by
    obtain ⟨x, hx_sec, hx_P⟩ := v.property
    exact ⟨⟨x, hx_P⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sec⟩⟩
  let D := S.image fun x ↦ T.weightedDist w v.val x.val
  let dmin : ℝ := D.min' (hS.image _)
  let Tmin : Finset ↥P := S.filter fun x ↦ T.weightedDist w v.val x.val = dmin
  have hTmin : Tmin.Nonempty := by
    obtain ⟨x, hxS, hx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem D (hS.image _))
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hx_eq⟩⟩
  have hmem : Tmin.min' hTmin ∈ Tmin := Finset.min'_mem Tmin hTmin
  have hS_mem : Tmin.min' hTmin ∈ S := (Finset.mem_filter.mp hmem).1
  have hd_eq : T.weightedDist w v.val (Tmin.min' hTmin).val = dmin :=
    (Finset.mem_filter.mp hmem).2
  change (Tmin.min' hTmin).val ∈ hT.sector r v.val ∧
    (∀ y : ↥P, y.val ∈ hT.sector r v.val →
      T.weightedDist w v.val (Tmin.min' hTmin).val ≤ T.weightedDist w v.val y.val) ∧
    (∀ y : ↥P, y.val ∈ hT.sector r v.val →
      T.weightedDist w v.val y.val = T.weightedDist w v.val (Tmin.min' hTmin).val →
      Tmin.min' hTmin ≤ y)
  refine ⟨(Finset.mem_filter.mp hS_mem).2, ?_, ?_⟩
  · intro y hy
    rw [hd_eq]
    exact Finset.min'_le D _ (Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
  · intro y hy hyd
    exact Finset.min'_le Tmin y (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hyd.trans hd_eq⟩)

lemma closestTerminal_mem_sector [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V) (P : Set V)
    [LinearOrder ↥P] (v : ↥(terminalBearingSet hT r P)) :
    (closestTerminal hT w r P v).val ∈ hT.sector r v.val :=
  (closestTerminal_mem_Tmin hT w r P v).1

lemma closestTerminal_dist_le [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V) (P : Set V)
    [LinearOrder ↥P] (v : ↥(terminalBearingSet hT r P)) {y : ↥P}
    (hy : y.val ∈ hT.sector r v.val) :
    T.weightedDist w v.val (closestTerminal hT w r P v).val ≤ T.weightedDist w v.val y.val :=
  (closestTerminal_mem_Tmin hT w r P v).2.1 y hy

lemma closestTerminal_le_of_dist_eq [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V) (P : Set V)
    [LinearOrder ↥P] (v : ↥(terminalBearingSet hT r P)) {y : ↥P}
    (hy : y.val ∈ hT.sector r v.val)
    (hdist : T.weightedDist w v.val y.val =
      T.weightedDist w v.val (closestTerminal hT w r P v).val) :
    closestTerminal hT w r P v ≤ y :=
  (closestTerminal_mem_Tmin hT w r P v).2.2 y hy hdist

/-- For every terminal `x : ↥P`, `closestTerminal` selects `x` itself. -/
theorem closestTerminal_mem_terminal [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} [LinearOrder ↥P] (x : ↥P) :
    closestTerminal hT w r P ⟨x.val, subset_terminalBearingSet hT r P x.property⟩ = x := by
  set v : ↥(terminalBearingSet hT r P) := ⟨x.val, subset_terminalBearingSet hT r P x.property⟩
  have hle : T.weightedDist w x.val (closestTerminal hT w r P v).val ≤
      T.weightedDist w x.val x.val :=
    closestTerminal_dist_le hT w r P v (hT.self_mem_sector r x.val)
  rw [weightedDist_self (posWeight_nonneg hw)] at hle
  have hnonneg : 0 ≤ T.weightedDist w x.val (closestTerminal hT w r P v).val :=
    weightedDist_nonneg (posWeight_nonneg hw) _ _
  have hzero : T.weightedDist w x.val (closestTerminal hT w r P v).val = 0 :=
    le_antisymm hle hnonneg
  exact Subtype.ext ((hT.weightedDist_eq_zero_iff hw).mp hzero).symm

private lemma mem_uniquePath_of_isAncestor_trans (hT : T.IsTree) {r u v y : V}
    (huv : hT.IsAncestor r u v) (hvy : hT.IsAncestor r v y) :
    v ∈ (hT.uniquePath u y).support := by
  have hcat_left :
      (((hT.uniquePath r u).append (hT.uniquePath u v)).append (hT.uniquePath v y)).IsPath := by
    rw [hT.uniquePath_append_of_mem_support huv, hT.uniquePath_append_of_mem_support hvy]
    exact hT.uniquePath_isPath r y
  have hcat :
      ((hT.uniquePath r u).append ((hT.uniquePath u v).append (hT.uniquePath v y))).IsPath := by
    simpa only [Walk.append_assoc] using hcat_left
  have huvy : ((hT.uniquePath u v).append (hT.uniquePath v y)).IsPath := hcat.of_append_right
  rw [← hT.uniquePath_eq_of_isPath huvy, Walk.mem_support_append_iff]
  exact Or.inl (hT.uniquePath u v).end_mem_support

/-- Tie-consistency of `closestTerminal`: if `v` lies in the rooted subtree `T_u` and
`f(u) ∈ T_v`, then `f(v) = f(u)`. -/
theorem closestTerminal_eq_of_isAncestor [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) (P : Set V) [LinearOrder ↥P]
    {u v : ↥(terminalBearingSet hT r P)} (hv : v.val ∈ hT.sector r u.val)
    (hfu : (closestTerminal hT w r P u).val ∈ hT.sector r v.val) :
    closestTerminal hT w r P v = closestTerminal hT w r P u := by
  set x := closestTerminal hT w r P u
  set y := closestTerminal hT w r P v
  have hy_sec_v : y.val ∈ hT.sector r v.val := closestTerminal_mem_sector hT w r P v
  have hy_sec_u : y.val ∈ hT.sector r u.val := hT.isAncestor_trans hv hy_sec_v
  have hadd_x : T.weightedDist w u.val v.val + T.weightedDist w v.val x.val =
      T.weightedDist w u.val x.val :=
    hT.weightedDist_add_eq_of_mem_uniquePath (posWeight_nonneg hw)
      (mem_uniquePath_of_isAncestor_trans hT hv hfu)
  have hadd_y : T.weightedDist w u.val v.val + T.weightedDist w v.val y.val =
      T.weightedDist w u.val y.val :=
    hT.weightedDist_add_eq_of_mem_uniquePath (posWeight_nonneg hw)
      (mem_uniquePath_of_isAncestor_trans hT hv hy_sec_v)
  have hdu : T.weightedDist w u.val x.val ≤ T.weightedDist w u.val y.val :=
    closestTerminal_dist_le hT w r P u hy_sec_u
  have hdv : T.weightedDist w v.val y.val ≤ T.weightedDist w v.val x.val :=
    closestTerminal_dist_le hT w r P v hfu
  have hdv_eq : T.weightedDist w v.val y.val = T.weightedDist w v.val x.val := by linarith
  have hdu_eq : T.weightedDist w u.val y.val = T.weightedDist w u.val x.val := by linarith
  have hxy : x ≤ y := closestTerminal_le_of_dist_eq hT w r P u hy_sec_u hdu_eq
  have hyx : y ≤ x := closestTerminal_le_of_dist_eq hT w r P v hfu hdv_eq.symm
  exact le_antisymm hyx hxy

end ClosestTerminalSelection

/-! ### 2. Top-Down Representative Assignment and Quotient Tree -/

section TopDownAssignment

variable {V : Type*} {T : SimpleGraph V}

/-- Top-down threshold assignment `φ : V⁺ → P`: sets `φ(r) = r`, and for `v ≠ r` with parent
`u = π(v)`, keeps `φ(u)` when `d_{T, w}(v, φ(u)) ≤ 3 * d_{T, w}(v, f(v))` and otherwise resets
to `f(v)`. -/
noncomputable def steinerAssignment [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V)
    {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] (v : ↥(terminalBearingSet hT r P)) : ↥P := by
  classical
  exact if hv : v.val = r then ⟨r, hr⟩
  else
    let u : ↥(terminalBearingSet hT r P) :=
      ⟨hT.treeParent r v.val, treeParent_mem_terminalBearingSet hT v.property hv⟩
    let φu := steinerAssignment hT w r hr u
    if T.weightedDist w v.val φu.val ≤
        3 * T.weightedDist w v.val (closestTerminal hT w r P v).val then
      φu
    else
      closestTerminal hT w r P v
termination_by T.vertexLength r v.val
decreasing_by
  have hlen := hT.vertexLength_treeParent_add_one hv
  omega

@[simp]
lemma steinerAssignment_root [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V)
    {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] :
    steinerAssignment hT w r hr ⟨r, root_mem_terminalBearingSet hT hr⟩ = ⟨r, hr⟩ := by
  rw [steinerAssignment]
  simp

lemma steinerAssignment_ne_root [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V)
    {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    {v : ↥(terminalBearingSet hT r P)} (hv : v.val ≠ r) :
    steinerAssignment hT w r hr v =
      @ite _ (T.weightedDist w v.val
        (steinerAssignment hT w r hr
          ⟨hT.treeParent r v.val, treeParent_mem_terminalBearingSet hT v.property hv⟩).val ≤
        3 * T.weightedDist w v.val (closestTerminal hT w r P v).val)
        (Classical.propDecidable _)
        (steinerAssignment hT w r hr
          ⟨hT.treeParent r v.val, treeParent_mem_terminalBearingSet hT v.property hv⟩)
        (closestTerminal hT w r P v) := by
  conv_lhs => rw [steinerAssignment]
  simp [hv]

/-- Every terminal `x ∈ P` is a fixed point of `steinerAssignment`: `φ(x) = x`. -/
@[simp]
theorem steinerAssignment_mem_terminal [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] (x : ↥P) :
    steinerAssignment hT w r hr ⟨x.val, subset_terminalBearingSet hT r P x.property⟩ = x := by
  by_cases hxr : x.val = r
  · have hx_eq : x = ⟨r, hr⟩ := Subtype.ext hxr
    subst hx_eq
    exact steinerAssignment_root hT w r hr
  · rw [steinerAssignment_ne_root hT w r hr hxr]
    have hfx : closestTerminal hT w r P ⟨x.val, subset_terminalBearingSet hT r P x.property⟩ = x :=
      closestTerminal_mem_terminal hT hw r x
    rw [hfx, weightedDist_self (posWeight_nonneg hw), mul_zero]
    set φu := steinerAssignment hT w r hr
      ⟨hT.treeParent r x.val, treeParent_mem_terminalBearingSet hT
        (subset_terminalBearingSet hT r P x.property) hxr⟩
    by_cases hφ : φu = x
    · rw [hφ, weightedDist_self (posWeight_nonneg hw)]
      simp
    · have hpos : 0 < T.weightedDist w x.val φu.val :=
        hT.weightedDist_pos_of_ne hw (fun heq ↦ hφ (Subtype.ext heq.symm))
      split_ifs with hle
      · exact False.elim ((not_le_of_gt hpos) hle)
      · rfl

/-- Every `v ∈ V⁺` satisfies the `3`-factor radius bound
`d_{T, w}(v, φ(v)) ≤ 3 d_{T, w}(v, f(v))`. -/
theorem weightedDist_steinerAssignment_le [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    (v : ↥(terminalBearingSet hT r P)) :
    T.weightedDist w v.val (steinerAssignment hT w r hr v).val ≤
      3 * T.weightedDist w v.val (closestTerminal hT w r P v).val := by
  by_cases hv : v.val = r
  · have hv_eq : v = ⟨r, root_mem_terminalBearingSet hT hr⟩ := Subtype.ext hv
    subst hv_eq
    rw [steinerAssignment_root, weightedDist_self (posWeight_nonneg hw)]
    exact mul_nonneg (by norm_num) (weightedDist_nonneg (posWeight_nonneg hw) _ _)
  · rw [steinerAssignment_ne_root hT w r hr hv]
    split_ifs with hkeep
    · exact hkeep
    · have hnonneg : 0 ≤ T.weightedDist w v.val (closestTerminal hT w r P v).val :=
        weightedDist_nonneg (posWeight_nonneg hw) _ _
      linarith

private lemma steinerAssignment_eq_along_path [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    {u' : ↥(terminalBearingSet hT r P)} {x : ↥P}
    (hφu : steinerAssignment hT w r hr u' = x) (hfu : closestTerminal hT w r P u' = x) :
    ∀ n : ℕ, ∀ z : ↥(terminalBearingSet hT r P),
      T.vertexLength r z.val - T.vertexLength r u'.val = n →
      hT.IsAncestor r u'.val z.val → hT.IsAncestor r z.val x.val →
      steinerAssignment hT w r hr z = x := by
  intro n
  induction n with
  | zero =>
    intro z hlen huz hzx
    have hle : T.vertexLength r u'.val ≤ T.vertexLength r z.val :=
      hT.vertexLength_le_of_isAncestor huz
    have heq_len : T.vertexLength r u'.val = T.vertexLength r z.val := by omega
    have heq : u'.val = z.val := by
      by_contra hne
      have hlt := hT.vertexLength_lt_of_isAncestor_ne huz hne
      omega
    exact (congrArg (steinerAssignment hT w r hr) (Subtype.ext heq).symm).trans hφu
  | succ n ih =>
    intro z hlen huz hzx
    have hle : T.vertexLength r u'.val ≤ T.vertexLength r z.val :=
      hT.vertexLength_le_of_isAncestor huz
    have huz_ne : u'.val ≠ z.val := fun h ↦ by rw [h] at hlen; omega
    have hzr : z.val ≠ r := fun h ↦ by
      rw [h, vertexLength_self] at hle
      have h0 : T.vertexLength r u'.val = 0 := Nat.eq_zero_of_le_zero hle
      have hur : u'.val = r := hT.vertexLength_eq_zero_iff.mp h0
      exact huz_ne (hur.trans h.symm)
    have hpar_anc : hT.IsAncestor r u'.val (hT.treeParent r z.val) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp huz with heq | hpar
      · exact False.elim (huz_ne heq)
      · exact hpar
    have hpar_x : hT.IsAncestor r (hT.treeParent r z.val) x.val :=
      hT.isAncestor_trans (hT.treeParent_isAncestor hzr) hzx
    set p : ↥(terminalBearingSet hT r P) :=
      ⟨hT.treeParent r z.val, treeParent_mem_terminalBearingSet hT z.property hzr⟩
    have hlen_p : T.vertexLength r p.val - T.vertexLength r u'.val = n := by
      have h1 := hT.vertexLength_treeParent_add_one hzr
      change T.vertexLength r (hT.treeParent r z.val) - T.vertexLength r u'.val = n
      omega
    have hφp : steinerAssignment hT w r hr p = x := ih p hlen_p hpar_anc hpar_x
    have hfz : closestTerminal hT w r P z = x := by
      rw [← hfu]
      exact closestTerminal_eq_of_isAncestor hT hw r P huz (by simpa [hfu] using hzx)
    rw [steinerAssignment_ne_root hT w r hr hzr]
    split_ifs
    · exact hφp
    · exact hfz

private lemma reachable_fiber_from_ancestor [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    {u' : ↥(terminalBearingSet hT r P)} {x : ↥P}
    (hφu : steinerAssignment hT w r hr u' = x) (hfu : closestTerminal hT w r P u' = x) :
    ∀ n : ℕ, ∀ z : ↥(terminalBearingSet hT r P),
      (hlen : T.vertexLength r z.val - T.vertexLength r u'.val = n) →
      (huz : hT.IsAncestor r u'.val z.val) → (hzx : hT.IsAncestor r z.val x.val) →
      ((T.induce (terminalBearingSet hT r P)).induce
        {v | steinerAssignment hT w r hr v = x}).Reachable
        ⟨u', hφu⟩
        ⟨z, steinerAssignment_eq_along_path hT hw r hr hφu hfu n z hlen huz hzx⟩ := by
  intro n
  induction n with
  | zero =>
    intro z hlen huz hzx
    have hle : T.vertexLength r u'.val ≤ T.vertexLength r z.val :=
      hT.vertexLength_le_of_isAncestor huz
    have heq : u' = z := Subtype.ext (by
      by_contra hne
      have hlt := hT.vertexLength_lt_of_isAncestor_ne huz hne
      omega)
    subst heq
    exact Reachable.refl _
  | succ n ih =>
    intro z hlen huz hzx
    have hle : T.vertexLength r u'.val ≤ T.vertexLength r z.val :=
      hT.vertexLength_le_of_isAncestor huz
    have huz_ne : u'.val ≠ z.val := fun h ↦ by rw [h] at hlen; omega
    have hzr : z.val ≠ r := fun h ↦ by
      rw [h, vertexLength_self] at hle
      have h0 : T.vertexLength r u'.val = 0 := Nat.eq_zero_of_le_zero hle
      exact huz_ne ((hT.vertexLength_eq_zero_iff.mp h0).trans h.symm)
    have hpar_anc : hT.IsAncestor r u'.val (hT.treeParent r z.val) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp huz with heq | hpar
      · exact False.elim (huz_ne heq)
      · exact hpar
    have hpar_x : hT.IsAncestor r (hT.treeParent r z.val) x.val :=
      hT.isAncestor_trans (hT.treeParent_isAncestor hzr) hzx
    set p : ↥(terminalBearingSet hT r P) :=
      ⟨hT.treeParent r z.val, treeParent_mem_terminalBearingSet hT z.property hzr⟩
    have hlen_p : T.vertexLength r p.val - T.vertexLength r u'.val = n := by
      have h1 := hT.vertexLength_treeParent_add_one hzr
      change T.vertexLength r (hT.treeParent r z.val) - T.vertexLength r u'.val = n
      omega
    have hreach := ih p hlen_p hpar_anc hpar_x
    have hadj : ((T.induce (terminalBearingSet hT r P)).induce
        {v | steinerAssignment hT w r hr v = x}).Adj
        ⟨p, steinerAssignment_eq_along_path hT hw r hr hφu hfu n p hlen_p hpar_anc hpar_x⟩
        ⟨z, steinerAssignment_eq_along_path hT hw r hr hφu hfu (n + 1) z hlen huz hzx⟩ :=
      hT.adj_treeParent hzr
    exact hreach.trans (Adj.reachable hadj)

private lemma reachable_fiber_to_terminal [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] (x : ↥P) :
    ∀ n : ℕ, ∀ v : ↥(terminalBearingSet hT r P),
      T.vertexLength r v.val = n →
      (hv : steinerAssignment hT w r hr v = x) →
      ((T.induce (terminalBearingSet hT r P)).induce
        {w₀ | steinerAssignment hT w r hr w₀ = x}).Reachable
        ⟨v, hv⟩
        ⟨⟨x.val, subset_terminalBearingSet hT r P x.property⟩,
          steinerAssignment_mem_terminal hT hw r hr x⟩ := by
  intro n
  induction n with
  | zero =>
    intro v hlen hv
    have hvr : v.val = r := hT.vertexLength_eq_zero_iff.mp hlen
    have hv_eq : v = ⟨r, root_mem_terminalBearingSet hT hr⟩ := Subtype.ext hvr
    have hx_eq : x = ⟨r, hr⟩ := by
      rw [← hv, hv_eq, steinerAssignment_root]
    subst hx_eq
    have hv_x : v = ⟨r, subset_terminalBearingSet hT r P hr⟩ := Subtype.ext hvr
    subst hv_x
    exact Reachable.refl _
  | succ n ih =>
    intro v hlen hv
    have hvr : v.val ≠ r := fun h ↦ by rw [h, vertexLength_self] at hlen; omega
    set p : ↥(terminalBearingSet hT r P) :=
      ⟨hT.treeParent r v.val, treeParent_mem_terminalBearingSet hT v.property hvr⟩
    by_cases hp : steinerAssignment hT w r hr p = x
    · have hadj : ((T.induce (terminalBearingSet hT r P)).induce
          {w₀ | steinerAssignment hT w r hr w₀ = x}).Adj ⟨v, hv⟩ ⟨p, hp⟩ :=
        (hT.adj_treeParent hvr).symm
      have hlen_p : T.vertexLength r p.val = n := by
        have h1 := hT.vertexLength_treeParent_add_one hvr
        change T.vertexLength r (hT.treeParent r v.val) = n
        omega
      exact (Adj.reachable hadj).trans (ih p hlen_p hp)
    · have hfv : closestTerminal hT w r P v = x := by
        have hdef := steinerAssignment_ne_root hT w r hr hvr (v := v)
        rw [hv] at hdef
        split_ifs at hdef with hkeep
        · exact False.elim (hp hdef.symm)
        · exact hdef.symm
      have hvx : hT.IsAncestor r v.val x.val := by
        have hmem := closestTerminal_mem_sector hT w r P v
        rw [hfv] at hmem
        exact hmem
      set xplus : ↥(terminalBearingSet hT r P) :=
        ⟨x.val, subset_terminalBearingSet hT r P x.property⟩
      exact reachable_fiber_from_ancestor hT hw r hr hv hfv
        (T.vertexLength r x.val - T.vertexLength r v.val) xplus rfl hvx (hT.isAncestor_refl r x.val)

/-- For every terminal `x : ↥P`, the fiber `φ⁻¹(x)` induces a connected subgraph of `T⁺`. -/
theorem connected_fiber_steinerAssignment [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] (x : ↥P) :
    ((T.induce (terminalBearingSet hT r P)).induce
      {v | steinerAssignment hT w r hr v = x}).Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ?_ }
  · have hu := reachable_fiber_to_terminal hT hw r hr x (T.vertexLength r u.val.val) u.val rfl
      u.property
    have hv := reachable_fiber_to_terminal hT hw r hr x (T.vertexLength r v.val.val) v.val rfl
      v.property
    exact hu.trans hv.symm
  · exact ⟨⟨⟨x.val, subset_terminalBearingSet hT r P x.property⟩,
      steinerAssignment_mem_terminal hT hw r hr x⟩⟩

/-- Fiber-contraction graph `T'` on vertex set `↥P`: distinct terminals `x ≠ y` are adjacent iff
there exists an edge `{u, v}` of `T⁺` with `φ(u) = x` and `φ(v) = y`. -/
@[expose]
def steinerQuotientGraph [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V) {P : Set V}
    (hr : r ∈ P) [LinearOrder ↥P] : SimpleGraph ↥P where
  Adj x y := x ≠ y ∧ ∃ u v : ↥(terminalBearingSet hT r P),
    T.Adj u.val v.val ∧ steinerAssignment hT w r hr u = x ∧ steinerAssignment hT w r hr v = y
  symm := ⟨by
    rintro x y ⟨hne, u, v, hadj, hu, hv⟩
    exact ⟨hne.symm, v, u, hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
lemma steinerQuotientGraph_adj [Finite V] (hT : T.IsTree) (w : V → V → ℝ) (r : V) {P : Set V}
    (hr : r ∈ P) [LinearOrder ↥P] (x y : ↥P) :
    (steinerQuotientGraph hT w r hr).Adj x y ↔ x ≠ y ∧ ∃ u v : ↥(terminalBearingSet hT r P),
      T.Adj u.val v.val ∧ steinerAssignment hT w r hr u = x ∧ steinerAssignment hT w r hr v = y :=
  Iff.rfl

private lemma steinerQuotientGraph_reachable_of_walk [Finite V] (hT : T.IsTree) (w : V → V → ℝ)
    (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] :
    ∀ {u v : ↥(terminalBearingSet hT r P)},
      (T.induce (terminalBearingSet hT r P)).Walk u v →
      (steinerQuotientGraph hT w r hr).Reachable
        (steinerAssignment hT w r hr u) (steinerAssignment hT w r hr v)
  | _, _, .nil => Reachable.refl _
  | u, _, .cons (v := z) hadj q => by
    have hrest := steinerQuotientGraph_reachable_of_walk hT w r hr q
    by_cases heq : steinerAssignment hT w r hr u = steinerAssignment hT w r hr z
    · rwa [heq]
    · have hadj' : (steinerQuotientGraph hT w r hr).Adj
          (steinerAssignment hT w r hr u) (steinerAssignment hT w r hr z) :=
        ⟨heq, u, z, hadj, rfl, rfl⟩
      exact (Adj.reachable hadj').trans hrest

private lemma not_reachable_deleteEdge_of_adj {W : Type*} {G : SimpleGraph W}
    (hG : G.IsTree) {u v : W} (huv : G.Adj u v) :
    ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
  classical
  intro ⟨q⟩
  set p := (q.map (Hom.ofLE (G.deleteEdges_le {s(u, v)}))).toPath
  have hp_path : p.val.IsPath := p.property
  have hup : p.val = hG.uniquePath u v := hG.uniquePath_eq_of_isPath hp_path
  have hmem_e : s(u, v) ∈ p.val.edges := by
    have huniq : hG.uniquePath u v = Walk.cons huv Walk.nil :=
      (hG.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]))).symm
    rw [hup, huniq]
    simp
  have hsub : p.val.edges ⊆ (q.map (Hom.ofLE (G.deleteEdges_le {s(u, v)}))).edges :=
    Walk.edges_toPath_subset_edges _
  have hmem_map : s(u, v) ∈ (q.map (Hom.ofLE (G.deleteEdges_le {s(u, v)}))).edges := hsub hmem_e
  rw [Walk.edges_map, List.mem_map] at hmem_map
  obtain ⟨e, he_mem, he_eq⟩ := hmem_map
  have he_not : e ∉ ({s(u, v)} : Set (Sym2 W)) := by
    have hsub_e := q.edges_subset_edgeSet he_mem
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, deleteEdges_adj] at hsub_e
      exact hsub_e.2
  have he_eq' : e = s(u, v) := by
    simpa using he_eq
  exact he_not (by simp [he_eq'])

private lemma reachable_deleteEdge_of_fiber_walk [Finite V] (hT : T.IsTree) (w : V → V → ℝ)
    (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    {u v : ↥(terminalBearingSet hT r P)}
    (hx_ne : steinerAssignment hT w r hr u ≠ steinerAssignment hT w r hr v)
    (z : ↥P) :
    ∀ {a b : {w₀ : ↥(terminalBearingSet hT r P) | steinerAssignment hT w r hr w₀ = z}},
      ((T.induce (terminalBearingSet hT r P)).induce
        {w₀ | steinerAssignment hT w r hr w₀ = z}).Walk a b →
      ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable a.val b.val
  | _, _, .nil => Reachable.refl _
  | a, _, .cons (v := c) hadj q => by
    have hne_edge : s(a.val, c.val) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hau, hcv⟩ | ⟨hav, hcu⟩
      · have ha : steinerAssignment hT w r hr a.val = z := a.property
        have hc : steinerAssignment hT w r hr c.val = z := c.property
        rw [hau] at ha
        rw [hcv] at hc
        exact hx_ne (ha.trans hc.symm)
      · have ha : steinerAssignment hT w r hr a.val = z := a.property
        have hc : steinerAssignment hT w r hr c.val = z := c.property
        rw [hav] at ha
        rw [hcu] at hc
        exact hx_ne (hc.trans ha.symm)
    have hadj_del : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Adj
        a.val c.val := by
      rw [deleteEdges_adj]
      exact ⟨hadj, hne_edge⟩
    exact (Adj.reachable hadj_del).trans (reachable_deleteEdge_of_fiber_walk hT w r hr hx_ne z q)

private lemma bridge_transport_walk [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    {u v : ↥(terminalBearingSet hT r P)} (huv : T.Adj u.val v.val)
    (hne_xy : steinerAssignment hT w r hr u ≠ steinerAssignment hT w r hr v) :
    ∀ {y z : ↥P} (p : (steinerQuotientGraph hT w r hr).Walk y z),
      s(steinerAssignment hT w r hr u, steinerAssignment hT w r hr v) ∉ p.edges →
      (((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable u
        ⟨y.val, subset_terminalBearingSet hT r P y.property⟩ ↔
      ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable u
        ⟨z.val, subset_terminalBearingSet hT r P z.property⟩)
  | _, _, .nil, _ => Iff.rfl
  | y, z, .cons (v := m) hadj q, hedges => by
    have he_ne : s(y, m) ≠ s(steinerAssignment hT w r hr u, steinerAssignment hT w r hr v) := by
      intro heq
      apply hedges
      simp [heq]
    have hq_edges : s(steinerAssignment hT w r hr u, steinerAssignment hT w r hr v) ∉ q.edges :=
      fun hm ↦ hedges (by simp [hm])
    have ih := bridge_transport_walk hT hw r hr huv hne_xy q hq_edges
    obtain ⟨_, ui, vi, hadj_uv, hui, hvi⟩ := hadj
    have hdel_uv : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Adj ui vi := by
      rw [deleteEdges_adj]
      refine ⟨hadj_uv, fun heq ↦ he_ne ?_⟩
      simp only [Set.mem_singleton_iff] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
      · rw [← hui, ← hvi, hu1, hv1]
      · rw [← hui, ← hvi, hu1, hv1, Sym2.eq_swap]
    have hconn_y := (connected_fiber_steinerAssignment hT hw r hr y).preconnected
      ⟨ui, hui⟩
      ⟨⟨y.val, subset_terminalBearingSet hT r P y.property⟩,
        steinerAssignment_mem_terminal hT hw r hr y⟩
    have hconn_m := (connected_fiber_steinerAssignment hT hw r hr m).preconnected
      ⟨vi, hvi⟩
      ⟨⟨m.val, subset_terminalBearingSet hT r P m.property⟩,
        steinerAssignment_mem_terminal hT hw r hr m⟩
    have hy_ui : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable
        ui ⟨y.val, subset_terminalBearingSet hT r P y.property⟩ := by
      obtain ⟨wy⟩ := hconn_y
      exact reachable_deleteEdge_of_fiber_walk hT w r hr hne_xy y wy
    have hm_vi : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable
        vi ⟨m.val, subset_terminalBearingSet hT r P m.property⟩ := by
      obtain ⟨wm⟩ := hconn_m
      exact reachable_deleteEdge_of_fiber_walk hT w r hr hne_xy m wm
    have hstep : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable u
        ⟨y.val, subset_terminalBearingSet hT r P y.property⟩ ↔
        ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable u
        ⟨m.val, subset_terminalBearingSet hT r P m.property⟩ := by
      constructor
      · intro h
        exact ((h.trans hy_ui.symm).trans (Adj.reachable hdel_uv)).trans hm_vi
      · intro h
        exact ((h.trans hm_vi.symm).trans (Adj.reachable hdel_uv.symm)).trans hy_ui
    exact hstep.trans ih

/-- The fiber-contraction graph `T'` on `↥P` is a finite tree. -/
theorem isTree_steinerQuotientGraph [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] :
    (steinerQuotientGraph hT w r hr).IsTree := by
  have hTp := isTree_induce_terminalBearingSet hT hr
  refine { connected := { preconnected := fun x y ↦ ?_, nonempty := ?_ }, isAcyclic := ?_ }
  · set xp : ↥(terminalBearingSet hT r P) := ⟨x.val, subset_terminalBearingSet hT r P x.property⟩
    set yp : ↥(terminalBearingSet hT r P) := ⟨y.val, subset_terminalBearingSet hT r P y.property⟩
    obtain ⟨wxy⟩ := hTp.connected xp yp
    have hreach := steinerQuotientGraph_reachable_of_walk hT w r hr wxy
    rwa [steinerAssignment_mem_terminal hT hw r hr x,
      steinerAssignment_mem_terminal hT hw r hr y] at hreach
  · exact ⟨⟨r, hr⟩⟩
  · intro x c hc
    have hlen := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ y _ hadj p =>
      have hp_edges : s(x, y) ∉ p.edges := by
        have hnd := hc.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      obtain ⟨hne_xy, u, v, huv, rfl, rfl⟩ := hadj
      have hiff := bridge_transport_walk hT hw r hr huv hne_xy p hp_edges
      have hx_reach : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable u
          ⟨(steinerAssignment hT w r hr u).val,
            subset_terminalBearingSet hT r P (steinerAssignment hT w r hr u).property⟩ := by
        obtain ⟨wu⟩ := (connected_fiber_steinerAssignment hT hw r hr
          (steinerAssignment hT w r hr u)).preconnected
          ⟨u, rfl⟩
          ⟨⟨(steinerAssignment hT w r hr u).val,
            subset_terminalBearingSet hT r P (steinerAssignment hT w r hr u).property⟩,
            steinerAssignment_mem_terminal hT hw r hr _⟩
        exact reachable_deleteEdge_of_fiber_walk hT w r hr hne_xy _ wu
      have hy_reach : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable u
          ⟨(steinerAssignment hT w r hr v).val,
            subset_terminalBearingSet hT r P (steinerAssignment hT w r hr v).property⟩ :=
        hiff.mpr hx_reach
      have hv_reach : ((T.induce (terminalBearingSet hT r P)).deleteEdges {s(u, v)}).Reachable
          v ⟨(steinerAssignment hT w r hr v).val,
            subset_terminalBearingSet hT r P (steinerAssignment hT w r hr v).property⟩ := by
        obtain ⟨wv⟩ := (connected_fiber_steinerAssignment hT hw r hr
          (steinerAssignment hT w r hr v)).preconnected
          ⟨v, rfl⟩
          ⟨⟨(steinerAssignment hT w r hr v).val,
            subset_terminalBearingSet hT r P (steinerAssignment hT w r hr v).property⟩,
            steinerAssignment_mem_terminal hT hw r hr _⟩
        exact reachable_deleteEdge_of_fiber_walk hT w r hr hne_xy _ wv
      exact not_reachable_deleteEdge_of_adj hTp huv (hy_reach.trans hv_reach.symm)

/-- The restricted tree distance `w'(x, y) = T.weightedDist w x.val y.val` is a positive symmetric
edge weight on `steinerQuotientGraph`. -/
theorem isPosEdgeWeight_steinerQuotientGraph [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P] :
    (steinerQuotientGraph hT w r hr).IsPosEdgeWeight
      (fun x y ↦ T.weightedDist w x.val y.val) := by
  refine ⟨fun x y hadj ↦ ?_, fun x y ↦ weightedDist_symm hw.symm x.val y.val⟩
  exact hT.weightedDist_pos_of_ne hw (fun h ↦ hadj.1 (Subtype.ext h))

end TopDownAssignment

/-! ### 3. The Distortion-8 Bound and Main Theorem -/

section DistortionBound

variable {V : Type*} {T : SimpleGraph V}

private lemma walk_cons_of_ne {W : Type*} {G : SimpleGraph W} {u v : W}
    (hne : u ≠ v) (p : G.Walk u v) :
    ∃ (c : W) (hadj : G.Adj u c) (q : G.Walk c v), p = Walk.cons hadj q := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons h q => exact ⟨_, h, q, rfl⟩

private lemma downward_bound_aux [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    (x : ↥P) :
    ∀ k : ℕ, ∀ u₀ b : ↥(terminalBearingSet hT r P),
      T.vertexLength r x.val - T.vertexLength r b.val = k →
      hT.IsAncestor r u₀.val b.val →
      hT.IsAncestor r b.val x.val →
      steinerAssignment hT w r hr b = steinerAssignment hT w r hr u₀ →
      (steinerQuotientGraph hT w r hr).weightedDist
        (fun a b ↦ T.weightedDist w a.val b.val) (steinerAssignment hT w r hr u₀) x ≤
        2 * T.weightedDist w u₀.val (steinerAssignment hT w r hr u₀).val +
        2 * T.weightedDist w u₀.val b.val +
        2 * T.weightedDist w b.val x.val := by
  intro k
  induction k with
  | zero =>
    intro u₀ b hk hub hbx hphi
    have hle : T.vertexLength r b.val ≤ T.vertexLength r x.val :=
      hT.vertexLength_le_of_isAncestor hbx
    have hbx_eq : b.val = x.val := by
      by_contra hne
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hbx hne
      omega
    have hb_x : b = ⟨x.val, subset_terminalBearingSet hT r P x.property⟩ := Subtype.ext hbx_eq
    have hφu : steinerAssignment hT w r hr u₀ = x := by
      rw [← hphi, hb_x, steinerAssignment_mem_terminal hT hw r hr x]
    have hw' := posWeight_nonneg (isPosEdgeWeight_steinerQuotientGraph hT hw r hr)
    rw [hφu, weightedDist_self hw']
    have h1 := weightedDist_nonneg (posWeight_nonneg hw)
      u₀.val (steinerAssignment hT w r hr u₀).val
    rw [hφu] at h1
    have h2 := weightedDist_nonneg (posWeight_nonneg hw) u₀.val b.val
    have h3 := weightedDist_nonneg (posWeight_nonneg hw) b.val x.val
    linarith
  | succ k ih =>
    intro u₀ b hk hub hbx hphi
    have hle : T.vertexLength r b.val ≤ T.vertexLength r x.val :=
      hT.vertexLength_le_of_isAncestor hbx
    have hbx_ne : b.val ≠ x.val := fun h ↦ by rw [h] at hk; omega
    obtain ⟨c, hbc, q, hpath_eq⟩ := walk_cons_of_ne hbx_ne (hT.uniquePath b.val x.val)
    have hc_supp : c ∈ (hT.uniquePath b.val x.val).support := by
      rw [hpath_eq]
      simp
    have hbc_cx := isAncestor_both_of_mem_uniquePath hT hbx hc_supp
    have hc_mem : c ∈ terminalBearingSet hT r P :=
      mem_terminalBearingSet_of_isAncestor hT hbc_cx.2
        (subset_terminalBearingSet hT r P x.property)
    set cplus : ↥(terminalBearingSet hT r P) := ⟨c, hc_mem⟩
    have huc : hT.IsAncestor r u₀.val c := hT.isAncestor_trans hub hbc_cx.1
    have hchild : hT.IsChild r b.val c := ⟨hbc, hbc_cx.1⟩
    have hcr : c ≠ r := hchild.ne_root
    have hpar : hT.treeParent r c = b.val := hT.isAncestor_treeParent_of_isChild hchild
    have hlen_c : T.vertexLength r x.val - T.vertexLength r c = k := by
      have hlen_bc := hchild.vertexLength_eq
      omega
    have hd_uc : T.weightedDist w u₀.val b.val + T.weightedDist w b.val c =
        T.weightedDist w u₀.val c :=
      hT.weightedDist_add_eq_of_mem_uniquePath (posWeight_nonneg hw)
        (mem_uniquePath_of_isAncestor_trans hT hub hbc_cx.1)
    have hd_bx : T.weightedDist w b.val c + T.weightedDist w c x.val =
        T.weightedDist w b.val x.val :=
      hT.weightedDist_add_eq_of_mem_uniquePath (posWeight_nonneg hw) hc_supp
    by_cases hφc : steinerAssignment hT w r hr cplus = steinerAssignment hT w r hr b
    · have hih := ih u₀ cplus hlen_c huc hbc_cx.2 (hφc.trans hphi)
      linarith
    · have hT'_tree := isTree_steinerQuotientGraph hT hw r hr
      have hw'_pos := isPosEdgeWeight_steinerQuotientGraph hT hw r hr
      have hadj' : (steinerQuotientGraph hT w r hr).Adj
          (steinerAssignment hT w r hr u₀) (steinerAssignment hT w r hr cplus) := by
        refine ⟨fun heq ↦ hφc (heq.symm.trans hphi.symm), b, cplus, hbc, hphi, rfl⟩
      have hkeep_fail :
          ¬ T.weightedDist w c (steinerAssignment hT w r hr b).val ≤
            3 * T.weightedDist w c (closestTerminal hT w r P cplus).val ∧
          steinerAssignment hT w r hr cplus = closestTerminal hT w r P cplus := by
        have hb_eq : (⟨hT.treeParent r c, treeParent_mem_terminalBearingSet hT hc_mem hcr⟩ :
            ↥(terminalBearingSet hT r P)) = b := Subtype.ext hpar
        have hdef := steinerAssignment_ne_root hT w r hr hcr (v := cplus)
        dsimp only [cplus] at hdef
        rw [hb_eq] at hdef
        split_ifs at hdef with hcond
        · exact False.elim (hφc hdef)
        · exact ⟨hcond, hdef⟩
      have hR_bound : 3 * T.weightedDist w c (steinerAssignment hT w r hr cplus).val ≤
          T.weightedDist w u₀.val b.val + T.weightedDist w b.val c +
          T.weightedDist w u₀.val (steinerAssignment hT w r hr u₀).val := by
        have hlt : 3 * T.weightedDist w c (steinerAssignment hT w r hr cplus).val <
            T.weightedDist w c (steinerAssignment hT w r hr u₀).val := by
          rw [hkeep_fail.2, ← hphi]
          exact lt_of_not_ge hkeep_fail.1
        have htri := weightedDist_triangle hT.connected (posWeight_nonneg hw) c u₀.val
          (steinerAssignment hT w r hr u₀).val
        have hsym : T.weightedDist w c u₀.val = T.weightedDist w u₀.val c :=
          weightedDist_symm hw.symm _ _
        linarith
      have hstep_T' : (steinerQuotientGraph hT w r hr).weightedDist
          (fun a b ↦ T.weightedDist w a.val b.val)
          (steinerAssignment hT w r hr u₀) (steinerAssignment hT w r hr cplus) ≤
          T.weightedDist w (steinerAssignment hT w r hr u₀).val
            (steinerAssignment hT w r hr cplus).val :=
        weightedDist_adj_le (posWeight_nonneg hw'_pos) hadj'
      have htri_step : T.weightedDist w (steinerAssignment hT w r hr u₀).val
          (steinerAssignment hT w r hr cplus).val ≤
          T.weightedDist w u₀.val (steinerAssignment hT w r hr u₀).val +
          T.weightedDist w u₀.val c +
          T.weightedDist w c (steinerAssignment hT w r hr cplus).val := by
        have h1 := weightedDist_triangle hT.connected (posWeight_nonneg hw)
          (steinerAssignment hT w r hr u₀).val u₀.val (steinerAssignment hT w r hr cplus).val
        have h2 := weightedDist_triangle hT.connected (posWeight_nonneg hw)
          u₀.val c (steinerAssignment hT w r hr cplus).val
        have hsym : T.weightedDist w (steinerAssignment hT w r hr u₀).val u₀.val =
            T.weightedDist w u₀.val (steinerAssignment hT w r hr u₀).val :=
          weightedDist_symm hw.symm _ _
        linarith
      have hih := ih cplus cplus hlen_c (hT.isAncestor_refl r c) hbc_cx.2 rfl
      rw [weightedDist_self (posWeight_nonneg hw)] at hih
      have htri_T' := weightedDist_triangle hT'_tree.connected (posWeight_nonneg hw'_pos)
        (steinerAssignment hT w r hr u₀) (steinerAssignment hT w r hr cplus) x
      linarith

/-- **Downward-Path Distortion Bound**: for every `a ∈ V⁺` and every terminal `x ∈ T_a ∩ P`,
`d_{T', w'}(φ(a), x) ≤ 2 (d_{T, w}(a, φ(a)) + d_{T, w}(a, x))`. -/
theorem weightedDist_steinerQuotientGraph_le_downward [Finite V] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (r : V) {P : Set V} (hr : r ∈ P) [LinearOrder ↥P]
    (a : ↥(terminalBearingSet hT r P)) {x : ↥P} (hx : x.val ∈ hT.sector r a.val) :
    (steinerQuotientGraph hT w r hr).weightedDist
      (fun u v ↦ T.weightedDist w u.val v.val) (steinerAssignment hT w r hr a) x ≤
      2 * (T.weightedDist w a.val (steinerAssignment hT w r hr a).val +
        T.weightedDist w a.val x.val) := by
  have h := downward_bound_aux hT hw r hr x (T.vertexLength r x.val - T.vertexLength r a.val)
    a a rfl (hT.isAncestor_refl r a.val) hx rfl
  rw [weightedDist_self (posWeight_nonneg hw)] at h
  linarith

private lemma weightedDist_le_weightedDist_of_weight_eq {P : Set V} {T' : SimpleGraph ↥P}
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (hT : T.IsTree)
    {x y : ↥P} (p : T'.Walk x y) :
    T.weightedDist w x.val y.val ≤ p.weight (fun a b ↦ T.weightedDist w a.val b.val) := by
  induction p with
  | nil =>
    rw [Walk.weight_nil, weightedDist_self (posWeight_nonneg hw)]
  | @cons a b c _ q ih =>
    rw [Walk.weight_cons]
    have htri := weightedDist_triangle hT.connected (posWeight_nonneg hw) a.val b.val c.val
    linarith

/-- **Gupta's Steiner Point Removal Theorem** (SODA 2001): given a finite tree `T` on `V` with
positive symmetric edge weights `w` and a nonempty subset `P ⊆ V`, there exists a tree `T'` on
vertex set `↥P` such that weighting every edge `{x, y}` of `T'` by `d_{T, w}(x, y)` gives a
positive symmetric edge weight `w'` on `T'` satisfying
`d_{T, w}(x, y) ≤ d_{T', w'}(x, y) ≤ 8 d_{T, w}(x, y)` for all `x, y : ↥P`. -/
theorem exists_steinerRemoval_tree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    {P : Set V} (hP : P.Nonempty) :
    ∃ T' : SimpleGraph ↥P,
      T'.IsTree ∧
      T'.IsPosEdgeWeight (fun x y ↦ T.weightedDist w x.val y.val) ∧
      ∀ x y : ↥P,
        T.weightedDist w x.val y.val ≤
          T'.weightedDist (fun a b ↦ T.weightedDist w a.val b.val) x y ∧
        T'.weightedDist (fun a b ↦ T.weightedDist w a.val b.val) x y ≤
          8 * T.weightedDist w x.val y.val := by
  obtain ⟨r, hr⟩ := hP
  let _ : LinearOrder ↥P :=
    LinearOrder.lift' (Finite.equivFin ↥P) (Finite.equivFin ↥P).injective
  let T' := steinerQuotientGraph hT w r hr
  have hT'_tree := isTree_steinerQuotientGraph hT hw r hr
  have hw' := isPosEdgeWeight_steinerQuotientGraph hT hw r hr
  refine ⟨T', hT'_tree, hw', fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [hT'_tree.weightedDist_eq_uniquePath_weight (posWeight_nonneg hw') x y]
    exact weightedDist_le_weightedDist_of_weight_eq hw hT (hT'_tree.uniquePath x y)
  · set a := (hT.rootedTreeIndex r).lca x.val y.val
    have ha_supp : a ∈ (hT.uniquePath x.val y.val).support := mem_uniquePath_lca hT r x.val y.val
    have hax : hT.IsAncestor r a x.val := (isAncestor_iff_isAnc_rooted hT r a x.val).mpr
      ((hT.rootedTreeIndex r).isAnc_iff.mpr ⟨(hT.rootedTreeIndex r).depth x.val -
        (hT.rootedTreeIndex r).lcaDepth x.val y.val, by
        rw [← (hT.rootedTreeIndex r).ancAt_def, ← (hT.rootedTreeIndex r).lca_def]⟩)
    have hay : hT.IsAncestor r a y.val := (isAncestor_iff_isAnc_rooted hT r a y.val).mpr
      ((hT.rootedTreeIndex r).isAnc_iff.mpr ⟨(hT.rootedTreeIndex r).depth y.val -
        (hT.rootedTreeIndex r).lcaDepth x.val y.val, by
        rw [← (hT.rootedTreeIndex r).ancAt_def,
          ← (hT.rootedTreeIndex r).ancAt_lcaDepth x.val y.val,
          ← (hT.rootedTreeIndex r).lca_def]⟩)
    have ha_mem : a ∈ terminalBearingSet hT r P :=
      mem_terminalBearingSet_of_isAncestor hT hax (subset_terminalBearingSet hT r P x.property)
    set aplus : ↥(terminalBearingSet hT r P) := ⟨a, ha_mem⟩
    have hsplit : T.weightedDist w a x.val + T.weightedDist w a y.val =
        T.weightedDist w x.val y.val := by
      have hadd := hT.weightedDist_add_eq_of_mem_uniquePath (posWeight_nonneg hw) ha_supp
      rw [weightedDist_symm hw.symm x.val a] at hadd
      exact hadd
    have hfa_x : T.weightedDist w a (closestTerminal hT w r P aplus).val ≤
        T.weightedDist w a x.val :=
      closestTerminal_dist_le hT w r P aplus hax
    have hfa_y : T.weightedDist w a (closestTerminal hT w r P aplus).val ≤
        T.weightedDist w a y.val :=
      closestTerminal_dist_le hT w r P aplus hay
    have hφa_le := weightedDist_steinerAssignment_le hT hw r hr aplus
    have h2φa : 2 * T.weightedDist w a (steinerAssignment hT w r hr aplus).val ≤
        3 * T.weightedDist w x.val y.val := by
      linarith
    have hdx := weightedDist_steinerQuotientGraph_le_downward hT hw r hr aplus hax
    have hdy := weightedDist_steinerQuotientGraph_le_downward hT hw r hr aplus hay
    have htri := weightedDist_triangle hT'_tree.connected (posWeight_nonneg hw')
      x (steinerAssignment hT w r hr aplus) y
    have hsym_x : T'.weightedDist (fun u v ↦ T.weightedDist w u.val v.val)
        x (steinerAssignment hT w r hr aplus) =
        T'.weightedDist (fun u v ↦ T.weightedDist w u.val v.val)
          (steinerAssignment hT w r hr aplus) x :=
      weightedDist_symm hw'.symm _ _
    linarith

end DistortionBound

/-! ### 4. Concrete Witness -/

section Witness

/-- The three-leaf terminal subset `{1, 2, 3} ⊆ Fin 4` of the `4`-star centered at `0`. -/
@[expose]
def starFourLeaves : Set (Fin 4) :=
  {x : Fin 4 | x ≠ 0}

@[simp]
lemma mem_starFourLeaves_iff (x : Fin 4) : x ∈ starFourLeaves ↔ x ≠ 0 := Iff.rfl

/-- The `3`-path on `starFourLeaves` with edges `{1, 2}` and `{1, 3}`. -/
@[expose]
def threeLeafPathGraph : SimpleGraph ↥starFourLeaves where
  Adj x y := (x.val = 1 ∧ (y.val = 2 ∨ y.val = 3)) ∨ (y.val = 1 ∧ (x.val = 2 ∨ x.val = 3))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by rintro ⟨x, _⟩ (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) <;> omega⟩

@[simp]
lemma threeLeafPathGraph_adj (x y : ↥starFourLeaves) :
    threeLeafPathGraph.Adj x y ↔
      (x.val = 1 ∧ (y.val = 2 ∨ y.val = 3)) ∨ (y.val = 1 ∧ (x.val = 2 ∨ x.val = 3)) :=
  Iff.rfl

private lemma starFour_weightedDist_eq_two {x y : Fin 4} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) x y = 2 := by
  have htree : (SimpleGraph.starGraph (0 : Fin 4)).IsTree := SimpleGraph.isTree_starGraph 0
  have hadj1 : (SimpleGraph.starGraph (0 : Fin 4)).Adj x 0 := by simp [starGraph_adj, hx]
  have hadj2 : (SimpleGraph.starGraph (0 : Fin 4)).Adj 0 y := by simp [starGraph_adj, hy.symm]
  have hpath : (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [hx, hy.symm, hxy]
  have hpos : (SimpleGraph.starGraph (0 : Fin 4)).IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) :=
    SimpleGraph.isPosEdgeWeight_const _ zero_lt_one
  rw [htree.weightedDist_eq_uniquePath_weight (posWeight_nonneg hpos) x y,
    ← htree.uniquePath_eq_of_isPath hpath]
  simp only [Walk.weight_cons, Walk.weight_nil]
  norm_num

private lemma one_mem_starFourLeaves : (1 : Fin 4) ∈ starFourLeaves := by simp

private lemma two_mem_starFourLeaves : (2 : Fin 4) ∈ starFourLeaves := by simp

private lemma three_mem_starFourLeaves : (3 : Fin 4) ∈ starFourLeaves := by simp

private lemma threeLeafPathGraph_isTree : threeLeafPathGraph.IsTree := by
  have h_one_two : threeLeafPathGraph.Adj ⟨1, one_mem_starFourLeaves⟩
      ⟨2, two_mem_starFourLeaves⟩ := by simp
  have h_one_three : threeLeafPathGraph.Adj ⟨1, one_mem_starFourLeaves⟩
      ⟨3, three_mem_starFourLeaves⟩ := by simp
  have hconn : threeLeafPathGraph.Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨1, one_mem_starFourLeaves⟩⟩ }
    have hx_reach : threeLeafPathGraph.Reachable x ⟨1, one_mem_starFourLeaves⟩ := by
      rcases x with ⟨xv, hx⟩
      fin_cases xv
      · exact False.elim (hx rfl)
      · exact Reachable.refl _
      · exact Adj.reachable h_one_two.symm
      · exact Adj.reachable h_one_three.symm
    have hy_reach : threeLeafPathGraph.Reachable ⟨1, one_mem_starFourLeaves⟩ y := by
      rcases y with ⟨yv, hy⟩
      fin_cases yv
      · exact False.elim (hy rfl)
      · exact Reachable.refl _
      · exact Adj.reachable h_one_two
      · exact Adj.reachable h_one_three
    exact hx_reach.trans hy_reach
  refine { connected := hconn, isAcyclic := fun x c hc ↦ ?_ }
  have hlen := hc.three_le_length
  have hnd := hc.edges_nodup
  cases c with
  | nil => simp at hlen
  | @cons _ a _ hxa p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ b _ hab p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hbd p3 =>
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        rcases hxa with ⟨hx1, ha23⟩ | ⟨ha1, _⟩ <;>
          rcases hab with ⟨ha1', hb23⟩ | ⟨hb1, ha23'⟩ <;>
          rcases hbd with ⟨hb1', hd23⟩ | ⟨hd1, _⟩
        · rcases ha23 with h | h <;> rw [h] at ha1' <;> simp at ha1'
        · rcases ha23 with h | h <;> rw [h] at ha1' <;> simp at ha1'
        · have hxb : x = b := Subtype.ext (hx1.trans hb1.symm)
          apply hnd.1.1
          rw [hxb, Sym2.eq_swap]
        · have hxb : x = b := Subtype.ext (hx1.trans hb1.symm)
          apply hnd.1.1
          rw [hxb, Sym2.eq_swap]
        · rcases hb23 with h | h <;> rw [h] at hb1' <;> simp at hb1'
        · have had : a = d := Subtype.ext (ha1.trans hd1.symm)
          apply hnd.2.1.1
          rw [had, Sym2.eq_swap]
        · rcases ha23' with h | h <;> rw [ha1] at h <;> simp at h
        · rcases ha23' with h | h <;> rw [ha1] at h <;> simp at h

/-- Concrete three-leaf star witness: for the unit-weight `4`-star `T` centered at `0` and
`P = {1, 2, 3}`, the `3`-path `T'` on `P` with edges `{1, 2}` and `{1, 3}` weighted by
`w'(x, y) = d_{T, w}(x, y)` is a tree on `P` with positive symmetric edge weights satisfying
`d_{T, w}(x, y) ≤ d_{T', w'}(x, y) ≤ 2 d_{T, w}(x, y) ≤ 8 d_{T, w}(x, y)` for all
`x, y ∈ P`. -/
theorem starFour_threeLeafPath_distortion :
    threeLeafPathGraph.IsTree ∧
    threeLeafPathGraph.IsPosEdgeWeight (fun x y ↦
      (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) x.val y.val) ∧
    ∀ x y : ↥starFourLeaves,
      (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) x.val y.val ≤
        threeLeafPathGraph.weightedDist (fun a b ↦
          (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) a.val b.val)
          x y ∧
      threeLeafPathGraph.weightedDist (fun a b ↦
          (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) a.val b.val)
          x y ≤
        2 * (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) x.val y.val ∧
      2 * (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) x.val y.val ≤
        8 * (SimpleGraph.starGraph (0 : Fin 4)).weightedDist (fun _ _ ↦ (1 : ℝ)) x.val y.val := by
  set T := SimpleGraph.starGraph (0 : Fin 4)
  set w : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  have hT_tree : T.IsTree := SimpleGraph.isTree_starGraph 0
  have hw : T.IsPosEdgeWeight w := SimpleGraph.isPosEdgeWeight_const T zero_lt_one
  have hT'_tree : threeLeafPathGraph.IsTree := threeLeafPathGraph_isTree
  have hw' : threeLeafPathGraph.IsPosEdgeWeight (fun x y ↦ T.weightedDist w x.val y.val) := by
    refine ⟨fun x y hadj ↦ hT_tree.weightedDist_pos_of_ne hw ?_,
      fun x y ↦ weightedDist_symm hw.symm x.val y.val⟩
    rcases x with ⟨xv, hx⟩
    rcases y with ⟨yv, hy⟩
    fin_cases xv <;> fin_cases yv <;> simp_all
  refine ⟨hT'_tree, hw', fun x y ↦ ?_⟩
  have hlow : T.weightedDist w x.val y.val ≤
      threeLeafPathGraph.weightedDist (fun a b ↦ T.weightedDist w a.val b.val) x y := by
    rw [hT'_tree.weightedDist_eq_uniquePath_weight (posWeight_nonneg hw') x y]
    exact weightedDist_le_weightedDist_of_weight_eq hw hT_tree (hT'_tree.uniquePath x y)
  have hnonneg : 0 ≤ T.weightedDist w x.val y.val :=
    weightedDist_nonneg (posWeight_nonneg hw) x.val y.val
  have h28 : 2 * T.weightedDist w x.val y.val ≤ 8 * T.weightedDist w x.val y.val := by linarith
  refine ⟨hlow, ?_, h28⟩
  set w' : ↥starFourLeaves → ↥starFourLeaves → ℝ := fun a b ↦ T.weightedDist w a.val b.val
  have h_one_two : threeLeafPathGraph.Adj ⟨1, one_mem_starFourLeaves⟩
      ⟨2, two_mem_starFourLeaves⟩ := by simp
  have h_one_three : threeLeafPathGraph.Adj ⟨1, one_mem_starFourLeaves⟩
      ⟨3, three_mem_starFourLeaves⟩ := by simp
  have h_cases : ∀ z : ↥starFourLeaves,
      z = ⟨1, one_mem_starFourLeaves⟩ ∨ z = ⟨2, two_mem_starFourLeaves⟩ ∨
      z = ⟨3, three_mem_starFourLeaves⟩ := by
    rintro ⟨zv, hz⟩
    fin_cases zv
    · exact False.elim (hz rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases h_cases x with rfl | rfl | rfl <;> rcases h_cases y with rfl | rfl | rfl
  · simp [weightedDist_self (posWeight_nonneg hw'), weightedDist_self (posWeight_nonneg hw)]
  · rw [hT'_tree.weightedDist_adj hw' h_one_two]
    have hd : T.weightedDist w 1 2 = 2 :=
      starFour_weightedDist_eq_two one_mem_starFourLeaves two_mem_starFourLeaves (by decide)
    dsimp only [w']
    linarith
  · rw [hT'_tree.weightedDist_adj hw' h_one_three]
    have hd : T.weightedDist w 1 3 = 2 :=
      starFour_weightedDist_eq_two one_mem_starFourLeaves three_mem_starFourLeaves (by decide)
    dsimp only [w']
    linarith
  · rw [hT'_tree.weightedDist_adj hw' h_one_two.symm]
    have hd : T.weightedDist w 2 1 = 2 :=
      starFour_weightedDist_eq_two two_mem_starFourLeaves one_mem_starFourLeaves (by decide)
    dsimp only [w']
    linarith
  · simp [weightedDist_self (posWeight_nonneg hw'), weightedDist_self (posWeight_nonneg hw)]
  · have htri := weightedDist_triangle hT'_tree.connected (posWeight_nonneg hw')
      ⟨2, two_mem_starFourLeaves⟩ ⟨1, one_mem_starFourLeaves⟩ ⟨3, three_mem_starFourLeaves⟩
    rw [hT'_tree.weightedDist_adj hw' h_one_two.symm,
      hT'_tree.weightedDist_adj hw' h_one_three] at htri
    have h21 : w' ⟨2, two_mem_starFourLeaves⟩ ⟨1, one_mem_starFourLeaves⟩ = 2 :=
      starFour_weightedDist_eq_two two_mem_starFourLeaves one_mem_starFourLeaves (by decide)
    have h13 : w' ⟨1, one_mem_starFourLeaves⟩ ⟨3, three_mem_starFourLeaves⟩ = 2 :=
      starFour_weightedDist_eq_two one_mem_starFourLeaves three_mem_starFourLeaves (by decide)
    have h23 : T.weightedDist w 2 3 = 2 :=
      starFour_weightedDist_eq_two two_mem_starFourLeaves three_mem_starFourLeaves (by decide)
    dsimp only at htri h21 h13 ⊢
    linarith
  · rw [hT'_tree.weightedDist_adj hw' h_one_three.symm]
    have hd : T.weightedDist w 3 1 = 2 :=
      starFour_weightedDist_eq_two three_mem_starFourLeaves one_mem_starFourLeaves (by decide)
    dsimp only [w']
    linarith
  · have htri := weightedDist_triangle hT'_tree.connected (posWeight_nonneg hw')
      ⟨3, three_mem_starFourLeaves⟩ ⟨1, one_mem_starFourLeaves⟩ ⟨2, two_mem_starFourLeaves⟩
    rw [hT'_tree.weightedDist_adj hw' h_one_three.symm,
      hT'_tree.weightedDist_adj hw' h_one_two] at htri
    have h31 : w' ⟨3, three_mem_starFourLeaves⟩ ⟨1, one_mem_starFourLeaves⟩ = 2 :=
      starFour_weightedDist_eq_two three_mem_starFourLeaves one_mem_starFourLeaves (by decide)
    have h12 : w' ⟨1, one_mem_starFourLeaves⟩ ⟨2, two_mem_starFourLeaves⟩ = 2 :=
      starFour_weightedDist_eq_two one_mem_starFourLeaves two_mem_starFourLeaves (by decide)
    have h32 : T.weightedDist w 3 2 = 2 :=
      starFour_weightedDist_eq_two three_mem_starFourLeaves two_mem_starFourLeaves (by decide)
    dsimp only at htri h31 h12 ⊢
    linarith
  · simp [weightedDist_self (posWeight_nonneg hw'), weightedDist_self (posWeight_nonneg hw)]

end Witness

end PaperLib.Geometry.Metric.TreeMetric
