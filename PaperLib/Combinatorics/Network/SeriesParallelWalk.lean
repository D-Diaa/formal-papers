/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.MultiCommodity
public import PaperLib.Combinatorics.Network.SeriesParallel
public import TauCeti.Combinatorics.Network.Acyclic
public import TauCeti.Combinatorics.Network.Excess
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Data.Finset.Card

/-!
# Walks, Acyclicity, Cut Localization, and Excess Identities in SP-Digraphs

Directed walk localization (`WalkIn`), acyclicity, terminal reachability, minimal-depth terminal
cut properties for walks crossing a subtree boundary, finite inner-vertex excess conservation, and
the negative `2`-cycle witness for `SPTree` decompositions.

## Main declarations

* `Combinatorics.Network.SPTree.WalkIn`: predicate stating that every arrow of a `TauCeti.ArrowWalk`
  belongs to an arrow set `S`.
* `Combinatorics.Network.SPTree.IsWellFormed.no_cycle_walkIn`,
  `Combinatorics.Network.SPTree.IsSPDecompFor.no_cycle`: every closed walk in a well-formed
  `sp`-tree has length `0`, and every series–parallel digraph is acyclic.
* `Combinatorics.Network.SPTree.IsWellFormed.reachable_from_startNode`,
  `Combinatorics.Network.SPTree.IsWellFormed.reachable_to_endNode`: terminal reachability within any
  well-formed `sp`-subtree.
* `Combinatorics.Network.SPTree.IsWellFormed.exists_mem_vertices_of_min_startNode`,
  `Combinatorics.Network.SPTree.IsWellFormed.exists_mem_vertices_of_min_endNode`: minimal-depth
  terminal cut localization for walks entering or leaving a subtree vertex set.
* `Combinatorics.Network.SPTree.innerFinset`,
  `Combinatorics.Network.SPTree.IsWellFormed.excessAt_restrict_of_mem_innerVertices`,
  `Combinatorics.Network.SPTree.IsWellFormed.outflowAt_sub_inflowAt_eq_sum_innerFinset`:
  inner-vertex excess conservation on finite series–parallel digraphs.
* `Combinatorics.Network.exists_not_isSeriesParallelDigraph_cycle`: directed `2`-cycle negative
  witness.
-/

@[expose] public section

namespace Combinatorics.Network

universe u v w

namespace SPTree

section WalksAndCut

variable {V : Type u} {Q : V → V → Type v}

/-- Predicate stating that every arrow traversed by a walk `w` lies in the arrow set `S`. -/
def WalkIn (S : Set (Σ x y : V, Q x y)) {x y : V} (w : TauCeti.ArrowWalk Q x y) : Prop :=
  ∀ a ∈ w.arrows, a ∈ S

theorem walkIn_def (S : Set (Σ x y : V, Q x y)) {x y : V} (w : TauCeti.ArrowWalk Q x y) :
    WalkIn S w ↔ ∀ a ∈ w.arrows, a ∈ S := Iff.rfl

@[simp] theorem walkIn_nil (S : Set (Σ x y : V, Q x y)) (x : V) :
    WalkIn S (TauCeti.ArrowWalk.nil x) := by
  intro a ha; simp at ha

@[simp] theorem walkIn_cons {S : Set (Σ x y : V, Q x y)} {x y z : V}
    {w : TauCeti.ArrowWalk Q x y} {e : Q y z} :
    WalkIn S (w.cons e) ↔ WalkIn S w ∧ (⟨y, z, e⟩ : Σ x y, Q x y) ∈ S := by
  simp [walkIn_def, TauCeti.ArrowWalk.arrows_cons, or_imp, forall_and, and_comm]

theorem walkIn_comp {S : Set (Σ x y : V, Q x y)} {x y z : V}
    {w₁ : TauCeti.ArrowWalk Q x y} {w₂ : TauCeti.ArrowWalk Q y z} :
    WalkIn S (w₁.comp w₂) ↔ WalkIn S w₁ ∧ WalkIn S w₂ := by
  simp [walkIn_def, TauCeti.ArrowWalk.arrows_comp, or_imp, forall_and]

theorem WalkIn.mono {S T : Set (Σ x y : V, Q x y)} (hST : S ⊆ T) {x y : V}
    {w : TauCeti.ArrowWalk Q x y} (hw : WalkIn S w) : WalkIn T w :=
  fun a ha ↦ hST (hw a ha)

theorem IsWellFormed.vertices_subset_of_walkIn {t : SPTree V Q} (ht : t.IsWellFormed) {x y : V}
    {w : TauCeti.ArrowWalk Q x y} (hw : WalkIn t.arrowSet w) (hlen : 0 < w.length) :
    ∀ z ∈ w.vertices, z ∈ t.vertexSet := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil => simp at hlen
  | @cons y z w e ih =>
    have he : (⟨y, z, e⟩ : Σ x y, Q x y) ∈ t.arrowSet := (walkIn_cons.mp hw).2
    obtain ⟨hy, hz⟩ := ht.mem_vertexSet_of_mem_arrowSet he
    intro v hv
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hvw | rfl
    · cases w with
      | nil =>
        rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hvw
        exact hvw ▸ hy
      | @cons u w' e' =>
        exact ih (walkIn_cons.mp hw).1 (by simp) v hvw
    · exact hz

private lemma walkIn_series_stay_right {l r : SPTree V Q} (ht : (series l r).IsWellFormed)
    {x y : V} {w : TauCeti.ArrowWalk Q x y} (hw : WalkIn (series l r).arrowSet w)
    (hx : x ∈ r.vertexSet) :
    WalkIn r.arrowSet w ∧ y ∈ r.vertexSet := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil => exact ⟨walkIn_nil _ _, hx⟩
  | @cons y z w e ih =>
    obtain ⟨hw', hy⟩ := ih (walkIn_cons.mp hw).1
    have he : (⟨y, z, e⟩ : Σ x y, Q x y) ∈ l.arrowSet ∪ r.arrowSet :=
      arrowSet_series l r ▸ (walkIn_cons.mp hw).2
    rcases he with hel | her
    · have hy_l := (ht.left_of_series.mem_vertexSet_of_mem_arrowSet hel).1
      have hy_inter : y ∈ l.vertexSet ∩ r.vertexSet := ⟨hy_l, hy⟩
      rw [ht.inter_vertexSet_series, Set.mem_singleton_iff] at hy_inter
      exact absurd hy_inter (ht.left_of_series.src_ne_endNode_of_mem_arrowSet hel)
    · exact ⟨walkIn_cons.mpr ⟨hw', her⟩, (ht.right_of_series.mem_vertexSet_of_mem_arrowSet her).2⟩

private lemma walkIn_series_left_of_end_left {l r : SPTree V Q} (ht : (series l r).IsWellFormed)
    {x y : V} {w : TauCeti.ArrowWalk Q x y} (hw : WalkIn (series l r).arrowSet w)
    (hy : y ∈ l.vertexSet) (hne : y ≠ l.endNode) :
    WalkIn l.arrowSet w := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil => exact walkIn_nil _ _
  | @cons y z w e ih =>
    have he : (⟨y, z, e⟩ : Σ x y, Q x y) ∈ l.arrowSet ∪ r.arrowSet :=
      arrowSet_series l r ▸ (walkIn_cons.mp hw).2
    rcases he with hel | her
    · have hy_l := (ht.left_of_series.mem_vertexSet_of_mem_arrowSet hel).1
      have hy_ne := ht.left_of_series.src_ne_endNode_of_mem_arrowSet hel
      exact walkIn_cons.mpr ⟨ih (walkIn_cons.mp hw).1 hy_l hy_ne, hel⟩
    · have hz_r := (ht.right_of_series.mem_vertexSet_of_mem_arrowSet her).2
      have hz_inter : z ∈ l.vertexSet ∩ r.vertexSet := ⟨hy, hz_r⟩
      rw [ht.inter_vertexSet_series, Set.mem_singleton_iff] at hz_inter
      exact absurd hz_inter hne

private lemma walkIn_parallel_split {l r : SPTree V Q} (ht : (parallel l r).IsWellFormed)
    {x y : V} {w : TauCeti.ArrowWalk Q x y} (hw : WalkIn (parallel l r).arrowSet w)
    (hlen : 0 < w.length) :
    WalkIn l.arrowSet w ∨ WalkIn r.arrowSet w := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil => simp at hlen
  | @cons y z w e ih =>
    have he : (⟨y, z, e⟩ : Σ x y, Q x y) ∈ l.arrowSet ∪ r.arrowSet :=
      arrowSet_parallel l r ▸ (walkIn_cons.mp hw).2
    cases w with
    | nil =>
      rcases he with hel | her
      · exact Or.inl (walkIn_cons.mpr ⟨walkIn_nil _ _, hel⟩)
      · exact Or.inr (walkIn_cons.mpr ⟨walkIn_nil _ _, her⟩)
    | @cons u _ w' e' =>
      have hw' : WalkIn (parallel l r).arrowSet (w'.cons e') := (walkIn_cons.mp hw).1
      rcases ih hw' (by simp) with hwl | hwr
      · have he'_l : (⟨u, y, e'⟩ : Σ x y, Q x y) ∈ l.arrowSet :=
          hwl ⟨u, y, e'⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
        rcases he with hel | her
        · exact Or.inl (walkIn_cons.mpr ⟨hwl, hel⟩)
        · exfalso
          have hy_inter : y ∈ l.vertexSet ∩ r.vertexSet :=
            ⟨(ht.left_of_parallel.mem_vertexSet_of_mem_arrowSet he'_l).2,
              (ht.right_of_parallel.mem_vertexSet_of_mem_arrowSet her).1⟩
          rw [ht.inter_vertexSet_parallel, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_inter
          rcases hy_inter with hs | hteq
          · exact ht.left_of_parallel.tgt_ne_startNode_of_mem_arrowSet he'_l hs
          · exact ht.right_of_parallel.src_ne_endNode_of_mem_arrowSet her
              (hteq.trans ht.endNode_eq_parallel)
      · have he'_r : (⟨u, y, e'⟩ : Σ x y, Q x y) ∈ r.arrowSet :=
          hwr ⟨u, y, e'⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
        rcases he with hel | her
        · exfalso
          have hy_inter : y ∈ l.vertexSet ∩ r.vertexSet :=
            ⟨(ht.left_of_parallel.mem_vertexSet_of_mem_arrowSet hel).1,
              (ht.right_of_parallel.mem_vertexSet_of_mem_arrowSet he'_r).2⟩
          rw [ht.inter_vertexSet_parallel, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_inter
          rcases hy_inter with hs | hteq
          · exact ht.right_of_parallel.tgt_ne_startNode_of_mem_arrowSet he'_r
              (hs.trans ht.startNode_eq_parallel)
          · exact ht.left_of_parallel.src_ne_endNode_of_mem_arrowSet hel hteq
        · exact Or.inr (walkIn_cons.mpr ⟨hwr, her⟩)

private lemma walkIn_no_pos_cycle {t : SPTree V Q} (ht : t.IsWellFormed) :
    ∀ {x : V} (w : TauCeti.ArrowWalk Q x x), WalkIn t.arrowSet w → 0 < w.length → False := by
  induction t with
  | leaf u v e =>
    intro x w hw hlen
    cases w with
    | nil => simp at hlen
    | @cons y _ w' e' =>
      have he' : (⟨y, x, e'⟩ : Σ a b, Q a b) = ⟨u, v, e⟩ := by
        simpa [arrowSet_leaf] using (walkIn_cons.mp hw).2
      have hx : x = v := congrArg (fun a : Σ a b, Q a b ↦ a.2.1) he'
      have hy : y = u := congrArg Sigma.fst he'
      cases w' with
      | nil => exact ht (hy.symm.trans hx)
      | @cons z _ w'' e'' =>
        have he'' : (⟨z, y, e''⟩ : Σ a b, Q a b) = ⟨u, v, e⟩ := by
          simpa [arrowSet_leaf] using (walkIn_cons.mp (walkIn_cons.mp hw).1).2
        have hy' : y = v := congrArg (fun a : Σ a b, Q a b ↦ a.2.1) he''
        exact ht (hy.symm.trans hy')
  | series l r ihl ihr =>
    intro x w hw hlen
    by_cases hxr : x ∈ r.vertexSet
    · exact ihr ht.right_of_series w (walkIn_series_stay_right ht hw hxr).1 hlen
    · have hmem : x ∈ (series l r).vertexSet :=
        ht.vertices_subset_of_walkIn hw hlen x (@Quiver.Path.start_mem_vertices V ⟨Q⟩ x x w)
      have hxl : x ∈ l.vertexSet := (vertexSet_series l r ▸ hmem).resolve_right hxr
      have hxne : x ≠ l.endNode := fun h ↦
        hxr (h ▸ ht.endNode_eq_startNode ▸ ht.right_of_series.startNode_mem)
      exact ihl ht.left_of_series w (walkIn_series_left_of_end_left ht hw hxl hxne) hlen
  | parallel l r ihl ihr =>
    intro x w hw hlen
    rcases walkIn_parallel_split ht hw hlen with hwl | hwr
    · exact ihl ht.left_of_parallel w hwl hlen
    · exact ihr ht.right_of_parallel w hwr hlen

/-- Every closed directed walk supported on the arrow set of a well-formed `sp`-tree has
length `0`. -/
theorem IsWellFormed.no_cycle_walkIn {t : SPTree V Q} (ht : t.IsWellFormed) {x : V}
    (w : TauCeti.ArrowWalk Q x x) (hw : WalkIn t.arrowSet w) : w.length = 0 := by
  by_contra hpos
  exact walkIn_no_pos_cycle ht w hw (Nat.pos_of_ne_zero hpos)

/-- Every series–parallel digraph is acyclic. -/
theorem IsSPDecompFor.no_cycle {T : SPTree V Q} {u₀ v₀ : V} (hT : T.IsSPDecompFor u₀ v₀)
    {x : V} (c : TauCeti.ArrowWalk Q x x) : ¬ c.IsCycle := by
  intro hc
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  have hw : WalkIn T.arrowSet c := fun a _ ↦ hT.2.2.2.2 ▸ Set.mem_univ a
  exact Nat.ne_of_gt hpos (hT.1.no_cycle_walkIn c hw)

private lemma walkIn_cast_end {S : Set (Σ x y : V, Q x y)} {a b₁ b₂ : V} (hb : b₁ = b₂)
    {w : TauCeti.ArrowWalk Q a b₁} (hw : WalkIn S w) : WalkIn S (hb ▸ w) := by
  cases hb; exact hw

private lemma walkIn_cast_start {S : Set (Σ x y : V, Q x y)} {a₁ a₂ b : V} (ha : a₁ = a₂)
    {w : TauCeti.ArrowWalk Q a₁ b} (hw : WalkIn S w) : WalkIn S (ha ▸ w) := by
  cases ha; exact hw

/-- Any vertex in `t.vertexSet` is reachable from `t.startNode` by a walk inside `t.arrowSet`. -/
theorem IsWellFormed.reachable_from_startNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {w : V} (hw : w ∈ t.vertexSet) :
    ∃ p : TauCeti.ArrowWalk Q t.startNode w, WalkIn t.arrowSet p := by
  induction t generalizing w with
  | leaf u v e =>
    simp only [vertexSet_leaf, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨TauCeti.ArrowWalk.nil _, walkIn_nil _ _⟩
    · exact ⟨(TauCeti.ArrowWalk.nil _).cons e, walkIn_cons.mpr ⟨walkIn_nil _ _, by simp⟩⟩
  | series l r ihl ihr =>
    rcases (vertexSet_series l r ▸ hw) with hwl | hwr
    · obtain ⟨p, hp⟩ := ihl ht.left_of_series hwl
      exact ⟨p, hp.mono (arrowSet_series l r ▸ Set.subset_union_left)⟩
    · obtain ⟨p₁, hp₁⟩ := ihl ht.left_of_series (ht.left_of_series.endNode_mem)
      obtain ⟨p₂, hp₂⟩ := ihr ht.right_of_series hwr
      exact ⟨(ht.endNode_eq_startNode ▸ p₁).comp p₂,
        walkIn_comp.mpr ⟨walkIn_cast_end ht.endNode_eq_startNode
          (hp₁.mono (arrowSet_series l r ▸ Set.subset_union_left)),
          hp₂.mono (arrowSet_series l r ▸ Set.subset_union_right)⟩⟩
  | parallel l r ihl ihr =>
    rcases (vertexSet_parallel l r ▸ hw) with hwl | hwr
    · obtain ⟨p, hp⟩ := ihl ht.left_of_parallel hwl
      exact ⟨p, hp.mono (arrowSet_parallel l r ▸ Set.subset_union_left)⟩
    · obtain ⟨p, hp⟩ := ihr ht.right_of_parallel hwr
      exact ⟨ht.startNode_eq_parallel.symm ▸ p,
        walkIn_cast_start ht.startNode_eq_parallel.symm
          (hp.mono (arrowSet_parallel l r ▸ Set.subset_union_right))⟩

/-- Every vertex in `t.vertexSet` can reach `t.endNode` by a walk inside `t.arrowSet`. -/
theorem IsWellFormed.reachable_to_endNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {w : V} (hw : w ∈ t.vertexSet) :
    ∃ p : TauCeti.ArrowWalk Q w t.endNode, WalkIn t.arrowSet p := by
  induction t generalizing w with
  | leaf u v e =>
    simp only [vertexSet_leaf, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨(TauCeti.ArrowWalk.nil _).cons e, walkIn_cons.mpr ⟨walkIn_nil _ _, by simp⟩⟩
    · exact ⟨TauCeti.ArrowWalk.nil _, walkIn_nil _ _⟩
  | series l r ihl ihr =>
    rcases (vertexSet_series l r ▸ hw) with hwl | hwr
    · obtain ⟨p₁, hp₁⟩ := ihl ht.left_of_series hwl
      obtain ⟨p₂, hp₂⟩ := ihr ht.right_of_series (ht.right_of_series.startNode_mem)
      exact ⟨(ht.endNode_eq_startNode ▸ p₁).comp p₂,
        walkIn_comp.mpr ⟨walkIn_cast_end ht.endNode_eq_startNode
          (hp₁.mono (arrowSet_series l r ▸ Set.subset_union_left)),
          hp₂.mono (arrowSet_series l r ▸ Set.subset_union_right)⟩⟩
    · obtain ⟨p, hp⟩ := ihr ht.right_of_series hwr
      exact ⟨p, hp.mono (arrowSet_series l r ▸ Set.subset_union_right)⟩
  | parallel l r ihl ihr =>
    rcases (vertexSet_parallel l r ▸ hw) with hwl | hwr
    · obtain ⟨p, hp⟩ := ihl ht.left_of_parallel hwl
      exact ⟨p, hp.mono (arrowSet_parallel l r ▸ Set.subset_union_left)⟩
    · obtain ⟨p, hp⟩ := ihr ht.right_of_parallel hwr
      exact ⟨ht.endNode_eq_parallel.symm ▸ p,
        walkIn_cast_end ht.endNode_eq_parallel.symm
          (hp.mono (arrowSet_parallel l r ▸ Set.subset_union_right))⟩

/-- At a minimal-depth node `p` with start node `u`, no arrow of `t` can leave
`V_p \ {v_p}` to a vertex outside `V_p`. -/
theorem IsWellFormed.arrow_target_mem_of_min_startNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {p : List Bool} (hp : t.IsPos p)
    (hmin : ∀ q, q <+: p → q ≠ p → (t.node q).startNode ≠ (t.node p).startNode)
    {a : Σ x y : V, Q x y} (ha : a ∈ t.arrowSet) (ha1 : a.1 ∈ (t.node p).vertexSet)
    (hne : a.1 ≠ (t.node p).endNode) : a.2.1 ∈ (t.node p).vertexSet := by
  by_cases ha_in : a ∈ (t.node p).arrowSet
  · exact ((ht.node hp).mem_vertexSet_of_mem_arrowSet ha_in).2
  · have hnot := ht.arrow_notMem_innerVertices_of_notMem hp ha ha_in
    have ha1_start : a.1 = (t.node p).startNode := by
      by_contra hns
      exact hnot.1 ((mem_innerVertices_iff (t.node p) a.1).mpr ⟨ha1, hns, hne⟩)
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp0; exact absurd ha (by simpa using ha_in)
    | cons b qrev =>
      let q := qrev.reverse
      have hp_eq : p = q ++ [b] := by
        simpa [q, List.reverse_reverse] using congrArg List.reverse hrev
      have hqp : q <+: p := ⟨[b], hp_eq.symm⟩
      have hqne : q ≠ p := fun heq ↦ by
        have hlen := congrArg List.length heq
        simp [hp_eq] at hlen
      have hq : t.IsPos q := isPos_of_prefix hqp hp
      have hqb : (t.node q).IsPos [b] := (node_append hq).mpr (hp_eq ▸ hp)
      have hnode_p : t.node p = (t.node q).node [b] := by
        rw [hp_eq]; exact (node_node hq hqb).symm
      have hst_ne := hmin q hqp hqne
      rw [hnode_p] at hst_ne ha1_start ha_in ⊢
      cases hs : t.node q with
      | leaf u v e => rw [hs] at hqb; simp at hqb
      | parallel l r =>
        exfalso; apply hst_ne
        rw [hs] at hqb ⊢
        cases b
        · simp [node_parallel_false l r [] (isPos_nil _)]
        · simp [node_parallel_true l r [] (isPos_nil _), (ht.node hq |> fun h ↦ by
            rw [hs] at h; exact h.startNode_eq_parallel)]
      | series l r =>
        cases b
        · exfalso; apply hst_ne
          rw [hs] at hqb ⊢
          simp [node_series_false l r [] (isPos_nil _)]
        · exfalso
          rw [hs] at hqb ha1_start ha_in
          simp only [node_series_true l r [] (isPos_nil _), node_nil] at ha1_start ha_in
          have hs_wf : (series l r).IsWellFormed := hs ▸ ht.node hq
          have ha1_inner : a.1 ∈ (t.node q).innerVertices := by
            rw [hs, ha1_start, ← hs_wf.endNode_eq_startNode]
            exact hs_wf.endNode_mem_innerVertices_series
          have ha_s : a ∈ (t.node q).arrowSet := by
            by_contra hans
            exact (ht.arrow_notMem_innerVertices_of_notMem hq ha hans).1 ha1_inner
          rw [hs, arrowSet_series, Set.mem_union] at ha_s
          rcases ha_s with hal | har
          · exact hs_wf.left_of_series.src_ne_endNode_of_mem_arrowSet hal
              (ha1_start.trans hs_wf.endNode_eq_startNode.symm)
          · exact ha_in har

/-- Minimal-depth start-node cut property: any walk in `t` from `x ∈ V_p` to `z ∉ V_p` must
visit `v_p` whenever `u_p` is not shared by any strict ancestor of `p`. -/
theorem IsWellFormed.exists_mem_vertices_of_min_startNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {p : List Bool} (hp : t.IsPos p)
    (hmin : ∀ q, q <+: p → q ≠ p → (t.node q).startNode ≠ (t.node p).startNode)
    {x z : V} (w : TauCeti.ArrowWalk Q x z) (hw : WalkIn t.arrowSet w)
    (hx : x ∈ (t.node p).vertexSet) (hz : z ∉ (t.node p).vertexSet) :
    (t.node p).endNode ∈ w.vertices := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil => exact absurd hx hz
  | @cons y z w' e ih =>
    by_cases hy : y ∈ (t.node p).vertexSet
    · have hye : y = (t.node p).endNode := by
        by_contra hne
        exact hz (ht.arrow_target_mem_of_min_startNode hp hmin (walkIn_cons.mp hw).2 hy hne)
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (hye ▸ (@Quiver.Path.end_mem_vertices V ⟨Q⟩ x y w'))
    · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (ih (walkIn_cons.mp hw).1 hy)

/-- At a minimal-depth node `p` with end node `v`, no arrow of `t` from outside `V_p` can
enter `V_p \ {u_p}`. -/
theorem IsWellFormed.arrow_source_mem_of_min_endNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {p : List Bool} (hp : t.IsPos p)
    (hmin : ∀ q, q <+: p → q ≠ p → (t.node q).endNode ≠ (t.node p).endNode)
    {a : Σ x y : V, Q x y} (ha : a ∈ t.arrowSet) (ha2 : a.2.1 ∈ (t.node p).vertexSet)
    (hne : a.2.1 ≠ (t.node p).startNode) : a.1 ∈ (t.node p).vertexSet := by
  by_cases ha_in : a ∈ (t.node p).arrowSet
  · exact ((ht.node hp).mem_vertexSet_of_mem_arrowSet ha_in).1
  · have hnot := ht.arrow_notMem_innerVertices_of_notMem hp ha ha_in
    have ha2_end : a.2.1 = (t.node p).endNode := by
      by_contra hnt
      exact hnot.2 ((mem_innerVertices_iff (t.node p) a.2.1).mpr ⟨ha2, hne, hnt⟩)
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp0; exact absurd ha (by simpa using ha_in)
    | cons b qrev =>
      let q := qrev.reverse
      have hp_eq : p = q ++ [b] := by
        simpa [q, List.reverse_reverse] using congrArg List.reverse hrev
      have hqp : q <+: p := ⟨[b], hp_eq.symm⟩
      have hqne : q ≠ p := fun heq ↦ by
        have hlen := congrArg List.length heq
        simp [hp_eq] at hlen
      have hq : t.IsPos q := isPos_of_prefix hqp hp
      have hqb : (t.node q).IsPos [b] := (node_append hq).mpr (hp_eq ▸ hp)
      have hnode_p : t.node p = (t.node q).node [b] := by
        rw [hp_eq]; exact (node_node hq hqb).symm
      have hst_ne := hmin q hqp hqne
      rw [hnode_p] at hst_ne ha2_end ha_in ⊢
      cases hs : t.node q with
      | leaf u v e => rw [hs] at hqb; simp at hqb
      | parallel l r =>
        exfalso; apply hst_ne
        rw [hs] at hqb ⊢
        cases b
        · simp [node_parallel_false l r [] (isPos_nil _)]
        · simp [node_parallel_true l r [] (isPos_nil _), (ht.node hq |> fun h ↦ by
            rw [hs] at h; exact h.endNode_eq_parallel)]
      | series l r =>
        cases b
        · exfalso
          rw [hs] at hqb ha2_end ha_in
          simp only [node_series_false l r [] (isPos_nil _), node_nil] at ha2_end ha_in
          have hs_wf : (series l r).IsWellFormed := hs ▸ ht.node hq
          have ha2_inner : a.2.1 ∈ (t.node q).innerVertices := by
            rw [hs, ha2_end]
            exact hs_wf.endNode_mem_innerVertices_series
          have ha_s : a ∈ (t.node q).arrowSet := by
            by_contra hans
            exact (ht.arrow_notMem_innerVertices_of_notMem hq ha hans).2 ha2_inner
          rw [hs, arrowSet_series, Set.mem_union] at ha_s
          rcases ha_s with hal | har
          · exact ha_in hal
          · exact hs_wf.right_of_series.tgt_ne_startNode_of_mem_arrowSet har
              (ha2_end.trans hs_wf.endNode_eq_startNode)
        · exfalso; apply hst_ne
          rw [hs] at hqb ⊢
          simp [node_series_true l r [] (isPos_nil _)]

/-- Minimal-depth end-node cut property: any walk in `t` from `x ∉ V_p` to `z ∈ V_p` must
visit `u_p` whenever `v_p` is not shared by any strict ancestor of `p`. -/
theorem IsWellFormed.exists_mem_vertices_of_min_endNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {p : List Bool} (hp : t.IsPos p)
    (hmin : ∀ q, q <+: p → q ≠ p → (t.node q).endNode ≠ (t.node p).endNode)
    {x z : V} (w : TauCeti.ArrowWalk Q x z) (hw : WalkIn t.arrowSet w)
    (hx : x ∉ (t.node p).vertexSet) (hz : z ∈ (t.node p).vertexSet) :
    (t.node p).startNode ∈ w.vertices := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil => exact absurd hz hx
  | @cons y z w' e ih =>
    by_cases hy : y ∈ (t.node p).vertexSet
    · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (ih (walkIn_cons.mp hw).1 hy)
    · have hzs : z = (t.node p).startNode := by
        by_contra hne
        exact hy (ht.arrow_source_mem_of_min_endNode hp hmin (walkIn_cons.mp hw).2 hz hne)
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton]
      exact Or.inr hzs.symm

end WalksAndCut

section InnerFinset

variable {V : Type u} {Q : V → V → Type v} [Fintype V]

/-- Finite set of inner vertices `V_t^\circ` when `V` is finite. -/
noncomputable def innerFinset (t : SPTree V Q) : Finset V := by
  classical exact Finset.univ.filter (· ∈ t.innerVertices)

@[simp] theorem mem_innerFinset (t : SPTree V Q) (x : V) :
    x ∈ t.innerFinset ↔ x ∈ t.innerVertices := by
  classical simp [innerFinset]

end InnerFinset

section FiniteFlow

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [∀ x y, Fintype (Q x y)]

theorem IsWellFormed.excessAt_restrict_of_notMem {t : SPTree V Q} (ht : t.IsWellFormed)
    {K : Type w} [AddCommGroup K] (f : TauCeti.Assignment Q K) {v : V} (hv : v ∉ t.vertexSet) :
    TauCeti.excessAt (t.restrict f) v = 0 := by
  classical
  rw [TauCeti.excessAt_def]
  have hin : ∑ w, ∑ e : Q w v, t.restrict f e = 0 :=
    Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      by_cases he : (⟨w, v, e⟩ : Σ x y, Q x y) ∈ t.arrowSet
      · exact absurd (ht.mem_vertexSet_of_mem_arrowSet he).2 hv
      · exact restrict_apply_notMem t f he
  have hout : ∑ w, ∑ e : Q v w, t.restrict f e = 0 :=
    Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      by_cases he : (⟨v, w, e⟩ : Σ x y, Q x y) ∈ t.arrowSet
      · exact absurd (ht.mem_vertexSet_of_mem_arrowSet he).1 hv
      · exact restrict_apply_notMem t f he
  rw [hin, hout, sub_zero]

theorem IsWellFormed.inflowAt_restrict_startNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {K : Type w} [AddCommMonoid K] (f : TauCeti.Assignment Q K) :
    TauCeti.inflowAt (t.restrict f) t.startNode = 0 := by
  classical
  rw [TauCeti.inflowAt_eq_sum]
  exact Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ by
    by_cases he : (⟨w, t.startNode, e⟩ : Σ x y, Q x y) ∈ t.arrowSet
    · exact absurd rfl (ht.tgt_ne_startNode_of_mem_arrowSet he)
    · exact restrict_apply_notMem t f he

theorem IsWellFormed.outflowAt_restrict_endNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {K : Type w} [AddCommMonoid K] (f : TauCeti.Assignment Q K) :
    TauCeti.outflowAt (t.restrict f) t.endNode = 0 := by
  classical
  rw [TauCeti.outflowAt_eq_sum]
  exact Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ by
    by_cases he : (⟨t.endNode, w, e⟩ : Σ x y, Q x y) ∈ t.arrowSet
    · exact absurd rfl (ht.src_ne_endNode_of_mem_arrowSet he)
    · exact restrict_apply_notMem t f he

theorem IsWellFormed.excessAt_restrict_startNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {K : Type w} [AddCommGroup K] (f : TauCeti.Assignment Q K) :
    TauCeti.excessAt (t.restrict f) t.startNode =
      -TauCeti.outflowAt (t.restrict f) t.startNode := by
  rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt, ht.inflowAt_restrict_startNode f, zero_sub]

theorem IsWellFormed.excessAt_restrict_endNode {t : SPTree V Q} (ht : t.IsWellFormed)
    {K : Type w} [AddCommGroup K] (f : TauCeti.Assignment Q K) :
    TauCeti.excessAt (t.restrict f) t.endNode = TauCeti.inflowAt (t.restrict f) t.endNode := by
  rw [TauCeti.excessAt_eq_inflowAt_sub_outflowAt, ht.outflowAt_restrict_endNode f, sub_zero]

theorem IsWellFormed.excessAt_restrict_of_mem_innerVertices {t : SPTree V Q} (ht : t.IsWellFormed)
    (htall : t.arrowSet = Set.univ) {p : List Bool} (hp : t.IsPos p) {K : Type w}
    [AddCommGroup K] (f : TauCeti.Assignment Q K) {v : V}
    (hv : v ∈ (t.node p).innerVertices) :
    TauCeti.excessAt ((t.node p).restrict f) v = TauCeti.excessAt f v := by
  classical
  rw [TauCeti.excessAt_def, TauCeti.excessAt_def]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    have he : (⟨w, v, e⟩ : Σ x y, Q x y) ∈ (t.node p).arrowSet := by
      by_contra hna
      exact (ht.arrow_notMem_innerVertices_of_notMem hp (htall ▸ Set.mem_univ _) hna).2 hv
    exact restrict_apply_mem (t.node p) f he
  · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    have he : (⟨v, w, e⟩ : Σ x y, Q x y) ∈ (t.node p).arrowSet := by
      by_contra hna
      exact (ht.arrow_notMem_innerVertices_of_notMem hp (htall ▸ Set.mem_univ _) hna).1 hv
    exact restrict_apply_mem (t.node p) f he

theorem IsWellFormed.outflowAt_sub_inflowAt_eq_sum_innerFinset {t : SPTree V Q}
    (ht : t.IsWellFormed) {K : Type w} [AddCommGroup K] (f : TauCeti.Assignment Q K) :
    TauCeti.outflowAt (t.restrict f) t.startNode -
      TauCeti.inflowAt (t.restrict f) t.endNode =
        ∑ v ∈ t.innerFinset, TauCeti.excessAt (t.restrict f) v := by
  classical
  have hzero : ∑ v : V, TauCeti.excessAt (t.restrict f) v = 0 := TauCeti.sum_excessAt _
  have hsplit : ∑ v : V, TauCeti.excessAt (t.restrict f) v =
      TauCeti.excessAt (t.restrict f) t.startNode + TauCeti.excessAt (t.restrict f) t.endNode +
        ∑ v ∈ t.innerFinset, TauCeti.excessAt (t.restrict f) v := by
    have hdisj : Disjoint ({t.startNode, t.endNode} : Finset V) t.innerFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvin
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [mem_innerFinset, mem_innerVertices_iff] at hvin
      rcases hv with rfl | rfl <;> tauto
    have hsum_union : ∑ v ∈ {t.startNode, t.endNode} ∪ t.innerFinset,
        TauCeti.excessAt (t.restrict f) v =
        TauCeti.excessAt (t.restrict f) t.startNode +
          TauCeti.excessAt (t.restrict f) t.endNode +
          ∑ v ∈ t.innerFinset, TauCeti.excessAt (t.restrict f) v := by
      rw [Finset.sum_union hdisj, Finset.sum_pair ht.startNode_ne_endNode]
    rw [← hsum_union]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvn ↦ ?_
    apply ht.excessAt_restrict_of_notMem f
    intro hvmem
    apply hvn
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_innerFinset,
      mem_innerVertices_iff]
    by_cases h1 : v = t.startNode
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : v = t.endNode
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨hvmem, h1, h2⟩
  rw [hsplit, ht.excessAt_restrict_startNode f, ht.excessAt_restrict_endNode f] at hzero
  rw [← sub_eq_zero]
  calc
    TauCeti.outflowAt (t.restrict f) t.startNode - TauCeti.inflowAt (t.restrict f) t.endNode -
        ∑ v ∈ t.innerFinset, TauCeti.excessAt (t.restrict f) v
      = -((-TauCeti.outflowAt (t.restrict f) t.startNode +
          TauCeti.inflowAt (t.restrict f) t.endNode) +
          ∑ v ∈ t.innerFinset, TauCeti.excessAt (t.restrict f) v) := by abel
    _ = 0 := by rw [hzero, neg_zero]

end FiniteFlow

end SPTree

section Witness

private inductive cycleFin2Hom : Fin 2 → Fin 2 → Type
  | a01 : cycleFin2Hom 0 1
  | a10 : cycleFin2Hom 1 0

/-- Negative witness: a directed `2`-cycle on `Fin 2` is not series–parallel for any choice of
terminals. -/
theorem exists_not_isSeriesParallelDigraph_cycle :
    ∃ (V : Type) (Q : V → V → Type),
      Nontrivial V ∧ ∀ u₀ v₀ : V, ¬ IsSeriesParallelDigraph Q u₀ v₀ := by
  refine ⟨Fin 2, cycleFin2Hom, inferInstance, fun u₀ v₀ ⟨T, hT⟩ ↦ ?_⟩
  let w : TauCeti.ArrowWalk cycleFin2Hom (0 : Fin 2) 0 :=
    ((TauCeti.ArrowWalk.nil (0 : Fin 2)).cons cycleFin2Hom.a01).cons cycleFin2Hom.a10
  have hcyc : w.IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def]
    refine ⟨by decide, ?_⟩
    simp [w]
  exact hT.no_cycle w hcyc

end Witness

end Combinatorics.Network
