/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Brandes Shortest-Path Counting, Edge-Traversal Decomposition, and Eccentricity Stability

Reusable infrastructure on Mathlib's `SimpleGraph V` for counting shortest walks (automatically
simple paths), Brandes's edge-traversal decomposition and edge-dependency criterion, dynamic
edge-deletion distance and eccentricity stability, and concrete active and sharpness witnesses on
the $4$-cycle `cycleGraph 4`.

## Main declarations

- **Shortest-walk finiteness and counting (`shortestWalkCount`)**:
  `SimpleGraph.instFiniteShortestWalk`, `SimpleGraph.shortestWalkCount`,
  `SimpleGraph.shortestWalkCount_def`, `SimpleGraph.shortestWalkCount_eq_card_isPath`,
  `SimpleGraph.shortestWalkCount_self`, `SimpleGraph.shortestWalkCount_comm`,
  `SimpleGraph.shortestWalkCount_eq_zero_of_not_reachable`,
  `SimpleGraph.shortestWalkCount_pos_iff`, `SimpleGraph.shortestWalkCount_of_adj`,
  `SimpleGraph.Iso.shortestWalkCount_eq`.
- **Brandes edge-traversal counting and decomposition (`shortestWalkCountThroughEdge`)**:
  `SimpleGraph.instFiniteShortestWalkThroughEdge`, `SimpleGraph.shortestWalkCountThroughEdge`,
  `SimpleGraph.shortestWalkCountThroughEdge_def`, `SimpleGraph.shortestWalkCountThroughEdge_le`,
  `SimpleGraph.shortestWalkCountThroughEdge_comm`,
  `SimpleGraph.shortestWalkCountThroughEdge_eq_zero_of_not_mem_edgeSet`,
  `SimpleGraph.shortestWalkCountThroughEdge_eq_zero_of_not_reachable`,
  `SimpleGraph.shortestWalkCountThroughEdge_self`,
  `SimpleGraph.shortestWalkCountThroughEdge_pos_iff`,
  `SimpleGraph.Iso.shortestWalkCountThroughEdge_eq`,
  `SimpleGraph.not_edist_add_one_add_edist_swap`,
  `SimpleGraph.shortestWalkThroughEdgeEquiv`,
  `SimpleGraph.shortestWalkThroughEdgeEquiv_symm_apply_val`,
  `SimpleGraph.shortestWalkThroughEdgeEquiv_apply_append`,
  `SimpleGraph.shortestWalkThroughEdgeEquiv_apply_append_eq`,
  `SimpleGraph.existsUnique_shortestWalk_append_cons`,
  `SimpleGraph.shortestWalkCountThroughEdge_eq_mul_of_edist_eq`,
  `SimpleGraph.shortestWalkCountThroughEdge_eq_mul_of_edist_eq_symm`,
  `SimpleGraph.shortestWalkCountThroughEdge_eq_zero_of_ne_edist`,
  `SimpleGraph.shortestWalkCountThroughEdge_eq_ite`,
  `SimpleGraph.forall_mem_edges_iff_shortestWalkCountThroughEdge_eq`.
- **Dynamic edge-deletion distance and eccentricity stability**:
  `SimpleGraph.edist_le_edist_deleteEdges`, `SimpleGraph.edist_deleteEdges_eq_iff`,
  `SimpleGraph.edist_deleteEdges_singleton_eq_iff_lt`,
  `SimpleGraph.edist_lt_edist_deleteEdges_singleton_iff`,
  `SimpleGraph.eccent_le_eccent_deleteEdges`,
  `SimpleGraph.eccent_deleteEdges_eq_of_forall_edist_eq`,
  `SimpleGraph.eccent_deleteEdges_eq_iff`,
  `SimpleGraph.eccent_deleteEdges_singleton_eq_iff`.
- **Active and sharpness witnesses on `cycleGraph 4`**:
  `SimpleGraph.edist_cycleGraph_four_zero_two`,
  `SimpleGraph.shortestWalkCount_cycleGraph_four_zero_two`,
  `SimpleGraph.shortestWalkCountThroughEdge_cycleGraph_four_zero_two`,
  `SimpleGraph.edist_deleteEdges_cycleGraph_four_zero_two`,
  `SimpleGraph.eccent_cycleGraph_four_zero`,
  `SimpleGraph.edist_eq_eccent_cycleGraph_four_zero_iff`,
  `SimpleGraph.edist_deleteEdges_cycleGraph_four_zero_three_preserve_two`,
  `SimpleGraph.edist_deleteEdges_cycleGraph_four_zero_three_three`,
  `SimpleGraph.eccent_deleteEdges_cycleGraph_four_zero_three`,
  `SimpleGraph.eccent_deleteEdges_cycleGraph_four_zero_sharpness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Shortest-walk finiteness and counting -/

section ShortestWalkCount

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma finite_list_length {V : Type*} [Finite V] (n : ℕ) :
    Finite {l : List V // l.length = n} := by
  refine Finite.of_injective
    (fun l : {l : List V // l.length = n} ↦ fun i : Fin n ↦ l.1[i.1]'(by rw [l.2]; exact i.2)) ?_
  intro l₁ l₂ h
  apply Subtype.ext
  refine List.ext_getElem (l₁.2.trans l₂.2.symm) fun i hi₁ _ ↦ ?_
  exact congrFun h ⟨i, by rw [← l₁.2]; exact hi₁⟩

/-- For a graph on a finite vertex type, there are only finitely many shortest walks between any
two vertices `u` and `v`. -/
instance instFiniteShortestWalk [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} := by
  have hfin : Finite {l : List V // l.length = G.dist u v + 1} :=
    finite_list_length (G.dist u v + 1)
  refine Finite.of_injective
    (fun p : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} ↦
      (⟨p.1.support, by
        have hp : p.1.length = G.dist u v := by
          simpa [dist] using congrArg ENat.toNat p.2
        rw [Walk.length_support, hp]⟩ :
        {l : List V // l.length = G.dist u v + 1}))
    fun p q h ↦ Subtype.ext (Walk.support_injective (congrArg Subtype.val h))

/-- The number of shortest walks from `u` to `v` in `G`. Because every shortest walk is
automatically a simple path, this coincides with the number of shortest simple `u`--`v` paths.
Returns `0` when `u` and `v` are unreachable (or when infinitely many shortest walks exist). -/
noncomputable def shortestWalkCount (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v}

/-- Definitional expansion of `SimpleGraph.shortestWalkCount`. -/
lemma shortestWalkCount_def (G : SimpleGraph V) (u v : V) :
    G.shortestWalkCount u v =
      Nat.card {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} :=
  rfl

/-- `G.shortestWalkCount u v` equals the number of shortest simple `u`--`v` paths in `G`. -/
theorem shortestWalkCount_eq_card_isPath (G : SimpleGraph V) (u v : V) :
    G.shortestWalkCount u v =
      Nat.card {p : G.Walk u v // p.IsPath ∧ (p.length : ℕ∞) = G.edist u v} := by
  rw [shortestWalkCount_def]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.1, p.1.isPath_of_length_eq_edist p.2, p.2⟩
      invFun := fun p ↦ ⟨p.1, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- There is a unique shortest walk from any vertex `u` to itself, namely the trivial walk. -/
@[simp]
theorem shortestWalkCount_self (G : SimpleGraph V) (u : V) : G.shortestWalkCount u u = 1 := by
  have : Unique {p : G.Walk u u // (p.length : ℕ∞) = G.edist u u} :=
    { default := ⟨Walk.nil, by simp⟩
      uniq := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        cases p with
        | nil => rfl
        | cons _ _ => simp at hp }
  exact Nat.card_unique

/-- Shortest-walk counts are symmetric in the two endpoints. -/
theorem shortestWalkCount_comm (G : SimpleGraph V) (u v : V) :
    G.shortestWalkCount u v = G.shortestWalkCount v u := by
  rw [shortestWalkCount_def, shortestWalkCount_def]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.1.reverse, by rw [Walk.length_reverse, p.2, edist_comm]⟩
      invFun := fun q ↦ ⟨q.1.reverse, by rw [Walk.length_reverse, q.2, edist_comm]⟩
      left_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.1)
      right_inv := fun q ↦ Subtype.ext (Walk.reverse_reverse q.1) }

/-- Unreachable pairs of vertices have zero shortest walks between them. -/
theorem shortestWalkCount_eq_zero_of_not_reachable {u v : V} (h : ¬ G.Reachable u v) :
    G.shortestWalkCount u v = 0 := by
  have : IsEmpty {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} :=
    ⟨fun p ↦ h ⟨p.1⟩⟩
  rw [shortestWalkCount_def, Nat.card_of_isEmpty]

/-- On a finite vertex type, `G.shortestWalkCount u v` is positive if and only if `u` and `v` are
reachable from each other in `G`. -/
theorem shortestWalkCount_pos_iff [Finite V] {u v : V} :
    0 < G.shortestWalkCount u v ↔ G.Reachable u v := by
  rw [shortestWalkCount_def, Nat.card_pos_iff]
  refine ⟨fun ⟨⟨⟨p, _⟩⟩, _⟩ ↦ ⟨p⟩, fun huv ↦ ⟨?_, inferInstance⟩⟩
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_edist
  exact ⟨⟨p, hp⟩⟩

/-- Adjacent vertices have a unique shortest walk between them, of length `1`. -/
theorem shortestWalkCount_of_adj {u v : V} (h : G.Adj u v) : G.shortestWalkCount u v = 1 := by
  have : Unique {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} :=
    { default := ⟨h.toWalk, by simp [edist_eq_one_iff_adj.mpr h]⟩
      uniq := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        have hp1 : p.length = 1 := by
          simpa using congrArg ENat.toNat (hp.trans (edist_eq_one_iff_adj.mpr h))
        exact Walk.eq_of_length_le_one hp1.le (by simp) }
  exact Nat.card_unique

/-- Graph isomorphisms preserve shortest-walk counts. -/
@[simp]
theorem Iso.shortestWalkCount_eq (φ : G ≃g H) (u v : V) :
    H.shortestWalkCount (φ u) (φ v) = G.shortestWalkCount u v := by
  rw [shortestWalkCount_def, shortestWalkCount_def]
  refine Nat.card_congr
    { toFun := fun q ↦
        ⟨(q.1.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v),
          by rw [Walk.length_copy, Walk.length_map, q.2, φ.edist_eq]⟩
      invFun := fun p ↦ ⟨p.1.map φ.toHom, by rw [Walk.length_map, p.2, φ.edist_eq]⟩
      left_inv := fun q ↦ Subtype.ext <| Walk.ext_support <| by
        dsimp only
        rw [Walk.support_map, Walk.support_copy, Walk.support_map, List.map_map]
        simp
      right_inv := fun p ↦ Subtype.ext <| Walk.ext_support <| by
        dsimp only
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
        simp }

end ShortestWalkCount

/-! ### 2. Brandes edge-traversal counting and decomposition -/

section ThroughEdge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- For a graph on a finite vertex type, there are only finitely many shortest `u`--`v` walks
traversing a given edge `e`. -/
instance instFiniteShortestWalkThroughEdge [Finite V] (G : SimpleGraph V) (u v : V)
    (e : Sym2 V) :
    Finite {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} :=
  Finite.of_injective
    (fun p : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} ↦
      (⟨p.1, p.2.1⟩ : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v}))
    fun p q h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- The number of shortest walks from `u` to `v` in `G` that traverse the unordered pair `e`.
Returns `0` if `u` and `v` are unreachable, if `e ∉ G.edgeSet`, or if infinitely many such
shortest walks exist. -/
noncomputable def shortestWalkCountThroughEdge (G : SimpleGraph V) (u v : V) (e : Sym2 V) : ℕ :=
  Nat.card {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges}

/-- Definitional expansion of `SimpleGraph.shortestWalkCountThroughEdge`. -/
lemma shortestWalkCountThroughEdge_def (G : SimpleGraph V) (u v : V) (e : Sym2 V) :
    G.shortestWalkCountThroughEdge u v e =
      Nat.card {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} :=
  rfl

/-- On a finite vertex type, the count of shortest `u`--`v` walks traversing `e` never exceeds the
total shortest-walk count between `u` and `v`. -/
theorem shortestWalkCountThroughEdge_le [Finite V] (G : SimpleGraph V) (u v : V) (e : Sym2 V) :
    G.shortestWalkCountThroughEdge u v e ≤ G.shortestWalkCount u v :=
  Nat.card_le_card_of_injective
    (fun p : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} ↦
      (⟨p.1, p.2.1⟩ : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v}))
    fun p q h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- Shortest-walk counts through an edge `e` are symmetric in the endpoints `u` and `v`. -/
theorem shortestWalkCountThroughEdge_comm (G : SimpleGraph V) (u v : V) (e : Sym2 V) :
    G.shortestWalkCountThroughEdge u v e = G.shortestWalkCountThroughEdge v u e := by
  rw [shortestWalkCountThroughEdge_def, shortestWalkCountThroughEdge_def]
  refine Nat.card_congr
    { toFun := fun p ↦
        ⟨p.1.reverse, by rw [Walk.length_reverse, p.2.1, edist_comm],
          by simpa [Walk.edges_reverse] using p.2.2⟩
      invFun := fun q ↦
        ⟨q.1.reverse, by rw [Walk.length_reverse, q.2.1, edist_comm],
          by simpa [Walk.edges_reverse] using q.2.2⟩
      left_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.1)
      right_inv := fun q ↦ Subtype.ext (Walk.reverse_reverse q.1) }

/-- Non-edges carry zero shortest-walk edge-traversal count. -/
theorem shortestWalkCountThroughEdge_eq_zero_of_not_mem_edgeSet {u v : V} {e : Sym2 V}
    (he : e ∉ G.edgeSet) : G.shortestWalkCountThroughEdge u v e = 0 := by
  have : IsEmpty {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} :=
    ⟨fun p ↦ he (p.1.edges_subset_edgeSet p.2.2)⟩
  rw [shortestWalkCountThroughEdge_def, Nat.card_of_isEmpty]

/-- Unreachable vertex pairs have zero shortest walks through any edge `e`. -/
theorem shortestWalkCountThroughEdge_eq_zero_of_not_reachable {u v : V}
    (h : ¬ G.Reachable u v) (e : Sym2 V) : G.shortestWalkCountThroughEdge u v e = 0 := by
  have : IsEmpty {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} :=
    ⟨fun p ↦ h ⟨p.1⟩⟩
  rw [shortestWalkCountThroughEdge_def, Nat.card_of_isEmpty]

/-- No shortest walk from a vertex `u` to itself traverses any edge. -/
@[simp]
theorem shortestWalkCountThroughEdge_self (G : SimpleGraph V) (u : V) (e : Sym2 V) :
    G.shortestWalkCountThroughEdge u u e = 0 := by
  have : IsEmpty {p : G.Walk u u // (p.length : ℕ∞) = G.edist u u ∧ e ∈ p.edges} :=
    ⟨by
      rintro ⟨p, hlen, hmem⟩
      cases p with
      | nil => simp at hmem
      | cons _ _ => simp at hlen⟩
  rw [shortestWalkCountThroughEdge_def, Nat.card_of_isEmpty]

/-- On a finite vertex type, `G.shortestWalkCountThroughEdge u v e` is positive if and only if
some shortest `u`--`v` walk traverses `e`. -/
theorem shortestWalkCountThroughEdge_pos_iff [Finite V] {u v : V} {e : Sym2 V} :
    0 < G.shortestWalkCountThroughEdge u v e ↔
      ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges := by
  rw [shortestWalkCountThroughEdge_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨p, hp⟩⟩, _⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨⟨⟨p, hp⟩⟩, inferInstance⟩⟩

/-- Graph isomorphisms preserve shortest-walk edge-traversal counts. -/
@[simp]
theorem Iso.shortestWalkCountThroughEdge_eq (φ : G ≃g H) (u v : V) (e : Sym2 V) :
    H.shortestWalkCountThroughEdge (φ u) (φ v) (Sym2.map φ e) =
      G.shortestWalkCountThroughEdge u v e := by
  rw [shortestWalkCountThroughEdge_def, shortestWalkCountThroughEdge_def]
  refine Nat.card_congr
    { toFun := fun q ↦
        ⟨(q.1.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v),
          by rw [Walk.length_copy, Walk.length_map, q.2.1, φ.edist_eq], by
            have hmem : Sym2.map φ.symm (Sym2.map φ e) ∈ (q.1.map φ.symm.toHom).edges := by
              rw [Walk.edges_map]
              exact List.mem_map_of_mem q.2.2
            have heq : Sym2.map φ.symm (Sym2.map φ e) = e := by
              rw [Sym2.map_map]
              simp
            rw [heq] at hmem
            simpa using hmem⟩
      invFun := fun p ↦
        ⟨p.1.map φ.toHom, by rw [Walk.length_map, p.2.1, φ.edist_eq], by
          rw [Walk.edges_map]
          exact List.mem_map_of_mem p.2.2⟩
      left_inv := fun q ↦ Subtype.ext <| Walk.ext_support <| by
        dsimp only
        rw [Walk.support_map, Walk.support_copy, Walk.support_map, List.map_map]
        simp
      right_inv := fun p ↦ Subtype.ext <| Walk.ext_support <| by
        dsimp only
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
        simp }

/-- **Orientation exclusivity** for Brandes edge traversal: for reachable vertices `u` and `v`, a
shortest path cannot simultaneously orient the pair `(a, b)` in both directions `u ⋯ a - b ⋯ v`
and `u ⋯ b - a ⋯ v`. -/
theorem not_edist_add_one_add_edist_swap {u v a b : V} (huv : G.Reachable u v)
    (h : G.edist u a + 1 + G.edist b v = G.edist u v) :
    ¬ (G.edist u b + 1 + G.edist a v = G.edist u v) := by
  intro hswap
  have huv_ne : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr huv
  have h1_ne : G.edist u a + 1 + G.edist b v ≠ ⊤ := h.symm ▸ huv_ne
  have h2_ne : G.edist u b + 1 + G.edist a v ≠ ⊤ := hswap.symm ▸ huv_ne
  have hua_ne : G.edist u a ≠ ⊤ :=
    WithTop.add_ne_top.mp (WithTop.add_ne_top.mp h1_ne).1 |>.1
  have hbv_ne : G.edist b v ≠ ⊤ := (WithTop.add_ne_top.mp h1_ne).2
  have hub_ne : G.edist u b ≠ ⊤ :=
    WithTop.add_ne_top.mp (WithTop.add_ne_top.mp h2_ne).1 |>.1
  have hav_ne : G.edist a v ≠ ⊤ := (WithTop.add_ne_top.mp h2_ne).2
  have huat := (reachable_of_edist_ne_top hua_ne).coe_dist_eq_edist
  have hbvt := (reachable_of_edist_ne_top hbv_ne).coe_dist_eq_edist
  have hubt := (reachable_of_edist_ne_top hub_ne).coe_dist_eq_edist
  have havt := (reachable_of_edist_ne_top hav_ne).coe_dist_eq_edist
  have huvt := huv.coe_dist_eq_edist
  have htri₁ : G.dist u v ≤ G.dist u a + G.dist a v := by
    have := G.edist_triangle (u := u) (v := a) (w := v)
    rw [← huvt, ← huat, ← havt, ← Nat.cast_add, Nat.cast_le] at this
    exact this
  have htri₂ : G.dist u v ≤ G.dist u b + G.dist b v := by
    have := G.edist_triangle (u := u) (v := b) (w := v)
    rw [← huvt, ← hubt, ← hbvt, ← Nat.cast_add, Nat.cast_le] at this
    exact this
  have hsum₁ : G.dist u a + 1 + G.dist b v = G.dist u v := by
    rw [← huat, ← hbvt, ← huvt] at h
    exact Nat.cast_injective (by simpa [Nat.cast_add] using h)
  have hsum₂ : G.dist u b + 1 + G.dist a v = G.dist u v := by
    rw [← hubt, ← havt, ← huvt] at hswap
    exact Nat.cast_injective (by simpa [Nat.cast_add] using hswap)
  omega

private lemma append_cons_length_eq_edist_iff {u v a b : V} (hadj : G.Adj a b)
    (q : G.Walk u a) (r : G.Walk b v)
    (hp : ((q.append (Walk.cons hadj r)).length : ℕ∞) = G.edist u v) :
    G.edist u a + 1 + G.edist b v = G.edist u v ∧
      (q.length : ℕ∞) = G.edist u a ∧ (r.length : ℕ∞) = G.edist b v := by
  have hua : G.Reachable u a := ⟨q⟩
  have hbv : G.Reachable b v := ⟨r⟩
  have huv : G.Reachable u v := ⟨q.append (Walk.cons hadj r)⟩
  have hlen : q.length + 1 + r.length = G.dist u v := by
    have hcast : ((q.length + 1 + r.length : ℕ) : ℕ∞) = (G.dist u v : ℕ∞) := by
      simpa [Walk.length_append, huv.coe_dist_eq_edist, add_assoc, add_comm, add_left_comm]
        using hp
    exact Nat.cast_injective hcast
  have htri : G.edist u v ≤ G.edist u a + 1 + G.edist b v := by
    calc
      G.edist u v ≤ G.edist u a + G.edist a v := G.edist_triangle
      _ ≤ G.edist u a + (G.edist a b + G.edist b v) :=
        add_le_add_right G.edist_triangle _
      _ = G.edist u a + 1 + G.edist b v := by
        rw [edist_eq_one_iff_adj.mpr hadj, add_assoc]
  have htri_nat : G.dist u v ≤ G.dist u a + 1 + G.dist b v := by
    rw [← hua.coe_dist_eq_edist, ← hbv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist] at htri
    exact Nat.cast_le.mp (by simpa [Nat.cast_add] using htri)
  have hqle : G.dist u a ≤ q.length := dist_le q
  have hrle : G.dist b v ≤ r.length := dist_le r
  have hqeq : q.length = G.dist u a := by omega
  have hreq : r.length = G.dist b v := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← hua.coe_dist_eq_edist, ← hbv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist]
    exact_mod_cast (by omega : G.dist u a + 1 + G.dist b v = G.dist u v)
  · rw [hqeq, hua.coe_dist_eq_edist]
  · rw [hreq, hbv.coe_dist_eq_edist]

private lemma append_cons_injective {u v a b : V} (hadj : G.Adj a b)
    {q₁ q₂ : G.Walk u a} {r₁ r₂ : G.Walk b v}
    (hq₁ : (q₁.length : ℕ∞) = G.edist u a) (hq₂ : (q₂.length : ℕ∞) = G.edist u a)
    (heq : q₁.append (Walk.cons hadj r₁) = q₂.append (Walk.cons hadj r₂)) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hlen : q₁.length = q₂.length := Nat.cast_injective (hq₁.trans hq₂.symm)
  have hsupp := congrArg Walk.support heq
  simp only [Walk.support_append, Walk.support_cons, List.tail_cons] at hsupp
  have hsupp_len : q₁.support.length = q₂.support.length := by
    simp [Walk.length_support, hlen]
  obtain ⟨hsq, hsr⟩ := List.append_inj hsupp hsupp_len
  exact ⟨Walk.support_injective hsq, Walk.support_injective hsr⟩

/-- Under `G.Adj a b` and `G.edist u a + 1 + G.edist b v = G.edist u v`, every shortest
`u`--`v` walk traversing `s(a, b)` splits uniquely into a shortest `u`--`a` walk and a shortest
`b`--`v` walk joined by `hadj`. -/
theorem existsUnique_shortestWalk_append_cons {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u a + 1 + G.edist b v = G.edist u v)
    (p : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ s(a, b) ∈ p.edges}) :
    ∃! qr : {q : G.Walk u a // (q.length : ℕ∞) = G.edist u a} ×
        {r : G.Walk b v // (r.length : ℕ∞) = G.edist b v},
      p.1 = qr.1.1.append (Walk.cons hadj qr.2.1) := by
  have hsub : hadj.toWalk.IsSubwalk p.1 := by
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges (p := p.1) hadj).mpr p.2.2 with hdir_sub | hswap_sub
    · exact hdir_sub
    · exfalso
      obtain ⟨q', r', hq'r'⟩ := hswap_sub
      have hp' : p.1 = q'.append (Walk.cons hadj.symm r') := by
        rw [← Walk.append_assoc, Adj.toWalk, Walk.cons_nil_append] at hq'r'
        exact hq'r'
      have hswap_edist :=
        (append_cons_length_eq_edist_iff hadj.symm q' r' (hp' ▸ p.2.1)).1
      exact not_edist_add_one_add_edist_swap ⟨p.1⟩ hdir hswap_edist
  obtain ⟨q, r, hqr⟩ := hsub
  have hp_eq : p.1 = q.append (Walk.cons hadj r) := by
    rw [← Walk.append_assoc, Adj.toWalk, Walk.cons_nil_append] at hqr
    exact hqr
  obtain ⟨_, hq, hr⟩ := append_cons_length_eq_edist_iff hadj q r (hp_eq ▸ p.2.1)
  refine ⟨(⟨q, hq⟩, ⟨r, hr⟩), hp_eq, fun ⟨⟨q', hq'⟩, ⟨r', hr'⟩⟩ heq' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := append_cons_injective hadj hq' hq (heq'.symm.trans hp_eq)
  rfl

/-- **Brandes edge-traversal decomposition equivalence**: when `G.Adj a b` and
`G.edist u a + 1 + G.edist b v = G.edist u v`, shortest `u`--`v` walks traversing `s(a, b)`
correspond bijectively to pairs consisting of a shortest `u`--`a` walk and a shortest `b`--`v`
walk, via `p = q.append (Walk.cons hadj r)`. -/
noncomputable def shortestWalkThroughEdgeEquiv {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u a + 1 + G.edist b v = G.edist u v) :
    {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ s(a, b) ∈ p.edges} ≃
      {q : G.Walk u a // (q.length : ℕ∞) = G.edist u a} ×
        {r : G.Walk b v // (r.length : ℕ∞) = G.edist b v} where
  toFun p := (existsUnique_shortestWalk_append_cons hadj hdir p).choose
  invFun qr :=
    ⟨qr.1.1.append (Walk.cons hadj qr.2.1),
      by
        rw [Walk.length_append, Walk.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one,
          qr.1.2, qr.2.2, ← add_assoc, add_comm (G.edist u a) (G.edist b v)]
        simpa [add_assoc, add_comm] using hdir,
      by simp⟩
  left_inv p := by
    apply Subtype.ext
    exact (existsUnique_shortestWalk_append_cons hadj hdir p).choose_spec.1.symm
  right_inv qr := by
    have hspec := (existsUnique_shortestWalk_append_cons hadj hdir
      ⟨qr.1.1.append (Walk.cons hadj qr.2.1),
        by
          rw [Walk.length_append, Walk.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one,
            qr.1.2, qr.2.2, ← add_assoc]
          simpa [add_assoc, add_comm] using hdir,
        by simp⟩).choose_spec.1
    obtain ⟨h1, h2⟩ := append_cons_injective hadj
      ((existsUnique_shortestWalk_append_cons hadj hdir _).choose.1.2) qr.1.2 hspec.symm
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- The inverse of `shortestWalkThroughEdgeEquiv` concatenates `q`, the edge `hadj`, and `r`. -/
@[simp]
theorem shortestWalkThroughEdgeEquiv_symm_apply_val {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u a + 1 + G.edist b v = G.edist u v)
    (qr : {q : G.Walk u a // (q.length : ℕ∞) = G.edist u a} ×
      {r : G.Walk b v // (r.length : ℕ∞) = G.edist b v}) :
    ((shortestWalkThroughEdgeEquiv hadj hdir).symm qr).1 =
      qr.1.1.append (Walk.cons hadj qr.2.1) :=
  rfl

/-- Applying `shortestWalkThroughEdgeEquiv` to a concatenated walk `q ++ (a - b) ++ r` recovers
`(q, r)`. -/
theorem shortestWalkThroughEdgeEquiv_apply_append {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u a + 1 + G.edist b v = G.edist u v)
    (q : {q : G.Walk u a // (q.length : ℕ∞) = G.edist u a})
    (r : {r : G.Walk b v // (r.length : ℕ∞) = G.edist b v})
    (hlen : ((q.1.append (Walk.cons hadj r.1)).length : ℕ∞) = G.edist u v)
    (hmem : s(a, b) ∈ (q.1.append (Walk.cons hadj r.1)).edges) :
    shortestWalkThroughEdgeEquiv hadj hdir ⟨q.1.append (Walk.cons hadj r.1), hlen, hmem⟩ =
      (q, r) :=
  (shortestWalkThroughEdgeEquiv hadj hdir).right_inv (q, r)

/-- Reconstructing a shortest walk from its `shortestWalkThroughEdgeEquiv` pair returns the
original walk. -/
theorem shortestWalkThroughEdgeEquiv_apply_append_eq {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u a + 1 + G.edist b v = G.edist u v)
    (p : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ s(a, b) ∈ p.edges}) :
    (shortestWalkThroughEdgeEquiv hadj hdir p).1.1.append
        (Walk.cons hadj (shortestWalkThroughEdgeEquiv hadj hdir p).2.1) = p.1 :=
  congrArg Subtype.val ((shortestWalkThroughEdgeEquiv hadj hdir).left_inv p)

/-- **Brandes edge-traversal decomposition (forward orientation)**: when `G.Adj a b` and
`G.edist u a + 1 + G.edist b v = G.edist u v`, the number of shortest `u`--`v` walks traversing
`s(a, b)` equals `G.shortestWalkCount u a * G.shortestWalkCount b v`. -/
theorem shortestWalkCountThroughEdge_eq_mul_of_edist_eq {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u a + 1 + G.edist b v = G.edist u v) :
    G.shortestWalkCountThroughEdge u v s(a, b) =
      G.shortestWalkCount u a * G.shortestWalkCount b v := by
  rw [shortestWalkCountThroughEdge_def,
    Nat.card_congr (shortestWalkThroughEdgeEquiv hadj hdir), Nat.card_prod,
    shortestWalkCount_def, shortestWalkCount_def]

/-- **Brandes edge-traversal decomposition (reverse orientation)**: when `G.Adj a b` and
`G.edist u b + 1 + G.edist a v = G.edist u v`, the number of shortest `u`--`v` walks traversing
`s(a, b)` equals `G.shortestWalkCount u b * G.shortestWalkCount a v`. -/
theorem shortestWalkCountThroughEdge_eq_mul_of_edist_eq_symm {u v a b : V} (hadj : G.Adj a b)
    (hdir : G.edist u b + 1 + G.edist a v = G.edist u v) :
    G.shortestWalkCountThroughEdge u v s(a, b) =
      G.shortestWalkCount u b * G.shortestWalkCount a v := by
  rw [Sym2.eq_swap]
  exact shortestWalkCountThroughEdge_eq_mul_of_edist_eq hadj.symm hdir

/-- **Brandes edge-traversal decomposition (off-geodesic case)**: if `G.Adj a b` and neither
orientation satisfies the geodesic distance identity, then zero shortest `u`--`v` walks traverse
`s(a, b)`. -/
theorem shortestWalkCountThroughEdge_eq_zero_of_ne_edist {u v a b : V} (hadj : G.Adj a b)
    (h₁ : G.edist u a + 1 + G.edist b v ≠ G.edist u v)
    (h₂ : G.edist u b + 1 + G.edist a v ≠ G.edist u v) :
    G.shortestWalkCountThroughEdge u v s(a, b) = 0 := by
  have : IsEmpty {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ s(a, b) ∈ p.edges} := by
    refine ⟨fun p ↦ ?_⟩
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges (p := p.1) hadj).mpr p.2.2 with hsub | hsub
    · obtain ⟨q, r, hqr⟩ := hsub
      have hp' : p.1 = q.append (Walk.cons hadj r) := by
        rw [← Walk.append_assoc, Adj.toWalk, Walk.cons_nil_append] at hqr
        exact hqr
      exact h₁ (append_cons_length_eq_edist_iff hadj q r (hp' ▸ p.2.1)).1
    · obtain ⟨q, r, hqr⟩ := hsub
      have hp' : p.1 = q.append (Walk.cons hadj.symm r) := by
        rw [← Walk.append_assoc, Adj.toWalk, Walk.cons_nil_append] at hqr
        exact hqr
      exact h₂ (append_cons_length_eq_edist_iff hadj.symm q r (hp' ▸ p.2.1)).1
  rw [shortestWalkCountThroughEdge_def, Nat.card_of_isEmpty]

/-- Combined piecewise Brandes edge-traversal decomposition for an adjacent pair `G.Adj a b`. -/
theorem shortestWalkCountThroughEdge_eq_ite {u v a b : V} (hadj : G.Adj a b) :
    G.shortestWalkCountThroughEdge u v s(a, b) =
      if G.edist u a + 1 + G.edist b v = G.edist u v then
        G.shortestWalkCount u a * G.shortestWalkCount b v
      else if G.edist u b + 1 + G.edist a v = G.edist u v then
        G.shortestWalkCount u b * G.shortestWalkCount a v
      else 0 := by
  split_ifs with h₁ h₂
  · exact shortestWalkCountThroughEdge_eq_mul_of_edist_eq hadj h₁
  · exact shortestWalkCountThroughEdge_eq_mul_of_edist_eq_symm hadj h₂
  · exact shortestWalkCountThroughEdge_eq_zero_of_ne_edist hadj h₁ h₂

/-- **Brandes edge-dependency criterion**: on a finite vertex type, every shortest `u`--`v` walk
traverses `e` if and only if `G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v`. -/
theorem forall_mem_edges_iff_shortestWalkCountThroughEdge_eq [Finite V] {u v : V}
    (e : Sym2 V) :
    (∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → e ∈ p.edges) ↔
      G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v := by
  let ι : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v ∧ e ∈ p.edges} →
      {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} :=
    fun p ↦ ⟨p.1, p.2.1⟩
  have hinj : Function.Injective ι :=
    fun p q h ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
  have hbij := Nat.bijective_iff_injective_and_card ι
  rw [← shortestWalkCountThroughEdge_def, ← shortestWalkCount_def] at hbij
  constructor
  · intro hall
    exact (hbij.mp ⟨hinj, fun ⟨p, hp⟩ ↦ ⟨⟨p, hp, hall p hp⟩, rfl⟩⟩).2
  · intro hcard p hp
    obtain ⟨q, hq⟩ := (hbij.mpr ⟨hinj, hcard⟩).2 ⟨p, hp⟩
    have hqp : q.1 = p := congrArg Subtype.val hq
    exact hqp ▸ q.2.2

end ThroughEdge

/-! ### 3. Dynamic edge-deletion distance and eccentricity stability -/

section DynamicEdgeDeletion

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting edges can only maintain or increase extended shortest-path distances. -/
theorem edist_le_edist_deleteEdges (G : SimpleGraph V) (s : Set (Sym2 V)) (u v : V) :
    G.edist u v ≤ (G.deleteEdges s).edist u v :=
  edist_anti (G.deleteEdges_le s)

/-- Deleting a set of edges `s` preserves the extended distance between `u` and `v` if and only
if either `u` and `v` are already unreachable in `G` or some shortest `u`--`v` walk avoids `s`. -/
theorem edist_deleteEdges_eq_iff (G : SimpleGraph V) (s : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges s).edist u v = G.edist u v ↔
      ¬ G.Reachable u v ∨
        ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ ∀ e ∈ p.edges, e ∉ s := by
  constructor
  · intro heq
    by_cases huv : G.Reachable u v
    · right
      have hne : (G.deleteEdges s).edist u v ≠ ⊤ :=
        heq.symm ▸ edist_ne_top_iff_reachable.mpr huv
      obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
      refine ⟨q.mapLe (G.deleteEdges_le s), by rw [Walk.length_mapLe, hq, heq], fun e he ↦ ?_⟩
      rw [Walk.edges_mapLe_eq_edges] at he
      exact ((edgeSet_deleteEdges (G := G) s).subset (q.edges_subset_edgeSet he)).2
    · exact Or.inl huv
  · rintro (hnot | ⟨p, hlen, havoid⟩)
    · have hnot' : ¬ (G.deleteEdges s).Reachable u v :=
        fun h ↦ hnot (h.mono (G.deleteEdges_le s))
      rw [edist_eq_top_of_not_reachable hnot, edist_eq_top_of_not_reachable hnot']
    · refine le_antisymm ?_ (G.edist_le_edist_deleteEdges s u v)
      have hle : (G.deleteEdges s).edist u v ≤ ((p.toDeleteEdges s havoid).length : ℕ∞) :=
        edist_le _
      simpa [hlen] using hle

/-- On a finite vertex type, deleting a single edge `e` preserves the extended distance between
reachable vertices `u` and `v` if and only if strictly fewer than all shortest `u`--`v` walks
traverse `e`. -/
theorem edist_deleteEdges_singleton_eq_iff_lt [Finite V] {u v : V} (huv : G.Reachable u v)
    (e : Sym2 V) :
    (G.deleteEdges {e}).edist u v = G.edist u v ↔
      G.shortestWalkCountThroughEdge u v e < G.shortestWalkCount u v := by
  rw [edist_deleteEdges_eq_iff]
  simp only [huv, not_true_eq_false, false_or, Set.mem_singleton_iff]
  have hle : G.shortestWalkCountThroughEdge u v e ≤ G.shortestWalkCount u v :=
    G.shortestWalkCountThroughEdge_le u v e
  have hcrit := G.forall_mem_edges_iff_shortestWalkCountThroughEdge_eq (u := u) (v := v) e
  constructor
  · rintro ⟨p, hlen, havoid⟩
    have hne : G.shortestWalkCountThroughEdge u v e ≠ G.shortestWalkCount u v := fun heq ↦
      havoid e (hcrit.mpr heq p hlen) rfl
    exact lt_of_le_of_ne hle hne
  · intro hlt
    by_contra! hall
    have hall' : ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → e ∈ p.edges := fun p hp ↦ by
      by_contra hnot
      obtain ⟨e', he', rfl⟩ := hall p hp
      exact hnot he'
    exact hlt.ne (hcrit.mp hall')

/-- On a finite vertex type, deleting a single edge `e` strictly increases the extended distance
between reachable vertices `u` and `v` if and only if every shortest `u`--`v` walk traverses `e`
(`shortestWalkCountThroughEdge u v e = shortestWalkCount u v`). -/
theorem edist_lt_edist_deleteEdges_singleton_iff [Finite V] {u v : V} (huv : G.Reachable u v)
    (e : Sym2 V) :
    G.edist u v < (G.deleteEdges {e}).edist u v ↔
      G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v := by
  have hle : G.edist u v ≤ (G.deleteEdges {e}).edist u v := G.edist_le_edist_deleteEdges {e} u v
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_comm, ne_eq,
    (G.edist_deleteEdges_singleton_eq_iff_lt huv e).not, not_lt]
  exact ⟨fun h ↦ le_antisymm (G.shortestWalkCountThroughEdge_le u v e) h, fun h ↦ h.ge⟩

/-- Deleting edges can only maintain or increase vertex eccentricities. -/
theorem eccent_le_eccent_deleteEdges (G : SimpleGraph V) (s : Set (Sym2 V)) (u : V) :
    G.eccent u ≤ (G.deleteEdges s).eccent u :=
  iSup_mono fun v ↦ G.edist_le_edist_deleteEdges s u v

/-- If deleting `s` preserves every extended distance from `u`, then it preserves `G.eccent u`. -/
theorem eccent_deleteEdges_eq_of_forall_edist_eq {s : Set (Sym2 V)} {u : V}
    (h : ∀ v, (G.deleteEdges s).edist u v = G.edist u v) :
    (G.deleteEdges s).eccent u = G.eccent u :=
  iSup_congr h

/-- Deleting edges `s` preserves `G.eccent u` if and only if every post-deletion distance from `u`
is bounded above by `G.eccent u`. -/
theorem eccent_deleteEdges_eq_iff (G : SimpleGraph V) (s : Set (Sym2 V)) (u : V) :
    (G.deleteEdges s).eccent u = G.eccent u ↔ ∀ v, (G.deleteEdges s).edist u v ≤ G.eccent u := by
  rw [le_antisymm_iff, and_iff_left (G.eccent_le_eccent_deleteEdges s u), eccent_le_iff]

/-- **Brandes eccentricity-stability test**: on a finite vertex type, deleting a single edge `e`
preserves `G.eccent u` if and only if every vertex `v` passing the Brandes edge-dependency test
(`G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v`) still has post-deletion
distance `(G.deleteEdges {e}).edist u v ≤ G.eccent u`. -/
theorem eccent_deleteEdges_singleton_eq_iff [Finite V] (G : SimpleGraph V) (e : Sym2 V)
    (u : V) :
    (G.deleteEdges {e}).eccent u = G.eccent u ↔
      ∀ v, G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v →
        (G.deleteEdges {e}).edist u v ≤ G.eccent u := by
  rw [G.eccent_deleteEdges_eq_iff {e} u]
  refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  by_cases huv : G.Reachable u v
  · by_cases heq : G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v
    · exact h v heq
    · have hlt : G.shortestWalkCountThroughEdge u v e < G.shortestWalkCount u v :=
        lt_of_le_of_ne (G.shortestWalkCountThroughEdge_le u v e) heq
      rw [(G.edist_deleteEdges_singleton_eq_iff_lt huv e).mpr hlt]
      exact edist_le_eccent
  · have htop : G.eccent u = ⊤ :=
      top_unique (edist_eq_top_of_not_reachable huv ▸ edist_le_eccent)
    rw [htop]
    exact le_top

end DynamicEdgeDeletion

/-! ### 4. Active and sharpness witnesses on `cycleGraph 4` -/

section CycleFourWitnesses

/-- In `cycleGraph 4`, the antipodal vertices `0` and `2` have extended distance `2`. -/
theorem edist_cycleGraph_four_zero_two : (cycleGraph 4).edist (0 : Fin 4) 2 = 2 :=
  edist_eq_two_iff.mpr
    ⟨by decide, by decide, ⟨1, (cycleGraph 4).mem_commonNeighbors.mpr ⟨by decide, by decide⟩⟩⟩

/-- Positive witness: `cycleGraph 4` has `2` shortest walks between `0` and `2`. -/
theorem shortestWalkCount_cycleGraph_four_zero_two :
    (cycleGraph 4).shortestWalkCount (0 : Fin 4) 2 = 2 := by
  rw [shortestWalkCount_def]
  have heq :
      {p : (cycleGraph 4).Walk 0 2 // (p.length : ℕ∞) = (cycleGraph 4).edist 0 2} ≃
        {p : (cycleGraph 4).Walk 0 2 // p.length = 2} :=
    { toFun := fun p ↦
        ⟨p.1, Nat.cast_injective (by simpa [edist_cycleGraph_four_zero_two] using p.2)⟩
      invFun := fun p ↦ ⟨p.1, by simp [p.2, edist_cycleGraph_four_zero_two]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcn : (cycleGraph 4).commonNeighbors (0 : Fin 4) 2 = ({1, 3} : Set (Fin 4)) := by
    ext x
    fin_cases x <;> decide
  rw [Nat.card_congr (heq.trans ((cycleGraph 4).walkLengthTwoEquivCommonNeighbors 0 2)), hcn,
    Nat.card_eq_card_toFinset]
  simp

/-- Positive witness: exactly `1` of the `2` shortest `0`--`2` walks in `cycleGraph 4` traverses
the edge `s(0, 1)`. -/
theorem shortestWalkCountThroughEdge_cycleGraph_four_zero_two :
    (cycleGraph 4).shortestWalkCountThroughEdge (0 : Fin 4) 2 s(0, 1) = 1 := by
  have hadj01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have hadj12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have hdir : (cycleGraph 4).edist (0 : Fin 4) 0 + 1 + (cycleGraph 4).edist 1 2 =
      (cycleGraph 4).edist 0 2 := by
    rw [edist_self, edist_eq_one_iff_adj.mpr hadj12, edist_cycleGraph_four_zero_two]
    rfl
  rw [shortestWalkCountThroughEdge_eq_mul_of_edist_eq hadj01 hdir, shortestWalkCount_self,
    shortestWalkCount_of_adj hadj12, mul_one]

/-- Deleting `s(0, 1)` from `cycleGraph 4` preserves `edist 0 2 = 2` (certified via the Brandes
edge-traversal inequality `1 < 2`). -/
theorem edist_deleteEdges_cycleGraph_four_zero_two :
    ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).edist 0 2 = 2 := by
  have hreach : (cycleGraph 4).Reachable (0 : Fin 4) 2 :=
    reachable_of_edist_ne_top (by rw [edist_cycleGraph_four_zero_two]; decide)
  have hlt :
      (cycleGraph 4).shortestWalkCountThroughEdge (0 : Fin 4) 2 s(0, 1) <
        (cycleGraph 4).shortestWalkCount 0 2 := by
    rw [shortestWalkCountThroughEdge_cycleGraph_four_zero_two,
      shortestWalkCount_cycleGraph_four_zero_two]
    decide
  rw [(edist_deleteEdges_singleton_eq_iff_lt hreach s(0, 1)).mpr hlt,
    edist_cycleGraph_four_zero_two]

/-- In `cycleGraph 4`, vertex `0` has eccentricity `2`. -/
theorem eccent_cycleGraph_four_zero : (cycleGraph 4).eccent (0 : Fin 4) = 2 := by
  refine le_antisymm ?_ (edist_cycleGraph_four_zero_two ▸ edist_le_eccent)
  rw [eccent_le_iff]
  intro v
  fin_cases v
  · simp
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
  · exact edist_cycleGraph_four_zero_two.le
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)

/-- In `cycleGraph 4`, `v = 2` is the unique vertex attaining `edist 0 v = eccent 0`. -/
theorem edist_eq_eccent_cycleGraph_four_zero_iff (v : Fin 4) :
    (cycleGraph 4).edist (0 : Fin 4) v = (cycleGraph 4).eccent 0 ↔ v = 2 := by
  rw [eccent_cycleGraph_four_zero]
  fin_cases v
  · simp
  · rw [edist_eq_one_iff_adj.mpr (by decide)]
    decide
  · simp [edist_cycleGraph_four_zero_two]
  · rw [edist_eq_one_iff_adj.mpr (by decide)]
    decide

/-- Deleting `s(0, 3)` from `cycleGraph 4` leaves the distance to the unique farthest vertex `2`
unchanged (`= 2`). -/
theorem edist_deleteEdges_cycleGraph_four_zero_three_preserve_two :
    ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).edist 0 2 = (cycleGraph 4).edist 0 2 := by
  rw [edist_cycleGraph_four_zero_two, edist_eq_two_iff]
  refine ⟨by decide, fun h ↦ absurd (deleteEdges_adj.mp h).1 (by decide), ⟨1, ?_⟩⟩
  rw [mem_commonNeighbors]
  exact ⟨deleteEdges_adj.mpr ⟨by decide, by decide⟩, deleteEdges_adj.mpr ⟨by decide, by decide⟩⟩

/-- Deleting `s(0, 3)` from `cycleGraph 4` increases `edist 0 3` from `1` to `3`. -/
theorem edist_deleteEdges_cycleGraph_four_zero_three_three :
    ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).edist 0 3 = 3 := by
  let G' := (cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}
  have h01 : G'.Adj 0 1 := deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have h12 : G'.Adj 1 2 := deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have h23 : G'.Adj 2 3 := deleteEdges_adj.mpr ⟨by decide, by decide⟩
  have hle : G'.edist 0 3 ≤ 3 :=
    edist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))
  have hcn : G'.commonNeighbors 0 3 = ∅ := by
    ext x
    simp only [G', mem_commonNeighbors, deleteEdges_adj, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨h0x, -⟩ h3x -
    fin_cases x <;> revert h0x h3x <;> decide
  have hlt : 2 < G'.edist 0 3 :=
    two_lt_edist_iff.mpr ⟨by decide, fun h ↦ (deleteEdges_adj.mp h).2 rfl, hcn⟩
  exact le_antisymm hle (Order.add_one_le_of_lt hlt)

/-- Deleting `s(0, 3)` from `cycleGraph 4` raises the eccentricity of `0` from `2` to `3`. -/
theorem eccent_deleteEdges_cycleGraph_four_zero_three :
    ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).eccent 0 = 3 := by
  let G' := (cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}
  refine le_antisymm ?_ (edist_deleteEdges_cycleGraph_four_zero_three_three ▸ edist_le_eccent)
  rw [eccent_le_iff]
  intro v
  fin_cases v
  · simp
  · have h01 : G'.Adj 0 1 := deleteEdges_adj.mpr ⟨by decide, by decide⟩
    exact (edist_eq_one_iff_adj.mpr h01).trans_le (by decide)
  · have h02 : G'.edist 0 2 = 2 :=
      edist_deleteEdges_cycleGraph_four_zero_three_preserve_two.trans
        edist_cycleGraph_four_zero_two
    exact h02.trans_le (by decide)
  · exact edist_deleteEdges_cycleGraph_four_zero_three_three.le

/-- **Sharpness counterexample** on `cycleGraph 4`: deleting `s(0, 3)` preserves `edist 0 v` for
every pre-deletion farthest vertex `v` attaining `eccent 0 = 2` (namely `v = 2`), yet strictly
increases `eccent 0` from `2` to `3`. -/
theorem eccent_deleteEdges_cycleGraph_four_zero_sharpness :
    (∀ v : Fin 4, (cycleGraph 4).edist 0 v = (cycleGraph 4).eccent 0 →
      ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).edist 0 v = (cycleGraph 4).edist 0 v) ∧
      ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).eccent 0 ≠ (cycleGraph 4).eccent 0 := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · rw [(edist_eq_eccent_cycleGraph_four_zero_iff v).mp hv]
    exact edist_deleteEdges_cycleGraph_four_zero_three_preserve_two
  · rw [eccent_deleteEdges_cycleGraph_four_zero_three, eccent_cycleGraph_four_zero]
    decide

end CycleFourWitnesses

end SimpleGraph
