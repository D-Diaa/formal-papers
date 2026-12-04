/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Union

/-!
# Stallings 2-Core, Single-Edge Addition Trichotomy, and White's Trivalent Edge Bound

This module develops the 2-core (Stallings core) `Graph.twoCore G` of a multigraph `G : Graph α β`,
defined as the union of all subgraphs `H ≤ G` whose every actual vertex has extended valency at
least `2`.

We establish:
1. **Closure-operator API on arbitrary multigraphs**:
   `twoCore_le`, `two_le_eDegree_twoCore`, `le_twoCore_of_two_le_eDegree`, `twoCore_mono`,
   `twoCore_idem`, `twoCore_bot`, `twoCore_eq_self_iff`, `twoCore_eq_bot_iff_vertexSet_eq_empty`.
2. **Forest vanishing and connectivity of the 2-core**:
   - `twoCore_eq_bot_iff_isForest`: on a finite multigraph (`Finite V(G)`), `G.twoCore = ⊥` (and
     equivalently `V(G.twoCore) = ∅`) if and only if `G.IsForest`.
   - `Connected.twoCore_connected`: on any connected multigraph `G` with `V(G.twoCore).Nonempty`,
     `G.twoCore` is connected (proved without finiteness assumptions by connecting any two vertices
     of `V(G.twoCore)` by a path in `G` and adjoining the path's traced graph).
3. **Single-edge addition trichotomy for the Stallings 2-core**:
   For a finite connected multigraph `G`, a spanning subgraph `Y ≤s G` with `E(G) = insert e E(Y)`,
   `e ∉ E(Y)`, and endpoints `G.IsLink e u v` lying in components `W₁, W₂` of `Y`:
   - `twoCore_eq_of_not_isTree_and_isTree`: if `¬ W₁.IsTree` and `W₂.IsTree`, then
     `e ∉ E(G.twoCore)` and `G.twoCore = W₁.twoCore`.
   - `mem_edgeSet_twoCore_of_not_isTree_and_not_isTree`: if `¬ W₁.IsTree` and `¬ W₂.IsTree`, then
     `e ∈ E(G.twoCore)`, `W₁.twoCore ≤ G.twoCore`, and `W₂.twoCore ≤ G.twoCore`.
   - `twoCore_of_isTree_and_isTree`: if `W₁.IsTree` and `W₂.IsTree`, then either `W₁ ≠ W₂` (in
     which case `G.IsTree` and `G.twoCore = ⊥`) or `W₁ = W₂` (in which case `e ∈ E(G.twoCore)` and
     `G.cyclomaticNumber = 1`).
4. **White's `3(r - 1)` trivalent edge bound**:
   - `Graph.ncard_edgeSet_le_three_mul_cyclomaticNumber_sub_one`: for any finite connected
     multigraph `G` with `2 ≤ G.cyclomaticNumber` and `∀ v ∈ V(G), 3 ≤ G.degree v`,
     `E(G).ncard ≤ 3 * (G.cyclomaticNumber - 1)`.
   - `Graph.ncard_edgeSet_eq_three_mul_cyclomaticNumber_sub_one_iff`: equality holds if and only if
     `G` is 3-regular (`∀ v ∈ V(G), G.degree v = 3`).
5. **Concrete witnesses**:
   Theta graph (2 vertices, 3 parallel edges achieving `|E| = 3 = 3 * (2 - 1)` with `twoCore = G`),
   lollipop graph (single loop plus a pendant edge, whose `twoCore` deletes the leaf), and
   2-vertex tree (`twoCore = ⊥`).

## Main declarations

* `Graph.twoCore`, `Graph.twoCore_def`, `Graph.mem_vertexSet_twoCore`,
  `Graph.mem_edgeSet_twoCore`, `Graph.twoCore_isLink`, `Graph.twoCore_le`,
  `Graph.two_le_eDegree_twoCore`, `Graph.le_twoCore_of_two_le_eDegree`, `Graph.twoCore_mono`,
  `Graph.twoCore_idem`, `Graph.twoCore_eq_self_iff`.
* `Graph.twoCore_eq_bot_iff_isForest`, `Graph.vertexSet_twoCore_eq_empty_iff_isForest`,
  `Graph.Connected.twoCore_connected`.
* `Graph.mem_vertexSet_components_of_insert`,
  `Graph.edgeSet_subset_union_components_of_insert`,
  `Graph.twoCore_eq_of_not_isTree_and_isTree`,
  `Graph.mem_edgeSet_twoCore_of_not_isTree_and_not_isTree`,
  `Graph.twoCore_of_isTree_and_isTree`.
* `Graph.ncard_edgeSet_le_three_mul_cyclomaticNumber_sub_one`,
  `Graph.ncard_edgeSet_eq_three_mul_cyclomaticNumber_sub_one_iff`.
* `Graph.thetaGraph_twoCore_and_trivalent_equality`,
  `Graph.lollipopGraph_twoCore_drops_leaf`,
  `Graph.twoVertexTree_twoCore_eq_bot`.
-/

public section

open Set
open scoped Graph

universe u v

namespace Graph

section BasicTwoCore

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The 2-core (Stallings core) of a multigraph `G`, defined as the union of all subgraphs `H ≤ G`
every vertex of which has extended valency at least `2` in `H`. -/
def twoCore (G : Graph α β) : Graph α β where
  vertexSet := {x : α | ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ x ∈ V(H)}
  edgeSet := {e : β | ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ e ∈ E(H)}
  IsLink e x y := ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ H.IsLink e x y
  isLink_symm _ _ := ⟨fun _ _ ⟨H, hHG, hdeg, hlink⟩ ↦ ⟨H, hHG, hdeg, hlink.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ := fun ⟨H₁, h₁, _, hl₁⟩ ⟨H₂, h₂, _, hl₂⟩ ↦
    (hl₁.mono h₁).left_eq_or_eq (hl₂.mono h₂)
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨H, hHG, hdeg, he⟩
      obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
      exact ⟨x, y, H, hHG, hdeg, hxy⟩
    · rintro ⟨x, y, H, hHG, hdeg, hxy⟩
      exact ⟨H, hHG, hdeg, hxy.edge_mem⟩
  left_mem_of_isLink _ _ _ := fun ⟨H, hHG, hdeg, hxy⟩ ↦ ⟨H, hHG, hdeg, hxy.left_mem⟩

/-- Unfolding characterization of `Graph.twoCore` on vertices and edges. -/
theorem twoCore_def (G : Graph α β) :
    V(G.twoCore) = {x : α | ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ x ∈ V(H)} ∧
      E(G.twoCore) = {e : β | ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ e ∈ E(H)} :=
  ⟨rfl, rfl⟩

/-- Vertex membership characterization for `G.twoCore`. -/
@[simp]
theorem mem_vertexSet_twoCore {x : α} :
    x ∈ V(G.twoCore) ↔ ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ x ∈ V(H) := Iff.rfl

/-- Edge membership characterization for `G.twoCore`. -/
@[simp]
theorem mem_edgeSet_twoCore {e : β} :
    e ∈ E(G.twoCore) ↔ ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ e ∈ E(H) := Iff.rfl

/-- Link characterization for `G.twoCore`. -/
@[simp]
theorem twoCore_isLink {e : β} {x y : α} :
    G.twoCore.IsLink e x y ↔ ∃ H ≤ G, (∀ v ∈ V(H), 2 ≤ H.eDegree v) ∧ H.IsLink e x y := Iff.rfl

/-- `G.twoCore` is a subgraph of `G`. -/
theorem twoCore_le (G : Graph α β) : G.twoCore ≤ G where
  vertexSet_mono _ := fun ⟨_, hHG, _, hx⟩ ↦ hHG.vertexSet_mono hx
  isLink_mono _ _ _ := fun ⟨_, hHG, _, hxy⟩ ↦ hxy.mono hHG

/-- Extended valency is monotone under subgraph inclusion. -/
theorem eDegree_mono (hHG : H ≤ G) (v : α) : H.eDegree v ≤ G.eDegree v := by
  rw [eDegree_def, eDegree_def]
  exact add_le_add
    (encard_le_encard fun _ he ↦ he.mono hHG)
    (encard_le_encard fun _ he ↦ he.mono hHG)

/-- Natural-number degree is monotone under subgraph inclusion when the supergraph has finite
incidence at `v`. -/
theorem degree_mono (hHG : H ≤ G) {v : α} (hfin : (G.incidenceSet v).Finite) :
    H.degree v ≤ G.degree v := by
  have hfinH : (H.incidenceSet v).Finite := hfin.subset fun _ he ↦ he.mono hHG
  have hle := eDegree_mono hHG v
  rw [← H.cast_degree_eq hfinH, ← G.cast_degree_eq hfin] at hle
  exact Nat.cast_le.mp hle

/-- Every subgraph `H ≤ G` with minimum extended valency at least `2` is contained in
`G.twoCore`. -/
theorem le_twoCore_of_two_le_eDegree (hHG : H ≤ G) (hdeg : ∀ v ∈ V(H), 2 ≤ H.eDegree v) :
    H ≤ G.twoCore where
  vertexSet_mono _ hx := ⟨H, hHG, hdeg, hx⟩
  isLink_mono _ _ _ hxy := ⟨H, hHG, hdeg, hxy⟩

/-- Every vertex of `G.twoCore` has extended valency at least `2` in `G.twoCore`. -/
theorem two_le_eDegree_twoCore (G : Graph α β) {v : α} (hv : v ∈ V(G.twoCore)) :
    2 ≤ G.twoCore.eDegree v := by
  obtain ⟨H, hHG, hdeg, hvH⟩ := hv
  exact (hdeg v hvH).trans (eDegree_mono (le_twoCore_of_two_le_eDegree hHG hdeg) v)

/-- Under `[Finite E(G)]`, every vertex of `G.twoCore` has natural-number degree at least `2`. -/
theorem two_le_degree_twoCore [Finite E(G)] {v : α} (hv : v ∈ V(G.twoCore)) :
    2 ≤ G.twoCore.degree v := by
  have hfin : (G.twoCore.incidenceSet v).Finite :=
    (G.finite_incidenceSet v).subset fun _ he ↦ he.mono G.twoCore_le
  have hle := G.two_le_eDegree_twoCore hv
  rw [← G.twoCore.cast_degree_eq hfin] at hle
  exact_mod_cast hle

/-- `Graph.twoCore` is monotone with respect to subgraph inclusion. -/
theorem twoCore_mono (hHG : H ≤ G) : H.twoCore ≤ G.twoCore :=
  le_twoCore_of_two_le_eDegree (H.twoCore_le.trans hHG) fun _ hv ↦ H.two_le_eDegree_twoCore hv

/-- `Graph.twoCore` is idempotent: `G.twoCore.twoCore = G.twoCore`. -/
@[simp]
theorem twoCore_idem (G : Graph α β) : G.twoCore.twoCore = G.twoCore :=
  le_antisymm G.twoCore.twoCore_le
    (le_twoCore_of_two_le_eDegree le_rfl fun _ hv ↦ G.two_le_eDegree_twoCore hv)

/-- The 2-core of the empty multigraph is empty. -/
@[simp]
theorem twoCore_bot : (⊥ : Graph α β).twoCore = ⊥ :=
  le_antisymm (twoCore_le ⊥) bot_le

/-- `G.twoCore = G` if and only if every vertex of `G` has extended valency at least `2`. -/
theorem twoCore_eq_self_iff : G.twoCore = G ↔ ∀ v ∈ V(G), 2 ≤ G.eDegree v :=
  ⟨fun h v hv ↦ by rw [← h]; exact G.two_le_eDegree_twoCore (h.symm ▸ hv),
    fun h ↦ le_antisymm G.twoCore_le (le_twoCore_of_two_le_eDegree le_rfl h)⟩

/-- `G.twoCore = ⊥` if and only if `V(G.twoCore) = ∅`. -/
theorem twoCore_eq_bot_iff_vertexSet_eq_empty : G.twoCore = ⊥ ↔ V(G.twoCore) = ∅ :=
  ⟨fun h ↦ by simp [h], fun h ↦ vertexSet_eq_empty_iff.mp h⟩

end BasicTwoCore

/-! ### Walk Subgraphs, Forest Vanishing, and Connectivity of the 2-Core -/

section ForestAndConnectivity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Any edge `e` incident to a vertex `v` in a walk `q` other than its endpoint or start is
accompanied by an earlier/later distinct edge in `q`. Here we prove directly that in a cycle
`p : G.Walk x x`, every vertex `v ∈ p.support` has extended valency at least `2` in
`G.walkGraph p`. -/
private theorem walkGraph_eDegree_ge_two_of_isCycle {x : α} {p : G.Walk x x}
    (hp : p.IsCycle) {v : α} (hv : v ∈ V(G.walkGraph p)) :
    2 ≤ (G.walkGraph p).eDegree v := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | @cons _ y _ e₀ h₀ q =>
    obtain ⟨hq, he₀q⟩ := (Walk.cons_isCycle_iff e₀ h₀ q).mp hp
    let C := G.walkGraph (Walk.cons e₀ h₀ q)
    have hv' : v ∈ (Walk.cons e₀ h₀ q).support := by
      simpa [C, Walk.vertexSet_walkGraph] using hv
    by_cases hloop : y = x
    · subst hloop
      have hqnil : q = .nil := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hq)
      subst hqnil
      have hvx : v = y := by simpa using hv'
      subst hvx
      have hlp : C.IsLoopAt e₀ v := (Walk.walkGraph_isLink _ e₀ v v).mpr ⟨h₀, by simp⟩
      have h1 : (1 : ℕ∞) ≤ (C.loopSet v).encard :=
        Order.one_le_iff_ne_zero.mpr (by rw [encard_ne_zero]; exact ⟨e₀, hlp⟩)
      have h2 : (1 : ℕ∞) ≤ (C.incidenceSet v).encard :=
        h1.trans (encard_le_encard (C.loopSet_subset_incidenceSet v))
      rw [eDegree_def]
      calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
        _ ≤ (C.incidenceSet v).encard + (C.loopSet v).encard := add_le_add h2 h1
    · have hne_edges : ∀ e₁ e₂ : β, e₁ ≠ e₂ → C.Inc e₁ v → C.Inc e₂ v → 2 ≤ C.eDegree v := by
        intro e₁ e₂ hne h₁ h₂
        have hsub : ({e₁, e₂} : Set β) ⊆ C.incidenceSet v := by
          rintro f (rfl | rfl) <;> assumption
        have hcard : (2 : ℕ∞) ≤ (C.incidenceSet v).encard := by
          calc (2 : ℕ∞) = ({e₁, e₂} : Set β).encard := by rw [encard_pair hne]
            _ ≤ (C.incidenceSet v).encard := encard_le_encard hsub
        rw [eDegree_def]
        exact hcard.trans le_self_add
      have hv_q : v ∈ q.support := by
        rw [Walk.support_cons, List.mem_cons] at hv'
        rcases hv' with rfl | hvq
        · exact Walk.end_mem_support q
        · exact hvq
      by_cases hvx : v = x
      · subst hvx
        cases hqr : q.reverse with
        | nil =>
          have hq_nil : q = .nil := by simpa using congrArg Walk.reverse hqr
          subst hq_nil
          exact (hloop rfl).elim
        | @cons _ w _ e₁ h₁ r' =>
          have he₁_mem : e₁ ∈ q.edges := by
            have : e₁ ∈ q.reverse.edges := by rw [hqr, Walk.edges_cons]; exact List.mem_cons_self
            rwa [Walk.edges_reverse, List.mem_reverse] at this
          have hne : e₀ ≠ e₁ := fun heq ↦ he₀q (heq ▸ he₁_mem)
          have he₀_C : e₀ ∈ (Walk.cons e₀ h₀ q).edges := by
            rw [Walk.edges_cons]; exact List.mem_cons_self
          have he₁_C : e₁ ∈ (Walk.cons e₀ h₀ q).edges := by
            rw [Walk.edges_cons]; exact List.mem_cons_of_mem e₀ he₁_mem
          exact hne_edges e₀ e₁ hne
            ⟨y, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₀, he₀_C⟩⟩
            ⟨w, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₁, he₁_C⟩⟩
      · obtain ⟨q₁, q₂, hsplit⟩ := Walk.mem_support_iff_exists_append.mp hv_q
        cases q₂ with
        | nil => exact (hvx rfl).elim
        | @cons _ w₂ _ e₂ h₂ q₂' =>
          by_cases hvy : v = y
          · subst hvy
            have he₂_q : e₂ ∈ q.edges := by
              rw [hsplit, Walk.edges_append, Walk.edges_cons]
              exact List.mem_append_right _ List.mem_cons_self
            have hne : e₀ ≠ e₂ := fun heq ↦ he₀q (heq ▸ he₂_q)
            have he₀_C : e₀ ∈ (Walk.cons e₀ h₀ q).edges := by
              rw [Walk.edges_cons]; exact List.mem_cons_self
            have he₂_C : e₂ ∈ (Walk.cons e₀ h₀ q).edges := by
              rw [Walk.edges_cons]; exact List.mem_cons_of_mem e₀ he₂_q
            exact hne_edges e₀ e₂ hne
              ⟨x, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₀.symm, he₀_C⟩⟩
              ⟨w₂, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₂, he₂_C⟩⟩
          · cases hq₁r : q₁.reverse with
            | nil =>
              have hq₁n : q₁ = .nil := by simpa using congrArg Walk.reverse hq₁r
              cases hq₁n
              exact (hvy rfl).elim
            | @cons _ w₁ _ e₁ h₁ r₁ =>
              have he₁_q₁ : e₁ ∈ q₁.edges := by
                have : e₁ ∈ q₁.reverse.edges := by
                  rw [hq₁r, Walk.edges_cons]; exact List.mem_cons_self
                rwa [Walk.edges_reverse, List.mem_reverse] at this
              have he₁_q : e₁ ∈ q.edges := by
                rw [hsplit, Walk.edges_append]; exact List.mem_append_left _ he₁_q₁
              have he₂_q : e₂ ∈ q.edges := by
                rw [hsplit, Walk.edges_append, Walk.edges_cons]
                exact List.mem_append_right _ List.mem_cons_self
              have htrail : (q₁.edges ++ e₂ :: q₂'.edges).Nodup := by
                rw [← Walk.edges_cons e₂ h₂ q₂', ← Walk.edges_append, ← hsplit]
                exact (Walk.isTrail_def q).mp hq.isTrail
              have hne : e₁ ≠ e₂ := fun heq ↦
                List.disjoint_of_nodup_append htrail he₁_q₁ (heq ▸ List.mem_cons_self)
              have he₁_C : e₁ ∈ (Walk.cons e₀ h₀ q).edges := by
                rw [Walk.edges_cons]; exact List.mem_cons_of_mem e₀ he₁_q
              have he₂_C : e₂ ∈ (Walk.cons e₀ h₀ q).edges := by
                rw [Walk.edges_cons]; exact List.mem_cons_of_mem e₀ he₂_q
              exact hne_edges e₁ e₂ hne
                ⟨w₁, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₁, he₁_C⟩⟩
                ⟨w₂, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₂, he₂_C⟩⟩

/-- Every cycle in `G` has all its vertices and edges inside `G.twoCore`. -/
theorem Walk.IsCycle.subset_twoCore {x : α} {p : G.Walk x x} (hp : p.IsCycle) :
    (∀ v ∈ p.support, v ∈ V(G.twoCore)) ∧ (∀ e ∈ p.edges, e ∈ E(G.twoCore)) := by
  have hx : x ∈ V(G) := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ h _ => exact h.left_mem
  have hle : G.walkGraph p ≤ G.twoCore :=
    le_twoCore_of_two_le_eDegree (p.walkGraph_le hx)
      (fun _ hv ↦ walkGraph_eDegree_ge_two_of_isCycle hp hv)
  exact ⟨fun v hv ↦ hle.vertexSet_mono (by simpa [Walk.vertexSet_walkGraph] using hv),
    fun e he ↦ hle.edgeSet_mono ((p.mem_edgeSet_walkGraph e).mpr he)⟩

private theorem one_le_componentCount_of_nonempty (hG : V(G).Nonempty)
    [Finite G.ConnectedComponent] : 1 ≤ G.componentCount := by
  obtain ⟨x, hx⟩ := hG
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentOf x hx⟩
  have hpos : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
  rwa [componentCount_def]

/-- Every finite nonempty forest has a vertex of extended valency at most `1`. -/
theorem IsForest.exists_eDegree_le_one [Finite V(G)] (hF : G.IsForest) (hne : V(G).Nonempty) :
    ∃ v ∈ V(G), G.eDegree v ≤ 1 := by
  have : Finite E(G) := hF.finite_edgeSet.to_subtype
  have hident := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have : Finite G.ConnectedComponent := Finite.of_equiv _ G.connectedComponentEquiv.symm
  have hcomp_pos : 1 ≤ G.componentCount := one_le_componentCount_of_nonempty hne
  have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  by_contra hall
  push Not at hall
  have hdeg_ge : ∀ v ∈ (Set.toFinite V(G)).toFinset, 2 ≤ G.degree v := by
    intro v hv
    have hvV : v ∈ V(G) := (Set.Finite.mem_toFinset _).mp hv
    have hlt := hall v hvV
    have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
    rw [← G.cast_degree_eq hfin] at hlt
    have h1 : 1 < G.degree v := by exact_mod_cast hlt
    omega
  have hsum_ge : 2 * (Set.toFinite V(G)).toFinset.card ≤
      ∑ v ∈ (Set.toFinite V(G)).toFinset, G.degree v := by
    calc 2 * (Set.toFinite V(G)).toFinset.card
        = ∑ _v ∈ (Set.toFinite V(G)).toFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ (Set.toFinite V(G)).toFinset, G.degree v := Finset.sum_le_sum hdeg_ge
  have hcardV : (Set.toFinite V(G)).toFinset.card = V(G).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  omega

/-- On a multigraph with finitely many vertices, `V(G.twoCore) = ∅` if and only if `G` is a
forest. -/
theorem vertexSet_twoCore_eq_empty_iff_isForest [Finite V(G)] :
    V(G.twoCore) = ∅ ↔ G.IsForest := by
  constructor
  · intro hempty
    rw [isForest_def]
    intro x p hp
    have hx : x ∈ V(G.twoCore) := hp.subset_twoCore.1 x (Walk.start_mem_support p)
    rw [hempty] at hx
    exact hx
  · intro hF
    by_contra hne
    have hnonempty : V(G.twoCore).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have : Finite V(G.twoCore) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset G.twoCore_le.vertexSet_mono)
    have hFcore : G.twoCore.IsForest := hF.anti G.twoCore_le
    obtain ⟨v, hv, hdeg⟩ := hFcore.exists_eDegree_le_one hnonempty
    have hge := G.two_le_eDegree_twoCore hv
    have h21 : (2 : ℕ∞) ≤ 1 := hge.trans hdeg
    exact absurd h21 (by decide)

/-- On a multigraph with finitely many vertices, `G.twoCore = ⊥` if and only if `G` is a forest. -/
theorem twoCore_eq_bot_iff_isForest [Finite V(G)] : G.twoCore = ⊥ ↔ G.IsForest :=
  twoCore_eq_bot_iff_vertexSet_eq_empty.trans vertexSet_twoCore_eq_empty_iff_isForest

/-- Adding a finite simple path `p` whose endpoints both lie in `V(G.twoCore)` yields a subgraph
of `G` with minimum extended valency at least `2`, so the entire path `p` lies in `G.twoCore`. -/
private theorem walkGraph_le_twoCore_of_endpoints_mem {x y : α} {p : G.Walk x y}
    (hp : p.IsPath) (hx : x ∈ V(G.twoCore)) (hy : y ∈ V(G.twoCore)) :
    G.walkGraph p ≤ G.twoCore := by
  have hxG : x ∈ V(G) := G.twoCore_le.vertexSet_mono hx
  let P := G.walkGraph p
  have hPG : P ≤ G := p.walkGraph_le hxG
  have hcomp : G.twoCore.Compatible P := Compatible.of_le_le G.twoCore_le hPG
  have hU_le : hcomp.union ≤ G := IsSubgraph.union_le G.twoCore_le hPG
  have hdeg : ∀ v ∈ V(hcomp.union), 2 ≤ hcomp.union.eDegree v := by
    intro v hv
    rw [hcomp.vertexSet_union] at hv
    rcases hv with hvC | hvP
    · exact (G.two_le_eDegree_twoCore hvC).trans (eDegree_mono hcomp.left_le_union v)
    · by_cases hvx : v = x
      · subst hvx
        exact (G.two_le_eDegree_twoCore hx).trans (eDegree_mono hcomp.left_le_union v)
      · by_cases hvy : v = y
        · subst hvy
          exact (G.two_le_eDegree_twoCore hy).trans (eDegree_mono hcomp.left_le_union v)
        · have hv_supp : v ∈ p.support := by simpa [P, Walk.vertexSet_walkGraph] using hvP
          obtain ⟨q₁, q₂, hsplit⟩ := Walk.mem_support_iff_exists_append.mp hv_supp
          cases q₂ with
          | nil => exact (hvy rfl).elim
          | @cons _ w₂ _ e₂ h₂ q₂' =>
            cases hq₁r : q₁.reverse with
            | nil =>
              have hq₁n : q₁ = .nil := by simpa using congrArg Walk.reverse hq₁r
              cases hq₁n
              exact (hvx rfl).elim
            | @cons _ w₁ _ e₁ h₁ r₁ =>
              have he₁_q₁ : e₁ ∈ q₁.edges := by
                have : e₁ ∈ q₁.reverse.edges := by
                  rw [hq₁r, Walk.edges_cons]; exact List.mem_cons_self
                rwa [Walk.edges_reverse, List.mem_reverse] at this
              have he₁_p : e₁ ∈ p.edges := by
                rw [hsplit, Walk.edges_append]; exact List.mem_append_left _ he₁_q₁
              have he₂_p : e₂ ∈ p.edges := by
                rw [hsplit, Walk.edges_append, Walk.edges_cons]
                exact List.mem_append_right _ List.mem_cons_self
              have htrail : (q₁.edges ++ e₂ :: q₂'.edges).Nodup := by
                rw [← Walk.edges_cons e₂ h₂ q₂', ← Walk.edges_append, ← hsplit]
                exact (Walk.isTrail_def p).mp hp.isTrail
              have hne : e₁ ≠ e₂ := fun heq ↦
                List.disjoint_of_nodup_append htrail he₁_q₁ (heq ▸ List.mem_cons_self)
              have hsub : ({e₁, e₂} : Set β) ⊆ P.incidenceSet v := by
                rintro f (rfl | rfl)
                · exact ⟨w₁, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₁, he₁_p⟩⟩
                · exact ⟨w₂, (Walk.walkGraph_isLink _ _ _ _).mpr ⟨h₂, he₂_p⟩⟩
              have hPdeg : 2 ≤ P.eDegree v := by
                rw [eDegree_def]
                calc (2 : ℕ∞) = ({e₁, e₂} : Set β).encard := by rw [encard_pair hne]
                  _ ≤ (P.incidenceSet v).encard := encard_le_encard hsub
                  _ ≤ (P.incidenceSet v).encard + (P.loopSet v).encard := le_self_add
              exact hPdeg.trans (eDegree_mono hcomp.right_le_union v)
  exact hcomp.right_le_union.trans (le_twoCore_of_two_le_eDegree hU_le hdeg)

/-- Every path in `G` whose endpoints lie in `V(G.twoCore)` is contained entirely in
`G.twoCore`. -/
theorem Walk.IsPath.subset_twoCore {x y : α} {p : G.Walk x y} (hp : p.IsPath)
    (hx : x ∈ V(G.twoCore)) (hy : y ∈ V(G.twoCore)) :
    (∀ v ∈ p.support, v ∈ V(G.twoCore)) ∧ (∀ e ∈ p.edges, e ∈ E(G.twoCore)) := by
  have hle := walkGraph_le_twoCore_of_endpoints_mem hp hx hy
  exact ⟨fun v hv ↦ hle.vertexSet_mono (by simpa [Walk.vertexSet_walkGraph] using hv),
    fun e he ↦ hle.edgeSet_mono ((p.mem_edgeSet_walkGraph e).mpr he)⟩

/-- If `G` is connected and `V(G.twoCore)` is nonempty, then `G.twoCore` is connected. -/
theorem Connected.twoCore_connected (hG : G.Connected) (hne : V(G.twoCore).Nonempty) :
    G.twoCore.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨hne, fun x y hx hy ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hG.reachable (G.twoCore_le.vertexSet_mono hx)
    (G.twoCore_le.vertexSet_mono hy)).exists_isPath
  have hsub := hp.subset_twoCore hx hy
  exact (p.transfer G.twoCore_le fun e he ↦ hsub.2 e he).reachable hx

end ForestAndConnectivity

/-! ### Single-Edge Addition Trichotomy for the Stallings 2-Core -/

section EdgeAdditionTrichotomy

variable {α : Type u} {β : Type v} {G Y : Graph α β}

/-- Any subgraph of `G` contained in `Y` whose vertices lie in a single component `C` of `Y`
is a subgraph of `C`. -/
private theorem le_component_of_le_and_vertexSet_subset {C H : Graph α β}
    (hC : C.IsConnectedComponentOf Y) (hHY : H ≤ Y) (hV : V(H) ⊆ V(C)) : H ≤ C :=
  hC.isInducedSubgraph.le_of_le_subset hHY hV

/-- Deleting an edge `e` from `G` when `Y ≤s G` and `E(G) = insert e E(Y)` with `e ∉ E(Y)`
recovers `Y`. -/
private theorem deleteEdges_singleton_eq_of_insert {e : β}
    (hY : Y ≤s G) (hE : E(G) = insert e E(Y)) (heY : e ∉ E(Y)) :
    G.deleteEdges {e} = Y := by
  refine (Compatible.of_le_le deleteEdges_le hY.le).ext ?_ ?_
  · rw [vertexSet_deleteEdges, hY.vertexSet_eq]
  · rw [edgeSet_deleteEdges, hE, insert_sdiff_self_of_notMem heY]

/-- In a connected multigraph `G` with `Y ≤s G`, `E(G) = insert e E(Y)`, `e ∉ E(Y)`, and
`G.IsLink e u v` with `u ∈ V(W₁)` and `v ∈ V(W₂)`, every vertex of `Y` belongs to `V(W₁) ∪ V(W₂)`.
-/
theorem mem_vertexSet_components_of_insert {e : β} {u v : α} {W₁ W₂ : Graph α β}
    (hG : G.Connected) (hY : Y ≤s G) (hE : E(G) = insert e E(Y))
    (hlink : G.IsLink e u v) (hW₁ : W₁.IsConnectedComponentOf Y)
    (hW₂ : W₂.IsConnectedComponentOf Y) (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂)) :
    ∀ z ∈ V(Y), z ∈ V(W₁) ∨ z ∈ V(W₂) := by
  intro z hz
  have hreachG : G.Reachable u z := hG.reachable hlink.left_mem (hY.vertexSet_eq ▸ hz)
  obtain ⟨p, hp⟩ := hreachG.exists_isPath
  by_cases hep : e ∈ p.edges
  · obtain ⟨a, b, hab, q₁, q₂, rfl⟩ := Walk.mem_edges_iff_exists_append.mp hep
    have htrail : (q₁.edges ++ e :: q₂.edges).Nodup := by
      simpa [Walk.edges_append, Walk.edges_cons, Walk.isTrail_def] using hp.isTrail
    have he_not_q₂ : e ∉ q₂.edges := fun hmem ↦
      (List.nodup_cons.mp (List.nodup_append.mp htrail).2.1).1 hmem
    have hq₂Y : Y.Reachable b z := by
      have htr : ∀ f ∈ q₂.edges, f ∈ E(Y) := fun f hf ↦ by
        have hfG : f ∈ E(G) := q₂.edges_subset_edgeSet hf
        rw [hE, mem_insert_iff] at hfG
        exact hfG.resolve_left fun hfe ↦ he_not_q₂ (hfe ▸ hf)
      have hbY : b ∈ V(Y) := hY.vertexSet_eq ▸ hab.right_mem
      exact (q₂.transfer hY.le htr).reachable hbY
    rcases hlink.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (hW₂.isClosedSubgraph.mem_vertexSet_of_reachable hv hq₂Y)
    · exact Or.inl (hW₁.isClosedSubgraph.mem_vertexSet_of_reachable hu hq₂Y)
  · have htr : ∀ f ∈ p.edges, f ∈ E(Y) := fun f hf ↦ by
      have hfG : f ∈ E(G) := p.edges_subset_edgeSet hf
      rw [hE, mem_insert_iff] at hfG
      exact hfG.resolve_left fun hfe ↦ hep (hfe ▸ hf)
    have huY : u ∈ V(Y) := hY.vertexSet_eq ▸ hlink.left_mem
    exact Or.inl (hW₁.isClosedSubgraph.mem_vertexSet_of_reachable hu
      ((p.transfer hY.le htr).reachable huY))

/-- In a connected multigraph `G` with `Y ≤s G`, `E(G) = insert e E(Y)`, and `G.IsLink e u v`
with `u ∈ V(W₁)` and `v ∈ V(W₂)` for connected components `W₁, W₂` of `Y`, every edge of `Y`
belongs to `E(W₁) ∪ E(W₂)`. -/
theorem edgeSet_subset_union_components_of_insert {e : β} {u v : α} {W₁ W₂ : Graph α β}
    (hG : G.Connected) (hY : Y ≤s G) (hE : E(G) = insert e E(Y))
    (hlink : G.IsLink e u v) (hW₁ : W₁.IsConnectedComponentOf Y)
    (hW₂ : W₂.IsConnectedComponentOf Y) (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂)) :
    E(Y) ⊆ E(W₁) ∪ E(W₂) := fun _ hf ↦ by
  obtain ⟨a, _, hab⟩ := exists_isLink_of_mem_edgeSet hf
  exact (mem_vertexSet_components_of_insert hG hY hE hlink hW₁ hW₂ hu hv a hab.left_mem).imp
    (hW₁.isClosedSubgraph.closed hab.inc_left) (hW₂.isClosedSubgraph.closed hab.inc_left)

/-- **Single-Edge Addition Trichotomy, Case 1 (Non-tree + Tree)**:
Let `G` be a finite connected multigraph obtained from a spanning subgraph `Y ≤s G` by adding a
single edge `e ∉ E(Y)` linking `u` and `v`, lying in components `W₁, W₂` of `Y`.
If `W₁` is not a tree and `W₂` is a tree, then `e ∉ E(G.twoCore)` and `G.twoCore = W₁.twoCore`. -/
theorem twoCore_eq_of_not_isTree_and_isTree [Finite V(G)] [Finite E(G)]
    {e : β} {u v : α} {W₁ W₂ : Graph α β}
    (hG : G.Connected) (hY : Y ≤s G) (hE : E(G) = insert e E(Y)) (heY : e ∉ E(Y))
    (hlink : G.IsLink e u v)
    (hW₁ : W₁.IsConnectedComponentOf Y) (hW₂ : W₂.IsConnectedComponentOf Y)
    (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂))
    (hW₁_nt : ¬ W₁.IsTree) (hW₂_t : W₂.IsTree) :
    e ∉ E(G.twoCore) ∧ G.twoCore = W₁.twoCore := by
  classical
  have hdel : G.deleteEdges {e} = Y := deleteEdges_singleton_eq_of_insert hY hE heY
  have hW₁₂ : W₁ ≠ W₂ := fun h ↦ hW₁_nt (h ▸ hW₂_t)
  have hY_comps := mem_vertexSet_components_of_insert hG hY hE hlink hW₁ hW₂ hu hv
  have hdisj : Disjoint V(W₁) V(W₂) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hW₁₂ (hW₁.eq_of_mem_of_mem hW₂ hz₁ hz₂)
  have hnoW₂ : ∀ z ∈ V(W₂), z ∉ V(G.twoCore) := by
    intro z hzW₂ hzC
    have hleW₂ : G.induce V(W₂) ≤ W₂ := by
      refine ⟨by simp, fun f a b hfab ↦ ?_⟩
      rw [induce_isLink] at hfab
      obtain ⟨hfG, haW₂, hbW₂⟩ := hfab
      have hfe : f ≠ e := by
        rintro rfl
        rcases hlink.eq_and_eq_or_eq_and_eq hfG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdisj.le_bot ⟨hu, haW₂⟩
        · exact hdisj.le_bot ⟨hu, hbW₂⟩
      have hfY : f ∈ E(Y) := by
        have := hfG.edge_mem; rw [hE, mem_insert_iff] at this; exact this.resolve_left hfe
      have hfYlink : Y.IsLink f a b := hfG.of_compatible (Compatible.of_le hY.le).symm hfY
      exact hW₂.isInducedSubgraph.isLink_of_mem_mem hfYlink haW₂ hbW₂
    let K := G.twoCore.induce (V(G.twoCore) ∩ V(W₂))
    have hKV : V(K) = V(G.twoCore) ∩ V(W₂) := vertexSet_induce _ _
    have hK_le_ind : K ≤ G.induce V(W₂) :=
      { vertexSet_mono := by simp [hKV]
        isLink_mono := fun f a b hfab ↦ by
          rw [induce_isLink] at hfab ⊢
          exact ⟨hfab.1.mono G.twoCore_le, hfab.2.1.2, hfab.2.2.2⟩ }
    have hK_le_W₂' : K ≤ W₂ := hK_le_ind.trans hleW₂
    have hK_forest : K.IsForest := hW₂_t.isForest.anti hK_le_W₂'
    have hK_ne : V(K).Nonempty := ⟨z, by rw [hKV]; exact ⟨hzC, hzW₂⟩⟩
    have : Finite V(K) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset (hK_le_W₂'.vertexSet_mono.trans
        (hW₂.le.vertexSet_mono.trans hY.le.vertexSet_mono)))
    have : Finite E(K) := hK_forest.finite_edgeSet.to_subtype
    have hK_deg : ∀ w ∈ V(K), (w ≠ v → 2 ≤ K.degree w) ∧ (w = v → 1 ≤ K.degree w) := by
      intro w hwK
      have hwC : w ∈ V(G.twoCore) := (hKV ▸ hwK).1
      have hwW₂ : w ∈ V(W₂) := (hKV ▸ hwK).2
      have hfinC : (G.twoCore.incidenceSet w).Finite :=
        (G.finite_incidenceSet w).subset fun _ hf ↦ hf.mono G.twoCore_le
      have hfinK : (K.incidenceSet w).Finite := K.finite_incidenceSet w
      have hCdeg : 2 ≤ G.twoCore.degree w := two_le_degree_twoCore hwC
      have hsub_inc : G.twoCore.incidenceSet w \ {e} ⊆ K.incidenceSet w := by
        intro f ⟨hfinc, hfe⟩
        obtain ⟨y', hwy'⟩ := hfinc
        have hfG : G.IsLink f w y' := hwy'.mono G.twoCore_le
        have hfY : f ∈ E(Y) := by
          have := hfG.edge_mem; rw [hE, mem_insert_iff] at this; exact this.resolve_left hfe
        have hfYlink : Y.IsLink f w y' := hfG.of_compatible (Compatible.of_le hY.le).symm hfY
        have hy'W₂ : y' ∈ V(W₂) :=
          hW₂.isClosedSubgraph.mem_vertexSet_of_reachable hwW₂ hfYlink.reachable
        exact ⟨y', by rw [induce_isLink]; exact ⟨hwy', ⟨hwC, hwW₂⟩, ⟨hwy'.right_mem, hy'W₂⟩⟩⟩
      have hloop_empty : G.twoCore.loopSet w = ∅ := by
        refine eq_empty_of_forall_notMem fun f hf ↦ ?_
        have hfloopG : G.IsLoopAt f w := hf.mono G.twoCore_le
        have hfe : f ≠ e := by
          rintro rfl
          rcases hlink.eq_and_eq_or_eq_and_eq hfloopG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj.le_bot ⟨hu, hwW₂⟩
          · exact hdisj.le_bot ⟨hu, hwW₂⟩
        have hfY : f ∈ E(Y) := by
          have := hfloopG.edge_mem; rw [hE, mem_insert_iff] at this; exact this.resolve_left hfe
        have hfloopW₂ : W₂.IsLoopAt f w :=
          hW₂.isInducedSubgraph.isLink_of_mem_mem
            (hfloopG.of_compatible (Compatible.of_le hY.le).symm hfY) hwW₂ hwW₂
        exact hW₂_t.loopless.not_isLoopAt f w hfloopW₂
      have hCdeg_eq : G.twoCore.degree w = (G.twoCore.incidenceSet w).ncard := by
        rw [G.twoCore.degree_eq_ncard_add_ncard hfinC, hloop_empty, ncard_empty, add_zero]
      have hKloop_empty : K.loopSet w = ∅ :=
        eq_empty_of_forall_notMem fun f hf ↦ hK_forest.loopless.not_isLoopAt f w hf
      have hKdeg_eq : K.degree w = (K.incidenceSet w).ncard := by
        rw [K.degree_eq_ncard_add_ncard hfinK, hKloop_empty, ncard_empty, add_zero]
      constructor
      · intro hwv
        have he_not : e ∉ G.twoCore.incidenceSet w := by
          intro heinc
          obtain ⟨y', hwy'⟩ := heinc
          have hwyG := hwy'.mono G.twoCore_le
          rcases hlink.eq_and_eq_or_eq_and_eq hwyG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj.le_bot ⟨hu, hwW₂⟩
          · exact hwv rfl
        have hsub : G.twoCore.incidenceSet w ⊆ K.incidenceSet w := fun f hf ↦
          hsub_inc ⟨hf, fun hfe ↦ he_not (hfe ▸ hf)⟩
        have hle := ncard_le_ncard hsub hfinK
        omega
      · intro _
        have hle1 :
            (G.twoCore.incidenceSet w).ncard ≤ (G.twoCore.incidenceSet w \ {e}).ncard + 1 := by
          by_cases he : e ∈ G.twoCore.incidenceSet w
          · have := ncard_sdiff_singleton_add_one he hfinC; omega
          · rw [sdiff_singleton_eq_self he]; omega
        have hle2 := ncard_le_ncard hsub_inc hfinK
        omega
    have hK_ident := hK_forest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have : Finite K.ConnectedComponent := Finite.of_equiv _ K.connectedComponentEquiv.symm
    have hK_comp_pos : 1 ≤ K.componentCount := one_le_componentCount_of_nonempty hK_ne
    have hK_sum := K.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
    let S := (Set.toFinite V(K)).toFinset
    have hScard : S.card = V(K).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hSpos : 1 ≤ S.card := by
      rw [hScard]
      obtain ⟨w₀, hw₀⟩ := hK_ne
      exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite V(K))).mpr ⟨w₀, hw₀⟩)
    have hsum_lb : 2 * S.card ≤ ∑ w ∈ S, K.degree w + 1 := by
      by_cases hvS : v ∈ S
      · have hvK : v ∈ V(K) := (Set.Finite.mem_toFinset _).mp hvS
        have hsplit := Finset.add_sum_erase S K.degree hvS
        have herase_lb : 2 * (S.erase v).card ≤ ∑ w ∈ S.erase v, K.degree w := by
          calc 2 * (S.erase v).card
              = ∑ _w ∈ S.erase v, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ w ∈ S.erase v, K.degree w := Finset.sum_le_sum fun w hw ↦
                (hK_deg w ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hw))).1
                  (Finset.ne_of_mem_erase hw)
        have hv1 : 1 ≤ K.degree v := (hK_deg v hvK).2 rfl
        have hcard_e := Finset.card_erase_add_one hvS
        omega
      · have hlb : 2 * S.card ≤ ∑ w ∈ S, K.degree w := by
          calc 2 * S.card
              = ∑ _w ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ w ∈ S, K.degree w := Finset.sum_le_sum fun w hw ↦
                (hK_deg w ((Set.Finite.mem_toFinset _).mp hw)).1 (fun h ↦ hvS (h ▸ hw))
        omega
    have hK_sum' : ∑ w ∈ S, K.degree w = 2 * E(K).ncard := by simpa [S] using hK_sum
    have hK_ident' : S.card = E(K).ncard + K.componentCount := by rwa [hScard]
    omega
  have he_not_core : e ∉ E(G.twoCore) := by
    intro heC
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet heC
    have habG := hab.mono G.twoCore_le
    rcases hlink.eq_and_eq_or_eq_and_eq habG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnoW₂ v hv hab.right_mem
    · exact hnoW₂ v hv hab.left_mem
  have hcore_le_Y : G.twoCore ≤ Y := by
    rw [← hdel]
    refine (Compatible.of_le_le G.twoCore_le deleteEdges_le).le_iff.mpr ⟨?_, ?_⟩
    · rw [vertexSet_deleteEdges]; exact G.twoCore_le.vertexSet_mono
    · rw [edgeSet_deleteEdges]
      intro f hf
      exact ⟨G.twoCore_le.edgeSet_mono hf, fun hfe ↦ he_not_core (hfe ▸ hf)⟩
  have hcore_V_W₁ : V(G.twoCore) ⊆ V(W₁) := by
    intro z hzC
    have hzY : z ∈ V(Y) := hcore_le_Y.vertexSet_mono hzC
    rcases hY_comps z hzY with hz₁ | hz₂
    · exact hz₁
    · exact (hnoW₂ z hz₂ hzC).elim
  have hcore_le_W₁ : G.twoCore ≤ W₁ :=
    le_component_of_le_and_vertexSet_subset hW₁ hcore_le_Y hcore_V_W₁
  refine ⟨he_not_core, le_antisymm ?_ (twoCore_mono (hW₁.le.trans hY.le))⟩
  exact le_twoCore_of_two_le_eDegree hcore_le_W₁ fun _ hz ↦ G.two_le_eDegree_twoCore hz

/-- **Single-Edge Addition Trichotomy, Case 2 (Non-tree + Non-tree)**:
Let `G` be a finite connected multigraph obtained from a spanning subgraph `Y ≤s G` by adding a
single edge `e ∉ E(Y)` linking `u` and `v`, lying in components `W₁, W₂` of `Y` (possibly equal).
If neither `W₁` nor `W₂` is a tree, then `e ∈ E(G.twoCore)`, `W₁.twoCore ≤ G.twoCore`, and
`W₂.twoCore ≤ G.twoCore`. -/
theorem mem_edgeSet_twoCore_of_not_isTree_and_not_isTree [Finite V(G)]
    {e : β} {u v : α} {W₁ W₂ : Graph α β}
    (hY : Y ≤s G) (heY : e ∉ E(Y)) (hlink : G.IsLink e u v)
    (hW₁ : W₁.IsConnectedComponentOf Y) (hW₂ : W₂.IsConnectedComponentOf Y)
    (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂))
    (hW₁_nt : ¬ W₁.IsTree) (hW₂_nt : ¬ W₂.IsTree) :
    e ∈ E(G.twoCore) ∧ W₁.twoCore ≤ G.twoCore ∧ W₂.twoCore ≤ G.twoCore := by
  have hW₁_le : W₁ ≤ G := hW₁.le.trans hY.le
  have hW₂_le : W₂ ≤ G := hW₂.le.trans hY.le
  have : Finite V(W₁) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset hW₁_le.vertexSet_mono)
  have : Finite V(W₂) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset hW₂_le.vertexSet_mono)
  have hW₁_nf : ¬ W₁.IsForest := fun hF ↦ hW₁_nt ((isTree_def W₁).mpr ⟨hW₁.connected, hF⟩)
  have hW₂_nf : ¬ W₂.IsForest := fun hF ↦ hW₂_nt ((isTree_def W₂).mpr ⟨hW₂.connected, hF⟩)
  have hC₁_ne : V(W₁.twoCore).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt vertexSet_twoCore_eq_empty_iff_isForest.mp hW₁_nf)
  have hC₂_ne : V(W₂.twoCore).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt vertexSet_twoCore_eq_empty_iff_isForest.mp hW₂_nf)
  obtain ⟨c₁, hc₁⟩ := hC₁_ne
  obtain ⟨c₂, hc₂⟩ := hC₂_ne
  have hC₁_le : W₁.twoCore ≤ G.twoCore := twoCore_mono hW₁_le
  have hC₂_le : W₂.twoCore ≤ G.twoCore := twoCore_mono hW₂_le
  refine ⟨?_, hC₁_le, hC₂_le⟩
  by_cases huv : u = v
  · subst huv
    exact hlink.isCycle_toWalk.subset_twoCore.2 e (by simp)
  · by_cases hW₁₂ : W₁ = W₂
    · subst hW₁₂
      obtain ⟨p, hp⟩ := (hW₁.connected.reachable hv hu).exists_isPath
      let pG : G.Walk v u := p.mapLe hW₁_le
      have hpG : pG.IsPath := by
        simpa [pG, Walk.isPath_def, Walk.support_mapLe_eq_support] using hp.support_nodup
      have he_not_pG : e ∉ pG.edges := fun hmem ↦ by
        have hmem_p : e ∈ p.edges := by simpa [pG] using hmem
        exact heY (hW₁.le.edgeSet_mono (p.edges_subset_edgeSet hmem_p))
      have hcyc : (Walk.cons e hlink pG).IsCycle :=
        (Walk.cons_isCycle_iff e hlink pG).mpr ⟨hpG, he_not_pG⟩
      exact hcyc.subset_twoCore.2 e (by simp)
    · obtain ⟨p₁, hp₁⟩ :=
        (hW₁.connected.reachable (W₁.twoCore_le.vertexSet_mono hc₁) hu).exists_isPath
      obtain ⟨p₂, hp₂⟩ :=
        (hW₂.connected.reachable hv (W₂.twoCore_le.vertexSet_mono hc₂)).exists_isPath
      let q : G.Walk c₁ c₂ := (p₁.mapLe hW₁_le).append (Walk.cons e hlink (p₂.mapLe hW₂_le))
      have hdisj : Disjoint V(W₁) V(W₂) := by
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        exact hW₁₂ (hW₁.eq_of_mem_of_mem hW₂ hz₁ hz₂)
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        have hsupp : q.support = p₁.support ++ p₂.support := by
          simp [q, Walk.support_append, Walk.support_cons, Walk.support_mapLe_eq_support]
        rw [hsupp, List.nodup_append]
        refine ⟨hp₁.support_nodup, hp₂.support_nodup, fun a ha b hb hab ↦ ?_⟩
        subst hab
        exact hdisj.le_bot
          ⟨p₁.support_subset_vertexSet (W₁.twoCore_le.vertexSet_mono hc₁) a ha,
           p₂.support_subset_vertexSet hv a hb⟩
      have he_in_q : e ∈ q.edges := by
        simp [q, Walk.edges_append]
      exact (hq_path.subset_twoCore (hC₁_le.vertexSet_mono hc₁) (hC₂_le.vertexSet_mono hc₂)).2 e
        he_in_q

/-- **Single-Edge Addition Trichotomy, Case 3 (Tree + Tree)**:
Let `G` be a finite connected multigraph obtained from a spanning subgraph `Y ≤s G` by adding a
single edge `e ∉ E(Y)` linking `u` and `v`, lying in tree components `W₁, W₂` of `Y`.
- If `W₁ ≠ W₂`, then `G` is a tree and `G.twoCore = ⊥`.
- If `W₁ = W₂`, then `e ∈ E(G.twoCore)` and `G.cyclomaticNumber = 1`. -/
theorem twoCore_of_isTree_and_isTree [Finite V(G)] [Finite E(G)]
    {e : β} {u v : α} {W₁ W₂ : Graph α β}
    (hG : G.Connected) (hY : Y ≤s G) (hE : E(G) = insert e E(Y)) (heY : e ∉ E(Y))
    (hlink : G.IsLink e u v)
    (hW₁ : W₁.IsConnectedComponentOf Y) (hW₂ : W₂.IsConnectedComponentOf Y)
    (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂))
    (hW₁_t : W₁.IsTree) (hW₂_t : W₂.IsTree) :
    (W₁ ≠ W₂ → G.IsTree ∧ G.twoCore = ⊥) ∧
      (W₁ = W₂ → e ∈ E(G.twoCore) ∧ G.cyclomaticNumber = 1) := by
  classical
  have hdel : G.deleteEdges {e} = Y := deleteEdges_singleton_eq_of_insert hY hE heY
  have hY_comps := mem_vertexSet_components_of_insert hG hY hE hlink hW₁ hW₂ hu hv
  have hY_forest : Y.IsForest := by
    rw [isForest_def]
    intro x p hp
    have hxY : x ∈ V(Y) := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons _ h _ => exact h.left_mem
    rcases hY_comps x hxY with hx₁ | hx₂
    · have htr : ∀ f ∈ p.edges, f ∈ E(W₁) := fun f hf ↦ by
        obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hf)
        have ha : a ∈ V(W₁) := hW₁.isClosedSubgraph.mem_vertexSet_of_reachable hx₁
          ((p.takeUntil a (p.mem_support_of_isLink_of_mem_edges hab hf)).reachable hxY)
        have hb : b ∈ V(W₁) := hW₁.isClosedSubgraph.mem_vertexSet_of_reachable ha hab.reachable
        exact (hW₁.isInducedSubgraph.isLink_of_mem_mem hab ha hb).edge_mem
      exact isForest_def.mp hW₁_t.isForest (p.transfer hW₁.le htr)
        ((Walk.isCycle_transfer hW₁.le p htr).mpr hp)
    · have htr : ∀ f ∈ p.edges, f ∈ E(W₂) := fun f hf ↦ by
        obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hf)
        have ha : a ∈ V(W₂) := hW₂.isClosedSubgraph.mem_vertexSet_of_reachable hx₂
          ((p.takeUntil a (p.mem_support_of_isLink_of_mem_edges hab hf)).reachable hxY)
        have hb : b ∈ V(W₂) := hW₂.isClosedSubgraph.mem_vertexSet_of_reachable ha hab.reachable
        exact (hW₂.isInducedSubgraph.isLink_of_mem_mem hab ha hb).edge_mem
      exact isForest_def.mp hW₂_t.isForest (p.transfer hW₂.le htr)
        ((Walk.isCycle_transfer hW₂.le p htr).mpr hp)
  have : Finite V(Y) := by rw [hY.vertexSet_eq]; infer_instance
  have : Finite E(Y) := hY_forest.finite_edgeSet.to_subtype
  have hY_cyc0 : Y.cyclomaticNumber = 0 := cyclomaticNumber_eq_zero_iff_isForest.mpr hY_forest
  constructor
  · intro hne
    have hnotreach : ¬ Y.Reachable u v := fun hr ↦
      hne (hW₁.eq_of_mem_of_mem hW₂ (hW₁.isClosedSubgraph.mem_vertexSet_of_reachable hu hr) hv)
    have hbridge : G.IsBridge e :=
      isBridge_iff_exists_not_reachable_deleteEdges.mpr ⟨u, v, hlink, hdel.symm ▸ hnotreach⟩
    have hG_cyc0 : G.cyclomaticNumber = 0 := by
      have := hbridge.cyclomaticNumber_deleteEdges
      rw [hdel, hY_cyc0] at this
      exact this.symm
    have hG_forest : G.IsForest := cyclomaticNumber_eq_zero_iff_isForest.mp hG_cyc0
    exact ⟨(isTree_def G).mpr ⟨hG, hG_forest⟩, twoCore_eq_bot_iff_isForest.mpr hG_forest⟩
  · intro heq
    subst heq
    have hW₁_le : W₁ ≤ G := hW₁.le.trans hY.le
    have hnot_bridge : ¬ G.IsBridge e := by
      intro hb
      obtain ⟨a, b, hab, hnr⟩ := isBridge_iff_exists_not_reachable_deleteEdges.mp hb
      rw [hdel] at hnr
      have hreach : Y.Reachable u v := (hW₁.connected.reachable hu hv).mono hW₁.le
      rcases hlink.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnr hreach
      · exact hnr hreach.symm
    have hG_cyc1 : G.cyclomaticNumber = 1 := by
      have hstep :=
        G.cyclomaticNumber_deleteEdges_add_one_of_not_isBridge hlink.edge_mem hnot_bridge
      rw [hdel, hY_cyc0] at hstep
      omega
    refine ⟨?_, hG_cyc1⟩
    by_cases huv : u = v
    · subst huv
      exact hlink.isCycle_toWalk.subset_twoCore.2 e (by simp)
    · obtain ⟨p, hp⟩ := (hW₁.connected.reachable hv hu).exists_isPath
      let pG : G.Walk v u := p.mapLe hW₁_le
      have hpG : pG.IsPath := by
        simpa [pG, Walk.isPath_def, Walk.support_mapLe_eq_support] using hp.support_nodup
      have he_not_pG : e ∉ pG.edges := fun hmem ↦
        heY (hW₁.le.edgeSet_mono (p.edges_subset_edgeSet (by simpa [pG] using hmem)))
      exact ((Walk.cons_isCycle_iff e hlink pG).mpr ⟨hpG, he_not_pG⟩).subset_twoCore.2 e (by simp)

end EdgeAdditionTrichotomy

/-! ### White's `3(r - 1)` Trivalent Edge Bound -/

section WhiteTrivalentBound

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **White's `3(r - 1)` Edge Bound**: for any finite connected multigraph `G` with cyclomatic
number `r = G.cyclomaticNumber ≥ 2` and minimum degree at least `3` (`∀ v ∈ V(G), 3 ≤ G.degree v`),
the number of edges satisfies `E(G).ncard ≤ 3 * (G.cyclomaticNumber - 1)`. -/
theorem ncard_edgeSet_le_three_mul_cyclomaticNumber_sub_one [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hr : 2 ≤ G.cyclomaticNumber) (hdeg : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    E(G).ncard ≤ 3 * (G.cyclomaticNumber - 1) := by
  have hcomp : G.componentCount = 1 := componentCount_eq_one_iff.mpr hG
  have hcyc := G.ncard_vertexSet_add_cyclomaticNumber
  rw [hcomp] at hcyc
  have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  let S := (Set.toFinite V(G)).toFinset
  have hScard : S.card = V(G).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum' : ∑ v ∈ S, G.degree v = 2 * E(G).ncard := by simpa [S] using hsum
  have hsum_lb : 3 * S.card ≤ ∑ v ∈ S, G.degree v := by
    calc 3 * S.card = ∑ _v ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, G.degree v :=
        Finset.sum_le_sum fun v hv ↦ hdeg v ((Set.Finite.mem_toFinset _).mp hv)
  have h3V : 3 * V(G).ncard ≤ 2 * E(G).ncard := by omega
  have hEV : E(G).ncard + 1 = V(G).ncard + G.cyclomaticNumber := hcyc.symm
  have h3E : 3 * E(G).ncard + 3 ≤ 2 * E(G).ncard + 3 * G.cyclomaticNumber := by
    calc 3 * E(G).ncard + 3 = 3 * (E(G).ncard + 1) := by omega
      _ = 3 * (V(G).ncard + G.cyclomaticNumber) := by rw [hEV]
      _ = 3 * V(G).ncard + 3 * G.cyclomaticNumber := Nat.mul_add 3 _ _
      _ ≤ 2 * E(G).ncard + 3 * G.cyclomaticNumber := Nat.add_le_add_right h3V _
  omega

/-- **Equality Characterization in White's `3(r - 1)` Edge Bound**: under the hypotheses of
`Graph.ncard_edgeSet_le_three_mul_cyclomaticNumber_sub_one`, equality
`E(G).ncard = 3 * (G.cyclomaticNumber - 1)` holds if and only if `G` is `3`-regular
(`∀ v ∈ V(G), G.degree v = 3`). -/
theorem ncard_edgeSet_eq_three_mul_cyclomaticNumber_sub_one_iff [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hr : 2 ≤ G.cyclomaticNumber) (hdeg : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    E(G).ncard = 3 * (G.cyclomaticNumber - 1) ↔ ∀ v ∈ V(G), G.degree v = 3 := by
  have hcomp : G.componentCount = 1 := componentCount_eq_one_iff.mpr hG
  have hcyc := G.ncard_vertexSet_add_cyclomaticNumber; rw [hcomp] at hcyc
  have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  let S := (Set.toFinite V(G)).toFinset
  have hScard : S.card = V(G).ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum' : ∑ v ∈ S, G.degree v = 2 * E(G).ncard := by simpa [S] using hsum
  have hsum_eq_iff : ∑ v ∈ S, G.degree v = 3 * S.card ↔ ∀ v ∈ V(G), G.degree v = 3 := by
    have h3 : 3 * S.card = ∑ _v ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h3]; refine ⟨fun heq v hv ↦ ?_, fun hall ↦ Finset.sum_congr rfl fun v hv ↦
      hall v ((Set.Finite.mem_toFinset _).mp hv)⟩
    have hvS : v ∈ S := (Set.Finite.mem_toFinset _).mpr hv
    have hge : ∀ w ∈ S, 3 ≤ G.degree w := fun w hw ↦ hdeg w ((Set.Finite.mem_toFinset _).mp hw)
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp heq.symm v hvS).symm
  rw [← hsum_eq_iff]
  have hr1 : 1 ≤ G.cyclomaticNumber := by omega
  have h3r : 3 * (G.cyclomaticNumber - 1) + 3 = 3 * G.cyclomaticNumber := by
    calc 3 * (G.cyclomaticNumber - 1) + 3 = 3 * ((G.cyclomaticNumber - 1) + 1) := by omega
      _ = 3 * G.cyclomaticNumber := by rw [Nat.sub_add_cancel hr1]
  have h3V : 3 * S.card + 3 * G.cyclomaticNumber = 3 * E(G).ncard + 3 := by
    calc 3 * S.card + 3 * G.cyclomaticNumber
        = 3 * (V(G).ncard + G.cyclomaticNumber) := by rw [hScard, Nat.mul_add]
      _ = 3 * (E(G).ncard + 1) := by rw [hcyc]
      _ = 3 * E(G).ncard + 3 := by omega
  omega

end WhiteTrivalentBound

/-! ### Concrete Witnesses -/

section Witnesses

/-- **Theta-graph witness** (`2` vertices, `3` parallel edges): connected, `cyclomaticNumber = 2`,
every vertex has degree `3`, `G.twoCore = G`, and White's trivalent bound holds with equality
`E(G).ncard = 3 = 3 * (2 - 1)`. -/
theorem thetaGraph_twoCore_and_trivalent_equality :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
    G.Connected ∧ G.twoCore = G ∧ G.cyclomaticNumber = 2 ∧
      E(G).ncard = 3 ∧ (∀ v ∈ V(G), G.degree v = 3) := by
  dsimp only; let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hconn : G.Connected := componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have hcardE : E(G).ncard = 3 := by rw [edgeSet_banana]; simp
  have hcardV : V(G).ncard = 2 := by rw [vertexSet_banana, ncard_pair h01]
  have hdeg : ∀ v ∈ V(G), G.degree v = 3 := fun v hv ↦ by
    rw [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · rw [degree_banana_left h01 Set.finite_univ]; simp
    · rw [degree_banana_right h01 Set.finite_univ]; simp
  have hedeg : ∀ v ∈ V(G), 2 ≤ G.eDegree v := fun v hv ↦ by
    rw [← G.cast_degree_eq (G.finite_incidenceSet v), hdeg v hv]; norm_cast
  have hcyc : G.cyclomaticNumber = 2 := by
    rw [cyclomaticNumber_def, componentCount_eq_one_iff.mpr hconn, hcardE, hcardV]
  exact ⟨hconn, twoCore_eq_self_iff.mpr hedeg, hcyc, hcardE, hdeg⟩

/-- **Lollipop-graph witness**: the compatible union of a single loop at `0 : Fin 2` (edge `0`)
and a pendant edge between `0` and `1` (edge `1`) is connected and not a forest, and its 2-core
equals the single-loop bouquet at `0` (dropping the leaf `1` and the pendant edge `1`). -/
theorem lollipopGraph_twoCore_drops_leaf :
    let B : Graph (Fin 2) (Fin 2) := Graph.bouquet (0 : Fin 2) ({0} : Set (Fin 2))
    let T : Graph (Fin 2) (Fin 2) := Graph.banana (0 : Fin 2) 1 ({1} : Set (Fin 2))
    let hcomp : B.Compatible T := Compatible.of_disjoint_edgeSet (by
      rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr (by decide))
    let G : Graph (Fin 2) (Fin 2) := hcomp.union
    G.twoCore = B ∧ (1 : Fin 2) ∉ V(G.twoCore) ∧ (1 : Fin 2) ∉ E(G.twoCore) := by
  dsimp only
  let B : Graph (Fin 2) (Fin 2) := Graph.bouquet (0 : Fin 2) ({0} : Set (Fin 2))
  let T : Graph (Fin 2) (Fin 2) := Graph.banana (0 : Fin 2) 1 ({1} : Set (Fin 2))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hcomp : B.Compatible T := Compatible.of_disjoint_edgeSet (by
    rw [edgeSet_banana, edgeSet_banana]; exact Set.disjoint_singleton.mpr h01)
  let G : Graph (Fin 2) (Fin 2) := hcomp.union
  have hB_deg : ∀ v ∈ V(B), 2 ≤ B.eDegree v := fun v hv ↦ by
    rw [vertexSet_bouquet, mem_singleton_iff] at hv; subst hv
    rw [eDegree_bouquet, encard_singleton, mul_one]
  have hB_le_core : B ≤ G.twoCore := le_twoCore_of_two_le_eDegree hcomp.left_le_union hB_deg
  have h1_not_V : (1 : Fin 2) ∉ V(G.twoCore) := fun h1 ↦ by
    have hge := G.two_le_eDegree_twoCore h1
    have hle := eDegree_mono G.twoCore_le (1 : Fin 2)
    have hGdeg1 : G.eDegree 1 = 1 := by
      rw [eDegree_def, hcomp.incidenceSet_union, hcomp.loopSet_union,
        B.incidenceSet_eq_empty_of_notMem (by simp [B, h01.symm]),
        B.loopSet_eq_empty_of_notMem (by simp [B, h01.symm]),
        empty_union, empty_union, incidenceSet_banana_right,
        loopSet_banana_right 0 1 {1} h01, encard_singleton, encard_empty, add_zero]
    exact absurd (hge.trans (hle.trans hGdeg1.le)) (by decide)
  have h1_not_E : (1 : Fin 2) ∉ E(G.twoCore) := fun h1e ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h1e
    have habG := hab.mono G.twoCore_le; rw [hcomp.union_isLink] at habG
    rcases habG with hB | hT
    · exact h01.symm (by simpa [B] using hB.edge_mem)
    · have h1link : T.IsLink 1 0 1 := by simp [T]
      rcases h1link.eq_and_eq_or_eq_and_eq hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1_not_V hab.right_mem
      · exact h1_not_V hab.left_mem
  have hcore_le_B : G.twoCore ≤ B := by
    refine (Compatible.of_le_le G.twoCore_le hcomp.left_le_union).le_iff.mpr
      ⟨fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · have hxG := G.twoCore_le.vertexSet_mono hx; rw [hcomp.vertexSet_union] at hxG
      rcases hxG with hxB | hxT
      · exact hxB
      · rw [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hxT
        rcases hxT with rfl | rfl
        · simp [B]
        · exact (h1_not_V hx).elim
    · have heG := G.twoCore_le.edgeSet_mono he; rw [hcomp.edgeSet_union] at heG
      rcases heG with heB | heT
      · exact heB
      · rw [edgeSet_banana, mem_singleton_iff] at heT; exact (h1_not_E (heT ▸ he)).elim
  exact ⟨le_antisymm hcore_le_B hB_le_core, h1_not_V, h1_not_E⟩

/-- **Two-vertex tree witness**: the single edge between `0` and `1` in `Fin 2` is a tree and has
empty 2-core (`G.twoCore = ⊥`). -/
theorem twoVertexTree_twoCore_eq_bot :
    let G := Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 1))
    G.IsTree ∧ G.twoCore = ⊥ := by
  have ht : (Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 1))).IsTree :=
    isTree_banana_singleton (by decide) (0 : Fin 1)
  exact ⟨ht, twoCore_eq_bot_iff_isForest.mpr ht.isForest⟩

end Witnesses

end Graph
