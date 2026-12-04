module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.Basic

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Weakly Convex Sets and Outer-Weakly Convex Domination

Foundational combinatorics for weakly convex vertex sets, outer-weakly convex dominating sets,
and the outer-weakly convex domination number $\widetilde{\gamma}_{\mathrm{wcon}}(G)$ on canonical
Mathlib `SimpleGraph` carriers.

## Main declarations

- **Weakly convex sets**: `SimpleGraph.IsWeaklyConvex`, `SimpleGraph.isWeaklyConvex_def`,
  `SimpleGraph.isWeaklyConvex_iff`, `SimpleGraph.isWeaklyConvex_iff_exists_walk_edist`,
  `SimpleGraph.isWeaklyConvex_empty`, `SimpleGraph.isWeaklyConvex_univ`,
  `SimpleGraph.isWeaklyConvex_singleton`, `SimpleGraph.IsClique.isWeaklyConvex`,
  `SimpleGraph.Iso.isWeaklyConvex_image_iff`, `SimpleGraph.Iso.isWeaklyConvex_preimage_iff`,
  `SimpleGraph.isWeaklyConvex_iff_induce_edist`, `SimpleGraph.isWeaklyConvex_iff_induce_dist`,
  `SimpleGraph.IsWeaklyConvex.reachable_induce`,
  `SimpleGraph.IsWeaklyConvex.reachable_induce_iff`,
  `SimpleGraph.IsWeaklyConvex.isPreconnected_induce`,
  `SimpleGraph.IsWeaklyConvex.isConnected_induce`,
  `SimpleGraph.isWeaklyConvex_of_geodesicInterval_subset`,
  `SimpleGraph.isWeaklyConvex_top`.
- **Outer-weakly convex dominating sets**: `SimpleGraph.IsOuterWeaklyConvexDominatingSet`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_def`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_iff`,
  `SimpleGraph.IsOuterWeaklyConvexDominatingSet.isDominatingSet`,
  `SimpleGraph.IsOuterWeaklyConvexDominatingSet.isWeaklyConvex_compl`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_univ`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_empty_iff`,
  `SimpleGraph.Iso.isOuterWeaklyConvexDominatingSet_image_iff`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_top_iff`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_bot_iff`.
- **Outer-weakly convex domination number**: `SimpleGraph.outerWeaklyConvexDominationNumber`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_def`,
  `SimpleGraph.exists_isOuterWeaklyConvexDominatingSet_card_eq`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_le_of_isOuterWeaklyConvexDominatingSet`,
  `SimpleGraph.le_outerWeaklyConvexDominationNumber_iff`,
  `SimpleGraph.dominationNumber_le_outerWeaklyConvexDominationNumber`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_le_card`,
  `SimpleGraph.one_le_outerWeaklyConvexDominationNumber_of_nonempty`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_of_isEmpty`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_eq_zero_iff`,
  `SimpleGraph.Iso.outerWeaklyConvexDominationNumber_eq`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_top_of_nonempty`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_bot`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_of_unique`.
- **Concrete witnesses**: `SimpleGraph.isWeaklyConvex_pathGraph_four_one_two`,
  `SimpleGraph.not_isWeaklyConvex_cycleGraph_four_zero_two`,
  `SimpleGraph.isWeaklyConvex_cycleGraph_four_zero_one_two`,
  `SimpleGraph.not_geodesicConvex_cycleGraph_four_zero_one_two`,
  `SimpleGraph.isOuterWeaklyConvexDominatingSet_pathGraph_three_zero_one`,
  `SimpleGraph.isDominatingSet_pathGraph_three_one`,
  `SimpleGraph.not_isOuterWeaklyConvexDominatingSet_pathGraph_three_one`,
  `SimpleGraph.dominationNumber_pathGraph_three`,
  `SimpleGraph.outerWeaklyConvexDominationNumber_pathGraph_three`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Weakly Convex Sets -/

section WeaklyConvex

variable {V W : Type*}

/-- A vertex subset `C` of a simple graph `G` is **weakly convex** if every pair of reachable
vertices `u, v ∈ C` is joined by at least one shortest `u`–`v` walk whose entire support lies in
`C`. -/
def IsWeaklyConvex (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → G.Reachable u v →
    ∃ p : G.Walk u v, p.length = G.dist u v ∧ ∀ x ∈ p.support, x ∈ C

/-- Definitional unfolding of `SimpleGraph.IsWeaklyConvex`. -/
lemma isWeaklyConvex_def (G : SimpleGraph V) (C : Set V) :
    G.IsWeaklyConvex C =
      (∀ ⦃u v : V⦄, u ∈ C → v ∈ C → G.Reachable u v →
        ∃ p : G.Walk u v, p.length = G.dist u v ∧ ∀ x ∈ p.support, x ∈ C) := rfl

/-- Characterization of `SimpleGraph.IsWeaklyConvex`. -/
@[grind =]
lemma isWeaklyConvex_iff (G : SimpleGraph V) (C : Set V) :
    G.IsWeaklyConvex C ↔
      ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → G.Reachable u v →
        ∃ p : G.Walk u v, p.length = G.dist u v ∧ ∀ x ∈ p.support, x ∈ C := Iff.rfl

/-- Characterization of weak convexity in terms of extended distance `SimpleGraph.edist`. -/
theorem isWeaklyConvex_iff_exists_walk_edist (G : SimpleGraph V) (C : Set V) :
    G.IsWeaklyConvex C ↔
      ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → G.Reachable u v →
        ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ ∀ x ∈ p.support, x ∈ C := by
  rw [isWeaklyConvex_iff]
  refine forall₅_congr fun u v _ _ huv ↦ exists_congr fun p ↦ ?_
  rw [← huv.coe_dist_eq_edist, Nat.cast_inj]

/-- The empty vertex set is weakly convex in every graph. -/
@[simp]
lemma isWeaklyConvex_empty (G : SimpleGraph V) : G.IsWeaklyConvex ∅ :=
  fun _ _ hu ↦ False.elim hu

/-- The full vertex set `Set.univ` is weakly convex in every graph. -/
@[simp]
lemma isWeaklyConvex_univ (G : SimpleGraph V) : G.IsWeaklyConvex Set.univ :=
  fun _ _ _ _ huv ↦
    let ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
    ⟨p, hp, fun _ _ ↦ Set.mem_univ _⟩

/-- Every clique in `G` is weakly convex. -/
theorem IsClique.isWeaklyConvex {G : SimpleGraph V} {C : Set V} (hC : G.IsClique C) :
    G.IsWeaklyConvex C := by
  intro u v hu hv _
  by_cases huv : u = v
  · subst huv
    exact ⟨Walk.nil, by simp, fun x hx ↦ by simpa [Walk.mem_support_nil_iff.mp hx] using hu⟩
  · have hadj : G.Adj u v := hC hu hv huv
    refine ⟨hadj.toWalk, by simp [dist_eq_one_iff_adj.mpr hadj], fun _ hx ↦ ?_⟩
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

/-- Every singleton vertex set `{v}` is weakly convex in `G`. -/
@[simp]
lemma isWeaklyConvex_singleton (G : SimpleGraph V) (v : V) : G.IsWeaklyConvex {v} :=
  (isClique_singleton v).isWeaklyConvex

private lemma isWeaklyConvex_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {C : Set V} (hC : G.IsWeaklyConvex C) : H.IsWeaklyConvex (e '' C) := by
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv
  obtain ⟨p, hp, hsupp⟩ := hC hu hv (e.reachable_iff.mp huv)
  refine ⟨p.map e.toHom, ?_, fun w hw ↦ ?_⟩
  · rw [Walk.length_map, hp, e.dist_eq]
  · rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hsupp x hx, rfl⟩

/-- Graph isomorphisms preserve and reflect weak convexity. -/
theorem Iso.isWeaklyConvex_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) : H.IsWeaklyConvex (e '' C) ↔ G.IsWeaklyConvex C := by
  refine ⟨fun h ↦ ?_, isWeaklyConvex_image_imp e⟩
  have heq : e.symm '' (e '' C) = C := by ext x; simp
  simpa [heq] using isWeaklyConvex_image_imp e.symm h

/-- Graph isomorphisms reflect weak convexity under preimage. -/
theorem Iso.isWeaklyConvex_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set W) : G.IsWeaklyConvex (e ⁻¹' D) ↔ H.IsWeaklyConvex D := by
  have heq : e '' (e ⁻¹' D) = D := Set.image_preimage_eq D e.surjective
  rw [← e.isWeaklyConvex_image_iff, heq]

/-- In a weakly convex set `C`, any pair of vertices reachable in `G` remains reachable in the
induced subgraph `G.induce C`. -/
theorem IsWeaklyConvex.reachable_induce {G : SimpleGraph V} {C : Set V} (hC : G.IsWeaklyConvex C)
    {u v : C} (huv : G.Reachable u.1 v.1) : (G.induce C).Reachable u v := by
  obtain ⟨p, -, hsupp⟩ := hC u.2 v.2 huv
  exact ⟨p.induce C hsupp⟩

/-- In a weakly convex set `C`, two vertices are reachable in `G.induce C` if and only if they are
reachable in `G`. -/
theorem IsWeaklyConvex.reachable_induce_iff {G : SimpleGraph V} {C : Set V}
    (hC : G.IsWeaklyConvex C) {u v : C} :
    (G.induce C).Reachable u v ↔ G.Reachable u.1 v.1 :=
  ⟨fun h ↦ h.map (Embedding.induce C).toHom, hC.reachable_induce⟩

/-- A weakly convex subset of a preconnected graph induces a preconnected subgraph. -/
theorem IsWeaklyConvex.isPreconnected_induce {G : SimpleGraph V} {C : Set V}
    (hC : G.IsWeaklyConvex C) (hG : G.Preconnected) : (G.induce C).Preconnected :=
  fun u v ↦ hC.reachable_induce (hG u.1 v.1)

/-- A nonempty weakly convex subset of a connected graph induces a connected subgraph. -/
theorem IsWeaklyConvex.isConnected_induce {G : SimpleGraph V} {C : Set V}
    (hC : G.IsWeaklyConvex C) (hCne : C.Nonempty) (hG : G.Connected) :
    (G.induce C).Connected :=
  have : Nonempty C := hCne.to_subtype
  ⟨hC.isPreconnected_induce hG.preconnected⟩

private lemma length_induce_walk {G : SimpleGraph V} {s : Set V} {u v : V}
    (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s) : (w.induce s hw).length = w.length := by
  induction w <;> simp [*]

/-- A vertex set `C` is weakly convex in `G` if and only if `G.induce C` preserves extended
distances between all `G`-reachable pairs in `C`. -/
theorem isWeaklyConvex_iff_induce_edist {G : SimpleGraph V} {C : Set V} :
    G.IsWeaklyConvex C ↔
      ∀ u v : C, G.Reachable u.1 v.1 → (G.induce C).edist u v = G.edist u.1 v.1 := by
  refine ⟨fun hC u v huv ↦ ?_, fun h u v hu hv huv ↦ ?_⟩
  · refine le_antisymm ?_ ((Embedding.induce C).toHom.edist_le u v)
    obtain ⟨p, hp, hsupp⟩ := hC u.2 v.2 huv
    calc
      (G.induce C).edist u v ≤ ((p.induce C hsupp).length : ℕ∞) := Walk.edist_le _
      _ = (p.length : ℕ∞) := by rw [length_induce_walk]
      _ = G.edist u.1 v.1 := by rw [hp, huv.coe_dist_eq_edist]
  · have hed : (G.induce C).edist ⟨u, hu⟩ ⟨v, hv⟩ = G.edist u v := h ⟨u, hu⟩ ⟨v, hv⟩ huv
    have hne : (G.induce C).edist ⟨u, hu⟩ ⟨v, hv⟩ ≠ ⊤ := by
      rw [hed]; exact edist_ne_top_iff_reachable.mpr huv
    obtain ⟨q, hq⟩ := (reachable_of_edist_ne_top hne).exists_walk_length_eq_dist
    let p : G.Walk u v := q.map (Embedding.induce C).toHom
    refine ⟨p, ?_, fun x hx ↦ ?_⟩
    · have hlen : p.length = q.length := Walk.length_map _ q
      have hcast : ((G.induce C).dist ⟨u, hu⟩ ⟨v, hv⟩ : ℕ∞) = (G.dist u v : ℕ∞) := by
        rw [(reachable_of_edist_ne_top hne).coe_dist_eq_edist, hed, huv.coe_dist_eq_edist]
      rw [hlen, hq]
      exact Nat.cast_injective hcast
    · have hmem : x ∈ (q.map (Embedding.induce (G := G) C).toHom).support := hx
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨y, -, hy⟩ := hmem
      exact hy ▸ y.2

/-- A vertex set `C` is weakly convex in `G` if and only if `G.induce C` preserves distances
between all `G`-reachable pairs in `C`. -/
theorem isWeaklyConvex_iff_induce_dist {G : SimpleGraph V} {C : Set V} :
    G.IsWeaklyConvex C ↔
      ∀ u v : C, G.Reachable u.1 v.1 → (G.induce C).dist u v = G.dist u.1 v.1 := by
  rw [isWeaklyConvex_iff_induce_edist]
  refine forall₃_congr fun u v huv ↦ ⟨fun hed ↦ ?_, fun hdist ↦ ?_⟩
  · exact congrArg ENat.toNat hed
  · have hreachC : (G.induce C).Reachable u v := by
      by_cases huveq : u = v
      · subst huveq; exact Reachable.refl _
      · have hne : u.1 ≠ v.1 := fun heq ↦ huveq (Subtype.ext heq)
        have hpos : 0 < G.dist u.1 v.1 := huv.pos_dist_of_ne hne
        have hposC : 0 < (G.induce C).dist u v := hdist ▸ hpos
        exact Reachable.of_dist_ne_zero (Nat.ne_of_gt hposC)
    rw [← hreachC.coe_dist_eq_edist, hdist, huv.coe_dist_eq_edist]

/-- Every geodesically convex set (closed under geodesic intervals `geodesicInterval G u v`) is
weakly convex. -/
theorem isWeaklyConvex_of_geodesicInterval_subset {G : SimpleGraph V} {C : Set V}
    (hC : ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → geodesicInterval G u v ⊆ C) :
    G.IsWeaklyConvex C := by
  intro u v hu hv huv
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  refine ⟨p, hp, fun x hx ↦ hC hu hv ?_⟩
  exact mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr ⟨p, hp, hx⟩

/-- Every subset of the complete graph `⊤` is weakly convex. -/
@[simp]
lemma isWeaklyConvex_top (C : Set V) : (⊤ : SimpleGraph V).IsWeaklyConvex C :=
  (IsClique.top C).isWeaklyConvex

end WeaklyConvex

/-! ### 2. Outer-Weakly Convex Dominating Sets and Domination Number -/

section OuterWeaklyConvex

variable {V W : Type*}

/-- A vertex subset `S` of a simple graph `G` is an **outer-weakly convex dominating set** if `S`
is a dominating set of `G` and its complement `Sᶜ` is weakly convex in `G`. -/
def IsOuterWeaklyConvexDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ G.IsWeaklyConvex Sᶜ

/-- Definitional unfolding of `SimpleGraph.IsOuterWeaklyConvexDominatingSet`. -/
lemma isOuterWeaklyConvexDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsOuterWeaklyConvexDominatingSet S = (G.IsDominatingSet S ∧ G.IsWeaklyConvex Sᶜ) := rfl

/-- Characterization of `SimpleGraph.IsOuterWeaklyConvexDominatingSet`. -/
@[grind =]
lemma isOuterWeaklyConvexDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsOuterWeaklyConvexDominatingSet S ↔ G.IsDominatingSet S ∧ G.IsWeaklyConvex Sᶜ := Iff.rfl

/-- An outer-weakly convex dominating set is a dominating set. -/
lemma IsOuterWeaklyConvexDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : G.IsOuterWeaklyConvexDominatingSet S) : G.IsDominatingSet S := h.1

/-- The complement of an outer-weakly convex dominating set is weakly convex. -/
lemma IsOuterWeaklyConvexDominatingSet.isWeaklyConvex_compl {G : SimpleGraph V} {S : Set V}
    (h : G.IsOuterWeaklyConvexDominatingSet S) : G.IsWeaklyConvex Sᶜ := h.2

/-- The full vertex set `Set.univ` is always an outer-weakly convex dominating set. -/
@[simp]
lemma isOuterWeaklyConvexDominatingSet_univ (G : SimpleGraph V) :
    G.IsOuterWeaklyConvexDominatingSet Set.univ := by
  simp [isOuterWeaklyConvexDominatingSet_iff]

/-- The empty set is an outer-weakly convex dominating set of `G` if and only if `V` is empty. -/
@[simp]
lemma isOuterWeaklyConvexDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsOuterWeaklyConvexDominatingSet ∅ ↔ IsEmpty V := by
  rw [isOuterWeaklyConvexDominatingSet_iff, isDominatingSet_empty_iff, Set.compl_empty]
  exact and_iff_left (G.isWeaklyConvex_univ)

/-- On the complete graph `⊤`, outer-weakly convex domination coincides with ordinary domination.
-/
@[simp]
lemma isOuterWeaklyConvexDominatingSet_top_iff (S : Set V) :
    (⊤ : SimpleGraph V).IsOuterWeaklyConvexDominatingSet S ↔
      (⊤ : SimpleGraph V).IsDominatingSet S :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isWeaklyConvex_top Sᶜ⟩⟩

/-- On the edgeless graph `⊥`, the unique outer-weakly convex dominating set is `Set.univ`. -/
@[simp]
lemma isOuterWeaklyConvexDominatingSet_bot_iff (S : Set V) :
    (⊥ : SimpleGraph V).IsOuterWeaklyConvexDominatingSet S ↔ S = Set.univ := by
  rw [isOuterWeaklyConvexDominatingSet_iff]
  refine ⟨fun ⟨hdom, _⟩ ↦ Set.eq_univ_iff_forall.mpr fun u ↦ by
      by_contra hu
      obtain ⟨v, _, hadj⟩ := hdom u hu
      exact (bot_adj u v).mp hadj,
    fun h ↦ by subst h; simp⟩

/-- Graph isomorphisms preserve and reflect outer-weakly convex dominating sets. -/
theorem Iso.isOuterWeaklyConvexDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsOuterWeaklyConvexDominatingSet (e '' S) ↔ G.IsOuterWeaklyConvexDominatingSet S := by
  rw [isOuterWeaklyConvexDominatingSet_iff, isOuterWeaklyConvexDominatingSet_iff,
    e.isDominatingSet_image_iff]
  have hcompl : (e '' S)ᶜ = e '' Sᶜ := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp [e.injective.mem_set_image]
  rw [hcompl, e.isWeaklyConvex_image_iff]

/-- The **outer-weakly convex domination number** $\widetilde{\gamma}_{\mathrm{wcon}}(G)$ of a
finite graph `G`: the minimum cardinality of an outer-weakly convex dominating set of `G`. -/
noncomputable def outerWeaklyConvexDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, G.IsOuterWeaklyConvexDominatingSet (S : Set V) ∧ S.card = k}

/-- Unbounded set-infimum formulation of `SimpleGraph.outerWeaklyConvexDominationNumber`. -/
lemma outerWeaklyConvexDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.outerWeaklyConvexDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsOuterWeaklyConvexDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [outerWeaklyConvexDominationNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits an outer-weakly convex dominating finset achieving
`G.outerWeaklyConvexDominationNumber`. -/
theorem exists_isOuterWeaklyConvexDominatingSet_card_eq [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsOuterWeaklyConvexDominatingSet (S : Set V) ∧
      S.card = G.outerWeaklyConvexDominationNumber := by
  rw [outerWeaklyConvexDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsOuterWeaklyConvexDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- Any outer-weakly convex dominating finset has cardinality at least
`G.outerWeaklyConvexDominationNumber`. -/
lemma outerWeaklyConvexDominationNumber_le_of_isOuterWeaklyConvexDominatingSet [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsOuterWeaklyConvexDominatingSet (S : Set V)) :
    G.outerWeaklyConvexDominationNumber ≤ S.card := by
  rw [outerWeaklyConvexDominationNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- On a finite graph, `k ≤ G.outerWeaklyConvexDominationNumber` holds if and only if `k ≤ S.card`
for every outer-weakly convex dominating finset `S`. -/
theorem le_outerWeaklyConvexDominationNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.outerWeaklyConvexDominationNumber ↔
      ∀ S : Finset V, G.IsOuterWeaklyConvexDominatingSet (S : Set V) → k ≤ S.card := by
  refine ⟨fun hk _ hS ↦
      hk.trans (outerWeaklyConvexDominationNumber_le_of_isOuterWeaklyConvexDominatingSet hS),
    fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isOuterWeaklyConvexDominatingSet_card_eq
  exact hcard ▸ h S hS

/-- The domination number never exceeds the outer-weakly convex domination number:
$\gamma(G) \le \widetilde{\gamma}_{\mathrm{wcon}}(G)$. -/
theorem dominationNumber_le_outerWeaklyConvexDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.outerWeaklyConvexDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isOuterWeaklyConvexDominatingSet_card_eq
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hcard

/-- The outer-weakly convex domination number of a finite graph is at most `Fintype.card V`. -/
lemma outerWeaklyConvexDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.outerWeaklyConvexDominationNumber ≤ Fintype.card V :=
  (G.outerWeaklyConvexDominationNumber_le_of_isOuterWeaklyConvexDominatingSet
    (S := Finset.univ) (by simp)).trans_eq Finset.card_univ

/-- Every nonempty finite graph has outer-weakly convex domination number at least `1`. -/
lemma one_le_outerWeaklyConvexDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.outerWeaklyConvexDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans
    G.dominationNumber_le_outerWeaklyConvexDominationNumber

/-- On an empty vertex type, `G.outerWeaklyConvexDominationNumber = 0`. -/
@[simp]
lemma outerWeaklyConvexDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.outerWeaklyConvexDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero
    (G.outerWeaklyConvexDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- A finite graph has outer-weakly convex domination number `0` if and only if `V` is empty. -/
lemma outerWeaklyConvexDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.outerWeaklyConvexDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
      have := G.one_le_outerWeaklyConvexDominationNumber_of_nonempty
      omega,
    fun _ ↦ G.outerWeaklyConvexDominationNumber_of_isEmpty⟩

/-- Graph isomorphisms preserve the outer-weakly convex domination number. -/
theorem Iso.outerWeaklyConvexDominationNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.outerWeaklyConvexDominationNumber = H.outerWeaklyConvexDominationNumber := by
  rw [outerWeaklyConvexDominationNumber_def, outerWeaklyConvexDominationNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isOuterWeaklyConvexDominatingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using
      (e.symm.isOuterWeaklyConvexDominatingSet_image_iff (T : Set W)).mpr hT

/-- The outer-weakly convex domination number of a nonempty finite complete graph is `1`. -/
theorem outerWeaklyConvexDominationNumber_top_of_nonempty [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).outerWeaklyConvexDominationNumber = 1 := by
  classical
  refine le_antisymm ?_
    (⊤ : SimpleGraph V).one_le_outerWeaklyConvexDominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS : (⊤ : SimpleGraph V).IsOuterWeaklyConvexDominatingSet
      (({v₀} : Finset V) : Set V) :=
    (isOuterWeaklyConvexDominatingSet_top_iff _).mpr
      fun u hu ↦ ⟨v₀, Finset.mem_singleton_self v₀, by simpa using hu⟩
  have hle :
      (⊤ : SimpleGraph V).outerWeaklyConvexDominationNumber ≤ ({v₀} : Finset V).card :=
    outerWeaklyConvexDominationNumber_le_of_isOuterWeaklyConvexDominatingSet hS
  exact hle.trans_eq (Finset.card_singleton v₀)

/-- The outer-weakly convex domination number of an edgeless finite graph is `Fintype.card V`. -/
theorem outerWeaklyConvexDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).outerWeaklyConvexDominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).outerWeaklyConvexDominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isOuterWeaklyConvexDominatingSet_card_eq
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    by_contra hu
    obtain ⟨v, _, hadj⟩ := hS.isDominatingSet u hu
    exact (bot_adj u v).mp hadj
  rw [← hcard, huniv, Finset.card_univ]

/-- Every one-vertex graph has outer-weakly convex domination number `1`. -/
theorem outerWeaklyConvexDominationNumber_of_unique [Unique V] (G : SimpleGraph V) :
    G.outerWeaklyConvexDominationNumber = 1 :=
  le_antisymm (G.outerWeaklyConvexDominationNumber_le_card.trans_eq Fintype.card_unique)
    G.one_le_outerWeaklyConvexDominationNumber_of_nonempty

end OuterWeaklyConvex

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Positive witness for `SimpleGraph.IsWeaklyConvex`: the internal edge `{1, 2}` of `pathGraph 4`
is a clique and hence weakly convex. -/
theorem isWeaklyConvex_pathGraph_four_one_two :
    (pathGraph 4).IsWeaklyConvex {1, 2} := by
  refine IsClique.isWeaklyConvex ?_
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · simp [pathGraph_adj]
  · simp [pathGraph_adj]
  · exact (huv rfl).elim

/-- Negative witness for `SimpleGraph.IsWeaklyConvex`: in `cycleGraph 4`, the antipodal pair
`{0, 2}` has distance `2` and both shortest `0`–`2` paths pass through `1` or `3`, outside `{0, 2}`.
-/
theorem not_isWeaklyConvex_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsWeaklyConvex {0, 2} := by
  intro hwc
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have hr02 : (cycleGraph 4).Reachable 0 2 := ⟨Walk.cons h01 (Walk.cons h12 Walk.nil)⟩
  obtain ⟨p, hlen, hsupp⟩ := hwc (by simp : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)))
    (by simp : (2 : Fin 4) ∈ ({0, 2} : Set (Fin 4))) hr02
  have hn02 : ¬ (cycleGraph 4).Adj 0 2 := by decide
  have hlt : 1 < (cycleGraph 4).dist 0 2 :=
    hr02.one_lt_dist_of_ne_of_not_adj (by decide) hn02
  have hp_pos : 0 < p.length := by omega
  have h1mem : p.getVert 1 ∈ ({0, 2} : Set (Fin 4)) :=
    hsupp (p.getVert 1) (Walk.getVert_mem_support p 1)
  have hadj0 : (cycleGraph 4).Adj 0 (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i := 0) hp_pos
  rcases h1mem with h0 | h2
  · rw [h0] at hadj0
    exact (cycleGraph 4).loopless.irrefl 0 hadj0
  · rw [h2] at hadj0
    exact hn02 hadj0

/-- Weak convexity without geodesic convexity: `{0, 1, 2}` is weakly convex in `cycleGraph 4`
since every pair of distinct vertices is joined by a shortest path inside `{0, 1, 2}`. -/
theorem isWeaklyConvex_cycleGraph_four_zero_one_two :
    (cycleGraph 4).IsWeaklyConvex {0, 1, 2} := by
  intro u v hu hv _
  fin_cases u <;> fin_cases v
  · exact ⟨Walk.nil, by simp, by simp⟩
  · exact ⟨Walk.cons (by decide) Walk.nil,
      by simp [dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 0 1)], by simp⟩
  · let q : (cycleGraph 4).Walk 0 2 :=
      Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)
    refine ⟨q, ?_, by simp [q]⟩
    have h02 : (cycleGraph 4).Reachable 0 2 := ⟨q⟩
    have hlt : 1 < (cycleGraph 4).dist 0 2 :=
      h02.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    have hle : (cycleGraph 4).dist 0 2 ≤ 2 := dist_le q
    change q.length = (cycleGraph 4).dist 0 2
    have hqlen : q.length = 2 := rfl
    omega
  · simp at hv
  · exact ⟨Walk.cons (by decide) Walk.nil,
      by simp [dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 1 0)], by simp⟩
  · exact ⟨Walk.nil, by simp, by simp⟩
  · exact ⟨Walk.cons (by decide) Walk.nil,
      by simp [dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 1 2)], by simp⟩
  · simp at hv
  · let q : (cycleGraph 4).Walk 2 0 :=
      Walk.cons (by decide : (cycleGraph 4).Adj 2 1)
        (Walk.cons (by decide : (cycleGraph 4).Adj 1 0) Walk.nil)
    refine ⟨q, ?_, by simp [q]⟩
    have h20 : (cycleGraph 4).Reachable 2 0 := ⟨q⟩
    have hlt : 1 < (cycleGraph 4).dist 2 0 :=
      h20.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    have hle : (cycleGraph 4).dist 2 0 ≤ 2 := dist_le q
    change q.length = (cycleGraph 4).dist 2 0
    have hqlen : q.length = 2 := rfl
    omega
  · exact ⟨Walk.cons (by decide) Walk.nil,
      by simp [dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 4).Adj 2 1)], by simp⟩
  · exact ⟨Walk.nil, by simp, by simp⟩
  · simp at hv
  · simp at hu
  · simp at hu
  · simp at hu
  · simp at hu

/-- Separation from geodesic convexity: `{0, 1, 2}` is not closed under the geodesic interval
`geodesicInterval 0 2` in `cycleGraph 4` because the antipodal path `(0, 3, 2)` visits `3`. -/
theorem not_geodesicConvex_cycleGraph_four_zero_one_two :
    ¬ (geodesicInterval (cycleGraph 4) 0 2 ⊆ {0, 1, 2}) := by
  intro hsub
  let q : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 2) Walk.nil)
  have hp : q.length = (cycleGraph 4).dist 0 2 := by
    have h02 : (cycleGraph 4).Reachable 0 2 := ⟨q⟩
    have hlt : 1 < (cycleGraph 4).dist 0 2 :=
      h02.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    have hle : (cycleGraph 4).dist 0 2 ≤ 2 := dist_le q
    have hqlen : q.length = 2 := rfl
    omega
  have hmem3 : (3 : Fin 4) ∈ geodesicInterval (cycleGraph 4) 0 2 :=
    mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr ⟨q, hp, by simp [q]⟩
  have h3 := hsub hmem3
  simp at h3

/-- Positive witness for `SimpleGraph.IsOuterWeaklyConvexDominatingSet`: `{0, 1}` is an
outer-weakly convex dominating set of `pathGraph 3` (its complement `{2}` is a singleton). -/
theorem isOuterWeaklyConvexDominatingSet_pathGraph_three_zero_one :
    (pathGraph 3).IsOuterWeaklyConvexDominatingSet ({0, 1} : Set (Fin 3)) := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · fin_cases u
    · exact False.elim (hu (by simp))
    · exact False.elim (hu (by simp))
    · exact ⟨1, by simp, by decide⟩
  · have hcompl : ({0, 1} : Set (Fin 3))ᶜ = {2} := by
      ext x
      fin_cases x <;> simp
    rw [hcompl]
    exact (pathGraph 3).isWeaklyConvex_singleton 2

/-- `{1}` is a minimum dominating set of `pathGraph 3`, witnessing `dominationNumber = 1`. -/
theorem isDominatingSet_pathGraph_three_one :
    (pathGraph 3).IsDominatingSet ({1} : Set (Fin 3)) := by
  intro u hu
  fin_cases u
  · exact ⟨1, by simp, by decide⟩
  · exact False.elim (hu (by simp))
  · exact ⟨1, by simp, by decide⟩

/-- The `3`-vertex path `pathGraph 3` has ordinary domination number `1`. -/
theorem dominationNumber_pathGraph_three : (pathGraph 3).dominationNumber = 1 :=
  le_antisymm
    (((pathGraph 3).dominationNumber_le_of_isDominatingSet (S := {1})
      (by simpa using isDominatingSet_pathGraph_three_one)).trans_eq (Finset.card_singleton 1))
    (pathGraph 3).one_le_dominationNumber_of_nonempty

/-- Negative witness for `SimpleGraph.IsOuterWeaklyConvexDominatingSet`: `{1}` dominates
`pathGraph 3`, yet its complement `{0, 2}` is not weakly convex since the unique shortest `0`–`2`
path visits `1`. -/
theorem not_isOuterWeaklyConvexDominatingSet_pathGraph_three_one :
    ¬ (pathGraph 3).IsOuterWeaklyConvexDominatingSet ({1} : Set (Fin 3)) := by
  intro h
  have hwc := h.isWeaklyConvex_compl
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have hr02 : (pathGraph 3).Reachable 0 2 := ⟨Walk.cons h01 (Walk.cons h12 Walk.nil)⟩
  obtain ⟨p, hlen, hsupp⟩ := hwc (by simp : (0 : Fin 3) ∈ ({1} : Set (Fin 3))ᶜ)
    (by simp : (2 : Fin 3) ∈ ({1} : Set (Fin 3))ᶜ) hr02
  have hn02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  have hlt : 1 < (pathGraph 3).dist 0 2 :=
    hr02.one_lt_dist_of_ne_of_not_adj (by decide) hn02
  have hp_pos : 0 < p.length := by omega
  have hmem : p.getVert 1 ∈ ({1} : Set (Fin 3))ᶜ :=
    hsupp (p.getVert 1) (Walk.getVert_mem_support p 1)
  have hadj0 : (pathGraph 3).Adj 0 (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i := 0) hp_pos
  have hget1 : p.getVert 1 = 1 := by
    have hv := p.getVert 1
    have : ∀ x : Fin 3, (pathGraph 3).Adj 0 x → x = 1 := by decide
    exact this _ hadj0
  exact hmem (by simp [hget1])

/-- Concrete invariant calculation: $\widetilde{\gamma}_{\mathrm{wcon}}(P_3) = 2$, strictly
exceeding $\gamma(P_3) = 1$. -/
theorem outerWeaklyConvexDominationNumber_pathGraph_three :
    (pathGraph 3).outerWeaklyConvexDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hS : (pathGraph 3).IsOuterWeaklyConvexDominatingSet
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa using isOuterWeaklyConvexDominatingSet_pathGraph_three_zero_one
    exact ((pathGraph 3).outerWeaklyConvexDominationNumber_le_of_isOuterWeaklyConvexDominatingSet
      hS).trans_eq (by decide)
  · rw [le_outerWeaklyConvexDominationNumber_iff]
    intro S hS
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.coe_empty,
        isOuterWeaklyConvexDominatingSet_empty_iff] at hS
      exact not_isEmpty_of_nonempty (Fin 3) hS
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      fin_cases v
      · have : ¬ (pathGraph 3).IsDominatingSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by decide
        exact this hS.isDominatingSet
      · exact not_isOuterWeaklyConvexDominatingSet_pathGraph_three_one (by simpa using hS)
      · have : ¬ (pathGraph 3).IsDominatingSet (({2} : Finset (Fin 3)) : Set (Fin 3)) := by decide
        exact this hS.isDominatingSet

end Witnesses

end SimpleGraph
