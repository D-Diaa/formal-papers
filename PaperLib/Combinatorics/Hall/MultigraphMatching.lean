/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Bipartite
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import TauCeti.Combinatorics.Graph.Matching.Regular
public import TauCeti.Combinatorics.Graph.VertexCover.Basic

import TauCeti.Combinatorics.Graph.Matching.Hall
import TauCeti.Combinatorics.Graph.Matching.VertexCover

/-!
# Bipartite Multigraph Matchings, Hall–König Duality, and Frobenius's Theorem

This module provides a unified `Graph.IsBipartiteWith` matching API for multigraphs `G : Graph α β`,
bridging displayed bipartitions with `TauCeti`'s finite bipartition and capacitated matching
machinery.

## Main definitions

* `Graph.neighborSet`: the open neighborhood `{v : α | ∃ u ∈ U, G.Adj v u}` of a vertex set `U`.
* `Graph.IsMatching.partner`: the involutive partner map associated with a matching `M`, sending
  each matched vertex to its unique matched neighbor and fixing unmatched vertices.

## Main results

* `Graph.IsMatching.card_le_card_left`, `Graph.IsMatching.card_le_card_right`,
  `Graph.IsMatching.card_left_le_card_right_of_complete`,
  `Graph.IsMatching.card_left_eq_card_right_of_perfect`,
  `Graph.IsMatching.complete_of_card_ge`, `Graph.IsMatching.perfect_of_complete_of_card_eq`:
  cardinality and completeness criteria for matchings in bipartite multigraphs.
* `Graph.IsMatching.ncard_le_ncard_of_isVertexCover`: weak König duality `M.ncard ≤ C.ncard` for
  any matching `M` and finite vertex cover `C`.
* `Graph.IsBipartiteWith.ncard_le_ncard_neighborSet_of_leftComplete`: necessity of Hall's condition.
* `Graph.IsBipartiteWith.exists_matching_add_ncard_eq_hallKonig` and
  `Graph.IsBipartiteWith.exists_matching_add_card_ge_hallKonig`: Hall–König deficiency formula
  for finite bipartite multigraphs.
* `Graph.IsBipartiteWith.exists_leftComplete_matching_of_hall` and
  `Graph.IsBipartiteWith.exists_leftComplete_matching_iff_hall`: Hall's marriage theorem for
  finite bipartite multigraphs.
* `Graph.IsBipartiteWith.exists_matching_isVertexCover_ncard_eq`: König's matching–vertex-cover
  duality theorem for finite bipartite multigraphs.
* `Graph.IsBipartiteWith.card_left_eq_card_right_of_regular` and
  `Graph.IsBipartiteWith.exists_isPerfectMatching_of_regular`: Frobenius's theorem that every
  finite `k`-regular (`k > 0`) bipartite multigraph has equal-sized parts and a perfect matching.
* Concrete positive (2-regular parallel-edge banana multigraph) and negative (star with two left
  vertices and one right vertex) witnesses.
-/

public section

open Set
open scoped Graph

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β} {X Y : Set α} {M : Set E(G)}

/-! ### Open Neighborhoods of Vertex Sets -/

/-- The open neighborhood of a vertex subset `U : Set α` in a multigraph `G : Graph α β`,
consisting of all vertices adjacent in `G` to at least one vertex of `U`. -/
@[expose] def neighborSet (G : Graph α β) (U : Set α) : Set α :=
  {v : α | ∃ u ∈ U, G.Adj v u}

/-- Unfolding characterization of `Graph.neighborSet`. -/
theorem neighborSet_def (G : Graph α β) (U : Set α) :
    G.neighborSet U = {v : α | ∃ u ∈ U, G.Adj v u} :=
  rfl

/-- Membership characterization for `Graph.neighborSet`. -/
@[simp]
theorem mem_neighborSet {U : Set α} {v : α} :
    v ∈ G.neighborSet U ↔ ∃ u ∈ U, G.Adj v u :=
  Iff.rfl

/-- Every vertex in `G.neighborSet U` is an actual vertex of `G`. -/
theorem neighborSet_subset_vertexSet (G : Graph α β) (U : Set α) :
    G.neighborSet U ⊆ V(G) := by
  rintro v ⟨u, -, huv⟩
  exact huv.left_mem

/-- Monotonicity of `Graph.neighborSet`. -/
theorem neighborSet_mono {U₁ U₂ : Set α} (h : U₁ ⊆ U₂) :
    G.neighborSet U₁ ⊆ G.neighborSet U₂ := by
  rintro v ⟨u, hu, huv⟩
  exact ⟨u, h hu, huv⟩

/-- The neighborhood of the empty vertex set is empty. -/
@[simp]
theorem neighborSet_empty (G : Graph α β) : G.neighborSet ∅ = ∅ := by
  ext v
  simp

/-- In a bipartite multigraph `(G, X, Y)`, the neighborhood of any subset `A ⊆ X` lies in `Y`. -/
theorem IsBipartiteWith.neighborSet_subset (hbip : G.IsBipartiteWith X Y) {A : Set α}
    (hA : A ⊆ X) : G.neighborSet A ⊆ Y := by
  rintro v ⟨u, hu, e, he⟩
  exact hbip.mem_right_of_isLink he.symm (hA hu)

/-! ### Matching Partner Involution and Cardinality Bounds -/

namespace IsMatching

/-- Every matched vertex `x ∈ G.matchingSupport M` has a unique partner linked to `x` by an edge
of `M`. -/
theorem existsUnique_partner (hM : G.IsMatching M) {x : α} (hx : x ∈ G.matchingSupport M) :
    ∃! y : α, ∃ e ∈ M, G.IsLink e x y := by
  obtain ⟨e, heM, hex⟩ := mem_matchingSupport.mp hx
  have hlink := hex.isLink_other
  refine ⟨hex.other, ⟨e, heM, hlink⟩, fun y ⟨f, hfM, hfy⟩ ↦ ?_⟩
  have hfe : f = e := hM.eq_of_inc hfM heM hfy.inc_left hex
  subst hfe
  exact (hlink.right_unique hfy).symm

/-- The partner map of a matching `M`, sending each matched vertex `x ∈ G.matchingSupport M` to
its unique matched neighbor and fixing unmatched vertices. -/
noncomputable def partner (hM : G.IsMatching M) (x : α) : α :=
  let _ := Classical.propDecidable (x ∈ G.matchingSupport M)
  if hx : x ∈ G.matchingSupport M then (hM.existsUnique_partner hx).choose else x

/-- If an edge `e ∈ M` links `x` and `y`, then `hM.partner x = y`. -/
theorem partner_eq_of_isLink (hM : G.IsMatching M) {e : E(G)} (he : e ∈ M) {x y : α}
    (hxy : G.IsLink e x y) : hM.partner x = y := by
  have hx : x ∈ G.matchingSupport M := mem_matchingSupport.mpr ⟨e, he, hxy.inc_left⟩
  rw [partner, dite_eq_left_of_eq_true (eq_true hx)]
  have hspec := (hM.existsUnique_partner hx).choose_spec.1
  exact (hM.existsUnique_partner hx).unique hspec ⟨e, he, hxy⟩

/-- For every matched vertex `x`, there is an edge `e ∈ M` linking `x` to `hM.partner x`. -/
theorem exists_isLink_partner (hM : G.IsMatching M) {x : α} (hx : x ∈ G.matchingSupport M) :
    ∃ e ∈ M, G.IsLink e x (hM.partner x) := by
  rw [partner, dite_eq_left_of_eq_true (eq_true hx)]
  exact (hM.existsUnique_partner hx).choose_spec.1

/-- The partner of an unmatched vertex is itself. -/
theorem partner_of_notMem (hM : G.IsMatching M) {x : α} (hx : x ∉ G.matchingSupport M) :
    hM.partner x = x := by
  rw [partner, dite_eq_right_of_eq_false (eq_false hx)]

/-- The partner of a matched vertex is adjacent to it. -/
theorem partner_adj (hM : G.IsMatching M) {x : α} (hx : x ∈ G.matchingSupport M) :
    G.Adj x (hM.partner x) := by
  obtain ⟨e, -, hlink⟩ := hM.exists_isLink_partner hx
  exact hlink.adj

/-- The partner of a matched vertex is also in `G.matchingSupport M`. -/
theorem partner_mem_matchingSupport (hM : G.IsMatching M) {x : α}
    (hx : x ∈ G.matchingSupport M) : hM.partner x ∈ G.matchingSupport M := by
  obtain ⟨e, heM, hlink⟩ := hM.exists_isLink_partner hx
  exact mem_matchingSupport.mpr ⟨e, heM, hlink.inc_right⟩

/-- No matched vertex is its own partner (as matchings contain no loops). -/
theorem partner_ne_self (hM : G.IsMatching M) {x : α} (hx : x ∈ G.matchingSupport M) :
    hM.partner x ≠ x := by
  intro heq
  obtain ⟨e, heM, hlink⟩ := hM.exists_isLink_partner hx
  rw [heq] at hlink
  exact hM.not_isLoopAt heM x hlink

/-- The partner map of any matching is an involution on `α`. -/
theorem partner_involutive (hM : G.IsMatching M) : Function.Involutive hM.partner := by
  intro x
  by_cases hx : x ∈ G.matchingSupport M
  · obtain ⟨e, heM, hlink⟩ := hM.exists_isLink_partner hx
    exact hM.partner_eq_of_isLink heM hlink.symm
  · rw [hM.partner_of_notMem hx, hM.partner_of_notMem hx]

/-- The partner map of any matching is injective on `α`. -/
theorem partner_injective (hM : G.IsMatching M) : Function.Injective hM.partner :=
  hM.partner_involutive.injective

/-- In a bipartite multigraph `(G, X, Y)`, the partner of a matched vertex in `X` lies in `Y`. -/
theorem partner_mem_right (hM : G.IsMatching M) (hbip : G.IsBipartiteWith X Y) {x : α}
    (hxX : x ∈ X) (hxM : x ∈ G.matchingSupport M) : hM.partner x ∈ Y := by
  obtain ⟨e, -, hlink⟩ := hM.exists_isLink_partner hxM
  exact hbip.mem_right_of_isLink hlink hxX

private theorem existsUnique_left_endpoint (hbip : G.IsBipartiteWith X Y) (e : E(G)) :
    ∃! x : α, x ∈ X ∧ G.Inc e x := by
  obtain ⟨x, y, he⟩ := G.exists_isLink_of_mem_edgeSet e.2
  rcases hbip.mem_of_isLink he with ⟨hxX, hyY⟩ | ⟨hxY, hyX⟩
  · refine ⟨x, ⟨hxX, he.inc_left⟩, fun z ⟨hzX, hze⟩ ↦ ?_⟩
    rcases hze.eq_or_eq_of_isLink he with rfl | rfl
    · rfl
    · exact absurd hzX (Set.disjoint_right.mp hbip.disjoint hyY)
  · refine ⟨y, ⟨hyX, he.inc_right⟩, fun z ⟨hzX, hze⟩ ↦ ?_⟩
    rcases hze.eq_or_eq_of_isLink he with rfl | rfl
    · exact absurd hzX (Set.disjoint_right.mp hbip.disjoint hxY)
    · rfl

/-- In a bipartite multigraph `(G, X, Y)` with finite `X`, every matching satisfies
`M.ncard ≤ X.ncard`. -/
theorem card_le_card_left (hM : G.IsMatching M) (hbip : G.IsBipartiteWith X Y)
    (hXfin : X.Finite) : M.ncard ≤ X.ncard := by
  let f : E(G) → α := fun e ↦ (existsUnique_left_endpoint hbip e).choose
  have hf_mem : ∀ e : E(G), f e ∈ X ∧ G.Inc e (f e) :=
    fun e ↦ (existsUnique_left_endpoint hbip e).choose_spec.1
  have hfinj : Set.InjOn f M := fun e₁ he₁ e₂ he₂ heq ↦
    hM.eq_of_inc he₁ he₂ (hf_mem e₁).2 (heq ▸ (hf_mem e₂).2)
  have hsub : f '' M ⊆ X := by
    rintro _ ⟨e, -, rfl⟩
    exact (hf_mem e).1
  calc
    M.ncard = (f '' M).ncard := (Set.InjOn.ncard_image hfinj).symm
    _ ≤ X.ncard := Set.ncard_le_ncard hsub hXfin

/-- In a bipartite multigraph `(G, X, Y)` with finite `Y`, every matching satisfies
`M.ncard ≤ Y.ncard`. -/
theorem card_le_card_right (hM : G.IsMatching M) (hbip : G.IsBipartiteWith X Y)
    (hYfin : Y.Finite) : M.ncard ≤ Y.ncard :=
  hM.card_le_card_left hbip.symm hYfin

/-- If a matching `M` covers `X` in a bipartite multigraph `(G, X, Y)` with finite `Y`, then
`X.ncard ≤ Y.ncard`. -/
theorem card_left_le_card_right_of_complete (hM : G.IsMatching M) (hbip : G.IsBipartiteWith X Y)
    (hcomp : X ⊆ G.matchingSupport M) (hYfin : Y.Finite) : X.ncard ≤ Y.ncard := by
  have hsub : hM.partner '' X ⊆ Y := by
    rintro _ ⟨x, hxX, rfl⟩
    exact hM.partner_mem_right hbip hxX (hcomp hxX)
  calc
    X.ncard = (hM.partner '' X).ncard := (Set.ncard_image_of_injective X hM.partner_injective).symm
    _ ≤ Y.ncard := Set.ncard_le_ncard hsub hYfin

/-- If `M` is a perfect matching of a bipartite multigraph `(G, X, Y)` with finite parts
`X, Y ⊆ V(G)`, then `X.ncard = Y.ncard`. -/
theorem card_left_eq_card_right_of_perfect (hM : G.IsPerfectMatching M)
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G))
    (hXfin : X.Finite) (hYfin : Y.Finite) : X.ncard = Y.ncard := by
  have hM' : G.IsMatching M := (isPerfectMatching_def.mp hM).1
  have hsup : V(G) ⊆ G.matchingSupport M := fun x hx ↦
    mem_matchingSupport.mpr ((isPerfectMatching_def.mp hM).2 ⟨x, hx⟩)
  exact le_antisymm
    (hM'.card_left_le_card_right_of_complete hbip (hX.trans hsup) hYfin)
    (hM'.card_left_le_card_right_of_complete hbip.symm (hY.trans hsup) hXfin)

/-- If a matching `M` in a bipartite multigraph `(G, X, Y)` with finite `X` satisfies
`X.ncard ≤ M.ncard`, then `M` covers every vertex of `X`. -/
theorem complete_of_card_ge (hM : G.IsMatching M) (hbip : G.IsBipartiteWith X Y)
    (hXfin : X.Finite) (hge : X.ncard ≤ M.ncard) : X ⊆ G.matchingSupport M := by
  let f : E(G) → α := fun e ↦ (existsUnique_left_endpoint hbip e).choose
  have hf_mem : ∀ e : E(G), f e ∈ X ∧ G.Inc e (f e) :=
    fun e ↦ (existsUnique_left_endpoint hbip e).choose_spec.1
  have hfinj : Set.InjOn f M := fun e₁ he₁ e₂ he₂ heq ↦
    hM.eq_of_inc he₁ he₂ (hf_mem e₁).2 (heq ▸ (hf_mem e₂).2)
  have hsubX : f '' M ⊆ X := by
    rintro _ ⟨e, -, rfl⟩
    exact (hf_mem e).1
  have hsubSup : f '' M ⊆ G.matchingSupport M := by
    rintro _ ⟨e, heM, rfl⟩
    exact mem_matchingSupport.mpr ⟨e, heM, (hf_mem e).2⟩
  have hcard : X.ncard ≤ (f '' M).ncard := by
    rw [Set.InjOn.ncard_image hfinj]
    exact hge
  have heq : f '' M = X := Set.eq_of_subset_of_ncard_le hsubX hcard hXfin
  exact heq ▸ hsubSup

/-- If a matching `M` covers `X` in a bipartite multigraph `(G, X, Y)` with `X, Y ⊆ V(G)`, finite
`Y`, and `X.ncard = Y.ncard`, then `M` is a perfect matching. -/
theorem perfect_of_complete_of_card_eq (hM : G.IsMatching M) (hbip : G.IsBipartiteWith X Y)
    (hYfin : Y.Finite) (hcomp : X ⊆ G.matchingSupport M) (hcard : X.ncard = Y.ncard) :
    G.IsPerfectMatching M := by
  have hsubY : hM.partner '' X ⊆ Y := by
    rintro _ ⟨x, hxX, rfl⟩
    exact hM.partner_mem_right hbip hxX (hcomp hxX)
  have hsubSup : hM.partner '' X ⊆ G.matchingSupport M := by
    rintro _ ⟨x, hxX, rfl⟩
    exact hM.partner_mem_matchingSupport (hcomp hxX)
  have hcardY : Y.ncard ≤ (hM.partner '' X).ncard := by
    rw [Set.ncard_image_of_injective X hM.partner_injective, hcard]
  have heqY : hM.partner '' X = Y := Set.eq_of_subset_of_ncard_le hsubY hcardY hYfin
  have hcompY : Y ⊆ G.matchingSupport M := heqY ▸ hsubSup
  refine isPerfectMatching_def.mpr ⟨hM, fun v ↦ ?_⟩
  rcases hbip.mem_or_mem v.2 with hvX | hvY
  · exact mem_matchingSupport.mp (hcomp hvX)
  · exact mem_matchingSupport.mp (hcompY hvY)

/-! ### Weak König Duality -/

/-- **Weak König duality.** In any multigraph `G`, every matching `M : Set E(G)` and finite
vertex cover `C : Set V(G)` satisfy `M.ncard ≤ C.ncard`. -/
theorem ncard_le_ncard_of_isVertexCover (hM : G.IsMatching M) {C : Set V(G)}
    (hC : G.IsVertexCover C) (hCfin : C.Finite) : M.ncard ≤ C.ncard := by
  choose g hgC hgInc using fun e : E(G) ↦ hC.exists_mem_inc e
  have hginj : Set.InjOn g M := fun e₁ he₁ e₂ he₂ heq ↦
    hM.eq_of_inc he₁ he₂ (hgInc e₁) (heq ▸ hgInc e₂)
  have hsub : g '' M ⊆ C := by
    rintro _ ⟨e, -, rfl⟩
    exact hgC e
  calc
    M.ncard = (g '' M).ncard := (Set.InjOn.ncard_image hginj).symm
    _ ≤ C.ncard := Set.ncard_le_ncard hsub hCfin

end IsMatching

/-! ### Hall Necessity, Hall–König Duality, Hall, König, and Frobenius -/

namespace IsBipartiteWith

/-- **Necessity of Hall's condition.** If a matching `M` covers `X` in a bipartite multigraph
`(G, X, Y)`, then every subset `U ⊆ X` with finite neighborhood satisfies
`U.ncard ≤ (G.neighborSet U).ncard`. -/
theorem ncard_le_ncard_neighborSet_of_leftComplete (_hbip : G.IsBipartiteWith X Y)
    {M : Set E(G)} (hM : G.IsMatching M) (hcomp : X ⊆ G.matchingSupport M)
    {U : Set α} (hU : U ⊆ X) (hNfin : (G.neighborSet U).Finite) :
    U.ncard ≤ (G.neighborSet U).ncard := by
  have hsub : hM.partner '' U ⊆ G.neighborSet U := by
    rintro _ ⟨u, huU, rfl⟩
    exact ⟨u, huU, (hM.partner_adj (hcomp (hU huU))).symm⟩
  calc
    U.ncard = (hM.partner '' U).ncard := (Set.ncard_image_of_injective U hM.partner_injective).symm
    _ ≤ (G.neighborSet U).ncard := Set.ncard_le_ncard hsub hNfin

private theorem exists_isBipartition_of_subset [Finite V(G)] (hbip : G.IsBipartiteWith X Y)
    (hX : X ⊆ V(G)) (hY : Y ⊆ V(G)) :
    ∃ L R : Finset V(G), G.IsBipartition L R ∧
      Subtype.val '' (L : Set V(G)) = X ∧
      Subtype.val '' (R : Set V(G)) = Y ∧
      ∀ S ⊆ L, Subtype.val '' (G.neighborsIn S R : Set V(G)) =
        G.neighborSet (Subtype.val '' (S : Set V(G))) := by
  classical
  have := Fintype.ofFinite V(G)
  let L : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ (v : α) ∈ X
  let R : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ (v : α) ∈ Y
  have hLR : G.IsBipartition L R := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvL hvR
      exact Set.disjoint_left.mp hbip.disjoint
        (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvR).2
    · intro v
      rcases hbip.mem_or_mem v.2 with hvX | hvY
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩)
    · intro e x y he
      rcases hbip.mem_of_isLink he with ⟨hxX, hyY⟩ | ⟨hxY, hyX⟩
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyY⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyX⟩⟩
  have hLX : Subtype.val '' (L : Set V(G)) = X := by
    ext x
    simp only [L, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hX hx, hx⟩⟩
  have hRY : Subtype.val '' (R : Set V(G)) = Y := by
    ext y
    simp only [R, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hY hy, hy⟩⟩
  refine ⟨L, R, hLR, hLX, hRY, fun S hSL ↦ ?_⟩
  ext y
  constructor
  · rintro ⟨v, hvN, rfl⟩
    obtain ⟨-, u, huS, e, he⟩ := mem_neighborsIn.mp (Finset.mem_coe.mp hvN)
    exact ⟨u.1, ⟨u, Finset.mem_coe.mpr huS, rfl⟩, e, he.symm⟩
  · rintro ⟨x, ⟨u, huS, rfl⟩, e, he⟩
    have huL : u ∈ L := hSL (Finset.mem_coe.mp huS)
    have hvY : y ∈ Y := hbip.mem_right_of_isLink he.symm (Finset.mem_filter.mp huL).2
    let v : V(G) := ⟨y, he.left_mem⟩
    have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩
    have hvN : v ∈ G.neighborsIn S R :=
      mem_neighborsIn.mpr ⟨hvR, u, Finset.mem_coe.mp huS, e, he.symm⟩
    exact ⟨v, Finset.mem_coe.mpr hvN, rfl⟩

/-- **Hall–König deficiency equality.** In a finite bipartite multigraph `(G, X, Y)` with
`X, Y ⊆ V(G)`, there exist a matching `M : Set E(G)` and a subset `U ⊆ X` such that
`M.ncard + U.ncard = X.ncard + (G.neighborSet U).ncard`. -/
theorem exists_matching_add_ncard_eq_hallKonig [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G)) :
    ∃ (M : Set E(G)) (U : Set α), G.IsMatching M ∧ U ⊆ X ∧
      M.ncard + U.ncard = X.ncard + (G.neighborSet U).ncard := by
  classical
  have := Fintype.ofFinite E(G)
  obtain ⟨L, R, hLR, hLX, hRY, hN⟩ := hbip.exists_isBipartition_of_subset hX hY
  obtain ⟨x, S, hx, hSL, heq⟩ := hLR.exists_isCapacitatedMatching_sum_add_sum_eq (fun _ ↦ 1)
  let Mf : Finset E(G) := Finset.univ.filter fun e ↦ x e ≠ 0
  have hM : G.IsMatching (Mf : Set E(G)) := hx.supportFinset_isMatching hbip.loopless
  let U : Set α := Subtype.val '' (S : Set V(G))
  have hUX : U ⊆ X := hLX ▸ Set.image_mono (Finset.coe_subset.mpr hSL)
  refine ⟨(Mf : Set E(G)), U, hM, hUX, ?_⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at heq
  rw [Set.ncard_coe_finset Mf, show U = Subtype.val '' (S : Set V(G)) from rfl, ← hLX,
    ← hN S hSL, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  simpa [Mf, hx.sum_eq_card_support] using heq

/-- **Hall–König matching inequality.** In a finite bipartite multigraph `(G, X, Y)` with
`X, Y ⊆ V(G)`, there exist a matching `M : Set E(G)` and a subset `U ⊆ X` such that
`(G.neighborSet U).ncard + X.ncard ≤ M.ncard + U.ncard`. -/
theorem exists_matching_add_card_ge_hallKonig [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G)) :
    ∃ (M : Set E(G)) (U : Set α), G.IsMatching M ∧ U ⊆ X ∧
      (G.neighborSet U).ncard + X.ncard ≤ M.ncard + U.ncard := by
  obtain ⟨M, U, hM, hUX, heq⟩ := hbip.exists_matching_add_ncard_eq_hallKonig hX hY
  exact ⟨M, U, hM, hUX, by omega⟩

/-- **Hall's marriage theorem for bipartite multigraphs.** If a finite bipartite multigraph
`(G, X, Y)` with `X, Y ⊆ V(G)` satisfies `U.ncard ≤ (G.neighborSet U).ncard` for every `U ⊆ X`,
then `G` has a matching covering `X`. -/
theorem exists_leftComplete_matching_of_hall [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G))
    (hhall : ∀ U ⊆ X, U.ncard ≤ (G.neighborSet U).ncard) :
    ∃ M : Set E(G), G.IsMatching M ∧ X ⊆ G.matchingSupport M := by
  obtain ⟨M, U, hM, hUX, hge⟩ := hbip.exists_matching_add_card_ge_hallKonig hX hY
  have hUh : U.ncard ≤ (G.neighborSet U).ncard := hhall U hUX
  have hXleM : X.ncard ≤ M.ncard := by omega
  have hXfin : X.Finite := (Set.finite_coe_iff.mp ‹Finite V(G)›).subset hX
  exact ⟨M, hM, hM.complete_of_card_ge hbip hXfin hXleM⟩

/-- **Hall's marriage theorem (equivalence form).** In a finite bipartite multigraph `(G, X, Y)`
with `X, Y ⊆ V(G)`, a matching covering `X` exists if and only if every `U ⊆ X` satisfies
`U.ncard ≤ (G.neighborSet U).ncard`. -/
theorem exists_leftComplete_matching_iff_hall [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G)) :
    (∃ M : Set E(G), G.IsMatching M ∧ X ⊆ G.matchingSupport M) ↔
      ∀ U ⊆ X, U.ncard ≤ (G.neighborSet U).ncard := by
  refine ⟨fun ⟨M, hM, hcomp⟩ U hU ↦ ?_, hbip.exists_leftComplete_matching_of_hall hX hY⟩
  have hVfin : V(G).Finite := Set.finite_coe_iff.mp ‹Finite V(G)›
  exact hbip.ncard_le_ncard_neighborSet_of_leftComplete hM hcomp hU
    (hVfin.subset (G.neighborSet_subset_vertexSet U))

/-- **König's theorem for bipartite multigraphs.** Every finite bipartite multigraph `(G, X, Y)`
with `X, Y ⊆ V(G)` admits a matching `M : Set E(G)` and a vertex cover `C : Set V(G)` of equal
cardinality `M.ncard = C.ncard`. -/
theorem exists_matching_isVertexCover_ncard_eq [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G)) :
    ∃ (M : Set E(G)) (C : Set V(G)), G.IsMatching M ∧ G.IsVertexCover C ∧ M.ncard = C.ncard := by
  obtain ⟨M, U, hM, hUX, hge⟩ := hbip.exists_matching_add_card_ge_hallKonig hX hY
  let Cset : Set α := (X \ U) ∪ G.neighborSet U
  let C : Set V(G) := {v : V(G) | (v : α) ∈ Cset}
  have hCset_sub : Cset ⊆ V(G) :=
    Set.union_subset (Set.sdiff_subset.trans hX) (G.neighborSet_subset_vertexSet U)
  have hCcov : G.IsVertexCover C := by
    rw [isVertexCover_def]
    intro e x y he
    rcases hbip.mem_of_isLink he with ⟨hxX, -⟩ | ⟨-, hyX⟩
    · by_cases hxU : (x : α) ∈ U
      · exact Or.inr (Or.inr ⟨x.1, hxU, e, he.symm⟩)
      · exact Or.inl (Or.inl ⟨hxX, hxU⟩)
    · by_cases hyU : (y : α) ∈ U
      · exact Or.inl (Or.inr ⟨y.1, hyU, e, he⟩)
      · exact Or.inr (Or.inl ⟨hyX, hyU⟩)
  have hVfin : V(G).Finite := Set.finite_coe_iff.mp ‹Finite V(G)›
  have hXfin : X.Finite := hVfin.subset hX
  have hCimg : Subtype.val '' C = Cset := by
    ext x
    simp only [C, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hCset_sub hx, hx⟩⟩
  have hCcard : C.ncard = Cset.ncard := by
    rw [← hCimg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hCset_le : Cset.ncard ≤ (X \ U).ncard + (G.neighborSet U).ncard :=
    Set.ncard_union_le (X \ U) (G.neighborSet U)
  have hdiff : (X \ U).ncard + U.ncard = X.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hUX hXfin
  have hC_le_M : C.ncard ≤ M.ncard := by omega
  have hM_le_C : M.ncard ≤ C.ncard := hM.ncard_le_ncard_of_isVertexCover hCcov (Set.toFinite C)
  exact ⟨M, C, hM, hCcov, le_antisymm hM_le_C hC_le_M⟩

/-- **Frobenius's side-equality theorem.** In a finite `k`-regular (`k > 0`) bipartite multigraph
`(G, X, Y)` with `X, Y ⊆ V(G)`, the two sides have equal cardinality `X.ncard = Y.ncard`. -/
theorem card_left_eq_card_right_of_regular [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) (hX : X ⊆ V(G)) (hY : Y ⊆ V(G))
    {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k) :
    X.ncard = Y.ncard := by
  obtain ⟨L, R, hLR, hLX, hRY, -⟩ := hbip.exists_isBipartition_of_subset hX hY
  have hcard : L.card = R.card := hLR.card_left_eq_card_right hk.ne' hreg
  rw [← hLX, ← hRY, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hcard

/-- **Frobenius's matching theorem.** Every finite `k`-regular (`k > 0`) bipartite multigraph
admits a perfect matching. -/
theorem exists_isPerfectMatching_of_regular [Finite V(G)] [Finite E(G)]
    (hbip : G.IsBipartiteWith X Y) {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k) :
    ∃ M : Set E(G), G.IsPerfectMatching M := by
  obtain ⟨L, R, hLR, -, -, -⟩ := hbip.inter_vertexSet.exists_isBipartition_of_subset
    Set.inter_subset_right Set.inter_subset_right
  exact hLR.exists_isPerfectMatching hk.ne' hreg

end IsBipartiteWith

/-! ### Positive and Negative Witnesses -/

/-- Positive witness: the 2-regular bipartite multigraph with two parallel edges between `false`
and `true` is non-simple, bipartite with parts `{false}` and `{true}`, and admits a perfect
matching. -/
theorem exists_isPerfectMatching_banana_two :
    let G : Graph Bool (Fin 2) := Graph.banana false true Set.univ
    G.IsBipartiteWith {false} {true} ∧ ¬ G.Simple ∧ ∃ M : Set E(G), G.IsPerfectMatching M := by
  intro G
  have hbip : G.IsBipartiteWith {false} {true} :=
    Graph.isBipartiteWith_banana (by decide : false ≠ true) Set.univ
  have hns : ¬ G.Simple := by
    intro hsimp
    have h0 : G.IsLink (0 : Fin 2) false true := by simp [G]
    have h1 : G.IsLink (1 : Fin 2) false true := by simp [G]
    have h01 : (0 : Fin 2) = 1 := hsimp.eq_of_isLink h0 h1
    exact absurd h01 (by decide)
  have hreg : G.IsRegularOfDegree 2 := by
    rw [isRegularOfDegree_def]
    intro x _
    have hinc : G.incidenceSet x = Set.univ := by
      ext e
      simp only [Set.mem_univ, iff_true, mem_incidenceSet]
      cases x
      · exact ⟨true, by simp [G]⟩
      · exact ⟨false, by simp [G]⟩
    rw [hinc, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ⟨hbip, hns, hbip.exists_isPerfectMatching_of_regular (by decide : 0 < 2) hreg⟩

/-- Negative witness: the 3-vertex bipartite star graph on `Fin 3` with `X = {0, 1}`, `Y = {2}`,
and edges joining `0` to `2` and `1` to `2` fails Hall's condition and admits no matching covering
`X`. -/
theorem not_exists_leftComplete_matching_star_three :
    let H : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun u v : Fin 3 ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)
    let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph H
    G.IsBipartiteWith ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3)) ∧
      ¬ ∃ M : Set E(G), G.IsMatching M ∧ ({0, 1} : Set (Fin 3)) ⊆ G.matchingSupport M := by
  intro H G
  have hbip : G.IsBipartiteWith ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      omega
    · intro x _
      rcases x with ⟨_ | _ | _ | k, hk⟩ <;> simp
      omega
    · intro e x y he
      have hadj : H.Adj x y := (Graph.ofSimpleGraph_adj_iff x y).mp ⟨e, he⟩
      rcases hadj with ⟨hxy, hrel⟩
      rcases hrel with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  refine ⟨hbip, fun ⟨M, hM, hcomp⟩ ↦ ?_⟩
  have hle : ({0, 1} : Set (Fin 3)).ncard ≤ ({2} : Set (Fin 3)).ncard :=
    hM.card_left_le_card_right_of_complete hbip hcomp (Set.finite_singleton 2)
  rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1), Set.ncard_singleton] at hle
  omega

end Graph
