/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Excess-$k$ Simple Graphs, Minimal Subgraphs, and Weighted Path Contractions

This module defines the excess-$k$ predicate `SimpleGraph.IsExcess` for finite simple graphs
(`|E(G)| ≥ |V(G)| + k`), develops its foundational API (monotonicity, isomorphism invariance,
acyclicity obstruction, and elementary girth bounds), and constructs maximal degree-`2` path
contractions (`SimpleGraph.PathContraction`) on minimal excess-$k$ subgraphs.

## Main declarations

* `SimpleGraph.IsExcess`: predicate asserting `Fintype.card V + k ≤ G.edgeSet.ncard`.
* `SimpleGraph.isExcess_def`, `SimpleGraph.isExcess_iff`,
  `SimpleGraph.isExcess_iff_card_edgeFinset`, `SimpleGraph.IsExcess.mono_left`,
  `SimpleGraph.IsExcess.mono_graph`, `SimpleGraph.Iso.isExcess_iff`: foundational API for
  excess-$k$ graphs.
* `SimpleGraph.IsExcess.nonempty_of_pos`, `SimpleGraph.IsExcess.not_isAcyclic`,
  `SimpleGraph.IsExcess.not_isAcyclic_of_pos`, `SimpleGraph.IsExcess.egirth_ne_top`,
  `SimpleGraph.IsExcess.egirth_le_card`, `SimpleGraph.IsExcess.three_le_girth`,
  `SimpleGraph.IsExcess.girth_le_card`: acyclicity obstruction and elementary girth bounds.
* `SimpleGraph.PathContraction`: weighted path contraction structure compressing maximal
  degree-`2`-internal paths of a simple graph `H` into weighted edges between branch vertices
  `V₀` of degree at least `3`.
* `SimpleGraph.exists_isCycle_le_of_isChain_edges`: extracts a simple cycle of length at most
  `w.length` from a nontrivial closed non-backtracking walk whose edges form a `≠`-chain with
  distinct endpoints.
* `SimpleGraph.exists_minimal_excess_subgraph`: extracts a vertex-induced subgraph `H ≤ G[W]`
  with exact excess `|E(H)| = |W| + k`, minimum degree at least `2`, and at least one vertex of
  degree at least `3` in every connected component.
* `SimpleGraph.exists_pathContraction`: constructs a `SimpleGraph.PathContraction` for any finite
  simple graph satisfying those minimum-degree and component-branch conditions.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Excess-$k$ Finite Simple Graphs and Basic API -/

section ExcessAPI

variable {V W : Type*} [Fintype V] [Fintype W] {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}

/-- A finite simple graph `G` has *excess at least `k`* if `|E(G)| ≥ |V(G)| + k`. -/
def IsExcess (G : SimpleGraph V) (k : ℕ) : Prop :=
  Fintype.card V + k ≤ G.edgeSet.ncard

/-- Definitional unfolding of `SimpleGraph.IsExcess`. -/
theorem isExcess_def (G : SimpleGraph V) (k : ℕ) :
    G.IsExcess k ↔ Fintype.card V + k ≤ G.edgeSet.ncard := Iff.rfl

/-- Characterization of `SimpleGraph.IsExcess` for `simp` and `grind`. -/
@[simp, grind =]
theorem isExcess_iff {k : ℕ} : G.IsExcess k ↔ Fintype.card V + k ≤ G.edgeSet.ncard := Iff.rfl

/-- Characterization of `SimpleGraph.IsExcess` in terms of `G.edgeFinset.card`. -/
theorem isExcess_iff_card_edgeFinset [DecidableRel G.Adj] {k : ℕ} :
    G.IsExcess k ↔ Fintype.card V + k ≤ G.edgeFinset.card := by
  classical rw [isExcess_iff, ← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]

/-- Monotonicity of `SimpleGraph.IsExcess` in the excess threshold `k`. -/
theorem IsExcess.mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : G.IsExcess k₂) : G.IsExcess k₁ :=
  le_trans (Nat.add_le_add_left hk _) h

/-- Monotonicity of `SimpleGraph.IsExcess` under subgraph inclusion on the same vertex set. -/
theorem IsExcess.mono_graph {k : ℕ} (hG : G₁ ≤ G₂) (h : G₁.IsExcess k) : G₂.IsExcess k :=
  h.trans <| Set.ncard_le_ncard (edgeSet_mono hG) (Set.toFinite _)

/-- Invariance of `SimpleGraph.IsExcess` under simple graph isomorphism. -/
theorem Iso.isExcess_iff (f : G ≃g H) {k : ℕ} : G.IsExcess k ↔ H.IsExcess k := by
  have hV : Fintype.card V = Fintype.card W := Fintype.card_congr f.toEquiv
  have hE : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [Set.ncard_def, Set.ncard_def]; congr 1; exact ENat.card_congr f.mapEdgeSet
  rw [isExcess_def, isExcess_def, hV, hE]

/-- Any finite simple graph with positive excess (`1 ≤ k`) has a nonempty vertex type. -/
theorem IsExcess.nonempty_of_pos {k : ℕ} (hk : 1 ≤ k) (h : G.IsExcess k) : Nonempty V := by
  by_contra hV; rw [not_nonempty_iff] at hV
  have hedge : G.edgeSet = ∅ := by
    ext e; refine ⟨fun _ ↦ ?_, False.elim⟩; rcases e with ⟨u, _⟩; exact hV.elim u
  rw [isExcess_iff, Fintype.card_eq_zero, hedge, Set.ncard_empty] at h; omega

/-- Every finite excess-`k` graph on a nonempty vertex set contains a cycle. -/
theorem IsExcess.not_isAcyclic [Nonempty V] {k : ℕ} (h : G.IsExcess k) : ¬ G.IsAcyclic := by
  intro hacyc
  have hle := hacyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at hle; rw [isExcess_iff] at h; omega

/-- Every finite excess-`k` graph with `1 ≤ k` contains a cycle. -/
theorem IsExcess.not_isAcyclic_of_pos {k : ℕ} (hk : 1 ≤ k) (h : G.IsExcess k) : ¬ G.IsAcyclic :=
  have : Nonempty V := h.nonempty_of_pos hk
  h.not_isAcyclic

/-- Every finite excess-`k` graph on a nonempty vertex set has finite extended girth. -/
theorem IsExcess.egirth_ne_top [Nonempty V] {k : ℕ} (h : G.IsExcess k) : G.egirth ≠ ⊤ :=
  egirth_eq_top.not.mpr h.not_isAcyclic

/-- The extended girth of a finite excess-`k` graph on a nonempty vertex set is at most `|V|`. -/
theorem IsExcess.egirth_le_card [Nonempty V] {k : ℕ} (h : G.IsExcess k) :
    G.egirth ≤ Fintype.card V := by
  obtain ⟨v, c, hc, hlen⟩ := exists_egirth_eq_length.mpr h.not_isAcyclic
  have hle : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at hle; rw [hlen]; exact_mod_cast hle

/-- The finite girth of a finite excess-`k` graph on a nonempty vertex set is at least `3`. -/
theorem IsExcess.three_le_girth [Nonempty V] {k : ℕ} (h : G.IsExcess k) : 3 ≤ G.girth :=
  SimpleGraph.three_le_girth h.not_isAcyclic

/-- The finite girth of a finite excess-`k` graph on a nonempty vertex set is at most `|V|`. -/
theorem IsExcess.girth_le_card [Nonempty V] {k : ℕ} (h : G.IsExcess k) :
    G.girth ≤ Fintype.card V :=
  ENat.natCast_le_natCast.mp ((ENat.natCast_toNat h.egirth_ne_top).symm ▸ h.egirth_le_card)

end ExcessAPI

/-! ### 2. Minimal Excess-$k$ Subgraph and Weighted Path Contraction -/

section Contraction

/-- Weighted path contraction of a finite simple graph `H`: `V₀` embeds into `W` as branch
vertices of degree at least `3`, and `E₀` indexes maximal degree-`2`-internal paths `walk e` of
positive length `wt e` in `H` whose edges partition `E(H)` and whose initial darts at each branch
vertex are pairwise distinct. -/
structure PathContraction {W : Type*} [Fintype W] (H : SimpleGraph W)
    (V₀ E₀ : Type*) [Fintype V₀] [Fintype E₀] where
  /-- Embedding of the branch-vertex type `V₀` into `W`. -/
  embed : V₀ ↪ W
  /-- Initial branch vertex of each contracted path edge. -/
  u : E₀ → V₀
  /-- Terminal branch vertex of each contracted path edge. -/
  v : E₀ → V₀
  /-- Integer edge weight (walk length in `H`) of each contracted path edge. -/
  wt : E₀ → ℕ
  /-- Every contracted path edge has length at least `1`. -/
  wt_pos : ∀ e, 1 ≤ wt e
  /-- Realizing non-backtracking walk in `H` from `embed (u e)` to `embed (v e)`. -/
  walk : ∀ e, H.Walk (embed (u e)) (embed (v e))
  /-- The realizing walk has length `wt e`. -/
  walk_len : ∀ e, (walk e).length = wt e
  /-- Consecutive edges along each realizing walk are distinct (non-backtracking). -/
  walk_nb : ∀ e, List.IsChain (· ≠ ·) (walk e).edges
  /-- Distinct oriented contracted darts incident to the same branch vertex start with distinct
  first edges in `H`. -/
  dart_first_edge_inj :
    ∀ d₁ d₂ : E₀ × Bool,
      (if d₁.2 then v d₁.1 else u d₁.1) = (if d₂.2 then v d₂.1 else u d₂.1) →
      d₁ ≠ d₂ →
      (if d₁.2 then (walk d₁.1).reverse.edges.head? else (walk d₁.1).edges.head?) ≠
      (if d₂.2 then (walk d₂.1).reverse.edges.head? else (walk d₂.1).edges.head?)
  /-- Sum of contracted path weights equals the number of edges of `H`. -/
  sum_wt : ∑ e : E₀, wt e = H.edgeSet.ncard
  /-- Contracted excess `|E₀| - |V₀|` equals `|E(H)| - |W|`. -/
  card_eq : Fintype.card E₀ = Fintype.card V₀ + (H.edgeSet.ncard - Fintype.card W)
  /-- Every branch vertex has contracted multigraph degree at least `3`. -/
  deg_ge_three : ∀ x : V₀,
    3 ≤ Set.ncard {d : E₀ × Bool | (if d.2 then v d.1 else u d.1) = x}

/-- Every nontrivial closed walk `w` in `H` whose edge list is a `≠`-chain with distinct first and
last edges contains a simple cycle of length at most `w.length`. -/
theorem exists_isCycle_le_of_isChain_edges {W : Type*} {H : SimpleGraph W}
    {x : W} (w : H.Walk x x) (hlen1 : 1 ≤ w.length)
    (hchain : List.IsChain (· ≠ ·) w.edges)
    (hcyc : w.edges.getLast? ≠ w.edges.head?) :
    ∃ (y : W) (c : H.Walk y y), c.IsCycle ∧ c.length ≤ w.length := by
  by_cases hnodup : w.support.tail.Nodup
  · have hlen3 : 3 ≤ w.length := by
      cases w with
      | nil => simp at hlen1
      | @cons _ y _ h₁ q =>
        cases q with
        | nil => exact (H.ne_of_adj h₁ rfl).elim
        | @cons _ z _ h₂ q' =>
          cases q' with
          | nil => exfalso; apply hcyc; simp [Sym2.eq_swap]
          | @cons _ _ _ _ _ => simp
    refine ⟨x, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen3⟩, le_rfl⟩
    cases w with
    | nil => simp at hlen1
    | cons _ q => exact Walk.IsPath.mk' (by simpa using hnodup)
  · cases w with
    | nil => simp at hlen1
    | @cons _ y _ h₁ q =>
      have hdecomp : ∃ (z : W) (q₁ : H.Walk y z) (q₂ : H.Walk z z) (q₃ : H.Walk z x),
          q = q₁.append (q₂.append q₃) ∧ 1 ≤ q₂.length ∧ q₂.support.tail.Nodup := by
        suffices ∀ m : ℕ, ∀ {a b : W} (p : H.Walk a b), p.length ≤ m → ¬ p.support.Nodup →
            ∃ (z : W) (p₁ : H.Walk a z) (p₂ : H.Walk z z) (p₃ : H.Walk z b),
              p = p₁.append (p₂.append p₃) ∧ 1 ≤ p₂.length ∧ p₂.support.tail.Nodup from
          this q.length q le_rfl (by simpa using hnodup)
        intro m; induction m with
        | zero => intro _ _ p hpm hnd; cases p with | nil => simp at hnd | cons _ _ => simp at hpm
        | succ m ihm =>
          intro a b p hpm hnd
          cases p with
          | nil => simp at hnd
          | @cons _ c _ h_ac r =>
            by_cases hrnd : r.support.Nodup
            · have ha_mem : a ∈ r.support := by
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact not_not.mp fun h ↦ hnd ⟨h, hrnd⟩
              classical
              let r₁ := r.takeUntil a ha_mem; let r₂ := r.dropUntil a ha_mem
              have happ : r₁.append r₂ = r := Walk.take_spec r ha_mem
              have hnd_r₁ : r₁.support.Nodup := hrnd.sublist <| by
                have hsp : (r₁.append r₂).support = r.support := congrArg Walk.support happ
                rw [Walk.support_append] at hsp; rw [← hsp]; exact List.sublist_append_left _ _
              refine ⟨a, Walk.nil, Walk.cons h_ac r₁, r₂, by simp [happ], by simp,
                by simpa using hnd_r₁⟩
            · obtain ⟨z, r₁, r₂, r₃, hr_eq, hr₂_pos, hr₂_nd⟩ :=
                ihm r (by simp at hpm; omega) hrnd
              exact ⟨z, Walk.cons h_ac r₁, r₂, r₃, by simp [hr_eq], hr₂_pos, hr₂_nd⟩
      obtain ⟨z, q₁, q₂, q₃, hq_eq, hq₂_pos, hq₂_nd⟩ := hdecomp
      have hq₂_chain : List.IsChain (· ≠ ·) q₂.edges := by
        have hq_chain : List.IsChain (· ≠ ·) q.edges :=
          (List.isChain_cons.mp (by simpa using hchain)).2
        have hsub2 : (q₂.append q₃).edges <:+ q.edges := by
          rw [hq_eq, Walk.edges_append q₁ (q₂.append q₃)]
          exact List.suffix_append _ _
        have hsub : q₂.edges <+: (q₂.append q₃).edges := by
          rw [Walk.edges_append]; exact List.prefix_append _ _
        exact (hq_chain.suffix hsub2).prefix hsub
      have hq₂_len_lt : q₂.length < (Walk.cons h₁ q).length := by
        have : q.length = q₁.length + q₂.length + q₃.length := by
          rw [hq_eq, Walk.length_append, Walk.length_append]; omega
        simp [this]; omega
      have hq₂_len3 : 3 ≤ q₂.length := by
        cases q₂ with
        | nil => simp at hq₂_pos
        | @cons _ u₁ _ hu₁ r₁ =>
          cases r₁ with
          | nil => exact (H.ne_of_adj hu₁ rfl).elim
          | @cons _ u₂ _ hu₂ r₂ =>
            cases r₂ with
            | nil =>
              exfalso
              simp only [Walk.edges_cons, Walk.edges_nil, List.isChain_cons_cons, ne_eq]
                at hq₂_chain
              exact hq₂_chain.1 (by simp [Sym2.eq_swap])
            | @cons _ _ _ _ _ => simp
      refine ⟨z, q₂, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hq₂_len3⟩, by omega⟩
      cases q₂ with
      | nil => simp at hq₂_pos
      | cons _ r => exact Walk.IsPath.mk' (by simpa using hq₂_nd)

/-- Every finite excess-`k` simple graph `G` admits an induced subgraph `H ≤ G[W]` with exact
excess `|E(H)| = |W| + k`, minimum degree at least `2`, and at least one vertex of degree at least
`3` in every connected component. -/
theorem exists_minimal_excess_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hG : G.IsExcess k) :
    ∃ (W : Finset V) (H : SimpleGraph W),
      H ≤ G.induce (W : Set V) ∧ H.edgeSet.ncard = W.card + k ∧
      (∀ w : W, 2 ≤ (H.neighborSet w).ncard) ∧
      (∀ C : H.ConnectedComponent, ∃ w : W, w ∈ C ∧ 3 ≤ (H.neighborSet w).ncard) := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ (W : Finset V) (H : SimpleGraph W),
      H ≤ G.induce (W : Set V) ∧ W.card + k ≤ H.edgeSet.ncard ∧ W.card + H.edgeSet.ncard = m
  have hexP : ∃ m, P m := by
    let U : Finset V := Finset.univ
    have hcard : U.card = Fintype.card V := Finset.card_univ
    have hedge : (G.induce (U : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
      let e : G.induce (U : Set V) ≃g G :=
        { toFun := Subtype.val, invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      rw [Set.ncard_def, Set.ncard_def]; congr 1; exact ENat.card_congr e.mapEdgeSet
    refine ⟨Fintype.card V + G.edgeSet.ncard, U, G.induce (U : Set V), le_rfl, ?_, ?_⟩
    · calc U.card + k = Fintype.card V + k := by rw [hcard]
        _ ≤ G.edgeSet.ncard := hG
        _ = (G.induce (U : Set V)).edgeSet.ncard := hedge.symm
    · rw [hcard]; exact congrArg (Fintype.card V + ·) hedge
  obtain ⟨W, H, hHG, hHex, hm₀⟩ := Nat.find_spec hexP
  have hmin : ∀ (W' : Finset V) (H' : SimpleGraph W'),
      H' ≤ G.induce (W' : Set V) → W'.card + k ≤ H'.edgeSet.ncard →
      W.card + H.edgeSet.ncard ≤ W'.card + H'.edgeSet.ncard := fun W' H' hle hex ↦ by
    rw [hm₀]; exact Nat.find_min' hexP ⟨W', H', hle, hex, rfl⟩
  have hExact : H.edgeSet.ncard = W.card + k := by
    by_contra hne
    have hgt : W.card + k < H.edgeSet.ncard := lt_of_le_of_ne hHex (Ne.symm hne)
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : H.edgeSet.ncard ≠ 0)
    have hcard' : (H.deleteEdges {e}).edgeSet.ncard + 1 = H.edgeSet.ncard := by
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)]
    have hle := hmin W (H.deleteEdges {e}) (le_trans (H.deleteEdges_le {e}) hHG) (by omega)
    omega
  have hDeg2 : ∀ w : W, 2 ≤ H.degree w := by
    intro w; by_contra hlt; push Not at hlt
    let W' : Finset V := W.erase w.1
    let emb : W' ↪ W := ⟨fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : W ↦ z.1) h)⟩
    let H' : SimpleGraph W' := H.comap emb
    have hW'_card : W'.card + 1 = W.card := Finset.card_erase_add_one w.2
    have hE_ge : H.edgeSet.ncard ≤ H'.edgeSet.ncard + H.degree w := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H'.coe_edgeFinset, Set.ncard_coe_finset]
      have hsub : H.edgeFinset ⊆ H'.edgeFinset.image (Sym2.map emb) ∪ H.incidenceFinset w := by
        intro e he; rw [mem_edgeFinset] at he; rcases e with ⟨a, b⟩; rw [mem_edgeSet] at he
        by_cases haw : a = w
        · subst haw; exact Finset.mem_union_right _ (mem_incidenceFinset.mpr ⟨he, by simp⟩)
        · by_cases hbw : b = w
          · subst hbw; exact Finset.mem_union_right _ (mem_incidenceFinset.mpr ⟨he, by simp⟩)
          · let a' : W' := ⟨a.1, Finset.mem_erase.mpr ⟨fun h ↦ haw (Subtype.ext h), a.2⟩⟩
            let b' : W' := ⟨b.1, Finset.mem_erase.mpr ⟨fun h ↦ hbw (Subtype.ext h), b.2⟩⟩
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(a', b'), ?_, rfl⟩)
            exact mem_edgeFinset.mpr (show H'.Adj a' b' from he)
      calc H.edgeFinset.card
          ≤ (H'.edgeFinset.image (Sym2.map emb) ∪ H.incidenceFinset w).card :=
            Finset.card_le_card hsub
        _ ≤ (H'.edgeFinset.image (Sym2.map emb)).card + (H.incidenceFinset w).card :=
            Finset.card_union_le _ _
        _ ≤ H'.edgeFinset.card + H.degree w := by
            rw [card_incidenceFinset_eq_degree]; exact Nat.add_le_add_right Finset.card_image_le _
    have hH'_le_card : H'.edgeSet.ncard ≤ H.edgeSet.ncard := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H'.coe_edgeFinset, Set.ncard_coe_finset]
      calc H'.edgeFinset.card = (H'.edgeFinset.image (Sym2.map emb)).card :=
              (Finset.card_image_of_injective _ (Sym2.map.injective emb.injective)).symm
        _ ≤ H.edgeFinset.card := Finset.card_le_card fun e he ↦ by
              rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, he', rfl⟩
              exact mem_edgeFinset.mpr (show H.Adj (emb a) (emb b) from mem_edgeFinset.mp he')
    have hle := hmin W' H' (fun _ _ h ↦ hHG h) (by omega)
    omega
  have hNo2Reg : ∀ C : H.ConnectedComponent, ∃ w : W, w ∈ C ∧ 3 ≤ H.degree w := by
    intro C; by_contra hno; push Not at hno
    have hdeg_eq2 : ∀ w : W, w ∈ C → H.degree w = 2 := fun w hw ↦
      le_antisymm (by have := hno w hw; omega) (hDeg2 w)
    let S : Finset V := (Finset.univ.filter fun w : W ↦ w ∈ C).image Subtype.val
    let W' : Finset V := W \ S
    let emb : W' ↪ W := ⟨fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : W ↦ z.1) h)⟩
    let H' : SimpleGraph W' := H.comap emb
    have hS_sub : S ⊆ W := fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
    have hS_pos : 0 < S.card := by
      obtain ⟨w, hw⟩ := C.nonempty_supp
      exact Finset.card_pos.mpr ⟨w.1, Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩⟩
    have hS_card : S.card = (Finset.univ.filter fun w : W ↦ w ∈ C).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hW'_card : W'.card + S.card = W.card := Finset.card_sdiff_add_card_eq_card hS_sub
    have hdeg_H' : ∀ x : W', H'.degree x = H.degree (emb x) := by
      intro x
      have hx_notC : emb x ∉ C := fun hmem ↦ (Finset.mem_sdiff.mp x.2).2 <|
        Finset.mem_image.mpr ⟨emb x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ emb y) (fun _ hy ↦ by simpa [H'] using hy)
        (fun _ _ _ _ h ↦ emb.injective h) fun z hz ↦ ?_
      have hadj : H.Adj (emb x) z := by simpa using hz
      have hz_notC : z ∉ C := fun hzC ↦ hx_notC ((C.mem_supp_congr_adj hadj).mpr hzC)
      have hz_mem : z.1 ∈ W' := Finset.mem_sdiff.mpr ⟨z.2, fun hzS ↦ by
        rcases Finset.mem_image.mp hzS with ⟨w, hw, hwz⟩
        exact hz_notC ((Subtype.ext hwz) ▸ (Finset.mem_filter.mp hw).2)⟩
      exact ⟨⟨z.1, hz_mem⟩, (mem_neighborFinset H' x ⟨z.1, hz_mem⟩).mpr hadj, rfl⟩
    have hsum_split : ∑ w : W, H.degree w =
        (∑ x : W', H'.degree x) + ∑ w ∈ Finset.univ.filter (fun w : W ↦ w ∈ C), H.degree w := by
      have hpart : (Finset.univ : Finset W) =
          (Finset.univ.image emb) ∪ (Finset.univ.filter fun w : W ↦ w ∈ C) := by
        ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          true_and, true_iff]
        by_cases hwC : w ∈ C
        · exact Or.inr hwC
        · left; refine ⟨⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, fun hwS ↦ ?_⟩⟩, rfl⟩
          rcases Finset.mem_image.mp hwS with ⟨u, hu, huw⟩
          exact hwC ((Subtype.ext huw) ▸ (Finset.mem_filter.mp hu).2)
      have hdisj : Disjoint (Finset.univ.image emb) (Finset.univ.filter fun w : W ↦ w ∈ C) := by
        rw [Finset.disjoint_left]; intro w hw₁ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨x, _, rfl⟩
        exact (Finset.mem_sdiff.mp x.2).2 <| Finset.mem_image.mpr
          ⟨emb x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw₂).2⟩, rfl⟩
      conv_lhs =>
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ (hdeg_H' x).symm
    have hsumC : ∑ w ∈ Finset.univ.filter (fun w : W ↦ w ∈ C), H.degree w = 2 * S.card := by
      rw [Finset.sum_congr rfl fun w hw ↦ hdeg_eq2 w (Finset.mem_filter.mp hw).2,
        Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
    have h2H : 2 * H.edgeSet.ncard = ∑ w : W, H.degree w := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset, H.sum_degrees_eq_twice_card_edges]
    have h2H' : 2 * H'.edgeSet.ncard = ∑ x : W', H'.degree x := by
      rw [← H'.coe_edgeFinset, Set.ncard_coe_finset, H'.sum_degrees_eq_twice_card_edges]
    have hle := hmin W' H' (fun _ _ h ↦ hHG h) (by omega)
    omega
  refine ⟨W, H, hHG, hExact, fun w ↦ ?_, fun C ↦ ?_⟩
  · rw [← H.coe_neighborFinset w, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    exact hDeg2 w
  · obtain ⟨w, hw, hd⟩ := hNo2Reg C
    exact ⟨w, hw, by
      rw [← H.coe_neighborFinset w, Set.ncard_coe_finset, card_neighborFinset_eq_degree]; exact hd⟩

/-- Every finite simple graph `H` of minimum degree at least `2` with a vertex of degree at least
`3` in every connected component admits a weighted path contraction onto its branch vertices. -/
theorem exists_pathContraction.{u} {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hdeg2 : ∀ w : W, 2 ≤ (H.neighborSet w).ncard)
    (hcomp : ∀ C : H.ConnectedComponent, ∃ w : W, w ∈ C ∧ 3 ≤ (H.neighborSet w).ncard) :
    ∃ (V₀ E₀ : Type u) (_ : Fintype V₀) (_ : Fintype E₀),
      Nonempty (PathContraction H V₀ E₀) := by
  classical
  have hncard_deg : ∀ w : W, (H.neighborSet w).ncard = H.degree w := fun w ↦ by
    have h1 := Set.ncard_coe_finset (H.neighborFinset w)
    rw [H.coe_neighborFinset w, card_neighborFinset_eq_degree] at h1; exact h1
  have hdeg2' : ∀ w : W, 2 ≤ H.degree w := fun w ↦ hncard_deg w ▸ hdeg2 w
  have hcomp' : ∀ C : H.ConnectedComponent, ∃ w : W, w ∈ C ∧ 3 ≤ H.degree w := fun C ↦ by
    obtain ⟨w, hw, hd⟩ := hcomp C; exact ⟨w, hw, hncard_deg w ▸ hd⟩
  have huniq_next : ∀ d : H.Dart, H.degree d.snd = 2 →
      ∃! d' : H.Dart, d'.fst = d.snd ∧ d' ≠ d.symm := by
    intro d hd2
    let s : Finset H.Dart := (Finset.univ.filter fun e : H.Dart ↦ e.fst = d.snd).erase d.symm
    have hcard : s.card = 1 := by
      have hmem : d.symm ∈ Finset.univ.filter fun e : H.Dart ↦ e.fst = d.snd := by simp
      rw [Finset.card_erase_of_mem hmem, H.dart_fst_fiber_card_eq_degree d.snd, hd2]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    refine ⟨e, ?_, fun e' ⟨hfst, hne⟩ ↦ ?_⟩
    · have hmem : e ∈ s := by rw [he]; exact Finset.mem_singleton_self e
      simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨hmem.2, hmem.1⟩
    · have hmem : e' ∈ s := by
        simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hne, hfst⟩
      exact Finset.mem_singleton.mp (he ▸ hmem)
  let nextDart (d : H.Dart) : H.Dart :=
    if h : H.degree d.snd = 2 then (huniq_next d h).choose else d
  have hnext_spec : ∀ d : H.Dart, H.degree d.snd = 2 →
      (nextDart d).fst = d.snd ∧ nextDart d ≠ d.symm := fun d hd ↦ by
    simpa [nextDart, hd] using (huniq_next d hd).choose_spec.1
  have hnext_uniq : ∀ d e : H.Dart, H.degree d.snd = 2 →
      e.fst = d.snd → e ≠ d.symm → e = nextDart d := fun d e hd hfst hne ↦ by
    simpa [nextDart, hd] using (huniq_next d hd).choose_spec.2 e ⟨hfst, hne⟩
  have hnext_symm : ∀ d : H.Dart, H.degree d.snd = 2 → nextDart (nextDart d).symm = d.symm := by
    intro d hd; obtain ⟨hfst, hne⟩ := hnext_spec d hd
    have hd' : H.degree (nextDart d).symm.snd = 2 := by
      change H.degree (nextDart d).fst = 2; rw [hfst]; exact hd
    exact (hnext_uniq _ _ hd' (by change d.snd = (nextDart d).fst; exact hfst.symm)
      (fun h ↦ hne (by rw [Dart.symm_symm] at h; exact h.symm))).symm
  have hreaches_V0 : ∀ d : H.Dart,
      ∃ m < Fintype.card H.Dart, 3 ≤ H.degree (nextDart^[m] d).snd := by
    intro d; by_contra hno; push Not at hno
    have hpair : ∃ i j : Fin (Fintype.card H.Dart + 1), i < j ∧
        nextDart^[i.1] d = nextDart^[j.1] d := by
      have hnotinj :
          ¬ Function.Injective (fun i : Fin (Fintype.card H.Dart + 1) ↦ nextDart^[i.1] d) :=
        fun hinj ↦ by have := Fintype.card_le_of_injective _ hinj; simp at this
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      obtain ⟨i, j, heq, hne⟩ := hnotinj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j, hlt, heq⟩
      · exact ⟨j, i, hgt, heq.symm⟩
    obtain ⟨i, j, hij, heq⟩ := hpair
    have hper : ∀ k : ℕ, nextDart^[i.1 + k] d = nextDart^[i.1 + k % (j.1 - i.1)] d := by
      intro k
      have hstep : ∀ q : ℕ, nextDart^[i.1 + q * (j.1 - i.1)] d = nextDart^[i.1] d := by
        intro q; induction q with
        | zero => simp
        | succ q ihq =>
          rw [show i.1 + (q + 1) * (j.1 - i.1) = (j.1 - i.1) + (i.1 + q * (j.1 - i.1)) by ring,
            Function.iterate_add_apply, ihq, ← Function.iterate_add_apply,
            show j.1 - i.1 + i.1 = j.1 by omega, ← heq]
      have hdiv : i.1 + k = k % (j.1 - i.1) + (i.1 + (k / (j.1 - i.1)) * (j.1 - i.1)) := by
        have := Nat.div_add_mod k (j.1 - i.1); rw [mul_comm] at this; omega
      rw [hdiv, Function.iterate_add_apply, hstep, ← Function.iterate_add_apply, add_comm]
    have hdeg2_iter : ∀ m : ℕ, H.degree (nextDart^[m] d).snd = 2 := by
      intro m
      have hlt_all : ∀ n < Fintype.card H.Dart, H.degree (nextDart^[n] d).snd = 2 :=
        fun n hn ↦ le_antisymm (by have := hno n hn; omega) (hdeg2' _)
      by_cases hm : m < Fintype.card H.Dart
      · exact hlt_all m hm
      · have hmod := Nat.mod_lt (m - i.1) (show 0 < j.1 - i.1 by omega)
        have hlt_j : i.1 + (m - i.1) % (j.1 - i.1) < Fintype.card H.Dart := by have := j.2; omega
        rw [show m = i.1 + (m - i.1) by omega, hper]; exact hlt_all _ hlt_j
    let C : H.ConnectedComponent := H.connectedComponentMk (nextDart^[i.1] d).snd
    obtain ⟨w, hwC, hw3⟩ := hcomp' C
    obtain ⟨p⟩ := ConnectedComponent.exact hwC.symm
    have hclosed : ∀ u v : W,
        (∃ m, i.1 ≤ m ∧ m < j.1 ∧ (nextDart^[m] d).snd = u) → H.Adj u v →
        ∃ m, i.1 ≤ m ∧ m < j.1 ∧ (nextDart^[m] d).snd = v := by
      intro u v ⟨m, hm1, hm2, hmu⟩ huv
      let dm := nextDart^[m] d; let e : H.Dart := ⟨(u, v), huv⟩
      by_cases heq_symm : e = dm.symm
      · have hv_eq : v = dm.fst := congrArg (fun x : H.Dart ↦ x.snd) heq_symm
        by_cases hmi : i.1 < m
        · refine ⟨m - 1, by omega, by omega, ?_⟩
          have hstep := (hnext_spec (nextDart^[m - 1] d) (hdeg2_iter (m - 1))).1
          rw [← Function.iterate_succ_apply' nextDart (m - 1) d,
            show (m - 1).succ = m by omega] at hstep
          exact hstep.symm.trans hv_eq.symm
        · refine ⟨j.1 - 1, by omega, by omega, ?_⟩
          have hstep := (hnext_spec (nextDart^[j.1 - 1] d) (hdeg2_iter (j.1 - 1))).1
          rw [← Function.iterate_succ_apply' nextDart (j.1 - 1) d,
            show (j.1 - 1).succ = j.1 by omega, ← heq, show i.1 = m by omega] at hstep
          exact hstep.symm.trans hv_eq.symm
      · have he_eq : e = nextDart dm := hnext_uniq dm e (hdeg2_iter m) hmu.symm heq_symm
        have hv_eq : v = (nextDart dm).snd := congrArg (fun x : H.Dart ↦ x.snd) he_eq
        by_cases hmj : m + 1 < j.1
        · refine ⟨m + 1, by omega, hmj, ?_⟩
          rw [Function.iterate_succ_apply' nextDart m d]; exact hv_eq.symm
        · refine ⟨i.1, le_rfl, hij, ?_⟩
          rw [heq, show j.1 = m + 1 by omega, Function.iterate_succ_apply' nextDart m d]
          exact hv_eq.symm
    have hw_in : ∀ {u v : W} (q : H.Walk u v),
        (∃ m, i.1 ≤ m ∧ m < j.1 ∧ (nextDart^[m] d).snd = u) →
        ∃ m, i.1 ≤ m ∧ m < j.1 ∧ (nextDart^[m] d).snd = v := by
      intro u v q; induction q with
      | nil => exact id
      | cons hadj _ ih => intro hu; exact ih (hclosed _ _ hu hadj)
    obtain ⟨m, _, _, rfl⟩ := hw_in p ⟨i.1, le_rfl, hij, rfl⟩
    have := hdeg2_iter m; omega
  let hitLen (d : H.Dart) : ℕ := Nat.find (hreaches_V0 d)
  have hhit_ge3 : ∀ d, 3 ≤ H.degree (nextDart^[hitLen d] d).snd :=
    fun d ↦ (Nat.find_spec (hreaches_V0 d)).2
  have hhit_lt : ∀ d m, m < hitLen d → H.degree (nextDart^[m] d).snd = 2 := by
    intro d m hm
    have hnot := Nat.find_min (hreaches_V0 d) hm
    have hlt : m < Fintype.card H.Dart := lt_trans hm (Nat.find_spec (hreaches_V0 d)).1
    have : ¬ (3 ≤ H.degree (nextDart^[m] d).snd) := fun h ↦ hnot ⟨hlt, h⟩
    have := hdeg2' (nextDart^[m] d).snd; omega
  let V₀ : Type u := {w : W // 3 ≤ H.degree w}
  let D₀ : Type u := {d : H.Dart // 3 ≤ H.degree d.fst}
  have hrev_trace : ∀ (m : ℕ) (d : H.Dart),
      (∀ i < m, H.degree (nextDart^[i] d).snd = 2) →
      nextDart^[m] (nextDart^[m] d).symm = d.symm ∧
      ∀ i < m, nextDart^[i] (nextDart^[m] d).symm = (nextDart^[m - i] d).symm := by
    intro m; induction m with
    | zero => intro _ _; exact ⟨rfl, fun _ hi ↦ by omega⟩
    | succ m ih =>
      intro d hall
      obtain ⟨hih_end, hih_mid⟩ := ih (nextDart d) fun i hi ↦ by
        rw [← Function.iterate_succ_apply nextDart]; exact hall (i + 1) (by omega)
      have hstep_m : nextDart^[m + 1] d = nextDart^[m] (nextDart d) :=
        Function.iterate_succ_apply nextDart m d
      refine ⟨by rw [hstep_m, Function.iterate_succ_apply', hih_end,
          hnext_symm d (hall 0 (by omega))], fun i hi ↦ ?_⟩
      rw [hstep_m]
      by_cases him : i < m
      · rw [hih_mid i him, show m + 1 - i = (m - i) + 1 by omega, Function.iterate_succ_apply]
      · rw [show i = m by omega, hih_end, show m + 1 - m = 1 by omega, Function.iterate_one]
  have hrev_step_deg2 : ∀ (m : ℕ) (d : H.Dart) (k : ℕ), k < m →
      (∀ i < m, H.degree (nextDart^[i] d).snd = 2) →
      H.degree (nextDart^[k] (nextDart^[m] d).symm).snd = 2 := by
    intro m d k hk hall
    rw [(hrev_trace m d hall).2 k hk]
    change H.degree (nextDart^[m - k] d).fst = 2
    have hstep := (hnext_spec (nextDart^[m - k - 1] d) (hall _ (by omega))).1
    rw [← Function.iterate_succ_apply' nextDart, show (m - k - 1).succ = m - k by omega] at hstep
    rw [hstep]; exact hall _ (by omega)
  have hrev_hitLen : ∀ d : D₀, hitLen (nextDart^[hitLen d.1] d.1).symm = hitLen d.1 ∧
      nextDart^[hitLen (nextDart^[hitLen d.1] d.1).symm] (nextDart^[hitLen d.1] d.1).symm =
        d.1.symm := by
    intro d
    obtain ⟨hend, _⟩ := hrev_trace (hitLen d.1) d.1 (hhit_lt d.1)
    have hlen_eq : hitLen (nextDart^[hitLen d.1] d.1).symm = hitLen d.1 := by
      apply le_antisymm
      · refine Nat.find_min' (hreaches_V0 _) ⟨(Nat.find_spec (hreaches_V0 d.1)).1, ?_⟩
        rw [hend]; exact d.2
      · by_contra hlt; push Not at hlt
        have h2 := hrev_step_deg2 (hitLen d.1) d.1 _ hlt (hhit_lt d.1)
        have h3 := hhit_ge3 (nextDart^[hitLen d.1] d.1).symm; omega
    exact ⟨hlen_eq, by rw [hlen_eq]; exact hend⟩
  let revD₀ : D₀ → D₀ := fun d ↦ ⟨(nextDart^[hitLen d.1] d.1).symm, hhit_ge3 d.1⟩
  have hrevD₀_invol : ∀ d : D₀, revD₀ (revD₀ d) = d := fun d ↦
    Subtype.ext (by dsimp only [revD₀]; rw [(hrev_hitLen d).2, Dart.symm_symm])
  have hrevD₀_ne : ∀ d : D₀, revD₀ d ≠ d := by
    intro d heq
    have hval : (nextDart^[hitLen d.1] d.1).symm = d.1 := congrArg Subtype.val heq
    rcases Nat.eq_zero_or_pos (hitLen d.1) with h0 | hpos
    · exact d.1.symm_ne (by simpa [h0] using hval)
    · obtain ⟨_, hmid⟩ := hrev_trace (hitLen d.1) d.1 (hhit_lt d.1)
      have hsym : ∀ i ≤ hitLen d.1, nextDart^[i] d.1 = (nextDart^[hitLen d.1 - i] d.1).symm := by
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [Nat.sub_self, Function.iterate_zero_apply]
          have h := congrArg Dart.symm hval; simpa using h
        · have h1 := hmid i hlt; rwa [hval] at h1
      by_cases heven : Even (hitLen d.1)
      · obtain ⟨q, hq⟩ := heven
        have hself := hsym q (by omega); rw [show hitLen d.1 - q = q by omega] at hself
        exact (nextDart^[q] d.1).symm_ne hself.symm
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp heven
        have h1 := hsym (q + 1) (by omega)
        rw [show hitLen d.1 - (q + 1) = q by omega, Function.iterate_succ_apply'] at h1
        exact (hnext_spec (nextDart^[q] d.1) (hhit_lt d.1 q (by omega))).2 h1
  let buildWalk : ∀ (m : ℕ) (d : H.Dart),
      (∀ i < m, H.degree (nextDart^[i] d).snd = 2) → H.Walk d.fst (nextDart^[m] d).snd :=
    Nat.rec (fun d _ ↦ Walk.cons d.adj Walk.nil) fun m ih d hall ↦
      Walk.cons d.adj ((ih (nextDart d) fun i hi ↦ by
        rw [← Function.iterate_succ_apply nextDart]; exact hall (i + 1) (by omega)).copy
        (hnext_spec d (hall 0 (by omega))).1 (by rw [Function.iterate_succ_apply]))
  have hbuild_len : ∀ (m : ℕ) (d : H.Dart) (hall : ∀ i < m, H.degree (nextDart^[i] d).snd = 2),
      (buildWalk m d hall).length = m + 1 := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro d hall; dsimp only [buildWalk]; rw [Walk.length_cons, Walk.length_copy, ih]
  have hbuild_edges : ∀ (m : ℕ) (d : H.Dart) (hall : ∀ i < m, H.degree (nextDart^[i] d).snd = 2),
      (buildWalk m d hall).edges = (List.range (m + 1)).map (fun i ↦ (nextDart^[i] d).edge) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro d hall; dsimp only [buildWalk]
      rw [Walk.edges_cons, Walk.edges_copy, ih]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons rfl (List.map_congr_left fun i _ ↦ ?_)
      simp [Function.iterate_succ_apply]
  have hbuild_head : ∀ (m : ℕ) (d : H.Dart) (hall : ∀ i < m, H.degree (nextDart^[i] d).snd = 2),
      (buildWalk m d hall).edges.head? = some d.edge := fun m d hall ↦ by
    rw [hbuild_edges, List.range_succ_eq_map, List.map_cons, List.head?_cons]; simp
  have hbuild_rev_head : ∀ (m : ℕ) (d : H.Dart)
      (hall : ∀ i < m, H.degree (nextDart^[i] d).snd = 2),
      (buildWalk m d hall).reverse.edges.head? = some (nextDart^[m] d).symm.edge :=
    fun m d hall ↦ by
      rw [Walk.edges_reverse, hbuild_edges, ← List.map_reverse, List.range_succ,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.head?_cons, Dart.edge_symm]
  have hbuild_chain : ∀ (m : ℕ) (d : H.Dart) (hall : ∀ i < m, H.degree (nextDart^[i] d).snd = 2),
      List.IsChain (· ≠ ·) (buildWalk m d hall).edges := by
    intro m; induction m with
    | zero => intro d _; exact List.isChain_singleton _
    | succ m ih =>
      intro d hall; dsimp only [buildWalk]
      rw [Walk.edges_cons, Walk.edges_copy]
      have h0 : H.degree d.snd = 2 := hall 0 (by omega)
      have hall' : ∀ i < m, H.degree (nextDart^[i] (nextDart d)).snd = 2 := fun i hi ↦ by
        rw [← Function.iterate_succ_apply nextDart]; exact hall (i + 1) (by omega)
      have hhead := hbuild_head m (nextDart d) hall'
      cases hEq : (buildWalk m (nextDart d) hall').edges with
      | nil => simp [hEq] at hhead
      | cons e es =>
        rw [hEq, List.head?_cons, Option.some.injEq] at hhead
        refine List.isChain_cons_cons.mpr ⟨?_, hEq ▸ ih (nextDart d) hall'⟩
        rw [hhead]; intro hsame
        rcases (H.dart_edge_eq_iff d (nextDart d)).mp hsame with h1 | h2
        · have hfst : d.fst = (nextDart d).fst := congrArg (fun x : H.Dart ↦ x.fst) h1
          rw [(hnext_spec d h0).1] at hfst; exact H.ne_of_adj d.adj hfst
        · have h2' : nextDart d = d.symm := by
            have := congrArg Dart.symm h2; simpa using this.symm
          exact (hnext_spec d h0).2 h2'
  let branchOf (e : H.Dart) : D₀ := ⟨(nextDart^[hitLen e.symm] e.symm).symm, hhit_ge3 e.symm⟩
  let idxOf (e : H.Dart) : ℕ := hitLen e.symm
  have hbranch_spec : ∀ e : H.Dart,
      idxOf e ≤ hitLen (branchOf e).1 ∧ nextDart^[idxOf e] (branchOf e).1 = e := by
    intro e
    obtain ⟨hend, _⟩ := hrev_trace (hitLen e.symm) e.symm (hhit_lt e.symm)
    have hle : idxOf e ≤ hitLen (branchOf e).1 := by
      by_contra hgt; push Not at hgt
      have h2 := hrev_step_deg2 (hitLen e.symm) e.symm
        (hitLen (branchOf e).1) hgt (hhit_lt e.symm)
      have h3 := hhit_ge3 (branchOf e).1
      change 3 ≤ H.degree (nextDart^[hitLen (branchOf e).1]
        (nextDart^[hitLen e.symm] e.symm).symm).snd at h3
      omega
    exact ⟨hle, by simpa [idxOf, branchOf] using hend⟩
  have hbranch_left : ∀ (d₀ : D₀) (i : ℕ), i ≤ hitLen d₀.1 →
      branchOf (nextDart^[i] d₀.1) = d₀ ∧ idxOf (nextDart^[i] d₀.1) = i := by
    intro d₀ i hi
    have hall : ∀ j < i, H.degree (nextDart^[j] d₀.1).snd = 2 :=
      fun j hj ↦ hhit_lt d₀.1 j (lt_of_lt_of_le hj hi)
    obtain ⟨hend, _⟩ := hrev_trace i d₀.1 hall
    have hidx : hitLen (nextDart^[i] d₀.1).symm = i := by
      apply le_antisymm
      · refine Nat.find_min' (hreaches_V0 _)
          ⟨lt_of_le_of_lt hi (Nat.find_spec (hreaches_V0 d₀.1)).1, ?_⟩
        rw [hend]; exact d₀.2
      · by_contra hlt; push Not at hlt
        have h2 := hrev_step_deg2 i d₀.1 _ hlt hall
        have h3 := hhit_ge3 (nextDart^[i] d₀.1).symm; omega
    exact ⟨Subtype.ext (by dsimp only [branchOf]; rw [hidx, hend, Dart.symm_symm]), hidx⟩
  let ord : D₀ ≃ Fin (Fintype.card D₀) := Fintype.equivFin D₀
  let E₀ : Type u := {d : D₀ // ord d < ord (revD₀ d)}
  let dartEquiv : E₀ × Bool ≃ D₀ :=
    { toFun := fun p ↦ if p.2 then revD₀ p.1.1 else p.1.1
      invFun := fun d ↦
        if h : ord d < ord (revD₀ d) then (⟨d, h⟩, false)
        else (⟨revD₀ d, by
          have hne : ord d ≠ ord (revD₀ d) := fun heq ↦ hrevD₀_ne d (ord.injective heq).symm
          rw [hrevD₀_invol]; exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩, true)
      left_inv := by
        rintro ⟨⟨d, hd⟩, b⟩; cases b with
        | false => simp [hd]
        | true => simp [hrevD₀_invol, not_lt.mpr hd.le]
      right_inv := fun d ↦ by by_cases h : ord d < ord (revD₀ d) <;> simp [h, hrevD₀_invol] }
  let allDartEquiv : H.Dart ≃ Σ d₀ : D₀, Fin (hitLen d₀.1 + 1) :=
    { toFun := fun e ↦ ⟨branchOf e, ⟨idxOf e, Nat.lt_succ_of_le (hbranch_spec e).1⟩⟩
      invFun := fun p ↦ nextDart^[p.2.1] p.1.1
      left_inv := fun e ↦ (hbranch_spec e).2
      right_inv := by
        rintro ⟨d₀, ⟨i, hi⟩⟩
        have h := hbranch_left d₀ i (Nat.lt_succ_iff.mp hi)
        refine Sigma.ext h.1 ?_
        have hval : (⟨idxOf (nextDart^[i] d₀.1),
            Nat.lt_succ_of_le (hbranch_spec (nextDart^[i] d₀.1)).1⟩ :
            Fin (hitLen (branchOf (nextDart^[i] d₀.1)).1 + 1)).1 = i := h.2
        have hfin : ∀ {a b : D₀} (hab : a = b) (x : Fin (hitLen a.1 + 1))
            (y : Fin (hitLen b.1 + 1)), x.1 = y.1 → HEq x y := by
          rintro a _ rfl x y hxy; exact heq_of_eq (Fin.ext hxy)
        exact hfin h.1 _ _ hval }
  have h2E : Fintype.card H.Dart = 2 * H.edgeSet.ncard := by
    rw [H.dart_card_eq_twice_card_edges, ← H.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum_D0 : ∑ d₀ : D₀, (hitLen d₀.1 + 1) = Fintype.card H.Dart := by
    have hcard := Fintype.card_congr allDartEquiv
    rw [Fintype.card_sigma] at hcard; simpa only [Fintype.card_fin] using hcard.symm
  have hsum_E0 : 2 * ∑ e : E₀, (hitLen e.1.1 + 1) = ∑ d₀ : D₀, (hitLen d₀.1 + 1) := by
    rw [← Equiv.sum_comp dartEquiv, Fintype.sum_prod_type_right, Fintype.sum_bool]
    have hrev_len : ∀ e : E₀, hitLen (revD₀ e.1).1 = hitLen e.1.1 := fun e ↦ (hrev_hitLen e.1).1
    simp only [dartEquiv, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, hrev_len]; ring
  have hsum_wt : ∑ e : E₀, (hitLen e.1.1 + 1) = H.edgeSet.ncard := by omega
  have hdeg2_darts : 2 * (Finset.univ.filter fun w : W ↦ H.degree w = 2).card =
      ∑ d₀ : D₀, hitLen d₀.1 := by
    have h1 : 2 * (Finset.univ.filter fun w : W ↦ H.degree w = 2).card =
        (Finset.univ.filter fun e : H.Dart ↦ H.degree e.fst = 2).card := by
      have hfib : (Finset.univ.filter fun e : H.Dart ↦ H.degree e.fst = 2).card =
          ∑ w ∈ Finset.univ.filter (fun w : W ↦ H.degree w = 2),
            (Finset.univ.filter fun e : H.Dart ↦ e.fst = w).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun e : H.Dart ↦ e.fst)]
        · refine Finset.sum_congr rfl fun w hw ↦ ?_
          congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hw, h⟩⟩
        · intro e he; simpa using he
      rw [hfib]
      have hcongr : ∀ w ∈ Finset.univ.filter (fun w : W ↦ H.degree w = 2),
          (Finset.univ.filter fun e : H.Dart ↦ e.fst = w).card = 2 := fun w hw ↦ by
        rw [H.dart_fst_fiber_card_eq_degree w]; exact (Finset.mem_filter.mp hw).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1]
    have hbij : (Finset.univ.filter fun e : H.Dart ↦ H.degree e.fst = 2).card =
        (Finset.univ.filter fun p : Σ d₀ : D₀, Fin (hitLen d₀.1 + 1) ↦ 0 < p.2.1).card := by
      refine Finset.card_bij (fun e _ ↦ allDartEquiv e) ?_
        (fun _ _ _ _ h ↦ allDartEquiv.injective h) ?_
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        change 0 < idxOf e; by_contra h0
        have heq := (hbranch_spec e).2
        rw [show idxOf e = 0 by omega, Function.iterate_zero_apply] at heq
        have h3 := (branchOf e).2; rw [heq] at h3; omega
      · rintro ⟨d₀, ⟨i, hi⟩⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨nextDart^[i] d₀.1, ?_, allDartEquiv.apply_symm_apply ⟨d₀, ⟨i, hi⟩⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hprev := (hnext_spec (nextDart^[i - 1] d₀.1) (hhit_lt d₀.1 (i - 1) (by omega))).1
        rw [← Function.iterate_succ_apply' nextDart, show (i - 1).succ = i by omega] at hprev
        rw [hprev]; exact hhit_lt d₀.1 (i - 1) (by omega)
    rw [hbij]
    have hsigma : (Finset.univ.filter fun p : Σ d₀ : D₀, Fin (hitLen d₀.1 + 1) ↦ 0 < p.2.1) =
        Finset.univ.sigma (fun d₀ : D₀ ↦
          Finset.univ.filter fun i : Fin (hitLen d₀.1 + 1) ↦ 0 < i.1) := by ext ⟨d₀, i⟩; simp
    rw [hsigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    have hfilt : (Finset.univ.filter fun i : Fin (hitLen d₀.1 + 1) ↦ 0 < i.1) =
        Finset.univ.erase (⟨0, Nat.zero_lt_succ _⟩ : Fin (hitLen d₀.1 + 1)) := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.mk.injEq, and_true]
      exact Nat.pos_iff_ne_zero
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hW_card : Fintype.card W =
      Fintype.card V₀ + (Finset.univ.filter fun w : W ↦ H.degree w = 2).card := by
    have hpart : (Finset.univ : Finset W) =
        (Finset.univ.filter fun w : W ↦ 3 ≤ H.degree w) ∪
        (Finset.univ.filter fun w : W ↦ H.degree w = 2) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have := hdeg2' w; omega
    have hdisj : Disjoint (Finset.univ.filter fun w : W ↦ 3 ≤ H.degree w)
        (Finset.univ.filter fun w : W ↦ H.degree w = 2) := by
      rw [Finset.disjoint_left]; intro w h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hc : (Finset.univ : Finset W).card =
        (Finset.univ.filter fun w : W ↦ 3 ≤ H.degree w).card +
        (Finset.univ.filter fun w : W ↦ H.degree w = 2).card := by
      conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hdisj
    rw [Finset.card_univ] at hc; rw [Fintype.card_subtype]; exact hc
  have hD0_card : Fintype.card D₀ = 2 * Fintype.card E₀ := by
    have h := Fintype.card_congr dartEquiv
    simp only [Fintype.card_prod, Fintype.card_bool] at h; omega
  have hcard_eq : Fintype.card E₀ = Fintype.card V₀ + (H.edgeSet.ncard - Fintype.card W) := by
    have hsum_split : ∑ d₀ : D₀, (hitLen d₀.1 + 1) =
        (∑ d₀ : D₀, hitLen d₀.1) + Fintype.card D₀ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have h3V : 3 * Fintype.card V₀ ≤ Fintype.card D₀ := by
      have hfib : Fintype.card D₀ =
          ∑ x : V₀, (Finset.univ.filter fun d : H.Dart ↦ d.fst = x.1).card := by
        have hbij : Fintype.card D₀ =
            (Finset.univ.filter fun d : H.Dart ↦ 3 ≤ H.degree d.fst).card := Fintype.card_subtype _
        rw [hbij, Finset.card_eq_sum_card_fiberwise
          (t := Finset.univ.filter fun w : W ↦ 3 ≤ H.degree w) (f := fun d : H.Dart ↦ d.fst)
          (fun d hd ↦ by simpa using hd)]
        refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩) fun w hw ↦ ?_
        congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hw).2, h⟩⟩
      rw [hfib]
      calc 3 * Fintype.card V₀ = ∑ _x : V₀, 3 := by simp [mul_comm]
        _ ≤ ∑ x : V₀, (Finset.univ.filter fun d : H.Dart ↦ d.fst = x.1).card :=
            Finset.sum_le_sum fun x _ ↦ by rw [H.dart_fst_fiber_card_eq_degree]; exact x.2
    omega
  refine ⟨V₀, E₀, inferInstance, inferInstance, ⟨{
    embed := Function.Embedding.subtype _
    u := fun e ↦ ⟨e.1.1.fst, e.1.2⟩
    v := fun e ↦ ⟨(nextDart^[hitLen e.1.1] e.1.1).snd, hhit_ge3 e.1.1⟩
    wt := fun e ↦ hitLen e.1.1 + 1
    wt_pos := fun _ ↦ by omega
    walk := fun e ↦ buildWalk (hitLen e.1.1) e.1.1 (hhit_lt e.1.1)
    walk_len := fun e ↦ hbuild_len (hitLen e.1.1) e.1.1 (hhit_lt e.1.1)
    walk_nb := fun e ↦ hbuild_chain (hitLen e.1.1) e.1.1 (hhit_lt e.1.1)
    dart_first_edge_inj := by
      intro d₁ d₂ hsrc hne heq
      have hhead : ∀ d : E₀ × Bool,
          (if d.2 then (buildWalk (hitLen d.1.1.1) d.1.1.1 (hhit_lt d.1.1.1)).reverse.edges.head?
            else (buildWalk (hitLen d.1.1.1) d.1.1.1 (hhit_lt d.1.1.1)).edges.head?) =
          some (dartEquiv d).1.edge := by
        rintro ⟨e, b⟩; cases b with
        | false => simpa [dartEquiv] using hbuild_head (hitLen e.1.1) e.1.1 (hhit_lt e.1.1)
        | true =>
          simpa [dartEquiv, revD₀] using hbuild_rev_head (hitLen e.1.1) e.1.1 (hhit_lt e.1.1)
      have hfst : ∀ d : E₀ × Bool,
          (dartEquiv d).1.fst =
            (if d.2 then (nextDart^[hitLen d.1.1.1] d.1.1.1).snd else d.1.1.1.fst) := by
        rintro ⟨e, b⟩; cases b <;> rfl
      have heq' : some (dartEquiv d₁).1.edge = some (dartEquiv d₂).1.edge :=
        (hhead d₁).symm.trans (heq.trans (hhead d₂))
      rw [Option.some.injEq] at heq'
      have hd_ne : (dartEquiv d₁).1 ≠ (dartEquiv d₂).1 :=
        fun h ↦ hne (dartEquiv.injective (Subtype.ext h))
      rcases (H.dart_edge_eq_iff (dartEquiv d₁).1 (dartEquiv d₂).1).mp heq' with h1 | h2
      · exact hd_ne h1
      · have hfst_eq : (dartEquiv d₁).1.fst = (dartEquiv d₂).1.fst := by
          rw [hfst d₁, hfst d₂]
          have hv := congrArg Subtype.val hsrc
          rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩
          cases b₁ <;> cases b₂ <;> simpa using hv
        have hsnd_eq : (dartEquiv d₁).1.fst = (dartEquiv d₁).1.snd := by
          rw [hfst_eq]; exact (congrArg (fun x : H.Dart ↦ x.snd) h2).symm
        exact H.ne_of_adj (dartEquiv d₁).1.adj hsnd_eq
    sum_wt := hsum_wt
    card_eq := hcard_eq
    deg_ge_three := by
      intro x
      have hnc : Set.ncard {d : E₀ × Bool |
            (if d.2 then (⟨(nextDart^[hitLen d.1.1.1] d.1.1.1).snd, hhit_ge3 d.1.1.1⟩ : V₀)
              else ⟨d.1.1.1.fst, d.1.1.2⟩) = x} =
          (Finset.univ.filter fun d : E₀ × Bool ↦
            (if d.2 then (⟨(nextDart^[hitLen d.1.1.1] d.1.1.1).snd, hhit_ge3 d.1.1.1⟩ : V₀)
              else ⟨d.1.1.1.fst, d.1.1.2⟩) = x).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext d; simp
      rw [hnc]
      have hbij : (Finset.univ.filter fun d : E₀ × Bool ↦
            (if d.2 then (⟨(nextDart^[hitLen d.1.1.1] d.1.1.1).snd, hhit_ge3 d.1.1.1⟩ : V₀)
              else ⟨d.1.1.1.fst, d.1.1.2⟩) = x).card =
          (Finset.univ.filter fun d : H.Dart ↦ d.fst = x.1).card := by
        refine Finset.card_bij (fun p _ ↦ (dartEquiv p).1) ?_
          (fun _ _ _ _ h ↦ dartEquiv.injective (Subtype.ext h)) ?_
        · rintro ⟨e, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          cases b with
          | false => simpa [dartEquiv] using congrArg Subtype.val hp
          | true => simpa [dartEquiv, revD₀] using congrArg Subtype.val hp
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          let d₀ : D₀ := ⟨d, hd ▸ x.2⟩
          refine ⟨dartEquiv.symm d₀, ?_, congrArg Subtype.val (dartEquiv.apply_symm_apply d₀)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hspec : dartEquiv (dartEquiv.symm d₀) = d₀ := dartEquiv.apply_symm_apply d₀
          rcases hpair : dartEquiv.symm d₀ with ⟨e, b⟩
          rw [hpair] at hspec
          cases b with
          | false =>
            exact Subtype.ext (by simp [show e.1.1 = d from congrArg Subtype.val hspec, hd])
          | true =>
            have h1 : (nextDart^[hitLen e.1.1] e.1.1).symm = d := congrArg Subtype.val hspec
            have h2 : (nextDart^[hitLen e.1.1] e.1.1).snd = d.fst :=
              congrArg (fun x : H.Dart ↦ x.fst) h1
            exact Subtype.ext (by simp [h2, hd])
      rw [hbij, H.dart_fst_fiber_card_eq_degree x.1]; exact x.2
  }⟩⟩

end Contraction

end SimpleGraph
