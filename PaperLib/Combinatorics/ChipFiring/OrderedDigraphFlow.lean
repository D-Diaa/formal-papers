/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ChipFiring.DirectedConfluence
public import PaperLib.Combinatorics.FlowPolytope.PiecewisePoly

import PaperLib.Combinatorics.Digraph.Basic
import PaperLib.Combinatorics.FlowPolytope.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Chip-Firing and Integer Edge Flows on Ordered Digraphs

This module develops the underlying simple-arc `Digraph` of an ordered directed multigraph
`FlowPolytope.OrderedDigraph m E`, characterizes chip-firing updates via star out-flows and
integer edge flows, establishes total chip conservation, forest flow uniqueness, Björner–Lovász
confluence for induced firing flows and exit flows, and transitive ordered digraphs under
standard Lean axioms.

## Main declarations

* **Simple ordered digraphs and underlying `Digraph`**:
  `orderedDigraphToDigraph`, `IsSimpleOrderedDigraph`,
  `IsSimpleOrderedDigraph.outDegree_eq_outdeg`, `IsSimpleOrderedDigraph.inDegree_eq_indeg`, and
  `IsSimpleOrderedDigraph.canUnlabeledFire_iff`.
* **Chip-firing balance and conservation**:
  `starOutFlow`, `unlabeledFire_eq_intNetFlow_delta`, `firingEdgeFlow`,
  `unlabeledFireSeq_eq_sub_intNetFlow`, `intNetFlow_totalChipConservation`,
  `unlabeledFire_sum_eq`, and `unlabeledFireSeq_sum_eq`.
* **Flow equivalence, forest uniqueness, confluence, and exit flows**:
  `FlowEquivConfig`, `unique_flow_of_cycleRank_eq_zero`, `firingEdgeFlow_eq_of_isStable`,
  `intNetFlow_firingEdgeFlow_eq_of_isStable`, `exitFlowOfLegalFiringSeq`, and
  `exitFlowOfLegalFiringSeq_eq_of_isStable`.
* **Transitivity and concrete examples**:
  `IsTransitiveOrderedDigraph`, `isTransitiveOrderedDigraph_iff_isTrans`,
  `completeOrderedDigraphFour_confluentFiring`, and
  `exists_nonSimpleOrderedDigraph_outdeg_ne_outDegree`.
-/

public section

namespace PaperLib.Combinatorics.ChipFiring

open Finset

/-! ### 1. Simple Ordered Digraphs and Underlying `Digraph` -/

section OrderedDigraphView

variable {m : ℕ} {E : Type*}

/-- Forgetful simple-arc digraph associated to `G : FlowPolytope.OrderedDigraph m E`, keeping
`u → v` iff some edge connects `u` to `v`. -/
def orderedDigraphToDigraph (G : FlowPolytope.OrderedDigraph m E) : Digraph (Fin m) where
  Adj u v := ∃ e : E, G.src e = u ∧ G.dst e = v

/-- Definitional unfolding of `orderedDigraphToDigraph`. -/
theorem orderedDigraphToDigraph_def (G : FlowPolytope.OrderedDigraph m E) :
    orderedDigraphToDigraph G = ⟨fun u v ↦ ∃ e : E, G.src e = u ∧ G.dst e = v⟩ := by
  unfold orderedDigraphToDigraph; rfl

/-- Adjacency in `orderedDigraphToDigraph G` characterizes existence of a directed edge in `G`. -/
@[simp, grind =]
theorem orderedDigraphToDigraph_adj (G : FlowPolytope.OrderedDigraph m E) (u v : Fin m) :
    (orderedDigraphToDigraph G).Adj u v ↔ ∃ e : E, G.src e = u ∧ G.dst e = v := by rfl

/-- Every arc of `orderedDigraphToDigraph G` is strictly increasing with respect to `<`. -/
theorem orderedDigraphToDigraph_lt_of_adj (G : FlowPolytope.OrderedDigraph m E) {u v : Fin m}
    (h : (orderedDigraphToDigraph G).Adj u v) : u < v :=
  let ⟨e, hs, hd⟩ := h; hs ▸ hd ▸ G.src_lt_dst e

/-- The digraph `orderedDigraphToDigraph G` is always loopless. -/
theorem orderedDigraphToDigraph_isLoopless (G : FlowPolytope.OrderedDigraph m E) :
    (orderedDigraphToDigraph G).IsLoopless := fun v hv ↦
  lt_irrefl v (orderedDigraphToDigraph_lt_of_adj G hv)

/-- The digraph `orderedDigraphToDigraph G` is always oriented (asymmetric). -/
theorem orderedDigraphToDigraph_isOriented (G : FlowPolytope.OrderedDigraph m E) :
    (orderedDigraphToDigraph G).IsOriented := fun _ _ huv hvu ↦
  lt_asymm (orderedDigraphToDigraph_lt_of_adj G huv) (orderedDigraphToDigraph_lt_of_adj G hvu)

/-- Every vertex in `orderedDigraphToDigraph G` has a finite out-neighborhood. -/
theorem orderedDigraphToDigraph_outNeighborSet_finite (G : FlowPolytope.OrderedDigraph m E)
    (v : Fin m) : ((orderedDigraphToDigraph G).outNeighborSet v).Finite := Set.toFinite _

/-- Reindexing the edge type preserves `orderedDigraphToDigraph`. -/
@[simp]
theorem orderedDigraphToDigraph_reindex {E₂ : Type*} (G : FlowPolytope.OrderedDigraph m E)
    (e : E₂ ≃ E) : orderedDigraphToDigraph (G.reindex e) = orderedDigraphToDigraph G := by
  ext u v; simp only [orderedDigraphToDigraph_adj, FlowPolytope.OrderedDigraph.reindex_src,
    FlowPolytope.OrderedDigraph.reindex_dst]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨e.symm x, by simpa using hx⟩⟩

/-- Adjacency in `orderedDigraphToDigraph (completeOrderedDigraph m)` is `<` on `Fin m`. -/
theorem orderedDigraphToDigraph_completeOrderedDigraph_adj (u v : Fin m) :
    (orderedDigraphToDigraph (FlowPolytope.completeOrderedDigraph m)).Adj u v ↔ u < v := by
  simp only [orderedDigraphToDigraph_adj, FlowPolytope.completeOrderedDigraph_src,
    FlowPolytope.completeOrderedDigraph_dst]
  exact ⟨fun ⟨e, hs, hd⟩ ↦ hs ▸ hd ▸ e.2, fun h ↦ ⟨⟨(u, v), h⟩, rfl, rfl⟩⟩

/-- An ordered directed multigraph `G` is simple if no two distinct edges share both endpoints. -/
def IsSimpleOrderedDigraph (G : FlowPolytope.OrderedDigraph m E) : Prop :=
  ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → e₁ = e₂

/-- Definitional unfolding of `IsSimpleOrderedDigraph`. -/
theorem isSimpleOrderedDigraph_def (G : FlowPolytope.OrderedDigraph m E) :
    IsSimpleOrderedDigraph G =
      (∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → e₁ = e₂) := by
  unfold IsSimpleOrderedDigraph; rfl

/-- Characterization of `IsSimpleOrderedDigraph`. -/
@[grind =]
theorem isSimpleOrderedDigraph_iff (G : FlowPolytope.OrderedDigraph m E) :
    IsSimpleOrderedDigraph G ↔
      ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → e₁ = e₂ := by rfl

/-- The complete ordered graph `completeOrderedDigraph m` is simple. -/
theorem isSimpleOrderedDigraph_completeOrderedDigraph (m : ℕ) :
    IsSimpleOrderedDigraph (FlowPolytope.completeOrderedDigraph m) := fun _ _ hs hd ↦
  Subtype.ext (Prod.ext hs hd)

/-- Restricting edges preserves simplicity of an ordered directed multigraph. -/
theorem IsSimpleOrderedDigraph.restrict {G : FlowPolytope.OrderedDigraph m E}
    (hG : IsSimpleOrderedDigraph G) (p : E → Prop) :
    IsSimpleOrderedDigraph (G.restrict p) := fun e₁ e₂ hs hd ↦ Subtype.ext (hG e₁.1 e₂.1 hs hd)

/-- Reindexing along an edge bijection preserves and reflects simplicity. -/
theorem isSimpleOrderedDigraph_reindex_iff {E₂ : Type*}
    (G : FlowPolytope.OrderedDigraph m E) (e : E₂ ≃ E) :
    IsSimpleOrderedDigraph (G.reindex e) ↔ IsSimpleOrderedDigraph G :=
  ⟨fun h x₁ x₂ hs hd ↦ e.symm.injective
      (h (e.symm x₁) (e.symm x₂) (by simpa using hs) (by simpa using hd)),
    fun h x₁ x₂ hs hd ↦ e.injective (h (e x₁) (e x₂) hs hd)⟩

/-- For a simple ordered digraph, `Digraph.outDegree` equals `OrderedDigraph.outdeg`. -/
theorem IsSimpleOrderedDigraph.outDegree_eq_outdeg [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G) (v : Fin m) :
    (orderedDigraphToDigraph G).outDegree v = G.outdeg v := by
  classical
  rw [Digraph.outDegree_eq_card_filter, FlowPolytope.OrderedDigraph.outdeg_def]
  exact (Finset.card_bij (fun e _ ↦ G.dst e)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, (Finset.mem_filter.mp he).2, rfl⟩⟩)
    (fun e₁ he₁ e₂ he₂ hd ↦ hG e₁ e₂
      ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) hd)
    fun w hw ↦ let ⟨e, hs, hd⟩ := (Finset.mem_filter.mp hw).2
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, hd⟩).symm

/-- For a simple ordered digraph, `Digraph.inDegree` equals `OrderedDigraph.indeg`. -/
theorem IsSimpleOrderedDigraph.inDegree_eq_indeg [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G) (v : Fin m) :
    (orderedDigraphToDigraph G).inDegree v = G.indeg v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, FlowPolytope.OrderedDigraph.indeg_def]
  exact (Finset.card_bij (fun e _ ↦ G.src e)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, rfl, (Finset.mem_filter.mp he).2⟩⟩)
    (fun e₁ he₁ e₂ he₂ hs ↦ hG e₁ e₂ hs
      ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
    fun u hu ↦ let ⟨e, hs, hd⟩ := (Finset.mem_filter.mp hu).2
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hs⟩).symm

/-- On a simple ordered digraph, `CanUnlabeledFire` holds at `v` iff `0 < G.outdeg v ≤ c v`. -/
theorem IsSimpleOrderedDigraph.canUnlabeledFire_iff [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (v : Fin m) :
    (orderedDigraphToDigraph G).CanUnlabeledFire (fun _ ↦ Set.toFinite _) c v ↔
      0 < G.outdeg v ∧ G.outdeg v ≤ c v := by
  rw [Digraph.canUnlabeledFire_iff_outDegree, hG.outDegree_eq_outdeg]

end OrderedDigraphView

/-! ### 2. Star Out-Flows, Chip-Firing Balance, and Total Conservation -/

section StarOutFlowAndConservation

variable {m : ℕ} {E : Type*}

/-- Unit star out-flow supported on the outgoing edges of vertex `v` in `G`. -/
def starOutFlow (G : FlowPolytope.OrderedDigraph m E) (v : Fin m) (e : E) : ℤ :=
  if G.src e = v then 1 else 0

/-- Definitional unfolding of `starOutFlow`. -/
theorem starOutFlow_def (G : FlowPolytope.OrderedDigraph m E) (v : Fin m) :
    starOutFlow G v = fun e ↦ if G.src e = v then 1 else 0 := by unfold starOutFlow; rfl

/-- Pointwise evaluation of `starOutFlow`. -/
@[simp, grind =]
theorem starOutFlow_apply (G : FlowPolytope.OrderedDigraph m E) (v : Fin m) (e : E) :
    starOutFlow G v e = if G.src e = v then 1 else 0 := by rfl

/-- At the fired vertex `v`, the net flow of `starOutFlow G v` equals `G.outdeg v`. -/
theorem intNetFlow_starOutFlow_self [Fintype E] (G : FlowPolytope.OrderedDigraph m E)
    (v : Fin m) : G.intNetFlow (starOutFlow G v) v = (G.outdeg v : ℤ) := by
  rw [FlowPolytope.OrderedDigraph.intNetFlow_def, FlowPolytope.OrderedDigraph.outdeg_def]
  have hsrc : ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v), starOutFlow G v e =
      ((Finset.univ.filter (fun e ↦ G.src e = v)).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ))
      fun e he ↦ by simp [(Finset.mem_filter.mp he).2]]; simp
  have hdst : ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = v), starOutFlow G v e = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp [ne_of_lt ((Finset.mem_filter.mp he).2 ▸ G.src_lt_dst e)]
  rw [hsrc, hdst, sub_zero]

/-- At any vertex `w ≠ v`, `intNetFlow (starOutFlow G v) w` is minus the edge multiplicity
`v → w`. -/
theorem intNetFlow_starOutFlow_ne [Fintype E] (G : FlowPolytope.OrderedDigraph m E)
    {v w : Fin m} (hwv : w ≠ v) : G.intNetFlow (starOutFlow G v) w =
      -((Finset.univ.filter fun e : E ↦ G.src e = v ∧ G.dst e = w).card : ℤ) := by
  rw [FlowPolytope.OrderedDigraph.intNetFlow_def]
  have hsrc : ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = w), starOutFlow G v e = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp [(Finset.mem_filter.mp he).2, hwv]
  have hdst : ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = w), starOutFlow G v e =
      ((Finset.univ.filter fun e : E ↦ G.src e = v ∧ G.dst e = w).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun e _ ↦ starOutFlow_apply G v e), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hsrc, hdst, zero_sub]

/-- On a simple ordered digraph, at `w ≠ v` `intNetFlow (starOutFlow G v) w` is `-1` on arcs
and `0` otherwise. -/
theorem intNetFlow_starOutFlow_ne_of_isSimple [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    {v w : Fin m} (hwv : w ≠ v) : G.intNetFlow (starOutFlow G v) w =
      by classical exact if (orderedDigraphToDigraph G).Adj v w then -1 else 0 := by
  classical
  rw [intNetFlow_starOutFlow_ne G hwv]; split_ifs with hadj
  · rcases (orderedDigraphToDigraph_adj G v w).mp hadj with ⟨e, hs, hd⟩
    have hcard : (Finset.univ.filter fun e' : E ↦ G.src e' = v ∧ G.dst e' = w).card = 1 :=
      Finset.card_eq_one.mpr ⟨e, Finset.ext fun e' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hs', hd'⟩ ↦ hG e' e (hs'.trans hs.symm) (hd'.trans hd.symm),
          fun h ↦ h ▸ ⟨hs, hd⟩⟩⟩
    simp [hcard]
  · simp [Finset.filter_eq_empty_iff.mpr fun e' _ hp ↦
      hadj ((orderedDigraphToDigraph_adj G v w).mpr ⟨e', hp⟩)]

/-- Single legal chip-firing step on a simple ordered digraph equals subtracting the net flow of
`starOutFlow G v`. -/
theorem unlabeledFire_eq_intNetFlow_delta [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (v w : Fin m)
    (hfire : (orderedDigraphToDigraph G).CanUnlabeledFire (fun _ ↦ Set.toFinite _) c v) :
    ((orderedDigraphToDigraph G).unlabeledFire (fun _ ↦ Set.toFinite _) c v w : ℤ) =
      (c w : ℤ) - G.intNetFlow (starOutFlow G v) w := by
  classical
  by_cases hwv : w = v
  · subst hwv; rw [Digraph.unlabeledFire_apply_self, intNetFlow_starOutFlow_self]
    have hno := (orderedDigraphToDigraph_isLoopless G).not_adj_self w
    have hnc : ((orderedDigraphToDigraph G).outNeighborSet w).ncard = G.outdeg w := by
      rw [← Digraph.outDegree_eq_ncard, hG.outDegree_eq_outdeg]
    have hle := ((hG.canUnlabeledFire_iff c w).mp hfire).2
    simp only [hno, ↓reduceIte, add_zero, hnc]; omega
  · rw [(orderedDigraphToDigraph G).unlabeledFire_apply_ne (fun _ ↦ Set.toFinite _) c hwv,
      intNetFlow_starOutFlow_ne_of_isSimple hG hwv]
    split_ifs <;> omega

/-- Edge-multiplicity flow induced by `L : List (Fin m)`, counting `L.count (G.src e)`. -/
def firingEdgeFlow (G : FlowPolytope.OrderedDigraph m E) (L : List (Fin m)) (e : E) : ℤ :=
  (L.count (G.src e) : ℤ)

/-- Definitional unfolding of `firingEdgeFlow`. -/
theorem firingEdgeFlow_def (G : FlowPolytope.OrderedDigraph m E) (L : List (Fin m)) :
    firingEdgeFlow G L = fun e ↦ (L.count (G.src e) : ℤ) := by unfold firingEdgeFlow; rfl

/-- Pointwise evaluation of `firingEdgeFlow`. -/
@[simp, grind =]
theorem firingEdgeFlow_apply (G : FlowPolytope.OrderedDigraph m E) (L : List (Fin m)) (e : E) :
    firingEdgeFlow G L e = (L.count (G.src e) : ℤ) := by rfl

/-- The empty firing sequence induces zero edge flow. -/
@[simp]
theorem firingEdgeFlow_nil (G : FlowPolytope.OrderedDigraph m E) :
    firingEdgeFlow G [] = 0 := by ext e; simp

/-- Prepending vertex `v` to a firing sequence adds `starOutFlow G v` to `firingEdgeFlow`. -/
@[simp]
theorem firingEdgeFlow_cons (G : FlowPolytope.OrderedDigraph m E) (v : Fin m) (L : List (Fin m)) :
    firingEdgeFlow G (v :: L) = starOutFlow G v + firingEdgeFlow G L := by
  ext e; simp only [firingEdgeFlow_apply, Pi.add_apply, starOutFlow_apply, List.count_cons]
  by_cases h : G.src e = v <;> simp [h, Ne.symm, add_comm]

/-- Edge flows add under concatenation of firing sequences. -/
@[simp]
theorem firingEdgeFlow_append (G : FlowPolytope.OrderedDigraph m E) (A B : List (Fin m)) :
    firingEdgeFlow G (A ++ B) = firingEdgeFlow G A + firingEdgeFlow G B := by
  ext e; simp only [firingEdgeFlow_apply, Pi.add_apply, List.count_append, Nat.cast_add]

/-- Any legal firing sequence on a simple ordered digraph shifts the chip vector by minus the net
flow of `firingEdgeFlow G L`. -/
theorem unlabeledFireSeq_eq_sub_intNetFlow [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (L : List (Fin m))
    (hL : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L)
    (w : Fin m) :
    ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L w : ℤ) =
      (c w : ℤ) - G.intNetFlow (firingEdgeFlow G L) w := by
  induction L generalizing c with
  | nil => simp [FlowPolytope.OrderedDigraph.intNetFlow_zero]
  | cons v L ih =>
    rcases ((orderedDigraphToDigraph G).isLegalUnlabeledFiringSeq_cons _ c v L).mp hL with ⟨hv, hL'⟩
    rw [Digraph.unlabeledFireSeq_cons, ih _ hL', unlabeledFire_eq_intNetFlow_delta hG c v w hv,
      firingEdgeFlow_cons, FlowPolytope.OrderedDigraph.intNetFlow_add]; ring

/-- Subtracting any integer net flow preserves the total chip sum across all vertices. -/
theorem intNetFlow_totalChipConservation [Fintype E]
    (G : FlowPolytope.OrderedDigraph m E) (c : Fin m → ℕ) (f : E → ℤ) :
    ∑ i : Fin m, ((c i : ℤ) - G.intNetFlow f i) = ∑ i : Fin m, (c i : ℤ) := by
  rw [Finset.sum_sub_distrib, FlowPolytope.OrderedDigraph.sum_intNetFlow_eq_zero, sub_zero]

private lemma finite_of_isSimple {G : FlowPolytope.OrderedDigraph m E}
    (hG : IsSimpleOrderedDigraph G) : Finite E :=
  Finite.of_injective (fun e ↦ (G.src e, G.dst e)) fun _ _ h ↦
    hG _ _ (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- A single legal firing step on a simple ordered digraph conserves the total chip count. -/
theorem unlabeledFire_sum_eq {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (v : Fin m)
    (hfire : (orderedDigraphToDigraph G).CanUnlabeledFire (fun _ ↦ Set.toFinite _) c v) :
    ∑ w : Fin m, (orderedDigraphToDigraph G).unlabeledFire (fun _ ↦ Set.toFinite _) c v w =
      ∑ w : Fin m, c w := by
  let _ : Finite E := finite_of_isSimple hG; let _ : Fintype E := Fintype.ofFinite E
  exact Int.ofNat.inj <| by
    simpa using (Finset.sum_congr rfl fun w _ ↦
      unlabeledFire_eq_intNetFlow_delta hG c v w hfire).trans
        (intNetFlow_totalChipConservation G c (starOutFlow G v))

/-- Every legal firing sequence on a simple ordered digraph conserves the total chip count. -/
theorem unlabeledFireSeq_sum_eq {G : FlowPolytope.OrderedDigraph m E}
    (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (L : List (Fin m))
    (hL : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L) :
    ∑ w : Fin m, (orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L w =
      ∑ w : Fin m, c w := by
  let _ : Finite E := finite_of_isSimple hG; let _ : Fintype E := Fintype.ofFinite E
  exact Int.ofNat.inj <| by
    simpa using (Finset.sum_congr rfl fun w _ ↦
      unlabeledFireSeq_eq_sub_intNetFlow hG c L hL w).trans
        (intNetFlow_totalChipConservation G c (firingEdgeFlow G L))

end StarOutFlowAndConservation

/-! ### 3. Flow Equivalence, Forest Uniqueness, Confluence, and Exit Flows -/

section FlowEquivAndConfluence

variable {m : ℕ} {E : Type*}

/-- Two chip configurations `c₁, c₂ : Fin m → ℕ` are flow-equivalent on `G` if `c₂ = c₁ - ∂f`
for some integer edge flow `f : E → ℤ`. -/
def FlowEquivConfig [Fintype E] (G : FlowPolytope.OrderedDigraph m E)
    (c₁ c₂ : Fin m → ℕ) : Prop :=
  ∃ f : E → ℤ, ∀ i : Fin m, (c₂ i : ℤ) = (c₁ i : ℤ) - G.intNetFlow f i

/-- Definitional unfolding of `FlowEquivConfig`. -/
theorem flowEquivConfig_def [Fintype E] (G : FlowPolytope.OrderedDigraph m E)
    (c₁ c₂ : Fin m → ℕ) : FlowEquivConfig G c₁ c₂ =
      (∃ f : E → ℤ, ∀ i : Fin m, (c₂ i : ℤ) = (c₁ i : ℤ) - G.intNetFlow f i) := by
  unfold FlowEquivConfig; rfl

/-- Characterization of `FlowEquivConfig`. -/
@[grind =]
theorem flowEquivConfig_iff [Fintype E] (G : FlowPolytope.OrderedDigraph m E)
    (c₁ c₂ : Fin m → ℕ) : FlowEquivConfig G c₁ c₂ ↔
      ∃ f : E → ℤ, ∀ i : Fin m, (c₂ i : ℤ) = (c₁ i : ℤ) - G.intNetFlow f i := by rfl

/-- Reflexivity of `FlowEquivConfig`. -/
theorem FlowEquivConfig.refl [Fintype E] (G : FlowPolytope.OrderedDigraph m E)
    (c : Fin m → ℕ) : FlowEquivConfig G c c :=
  ⟨0, fun i ↦ by simp [FlowPolytope.OrderedDigraph.intNetFlow_zero]⟩

/-- Symmetry of `FlowEquivConfig`. -/
theorem FlowEquivConfig.symm [Fintype E] {G : FlowPolytope.OrderedDigraph m E}
    {c₁ c₂ : Fin m → ℕ} (h : FlowEquivConfig G c₁ c₂) : FlowEquivConfig G c₂ c₁ :=
  let ⟨f, hf⟩ := h; ⟨-f, fun i ↦ by rw [FlowPolytope.OrderedDigraph.intNetFlow_neg, hf i]; ring⟩

/-- Transitivity of `FlowEquivConfig`. -/
theorem FlowEquivConfig.trans [Fintype E] {G : FlowPolytope.OrderedDigraph m E}
    {c₁ c₂ c₃ : Fin m → ℕ} (h₁₂ : FlowEquivConfig G c₁ c₂) (h₂₃ : FlowEquivConfig G c₂ c₃) :
    FlowEquivConfig G c₁ c₃ :=
  let ⟨f₁, hf₁⟩ := h₁₂; let ⟨f₂, hf₂⟩ := h₂₃
  ⟨f₁ + f₂, fun i ↦ by rw [FlowPolytope.OrderedDigraph.intNetFlow_add, hf₂ i, hf₁ i]; ring⟩

/-- Flow-equivalent configurations have the same total chip count. -/
theorem FlowEquivConfig.sum_eq [Fintype E] {G : FlowPolytope.OrderedDigraph m E}
    {c₁ c₂ : Fin m → ℕ} (h : FlowEquivConfig G c₁ c₂) : ∑ i : Fin m, c₂ i = ∑ i : Fin m, c₁ i := by
  rcases h with ⟨f, hf⟩; exact Int.ofNat.inj <| by
    simpa using (Finset.sum_congr rfl fun i _ ↦ hf i).trans
      (intNetFlow_totalChipConservation G c₁ f)

/-- A nonnegative flow witnessing `c₁ - c₂` gives `FlowEquivConfig G c₁ c₂`. -/
theorem FlowEquivConfig.of_nonnegFlow [Fintype E] {G : FlowPolytope.OrderedDigraph m E}
    {c₁ c₂ : Fin m → ℕ} (F : FlowPolytope.NonnegFlow G (fun i ↦ (c₁ i : ℤ) - (c₂ i : ℤ))) :
    FlowEquivConfig G c₁ c₂ := ⟨fun e ↦ (F.edge e : ℤ), fun i ↦ by rw [F.balance i]; ring⟩

/-- Any legal firing sequence on a simple ordered digraph produces a flow-equivalent
configuration. -/
theorem FlowEquivConfig.of_isLegalUnlabeledFiringSeq [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    {c : Fin m → ℕ} {L : List (Fin m)}
    (hL : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L) :
    FlowEquivConfig G c
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L) :=
  ⟨firingEdgeFlow G L, unlabeledFireSeq_eq_sub_intNetFlow hG c L hL⟩

/-- On an ordered forest (`G.cycleRank = 0`), an integer flow connecting `c₁` and `c₂` is
uniquely determined. -/
theorem unique_flow_of_cycleRank_eq_zero [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hcyc : G.cycleRank = 0)
    {c₁ c₂ : Fin m → ℕ} {f₁ f₂ : E → ℤ}
    (hf₁ : ∀ i : Fin m, (c₂ i : ℤ) = (c₁ i : ℤ) - G.intNetFlow f₁ i)
    (hf₂ : ∀ i : Fin m, (c₂ i : ℤ) = (c₁ i : ℤ) - G.intNetFlow f₂ i) : f₁ = f₂ := by
  have hker : LinearMap.ker G.incidenceMap = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [← FlowPolytope.OrderedDigraph.cycleRank_def, hcyc])
  have hd_mem : (fun e ↦ ((f₁ e - f₂ e : ℤ) : ℚ)) ∈ LinearMap.ker G.incidenceMap := by
    rw [LinearMap.mem_ker]; ext i
    change G.incidenceMap (fun e ↦ (((f₁ - f₂) e : ℤ) : ℚ)) i = 0
    rw [G.incidenceMap_intCast, FlowPolytope.OrderedDigraph.intNetFlow_sub]
    have h1 := hf₁ i; have h2 := hf₂ i
    simp [show G.intNetFlow f₁ i - G.intNetFlow f₂ i = 0 by omega]
  rw [hker, Submodule.mem_bot] at hd_mem
  ext e; have hez : f₁ e - f₂ e = 0 := Int.cast_eq_zero.mp (congrFun hd_mem e); omega

/-- By Björner–Lovász confluence, stabilizing legal firing sequences induce equal
`firingEdgeFlow`. -/
theorem firingEdgeFlow_eq_of_isStable
    (G : FlowPolytope.OrderedDigraph m E) {c : Fin m → ℕ} {L₁ L₂ : List (Fin m)}
    (hL₁ : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L₁)
    (hstab₁ : (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L₁))
    (hL₂ : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L₂)
    (hstab₂ : (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L₂)) :
    firingEdgeFlow G L₁ = firingEdgeFlow G L₂ :=
  funext fun e ↦ congrArg Nat.cast (hL₁.count_eq_of_isStable hstab₁ hL₂ hstab₂ (G.src e))

/-- By Björner–Lovász confluence, stabilizing legal firing sequences induce equal
`intNetFlow`. -/
theorem intNetFlow_firingEdgeFlow_eq_of_isStable [Fintype E]
    (G : FlowPolytope.OrderedDigraph m E) {c : Fin m → ℕ} {L₁ L₂ : List (Fin m)}
    (hL₁ : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L₁)
    (hstab₁ : (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L₁))
    (hL₂ : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L₂)
    (hstab₂ : (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L₂)) :
    G.intNetFlow (firingEdgeFlow G L₁) = G.intNetFlow (firingEdgeFlow G L₂) := by
  rw [firingEdgeFlow_eq_of_isStable G hL₁ hstab₁ hL₂ hstab₂]

/-- Canonical `FlowPolytope.ExitFlow G c` associated to a legal firing sequence `L` from `c`. -/
noncomputable def exitFlowOfLegalFiringSeq [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (L : List (Fin m))
    (hL : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L) :
    FlowPolytope.ExitFlow G c where
  edge e := L.count (G.src e)
  exit i := (orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L i
  balance i := Int.natCast_inj.mp <| by
    have hbal := unlabeledFireSeq_eq_sub_intNetFlow hG c L hL i
    rw [FlowPolytope.OrderedDigraph.intNetFlow_def] at hbal
    simp only [firingEdgeFlow_apply] at hbal; push_cast; omega

/-- Edge flow evaluation of `exitFlowOfLegalFiringSeq`. -/
@[simp, grind =]
theorem exitFlowOfLegalFiringSeq_edge [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (L : List (Fin m))
    (hL : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L)
    (e : E) : (exitFlowOfLegalFiringSeq hG c L hL).edge e = L.count (G.src e) := by rfl

/-- Exit value evaluation of `exitFlowOfLegalFiringSeq`. -/
@[simp, grind =]
theorem exitFlowOfLegalFiringSeq_exit [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    (c : Fin m → ℕ) (L : List (Fin m))
    (hL : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L)
    (i : Fin m) : (exitFlowOfLegalFiringSeq hG c L hL).exit i =
      (orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L i := by rfl

/-- Any two stabilizing legal firing sequences induce the same `FlowPolytope.ExitFlow G c`. -/
theorem exitFlowOfLegalFiringSeq_eq_of_isStable [Fintype E]
    {G : FlowPolytope.OrderedDigraph m E} (hG : IsSimpleOrderedDigraph G)
    {c : Fin m → ℕ} {L₁ L₂ : List (Fin m)}
    (hL₁ : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L₁)
    (hstab₁ : (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L₁))
    (hL₂ : (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c L₂)
    (hstab₂ : (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _)
      ((orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c L₂)) :
    exitFlowOfLegalFiringSeq hG c L₁ hL₁ = exitFlowOfLegalFiringSeq hG c L₂ hL₂ :=
  FlowPolytope.ExitFlow.ext
    (funext fun x ↦ hL₁.count_eq_of_isStable hstab₁ hL₂ hstab₂ (G.src x))
    (hL₁.unlabeledFireSeq_eq_of_isStable hstab₁ hL₂ hstab₂)

end FlowEquivAndConfluence

/-! ### 4. Transitive Ordered Digraphs and Concrete Examples -/

section TransitivityAndExamples

/-- An ordered directed multigraph `G` is transitive if every two-step path `e₁ : u → v`,
`e₂ : v → w` admits a direct edge `e₃ : u → w`. -/
def IsTransitiveOrderedDigraph {m : ℕ} {E : Type*} (G : FlowPolytope.OrderedDigraph m E) : Prop :=
  ∀ e₁ e₂ : E, G.dst e₁ = G.src e₂ → ∃ e₃ : E, G.src e₃ = G.src e₁ ∧ G.dst e₃ = G.dst e₂

/-- Definitional unfolding of `IsTransitiveOrderedDigraph`. -/
theorem isTransitiveOrderedDigraph_def {m : ℕ} {E : Type*}
    (G : FlowPolytope.OrderedDigraph m E) : IsTransitiveOrderedDigraph G =
      (∀ e₁ e₂ : E, G.dst e₁ = G.src e₂ → ∃ e₃ : E, G.src e₃ = G.src e₁ ∧ G.dst e₃ = G.dst e₂) := by
  unfold IsTransitiveOrderedDigraph; rfl

/-- Characterization of `IsTransitiveOrderedDigraph`. -/
@[grind =]
theorem isTransitiveOrderedDigraph_iff {m : ℕ} {E : Type*}
    (G : FlowPolytope.OrderedDigraph m E) : IsTransitiveOrderedDigraph G ↔
      ∀ e₁ e₂ : E, G.dst e₁ = G.src e₂ → ∃ e₃ : E, G.src e₃ = G.src e₁ ∧ G.dst e₃ = G.dst e₂ := by
  rfl

/-- Every complete ordered graph `completeOrderedDigraph m` is transitive. -/
theorem isTransitiveOrderedDigraph_completeOrderedDigraph (m : ℕ) :
    IsTransitiveOrderedDigraph (FlowPolytope.completeOrderedDigraph m) := fun e₁ e₂ h ↦
  ⟨⟨(e₁.1.1, e₂.1.2), lt_trans e₁.2 ((by simpa using h : e₁.1.2 = e₂.1.1) ▸ e₂.2)⟩, rfl, rfl⟩

/-- `IsTransitiveOrderedDigraph G` holds iff the adjacency relation of `orderedDigraphToDigraph G`
is transitive. -/
theorem isTransitiveOrderedDigraph_iff_isTrans {m : ℕ} {E : Type*}
    (G : FlowPolytope.OrderedDigraph m E) :
    IsTransitiveOrderedDigraph G ↔ IsTrans (Fin m) (orderedDigraphToDigraph G).Adj := by
  refine ⟨fun h ↦ ⟨fun u v w ⟨e₁, hs₁, hd₁⟩ ⟨e₂, hs₂, hd₂⟩ ↦ ?_⟩, fun h e₁ e₂ hdv ↦ ?_⟩
  · obtain ⟨e₃, hs₃, hd₃⟩ := h e₁ e₂ (hd₁.trans hs₂.symm)
    exact ⟨e₃, hs₃.trans hs₁, hd₃.trans hd₂⟩
  · exact h.trans _ _ _ ⟨e₁, rfl, rfl⟩ ⟨e₂, hdv.symm, rfl⟩

/-- Confluent chip-firing example on `completeOrderedDigraph 4`: `[0, 1, 2, 2]` and `[0, 2, 1, 2]`
both stabilize `![3, 1, 0, 0]` to `![0, 0, 0, 4]` with equal net flows and total chip sum `4`. -/
theorem completeOrderedDigraphFour_confluentFiring :
    let G := FlowPolytope.completeOrderedDigraph 4
    let c₀ : Fin 4 → ℕ := ![3, 1, 0, 0]
    let c₁ : Fin 4 → ℕ := ![0, 0, 0, 4]
    let L₁ : List (Fin 4) := [0, 1, 2, 2]
    let L₂ : List (Fin 4) := [0, 2, 1, 2]
    IsSimpleOrderedDigraph G ∧ IsTransitiveOrderedDigraph G ∧
      (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c₀ L₁ ∧
      (orderedDigraphToDigraph G).IsLegalUnlabeledFiringSeq (fun _ ↦ Set.toFinite _) c₀ L₂ ∧
      (orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c₀ L₁ = c₁ ∧
      (orderedDigraphToDigraph G).unlabeledFireSeq (fun _ ↦ Set.toFinite _) c₀ L₂ = c₁ ∧
      (orderedDigraphToDigraph G).IsStableUnlabeledConfig (fun _ ↦ Set.toFinite _) c₁ ∧
      (∀ w : Fin 4, (c₁ w : ℤ) = (c₀ w : ℤ) - G.intNetFlow (firingEdgeFlow G L₁) w) ∧
      G.intNetFlow (firingEdgeFlow G L₁) = G.intNetFlow (firingEdgeFlow G L₂) ∧
      (∑ w : Fin 4, c₁ w = 4 ∧ ∑ w : Fin 4, c₀ w = 4) := by
  classical
  let G := FlowPolytope.completeOrderedDigraph 4; let D := orderedDigraphToDigraph G
  let hfin : ∀ v : Fin 4, (D.outNeighborSet v).Finite := fun _ ↦ Set.toFinite _
  let c₀ : Fin 4 → ℕ := ![3, 1, 0, 0]; let c₁ : Fin 4 → ℕ := ![0, 0, 0, 4]
  let L₁ : List (Fin 4) := [0, 1, 2, 2]; let L₂ : List (Fin 4) := [0, 2, 1, 2]
  have hSimp := isSimpleOrderedDigraph_completeOrderedDigraph 4
  have hTrans := isTransitiveOrderedDigraph_completeOrderedDigraph 4
  have hnc : ∀ v : Fin 4, (D.outNeighborSet v).ncard = 3 - v.val := fun v ↦ by
    rw [← Digraph.outDegree_eq_ncard, hSimp.outDegree_eq_outdeg,
      FlowPolytope.outdeg_completeOrderedDigraph]
  have hfire (c : Fin 4 → ℕ) (v : Fin 4) :
      D.CanUnlabeledFire hfin c v ↔ 0 < 3 - v.val ∧ 3 - v.val ≤ c v :=
    (D.canUnlabeledFire_iff hfin c v).trans (by rw [hnc v])
  have hstep (c : Fin 4 → ℕ) (v w : Fin 4) : D.unlabeledFire hfin c v w =
      (c w - if w = v then 3 - v.val else 0) + if v < w then 1 else 0 := by
    by_cases hwv : w = v
    · subst hwv; rw [Digraph.unlabeledFire_apply_self, hnc]
      have hno : ¬ D.Adj w w := (orderedDigraphToDigraph_isLoopless G).not_adj_self w
      simp [hno]
    · rw [D.unlabeledFire_apply_ne hfin c hwv]; simp [hwv, D, G]
  have huf (c c' : Fin 4 → ℕ) (v : Fin 4)
      (h : ∀ w, (c w - if w = v then 3 - v.val else 0) + (if v < w then 1 else 0) = c' w) :
      D.unlabeledFire hfin c v = c' := funext fun w ↦ (hstep c v w).trans (h w)
  have hf0 := huf c₀ ![0, 2, 1, 1] 0 (by decide)
  have hf01 := huf ![0, 2, 1, 1] ![0, 0, 2, 2] 1 (by decide)
  have hf02 := huf ![0, 2, 1, 1] ![0, 2, 0, 2] 2 (by decide)
  have hf012 := huf ![0, 0, 2, 2] ![0, 0, 1, 3] 2 (by decide)
  have hf021 := huf ![0, 2, 0, 2] ![0, 0, 1, 3] 1 (by decide)
  have hf0122 := huf ![0, 0, 1, 3] c₁ 2 (by decide)
  have hL₁ : D.IsLegalUnlabeledFiringSeq hfin c₀ L₁ := by
    simp only [L₁, Digraph.isLegalUnlabeledFiringSeq_cons, Digraph.isLegalUnlabeledFiringSeq_nil,
      hf0, hf01, hf012, hfire]; decide
  have hL₂ : D.IsLegalUnlabeledFiringSeq hfin c₀ L₂ := by
    simp only [L₂, Digraph.isLegalUnlabeledFiringSeq_cons, Digraph.isLegalUnlabeledFiringSeq_nil,
      hf0, hf02, hf021, hfire]; decide
  have hseq₁ : D.unlabeledFireSeq hfin c₀ L₁ = c₁ := by
    simp only [L₁, Digraph.unlabeledFireSeq_cons, Digraph.unlabeledFireSeq_nil,
      hf0, hf01, hf012, hf0122]
  have hseq₂ : D.unlabeledFireSeq hfin c₀ L₂ = c₁ := by
    simp only [L₂, Digraph.unlabeledFireSeq_cons, Digraph.unlabeledFireSeq_nil,
      hf0, hf02, hf021, hf0122]
  have hstab : D.IsStableUnlabeledConfig hfin c₁ := by
    rw [Digraph.isStableUnlabeledConfig_iff]; intro v hv; rw [hfire] at hv
    fin_cases v <;> simp [c₁] at hv
  exact ⟨hSimp, hTrans, hL₁, hL₂, hseq₁, hseq₂, hstab,
    fun w ↦ by have h := unlabeledFireSeq_eq_sub_intNetFlow hSimp c₀ L₁ hL₁ w; rwa [hseq₁] at h,
    intNetFlow_firingEdgeFlow_eq_of_isStable G hL₁ (hseq₁ ▸ hstab) hL₂ (hseq₂ ▸ hstab),
    ⟨by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four]⟩⟩

private def doubleEdgeTwo : FlowPolytope.OrderedDigraph 2 (Fin 2) :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by decide⟩

/-- Non-simple multigraph sharpness: on the two-vertex parallel-edge multigraph `doubleEdgeTwo`,
simplicity fails, `outdeg 0 = 2 ≠ 1 = (orderedDigraphToDigraph doubleEdgeTwo).outDegree 0`, and
`CanUnlabeledFire` holds at `![1, 0]` even though `outdeg 0 > 1`. -/
theorem exists_nonSimpleOrderedDigraph_outdeg_ne_outDegree :
    ∃ G : FlowPolytope.OrderedDigraph 2 (Fin 2),
      ¬ IsSimpleOrderedDigraph G ∧ G.outdeg 0 = 2 ∧
      (orderedDigraphToDigraph G).outDegree 0 = 1 ∧
      G.outdeg 0 ≠ (orderedDigraphToDigraph G).outDegree 0 ∧
      ∃ c : Fin 2 → ℕ, (orderedDigraphToDigraph G).CanUnlabeledFire (fun _ ↦ Set.toFinite _) c 0 ∧
        ¬ (0 < G.outdeg 0 ∧ G.outdeg 0 ≤ c 0) := by
  classical
  have hnot : ¬ IsSimpleOrderedDigraph doubleEdgeTwo := fun h ↦ absurd (h 0 1 rfl rfl) (by decide)
  have hout : doubleEdgeTwo.outdeg 0 = 2 := by rw [FlowPolytope.OrderedDigraph.outdeg_def]; decide
  have hdeg : (orderedDigraphToDigraph doubleEdgeTwo).outDegree 0 = 1 := by
    rw [Digraph.outDegree_eq_card_filter, show (Finset.univ.filter fun w : Fin 2 ↦
      (orderedDigraphToDigraph doubleEdgeTwo).Adj 0 w) = {1} from by
        ext w; fin_cases w <;> simp [orderedDigraphToDigraph_adj, doubleEdgeTwo],
      Finset.card_singleton]
  have hfire : (orderedDigraphToDigraph doubleEdgeTwo).CanUnlabeledFire
      (fun _ ↦ Set.toFinite _) ![1, 0] 0 := by
    rw [Digraph.canUnlabeledFire_iff_outDegree, hdeg]; simp
  exact ⟨doubleEdgeTwo, hnot, hout, hdeg, by omega, ![1, 0], hfire, fun ⟨_, hle⟩ ↦ by
    simp [hout] at hle⟩

end TransitivityAndExamples

end PaperLib.Combinatorics.ChipFiring

end
