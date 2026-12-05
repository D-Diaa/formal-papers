/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Graph.DirectedCycle
public import CslibFrontier.Computability.Complexity.Problems.StronglyConnected
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.DirectedClique
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Polynomial-Time Topological Ordering of Finite Directed Acyclic Graphs

This module formalizes Kahn's source-peeling topological-sorting algorithm for finite directed
graphs on arbitrary duplicate-free vertex lists, proves its exact correctness and acyclicity
characterization, and establishes deterministic polynomial-time computability of topological vertex
orderings, bijective position maps, and directed acyclicity recognition across canonical
adjacency-matrix (`Cslib.Complexity.encDigraph`, `PaperLib.Computability.encFinDigraph`) and
vertex-edge-list (`Cslib.Complexity.encGraph`) encodings on deterministic multi-tape Turing
machines (and, via `PaperLib.Computability.computableInPolyTime_of_multiTape`, on multi-stack
Turing machines). All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.inducedDigraph`: finite induced digraph on `{v : α // v ∈ V}` from a
  decidable adjacency predicate `adj : α → α → Bool`.
- `PaperLib.Computability.kahnIsSource`, `PaperLib.Computability.kahnStep`,
  `PaperLib.Computability.kahnOrder`, `PaperLib.Computability.kahnPosList`,
  `PaperLib.Computability.KahnInv`: Kahn's source-peeling operator, ordering, position list, and
  four-part prefix invariant.
- `PaperLib.Computability.digraphAdjNat`, `PaperLib.Computability.digraphInstanceToDigraph`,
  `PaperLib.Computability.topOrderDigraph`, `PaperLib.Computability.topPosDigraph`,
  `PaperLib.Computability.decIsAcyclicDigraph`: matrix-encoded digraph topological ordering and
  acyclicity decider over `Cslib.Complexity.DigraphInstance` (`Cslib.Complexity.encDigraph`).
- `PaperLib.Computability.encFinDigraph`, `PaperLib.Computability.finDigraphAdjNat`,
  `PaperLib.Computability.topOrderFinDigraph`, `PaperLib.Computability.topPosFinDigraph`,
  `PaperLib.Computability.decIsAcyclicFinDigraph`: plain matrix-encoded digraph topological ordering
  and acyclicity decider over `Digraph.FinDigraph`.
- `PaperLib.Computability.dirAdjBool`, `PaperLib.Computability.topOrderGraph`,
  `PaperLib.Computability.topPosGraph`, `PaperLib.Computability.decIsDirAcyclic`: listed-digraph
  topological ordering and acyclicity decider over `Cslib.Complexity.Graph`
  (`Cslib.Complexity.encGraph`).

## Main results

- `PaperLib.Computability.kahnInv_nil`, `PaperLib.Computability.KahnInv.kahnStep`,
  `PaperLib.Computability.kahnInv_iterate_kahnStep`,
  `PaperLib.Computability.exists_kahnIsSource_of_length_lt`: prefix invariant preservation and
  source-existence progress under directed acyclicity.
- `PaperLib.Computability.kahnOrder_kahnInv`,
  `PaperLib.Computability.isAcyclic_inducedDigraph_iff_length_kahnOrder`,
  `PaperLib.Computability.kahnOrder_perm_of_isAcyclic`, `PaperLib.Computability.kahnPosEquiv`,
  `PaperLib.Computability.kahnPosList_perm_range`,
  `PaperLib.Computability.kahnPosList_lt_of_adj`: exact correctness and acyclicity criterion for
  Kahn's algorithm on duplicate-free finite vertex lists.
- `PaperLib.Computability.computableInPolyTime_topOrderDigraph`,
  `PaperLib.Computability.computableInPolyTime_topPosDigraph`,
  `PaperLib.Computability.decIsAcyclicDigraph_eq_true_iff`,
  `PaperLib.Computability.isAcyclicDigraph_mem_P`: polynomial-time topological ordering and
  acyclicity decision for `Cslib.Complexity.encDigraph`.
- `PaperLib.Computability.computableInPolyTime_topOrderFinDigraph`,
  `PaperLib.Computability.computableInPolyTime_topPosFinDigraph`,
  `PaperLib.Computability.decIsAcyclicFinDigraph_eq_true_iff`,
  `PaperLib.Computability.isAcyclicFinDigraph_mem_P`: polynomial-time topological ordering and
  acyclicity decision for `PaperLib.Computability.encFinDigraph`.
- `PaperLib.Computability.computableInPolyTime_topOrderGraph`,
  `PaperLib.Computability.computableInPolyTime_topPosGraph`,
  `PaperLib.Computability.decIsDirAcyclic_eq_true_iff`,
  `PaperLib.Computability.dirAcyclic_mem_P`: polynomial-time topological ordering and acyclicity
  decision for `Cslib.Complexity.encGraph`.

## References

- T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  MIT Press, 2009, ISBN `978-0-262-03384-8`, Section 22.4.
- A. B. Kahn, "Topological sorting of large networks", *Communications of the ACM* **5** (1962),
  no. 11, 558–562.

## Tags

topological ordering, Kahn algorithm, directed acyclic graph, polynomial time, Turing machine
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Kahn's Source-Peeling Algorithm and Exact Acyclicity Characterization -/

section KahnAlgorithm

variable {α : Type*}

/-- The finite induced digraph `D(V, adj)` on the declared vertex subtype `{v : α // v ∈ V}`,
with directed arc `u → v` iff `adj u.val v.val = true`. -/
@[expose] def inducedDigraph (V : List α) (adj : α → α → Bool) :
    Digraph {v : α // v ∈ V} where
  Adj u v := adj u.val v.val = true

/-- Adjacency characterization in `inducedDigraph`. -/
@[simp] theorem inducedDigraph_adj (V : List α) (adj : α → α → Bool)
    (u v : {v : α // v ∈ V}) :
    (inducedDigraph V adj).Adj u v ↔ adj u.val v.val = true := Iff.rfl

variable [DecidableEq α]

/-- Available-source predicate for Kahn's algorithm: `v` has not yet been placed in `acc` and
every incoming neighbor `u ∈ V` with `adj u v = true` already belongs to `acc`. -/
@[expose] def kahnIsSource (V : List α) (adj : α → α → Bool) (acc : List α) (v : α) : Bool :=
  !(decide (v ∈ acc)) && V.all fun u ↦ !(adj u v) || decide (u ∈ acc)

/-- Boolean characterization of `kahnIsSource`. -/
theorem kahnIsSource_eq_true_iff {V : List α} {adj : α → α → Bool} {acc : List α} {v : α} :
    kahnIsSource V adj acc v = true ↔
      v ∉ acc ∧ ∀ u ∈ V, adj u v = true → u ∈ acc := by
  simp only [kahnIsSource, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hv, hall⟩ ↦ ⟨hv, fun u hu huv ↦ ?_⟩, fun ⟨hv, hall⟩ ↦ ⟨hv, fun u hu ↦ ?_⟩⟩
  · cases h : adj u v with
    | false => simp [h] at huv
    | true => simpa [h] using hall u hu
  · by_cases h : adj u v = true
    · exact Or.inr (hall u hu h)
    · simp [h]

/-- One Kahn source-peeling step: scan `V` for the first available source and append it to `acc`,
or leave `acc` unchanged when none exists. -/
@[expose] def kahnStep (V : List α) (adj : α → α → Bool) (acc : List α) : List α :=
  (V.find? (kahnIsSource V adj acc)).elim acc fun s ↦ acc ++ [s]

/-- Kahn's topological vertex ordering obtained by iterating `kahnStep` `V.length` times from `[]`.
-/
@[expose] def kahnOrder (V : List α) (adj : α → α → Bool) : List α :=
  (kahnStep V adj)^[V.length] []

/-- Position list along `V` recording `idxOf v (kahnOrder V adj)` for each `v ∈ V`. -/
@[expose] def kahnPosList (V : List α) (adj : α → α → Bool) : List ℕ :=
  V.map (kahnOrder V adj).idxOf

/-- Four-part prefix invariant tracked across iterations of `kahnStep`: `acc` is duplicate-free,
contained in `V`, downward-closed under incoming arcs in `V`, and strictly orders every arc
among its entries. -/
structure KahnInv (V : List α) (adj : α → α → Bool) (acc : List α) : Prop where
  /-- The placed prefix `acc` has no duplicate entries. -/
  nodup : acc.Nodup
  /-- Every entry of `acc` belongs to `V`. -/
  subset : ∀ x ∈ acc, x ∈ V
  /-- `acc` is downward-closed under incoming arcs from `V`. -/
  downward : ∀ u ∈ V, ∀ v ∈ V, v ∈ acc → adj u v = true → u ∈ acc
  /-- Every arc among entries of `acc` points strictly forward in `acc`. -/
  ordered : ∀ u ∈ acc, ∀ v ∈ acc, adj u v = true → acc.idxOf u < acc.idxOf v

/-- The empty prefix `[]` satisfies `KahnInv V adj []`. -/
theorem kahnInv_nil (V : List α) (adj : α → α → Bool) : KahnInv V adj [] where
  nodup := List.nodup_nil
  subset _ h := nomatch h
  downward _ _ _ _ h := nomatch h
  ordered _ h := nomatch h

private lemma idxOf_append_singleton_of_mem {l : List α} {s w : α} (hw : w ∈ l) :
    (l ++ [s]).idxOf w = l.idxOf w := by
  induction l with
  | nil => nomatch hw
  | cons a t ih =>
    simp only [List.cons_append]
    by_cases hwa : a = w
    · subst hwa
      rw [List.idxOf_cons_self, List.idxOf_cons_self]
    · have hmem : w ∈ t := (List.mem_cons.mp hw).resolve_left (Ne.symm hwa)
      rw [List.idxOf_cons_ne _ hwa, List.idxOf_cons_ne _ hwa, ih hmem]

private lemma idxOf_append_singleton_self {l : List α} {s : α} (hs : s ∉ l) :
    (l ++ [s]).idxOf s = l.length := by
  rw [List.idxOf_append_of_notMem hs, List.idxOf_cons_self, add_zero]

/-- One step of `kahnStep` preserves `KahnInv` and increases prefix length by at most `1`. -/
theorem KahnInv.kahnStep {V : List α} {adj : α → α → Bool} {acc : List α}
    (h : KahnInv V adj acc) :
    KahnInv V adj (_root_.PaperLib.Computability.kahnStep V adj acc) ∧
      (_root_.PaperLib.Computability.kahnStep V adj acc).length ≤ acc.length + 1 := by
  rcases hfind : V.find? (kahnIsSource V adj acc) with _ | s
  · simp only [_root_.PaperLib.Computability.kahnStep, hfind, Option.elim_none]
    exact ⟨h, Nat.le_succ _⟩
  · have hk : _root_.PaperLib.Computability.kahnStep V adj acc = acc ++ [s] := by
      simp only [_root_.PaperLib.Computability.kahnStep, hfind, Option.elim_some]
    rw [hk]
    have hsV : s ∈ V := List.mem_of_find?_eq_some hfind
    have hsSrc : kahnIsSource V adj acc s = true := List.find?_some hfind
    obtain ⟨hsNotMem, hsPred⟩ := kahnIsSource_eq_true_iff.mp hsSrc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp⟩
    · exact h.nodup.append (List.nodup_singleton s) (fun _ h₁ h₂ ↦ by
        simp only [List.mem_singleton] at h₂; subst h₂; exact hsNotMem h₁)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.subset x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hsV
    · intro u hu v hv hvmem huv
      rcases List.mem_append.mp hvmem with hvacc | hvs
      · exact List.mem_append_left [s] (h.downward u hu v hv hvacc huv)
      · simp only [List.mem_singleton] at hvs; subst hvs
        exact List.mem_append_left _ (hsPred u hu huv)
    · intro u hu v hv huv
      rcases List.mem_append.mp hv with hvacc | hvs
      · have huV : u ∈ V := by
          rcases List.mem_append.mp hu with huacc | hus
          · exact h.subset u huacc
          · simp only [List.mem_singleton] at hus; subst hus; exact hsV
        have huacc : u ∈ acc := h.downward u huV v (h.subset v hvacc) hvacc huv
        rw [idxOf_append_singleton_of_mem huacc, idxOf_append_singleton_of_mem hvacc]
        exact h.ordered u huacc v hvacc huv
      · simp only [List.mem_singleton] at hvs; subst hvs
        have huacc : u ∈ acc := by
          rcases List.mem_append.mp hu with huacc | hus
          · exact huacc
          · simp only [List.mem_singleton] at hus; subst hus
            exact hsPred u hsV huv
        rw [idxOf_append_singleton_of_mem huacc, idxOf_append_singleton_self hsNotMem]
        exact List.idxOf_lt_length_of_mem huacc

/-- For every `t : ℕ`, `(kahnStep V adj)^[t] []` satisfies `KahnInv` and has length at most `t`.
-/
theorem kahnInv_iterate_kahnStep (V : List α) (adj : α → α → Bool) (t : ℕ) :
    KahnInv V adj ((kahnStep V adj)^[t] []) ∧ ((kahnStep V adj)^[t] []).length ≤ t := by
  induction t with
  | zero => exact ⟨kahnInv_nil V adj, le_rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hlen⟩ := ih.1.kahnStep
    exact ⟨hinv, le_trans hlen (Nat.succ_le_succ ih.2)⟩

omit [DecidableEq α] in
private lemma exists_mem_notMem_of_length_lt {V acc : List α} (hV : V.Nodup)
    (hlt : acc.length < V.length) :
    ∃ v ∈ V, v ∉ acc := by
  classical
  by_contra hnone
  push Not at hnone
  have hle : V.length ≤ acc.length := by
    have hsubV : V ⊆ acc := fun v hv ↦ hnone v hv
    calc V.length = V.toFinset.card := (List.toFinset_card_of_nodup hV).symm
      _ ≤ acc.toFinset.card := Finset.card_le_card fun v hv ↦
          List.mem_toFinset.mpr (hsubV (List.mem_toFinset.mp hv))
      _ ≤ acc.length := List.toFinset_card_le acc
  omega

/-- When `V` is duplicate-free and `inducedDigraph V adj` is acyclic, any prefix `acc` of length
strictly less than `V.length` admits an available source in `V`, so `kahnStep` strictly increases
its length by `1`. -/
theorem exists_kahnIsSource_of_length_lt {V acc : List α} {adj : α → α → Bool}
    (hV : V.Nodup) (hacyc : (inducedDigraph V adj).IsAcyclic) (hlt : acc.length < V.length) :
    (∃ s ∈ V, kahnIsSource V adj acc s = true) ∧
      (kahnStep V adj acc).length = acc.length + 1 := by
  obtain ⟨v₀, hv₀V, hv₀Acc⟩ := exists_mem_notMem_of_length_lt hV hlt
  let S : Set {v : α // v ∈ V} := {v | v.val ∉ acc}
  let D : Digraph {v : α // v ∈ V} := inducedDigraph V adj
  have : Finite {v : α // v ∈ V} :=
    Finite.of_equiv {x : α // x ∈ V.toFinset} (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset)
  have : Nonempty S := ⟨⟨⟨v₀, hv₀V⟩, hv₀Acc⟩⟩
  have hD_ind : (D.induce S).IsAcyclic := hacyc.induce S
  obtain ⟨s, hsSrc⟩ := hD_ind.exists_isSource
  have hsMemV : s.val.val ∈ V := s.val.property
  have hsNotAcc : s.val.val ∉ acc := s.property
  have hsKahn : kahnIsSource V adj acc s.val.val = true := by
    rw [kahnIsSource_eq_true_iff]
    refine ⟨hsNotAcc, fun u huV huv ↦ ?_⟩
    by_contra huAcc
    exact hsSrc ⟨⟨u, huV⟩, huAcc⟩ (Digraph.induce_adj.mpr huv)
  refine ⟨⟨s.val.val, hsMemV, hsKahn⟩, ?_⟩
  unfold kahnStep
  have hnotNone : V.find? (kahnIsSource V adj acc) ≠ none := by
    intro hnone
    rw [List.find?_eq_none] at hnone
    exact absurd hsKahn (hnone s.val.val hsMemV)
  rcases Option.ne_none_iff_exists'.mp hnotNone with ⟨s', hs'⟩
  simp [hs']

/-- `kahnOrder V adj` always satisfies `KahnInv V adj` and has length at most `V.length`. -/
theorem kahnOrder_kahnInv (V : List α) (adj : α → α → Bool) :
    KahnInv V adj (kahnOrder V adj) ∧ (kahnOrder V adj).length ≤ V.length :=
  kahnInv_iterate_kahnStep V adj V.length

omit [DecidableEq α] in
private lemma all_mem_of_nodup_subset_length_eq {V ord : List α} (hV : V.Nodup)
    (hord : ord.Nodup) (hsub : ∀ x ∈ ord, x ∈ V) (hlen : ord.length = V.length) :
    ∀ v, v ∈ ord ↔ v ∈ V := by
  classical
  intro v
  refine ⟨fun hv ↦ hsub v hv, fun hv ↦ ?_⟩
  by_contra hvOrd
  have hssub : ord.toFinset ⊂ V.toFinset := by
    rw [Finset.ssubset_iff_of_subset (fun x hx ↦
      List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))]
    exact ⟨v, List.mem_toFinset.mpr hv, fun h ↦ hvOrd (List.mem_toFinset.mp h)⟩
  have hlt := Finset.card_lt_card hssub
  rw [List.toFinset_card_of_nodup hord, List.toFinset_card_of_nodup hV] at hlt
  omega

/-- Exact acyclicity criterion for Kahn's algorithm on a duplicate-free vertex list `V`:
`inducedDigraph V adj` is acyclic if and only if `(kahnOrder V adj).length = V.length`. -/
theorem isAcyclic_inducedDigraph_iff_length_kahnOrder {V : List α} (hV : V.Nodup)
    (adj : α → α → Bool) :
    (inducedDigraph V adj).IsAcyclic ↔ (kahnOrder V adj).length = V.length := by
  constructor
  · intro hacyc
    have hstep : ∀ t ≤ V.length, ((kahnStep V adj)^[t] []).length = t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hlt : t < V.length := Nat.lt_of_succ_le ht
        have iht := ih (Nat.le_of_lt hlt)
        have hlen_lt : ((kahnStep V adj)^[t] []).length < V.length := by
          rw [iht]; exact hlt
        rw [(exists_kahnIsSource_of_length_lt hV hacyc hlen_lt).2, iht]
    exact hstep V.length le_rfl
  · intro hlen v hvWalk
    obtain ⟨hinv, _⟩ := kahnOrder_kahnInv V adj
    have hmem : ∀ x, x ∈ kahnOrder V adj ↔ x ∈ V :=
      all_mem_of_nodup_subset_length_eq hV hinv.nodup hinv.subset hlen
    have hlt : ∀ u v : {x : α // x ∈ V},
        (inducedDigraph V adj).Adj u v →
          (kahnOrder V adj).idxOf u.val < (kahnOrder V adj).idxOf v.val := by
      intro u v huv
      exact hinv.ordered u.val ((hmem u.val).mpr u.property)
        v.val ((hmem v.val).mpr v.property) huv
    exact lt_irrefl ((kahnOrder V adj).idxOf v.val)
      (@Relation.transGen_minimal _ _
        (fun a b ↦ (kahnOrder V adj).idxOf a.val < (kahnOrder V adj).idxOf b.val)
        ⟨fun _ _ _ ↦ Nat.lt_trans⟩ hlt v v hvWalk)

/-- When `inducedDigraph V adj` is acyclic, `kahnOrder V adj` is a permutation of `V`. -/
theorem kahnOrder_perm_of_isAcyclic {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) :
    (kahnOrder V adj).Perm V := by
  obtain ⟨hinv, _⟩ := kahnOrder_kahnInv V adj
  have hlen := (isAcyclic_inducedDigraph_iff_length_kahnOrder hV adj).mp hacyc
  exact (List.perm_iff_count.mpr fun a ↦ by
    have hmem := all_mem_of_nodup_subset_length_eq hV hinv.nodup hinv.subset hlen a
    by_cases ha : a ∈ V
    · rw [List.count_eq_one_of_mem hinv.nodup (hmem.mpr ha), List.count_eq_one_of_mem hV ha]
    · rw [List.count_eq_zero_of_not_mem (fun h ↦ ha (hmem.mp h)),
        List.count_eq_zero_of_not_mem ha])

/-- When `inducedDigraph V adj` is acyclic, the position map `v ↦ idxOf v (kahnOrder V adj)`
defines a bijection `{v : α // v ∈ V} ≃ Fin V.length`. -/
@[expose] def kahnPosEquiv {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) :
    {v : α // v ∈ V} ≃ Fin V.length :=
  have hperm := kahnOrder_perm_of_isAcyclic hV hacyc
  have hlen : (kahnOrder V adj).length = V.length := hperm.length_eq
  have hnodup : (kahnOrder V adj).Nodup := (hperm.nodup_iff).mpr hV
  { toFun := fun v ↦
      ⟨(kahnOrder V adj).idxOf v.val,
        hlen ▸ List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr v.property)⟩
    invFun := fun i ↦
      ⟨(kahnOrder V adj)[i.val]'(hlen.symm ▸ i.isLt),
        hperm.mem_iff.mp (List.getElem_mem (hlen.symm ▸ i.isLt))⟩
    left_inv := fun _ ↦ Subtype.ext (List.getElem_idxOf _)
    right_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem hnodup i.val _) }

/-- Evaluation formula for `kahnPosEquiv`. -/
@[simp] theorem kahnPosEquiv_apply {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) (v : {v : α // v ∈ V}) :
    (kahnPosEquiv hV hacyc v).val = (kahnOrder V adj).idxOf v.val := rfl

/-- Evaluation formula for `(kahnPosEquiv hV hacyc).symm`. -/
@[simp] theorem kahnPosEquiv_symm_apply {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) (i : Fin V.length) :
    ((kahnPosEquiv hV hacyc).symm i).val =
      (kahnOrder V adj)[i.val]'(
        (kahnOrder_perm_of_isAcyclic hV hacyc).length_eq.symm ▸ i.isLt) := rfl

/-- Every arc in an acyclic induced digraph strictly increases `kahnPosEquiv`. -/
theorem kahnPosEquiv_lt_of_adj {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) {u v : {v : α // v ∈ V}}
    (huv : adj u.val v.val = true) :
    kahnPosEquiv hV hacyc u < kahnPosEquiv hV hacyc v := by
  have hperm := kahnOrder_perm_of_isAcyclic hV hacyc
  have hinv := (kahnOrder_kahnInv V adj).1
  exact Fin.mk_lt_mk.mpr (hinv.ordered u.val (hperm.mem_iff.mpr u.property)
    v.val (hperm.mem_iff.mpr v.property) huv)

/-- `kahnPosList V adj` always has length `V.length`. -/
@[simp] theorem length_kahnPosList (V : List α) (adj : α → α → Bool) :
    (kahnPosList V adj).length = V.length := by
  simp [kahnPosList]

/-- When `inducedDigraph V adj` is acyclic, `kahnPosList V adj` is a permutation of
`List.range V.length`. -/
theorem kahnPosList_perm_range {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) :
    (kahnPosList V adj).Perm (List.range V.length) := by
  have hperm := kahnOrder_perm_of_isAcyclic hV hacyc
  have hlen : (kahnOrder V adj).length = V.length := hperm.length_eq
  have hnodupOrd : (kahnOrder V adj).Nodup := hperm.nodup_iff.mpr hV
  have hnodupPos : (kahnPosList V adj).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy ↦ ?_) hV
    have hx' : x ∈ kahnOrder V adj := hperm.mem_iff.mpr hx
    have hy' : y ∈ kahnOrder V adj := hperm.mem_iff.mpr hy
    have hix := List.idxOf_lt_length_of_mem hx'
    have hiy := List.idxOf_lt_length_of_mem hy'
    calc x = (kahnOrder V adj)[(kahnOrder V adj).idxOf x]'hix := (List.getElem_idxOf hix).symm
      _ = (kahnOrder V adj)[(kahnOrder V adj).idxOf y]'hiy := by simp [hxy]
      _ = y := List.getElem_idxOf hiy
  refine (List.perm_iff_count.mpr fun i ↦ ?_)
  by_cases hi : i < V.length
  · have hiPos : i ∈ kahnPosList V adj := by
      refine List.mem_map.mpr ⟨(kahnOrder V adj)[i]'(hlen.symm ▸ hi), ?_, ?_⟩
      · exact hperm.mem_iff.mp (List.getElem_mem (hlen.symm ▸ hi))
      · exact List.Nodup.idxOf_getElem hnodupOrd i (hlen.symm ▸ hi)
    rw [List.count_eq_one_of_mem hnodupPos hiPos,
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hi)]
  · have hiNotPos : i ∉ kahnPosList V adj := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨v, hv, rfl⟩
      exact hi (hlen ▸ List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr hv))
    rw [List.count_eq_zero_of_not_mem hiNotPos,
      List.count_eq_zero_of_not_mem (by simpa [List.mem_range] using hi)]

/-- When `inducedDigraph V adj` is acyclic, every arc `adj u v = true` with `u, v ∈ V` satisfies
`(kahnPosList V adj)[V.idxOf u] < (kahnPosList V adj)[V.idxOf v]`. -/
theorem kahnPosList_lt_of_adj {V : List α} (hV : V.Nodup) {adj : α → α → Bool}
    (hacyc : (inducedDigraph V adj).IsAcyclic) {u v : α} (hu : u ∈ V) (hv : v ∈ V)
    (huv : adj u v = true) :
    (kahnPosList V adj)[V.idxOf u]'(by
        rw [length_kahnPosList]; exact List.idxOf_lt_length_of_mem hu) <
      (kahnPosList V adj)[V.idxOf v]'(by
        rw [length_kahnPosList]; exact List.idxOf_lt_length_of_mem hv) := by
  have hu' : V.idxOf u < V.length := List.idxOf_lt_length_of_mem hu
  have hv' : V.idxOf v < V.length := List.idxOf_lt_length_of_mem hv
  simp only [kahnPosList, List.getElem_map, List.getElem_idxOf hu', List.getElem_idxOf hv']
  exact kahnPosEquiv_lt_of_adj hV hacyc (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv

end KahnAlgorithm

/-! ### 2. Generic Polynomial-Time Kahn Solver and Matrix-Encoded Digraphs -/

section GenericPolyTimeKahn

private lemma kahnStep_poly {γ : Type} {encIn : γ ↪ List Bool} {encV : ℕ ↪ List Bool}
    {V : γ → List ℕ} {adj : γ → ℕ → ℕ → Bool}
    (hV : ComputableInPolyTime V encIn (encList encV))
    (hadj : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ adj p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encV) encV) encBool) :
    ComputableInPolyTime (fun p : γ × List ℕ ↦ kahnStep (V p.1) (adj p.1) p.2)
      (encPair encIn (encList encV)) (encList encV) := by
  have hsource : ComputableInPolyTime
      (fun p : (γ × List ℕ) × ℕ ↦ kahnIsSource (V p.1.1) (adj p.1.1) p.1.2 p.2)
      (encPair (encPair encIn (encList encV)) encV) encBool := by
    have hp1 : ComputableInPolyTime (fun p : (γ × List ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair encIn (encList encV)) encV) encIn := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : (γ × List ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair encIn (encList encV)) encV) (encList encV) := by fun_prop
    have hp3 : ComputableInPolyTime (fun p : (γ × List ℕ) × ℕ ↦ p.2)
        (encPair (encPair encIn (encList encV)) encV) encV := by fun_prop
    have hnotmem : ComputableInPolyTime (fun p : (γ × List ℕ) × ℕ ↦ !(decide (p.2 ∈ p.1.2)))
        (encPair (encPair encIn (encList encV)) encV) encBool := by fun_prop
    have hinner : ComputableInPolyTime
        (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ !(adj q.1.1.1 q.2 q.1.2) || decide (q.2 ∈ q.1.1.2))
        (encPair (encPair (encPair encIn (encList encV)) encV) encV) encBool := by
      have hqG : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) encIn := by fun_prop
      have hqAcc : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ q.1.1.2)
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) (encList encV) := by
        fun_prop
      have hqV : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) encV := by fun_prop
      have hqU : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ q.2)
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) encV := by fun_prop
      have hadj' : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ adj q.1.1.1 q.2 q.1.2)
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) encBool :=
        hadj.comp ((hqG.prod hqU).prod hqV)
      have hnotadj : ComputableInPolyTime
          (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ !(adj q.1.1.1 q.2 q.1.2))
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) encBool :=
        ComputableInPolyTime.bool_not.comp hadj'
      have hmemU : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ ↦ decide (q.2 ∈ q.1.1.2))
          (encPair (encPair (encPair encIn (encList encV)) encV) encV) encBool := by fun_prop
      exact ComputableInPolyTime.bool_or.comp (hnotadj.prod hmemU)
    have hall : ComputableInPolyTime
        (fun p : (γ × List ℕ) × ℕ ↦
          (V p.1.1).all fun u ↦ !(adj p.1.1 u p.2) || decide (u ∈ p.1.2))
        (encPair (encPair encIn (encList encV)) encV) encBool :=
      ComputableInPolyTime.allWithInput (hV.comp hp1) hinner
    exact ComputableInPolyTime.bool_and.comp (hnotmem.prod hall)
  have hfind : ComputableInPolyTime
      (fun p : γ × List ℕ ↦ (V p.1).find? (kahnIsSource (V p.1) (adj p.1) p.2))
      (encPair encIn (encList encV)) (encOption encV) :=
    ComputableInPolyTime.findWithInput (hV.comp (ComputableInPolyTime.fst encIn (encList encV)))
      hsource
  have hsnoc : ComputableInPolyTime
      (fun q : (γ × List ℕ) × ℕ ↦ q.1.2 ++ [q.2])
      (encPair (encPair encIn (encList encV)) encV) (encList encV) :=
    (ComputableInPolyTime.snoc encV).comp
      ((ComputableInPolyTime.snd encIn (encList encV)).comp
        (ComputableInPolyTime.fst (encPair encIn (encList encV)) encV) |>.prod
        (ComputableInPolyTime.snd (encPair encIn (encList encV)) encV))
  exact ComputableInPolyTime.optionElimWithInput hfind
    (ComputableInPolyTime.snd encIn (encList encV)) hsnoc

private lemma kahnOrder_and_kahnPosList_poly {γ : Type} {encIn : γ ↪ List Bool}
    {encV : ℕ ↪ List Bool} {V : γ → List ℕ} {adj : γ → ℕ → ℕ → Bool}
    (hV : ComputableInPolyTime V encIn (encList encV))
    (hadj : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ adj p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encV) encV) encBool)
    {bound : γ → ℕ} (hbound : PolyBounded (fun x ↦ (encIn x).length) bound)
    (hstates : ∀ x, ∀ i ≤ (V x).length,
      (encList encV ((kahnStep (V x) (adj x))^[i] [])).length ≤ bound x) :
    ComputableInPolyTime (fun x ↦ kahnOrder (V x) (adj x)) encIn (encList encV) ∧
      ComputableInPolyTime (fun x ↦ kahnPosList (V x) (adj x)) encIn (encList encUnary) := by
  have hcount : ComputableInPolyTime (fun x ↦ (V x).length) encIn encUnary := by fun_prop
  have hord : ComputableInPolyTime (fun x ↦ kahnOrder (V x) (adj x)) encIn (encList encV) :=
    ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount
      (ComputableInPolyTime.const []) (kahnStep_poly hV hadj) hbound hstates
  have hpos : ComputableInPolyTime (fun x ↦ kahnPosList (V x) (adj x))
      encIn (encList encUnary) :=
    ComputableInPolyTime.mapWith (ComputableInPolyTime.idxOf encV) hord hV
  exact ⟨hord, hpos⟩

end GenericPolyTimeKahn

section MatrixRepresentations

/-- Totalized natural-number adjacency test for a matrix-encoded `DigraphInstance`. -/
@[expose] def digraphAdjNat (G : DigraphInstance) (u v : ℕ) : Bool :=
  if hu : u < G.n then
    if hv : v < G.n then G.adj ⟨u, hu⟩ ⟨v, hv⟩ else false
  else false

/-- The Mathlib `Digraph (Fin G.n)` corresponding to `G : DigraphInstance`. -/
@[expose] def digraphInstanceToDigraph (G : DigraphInstance) : Digraph (Fin G.n) where
  Adj := G.Adj

/-- Kahn topological vertex ordering on `List.range G.n` for `G : DigraphInstance`. -/
@[expose] def topOrderDigraph (G : DigraphInstance) : List ℕ :=
  kahnOrder (List.range G.n) (digraphAdjNat G)

/-- Kahn topological position list on `List.range G.n` for `G : DigraphInstance`. -/
@[expose] def topPosDigraph (G : DigraphInstance) : List ℕ :=
  kahnPosList (List.range G.n) (digraphAdjNat G)

/-- Boolean acyclicity decider for `G : DigraphInstance`. -/
@[expose] def decIsAcyclicDigraph (G : DigraphInstance) : Bool :=
  (topOrderDigraph G).length == G.n

/-- Canonical injective row-major binary adjacency-matrix embedding of `Digraph.FinDigraph`. -/
@[expose] noncomputable def encFinDigraph : Digraph.FinDigraph ↪ List Bool :=
  ⟨Digraph.encodeFinDigraph, Digraph.encodeFinDigraph_injective⟩

/-- Evaluation of `encFinDigraph`. -/
@[simp] theorem encFinDigraph_apply (I : Digraph.FinDigraph) :
    encFinDigraph I = Digraph.encodeFinDigraph I := rfl

/-- Totalized natural-number adjacency test for `I : Digraph.FinDigraph`. -/
@[expose] noncomputable def finDigraphAdjNat (I : Digraph.FinDigraph) (u v : ℕ) : Bool :=
  let _ := Classical.decRel I.snd.Adj
  if hu : u < I.fst then
    if hv : v < I.fst then decide (I.snd.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false
  else false

/-- Kahn topological vertex ordering on `List.range I.fst` for `I : Digraph.FinDigraph`. -/
@[expose] noncomputable def topOrderFinDigraph (I : Digraph.FinDigraph) : List ℕ :=
  kahnOrder (List.range I.fst) (finDigraphAdjNat I)

/-- Kahn topological position list on `List.range I.fst` for `I : Digraph.FinDigraph`. -/
@[expose] noncomputable def topPosFinDigraph (I : Digraph.FinDigraph) : List ℕ :=
  kahnPosList (List.range I.fst) (finDigraphAdjNat I)

/-- Boolean acyclicity decider for `I : Digraph.FinDigraph`. -/
@[expose] noncomputable def decIsAcyclicFinDigraph (I : Digraph.FinDigraph) : Bool :=
  (topOrderFinDigraph I).length == I.fst

private lemma idxOf_false_encDigraph (G : DigraphInstance) :
    (encDigraph G).idxOf false = G.n := by
  have hnot : false ∉ List.replicate G.n true := by simp
  rw [encDigraph_apply, DigraphInstance.encode, List.idxOf_append_of_notMem hnot,
    List.length_replicate, List.idxOf_cons_self, add_zero]

private def natSqrtSearch (L : ℕ) : ℕ :=
  ((List.range (L + 1)).find? fun k ↦ k * k == L).getD 0

private lemma natSqrtSearch_sq (n : ℕ) : natSqrtSearch (n * n) = n := by
  unfold natSqrtSearch
  have hnle : n ≤ n * n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.le_mul_self n
  have hmem : n ∈ List.range (n * n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hnle)
  have hne : (List.range (n * n + 1)).find? (fun k ↦ k * k == n * n) ≠ none := by
    intro hnone
    rw [List.find?_eq_none] at hnone
    exact absurd (by simp) (hnone n hmem)
  rcases Option.ne_none_iff_exists'.mp hne with ⟨k, hk⟩
  have hsq : k * k = n * n := by simpa using List.find?_some hk
  have hkn : k = n := by nlinarith
  simp [hk, hkn]

private lemma computableInPolyTime_natSqrtSearch :
    ComputableInPolyTime natSqrtSearch encUnary encUnary := by
  unfold natSqrtSearch
  fun_prop

/-- Extracting the vertex count `G.n` from `encDigraph` into `encUnary` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_digraphInstance_n :
    ComputableInPolyTime DigraphInstance.n encDigraph encUnary := by
  have hidx : ComputableInPolyTime (fun w : List Bool ↦ w.idxOf false) encBits encUnary :=
    (ComputableInPolyTime.idxOf encBool).comp
      (((Turing.MultiTapeTM.bits_encList_polyTime encBool).1).prod
        (ComputableInPolyTime.const false))
  have hcomp : ComputableInPolyTime (fun G : DigraphInstance ↦ (encDigraph G).idxOf false)
      encDigraph encUnary :=
    hidx.comp (ComputableInPolyTime.of_eq (encOut := encBits) fun _ ↦ rfl)
  have hfun : (fun G : DigraphInstance ↦ (encDigraph G).idxOf false) = DigraphInstance.n :=
    funext idxOf_false_encDigraph
  exact hfun ▸ hcomp

/-- Totalized adjacency `digraphAdjNat` on `encDigraph` (with unary vertex indices) is
polynomial-time. -/
theorem computableInPolyTime_digraphAdjNat :
    ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ digraphAdjNat p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraph encUnary) encUnary) encBool := by
  let f : (DigraphInstance × ℕ) × ℕ → Bool := fun p ↦
    decide (p.1.2 < p.1.1.n) && decide (p.2 < p.1.1.n) &&
      (encDigraph p.1.1).getD (p.1.1.n + 1 + (p.1.2 * p.1.1.n + p.2)) false
  have hf : ComputableInPolyTime f
      (encPair (encPair encDigraph encUnary) encUnary) encBool := by
    have hpG : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair encDigraph encUnary) encUnary) encDigraph := by fun_prop
    have hpn : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.1.n)
        (encPair (encPair encDigraph encUnary) encUnary) encUnary := by fun_prop
    have hpu : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair encDigraph encUnary) encUnary) encUnary := by fun_prop
    have hpv : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ p.2)
        (encPair (encPair encDigraph encUnary) encUnary) encUnary := by fun_prop
    have hw : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ encDigraph p.1.1)
        (encPair (encPair encDigraph encUnary) encUnary) encBits :=
      ComputableInPolyTime.encoding_comp hpG
    have hbit : ComputableInPolyTime
        (fun p : (DigraphInstance × ℕ) × ℕ ↦
          (encDigraph p.1.1).getD (p.1.1.n + 1 + (p.1.2 * p.1.1.n + p.2)) false)
        (encPair (encPair encDigraph encUnary) encUnary) encBool := by fun_prop
    have hlt1 : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ decide (p.1.2 < p.1.1.n))
        (encPair (encPair encDigraph encUnary) encUnary) encBool := by fun_prop
    have hlt2 : ComputableInPolyTime (fun p : (DigraphInstance × ℕ) × ℕ ↦ decide (p.2 < p.1.1.n))
        (encPair (encPair encDigraph encUnary) encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hlt1.prod hlt2)).prod hbit)
  have heq : f = fun p : (DigraphInstance × ℕ) × ℕ ↦ digraphAdjNat p.1.1 p.1.2 p.2 := by
    funext p
    rcases p with ⟨⟨G, u⟩, v⟩
    simp only [f, digraphAdjNat]
    by_cases hu : u < G.n
    · by_cases hv : v < G.n
      · have helem := G.getElem?_encode_matrix hu hv
        simp [hu, hv, List.getD_eq_getElem?_getD, helem]
      · simp [hu, hv]
    · simp [hu]
  exact heq ▸ hf

/-- Extracting the vertex count `I.fst` from `encFinDigraph` into `encUnary` is polynomial-time.
-/
@[fun_prop]
theorem computableInPolyTime_finDigraph_fst :
    ComputableInPolyTime (fun I : Digraph.FinDigraph ↦ I.fst) encFinDigraph encUnary := by
  have hcomp : ComputableInPolyTime
      (fun I : Digraph.FinDigraph ↦ natSqrtSearch (encFinDigraph I).length)
      encFinDigraph encUnary :=
    computableInPolyTime_natSqrtSearch.comp (ComputableInPolyTime.encoding_length encFinDigraph)
  have heq : (fun I : Digraph.FinDigraph ↦ natSqrtSearch (encFinDigraph I).length) =
      fun I : Digraph.FinDigraph ↦ I.fst := by
    funext I
    rw [encFinDigraph_apply, Digraph.length_encodeFinDigraph, natSqrtSearch_sq]
  exact heq ▸ hcomp

/-- Totalized adjacency `finDigraphAdjNat` on `encFinDigraph` (with unary vertex indices) is
polynomial-time. -/
theorem computableInPolyTime_finDigraphAdjNat :
    ComputableInPolyTime (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ finDigraphAdjNat p.1.1 p.1.2 p.2)
      (encPair (encPair encFinDigraph encUnary) encUnary) encBool := by
  let f : (Digraph.FinDigraph × ℕ) × ℕ → Bool := fun p ↦
    decide (p.1.2 < p.1.1.fst) && decide (p.2 < p.1.1.fst) &&
      (encFinDigraph p.1.1).getD (p.1.2 * p.1.1.fst + p.2) false
  have hf : ComputableInPolyTime f
      (encPair (encPair encFinDigraph encUnary) encUnary) encBool := by
    have hpI : ComputableInPolyTime (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair encFinDigraph encUnary) encUnary) encFinDigraph := by fun_prop
    have hpn : ComputableInPolyTime (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ p.1.1.fst)
        (encPair (encPair encFinDigraph encUnary) encUnary) encUnary := by fun_prop
    have hpu : ComputableInPolyTime (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair encFinDigraph encUnary) encUnary) encUnary := by fun_prop
    have hpv : ComputableInPolyTime (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ p.2)
        (encPair (encPair encFinDigraph encUnary) encUnary) encUnary := by fun_prop
    have hw : ComputableInPolyTime (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ encFinDigraph p.1.1)
        (encPair (encPair encFinDigraph encUnary) encUnary) encBits :=
      ComputableInPolyTime.encoding_comp hpI
    have hbit : ComputableInPolyTime
        (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦
          (encFinDigraph p.1.1).getD (p.1.2 * p.1.1.fst + p.2) false)
        (encPair (encPair encFinDigraph encUnary) encUnary) encBool := by fun_prop
    have hlt1 : ComputableInPolyTime
        (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ decide (p.1.2 < p.1.1.fst))
        (encPair (encPair encFinDigraph encUnary) encUnary) encBool := by fun_prop
    have hlt2 : ComputableInPolyTime
        (fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ decide (p.2 < p.1.1.fst))
        (encPair (encPair encFinDigraph encUnary) encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hlt1.prod hlt2)).prod hbit)
  have heq : f = fun p : (Digraph.FinDigraph × ℕ) × ℕ ↦ finDigraphAdjNat p.1.1 p.1.2 p.2 := by
    funext p
    rcases p with ⟨⟨I, u⟩, v⟩
    simp only [f, finDigraphAdjNat]
    by_cases hu : u < I.fst
    · by_cases hv : v < I.fst
      · have hget := Digraph.encodeFinDigraph_getD I ⟨u, hu⟩ ⟨v, hv⟩
        simp only [encFinDigraph_apply]
        rw [hget]
        simp [hu, hv]
      · simp [hu, hv]
    · simp [hu]
  exact heq ▸ hf

/-- Every reachable iterate `(kahnStep (List.range n) adj)^[t] []` has all entries `< n` and
framed unary-list encoding length at most `n * (2 * n + 1) ≤ 3 * n ^ 2`. -/
theorem length_encList_unary_iterate_kahnStep_le (n : ℕ) (adj : ℕ → ℕ → Bool) (t : ℕ) :
    (∀ v ∈ (kahnStep (List.range n) adj)^[t] [], v < n) ∧
      (encList encUnary ((kahnStep (List.range n) adj)^[t] [])).length ≤ 3 * n ^ 2 := by
  obtain ⟨hinv, _⟩ := kahnInv_iterate_kahnStep (List.range n) adj t
  have hmem : ∀ v ∈ (kahnStep (List.range n) adj)^[t] [], v < n := fun v hv ↦
    List.mem_range.mp (hinv.subset v hv)
  have hnodup : ((kahnStep (List.range n) adj)^[t] []).Nodup := hinv.nodup
  have hlenLe : ((kahnStep (List.range n) adj)^[t] []).length ≤ n := by
    calc ((kahnStep (List.range n) adj)^[t] []).length
        = ((kahnStep (List.range n) adj)^[t] []).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (List.range n).toFinset.card := Finset.card_le_card fun v hv ↦
          List.mem_toFinset.mpr (hinv.subset v (List.mem_toFinset.mp hv))
      _ ≤ (List.range n).length := List.toFinset_card_le _
      _ = n := List.length_range
  have hbound : (encList encUnary ((kahnStep (List.range n) adj)^[t] [])).length ≤
      ((kahnStep (List.range n) adj)^[t] []).length * (2 * n + 1) := by
    refine Turing.MultiTapeTM.length_encList_le encUnary _ fun v hv ↦ ?_
    rw [encUnary_apply, List.length_replicate]
    exact le_of_lt (hmem v hv)
  have hmul : ((kahnStep (List.range n) adj)^[t] []).length * (2 * n + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul_right (2 * n + 1) hlenLe
  have hquad : n * (2 * n + 1) ≤ 3 * n ^ 2 := by nlinarith
  exact ⟨hmem, le_trans hbound (le_trans hmul hquad)⟩

/-- `topOrderDigraph` is computable in polynomial time into framed unary lists `encList encUnary`.
-/
theorem computableInPolyTime_topOrderDigraph_unary :
    ComputableInPolyTime topOrderDigraph encDigraph (encList encUnary) := by
  refine (kahnOrder_and_kahnPosList_poly (encV := encUnary)
    (V := fun G ↦ List.range G.n) (adj := digraphAdjNat)
    (by fun_prop)
    computableInPolyTime_digraphAdjNat
    (bound := fun G ↦ 3 * (encDigraph G).length ^ 2)
    (PolyBounded.of_forall_le 3 2 fun G ↦ by gcongr; exact Nat.le_succ _)
    fun G i _ ↦ ?_).1
  have hlen : G.n ≤ (encDigraph G).length := by
    rw [encDigraph_apply, G.length_encode]; omega
  calc (encList encUnary ((kahnStep (List.range G.n) (digraphAdjNat G))^[i] [])).length
      ≤ 3 * G.n ^ 2 := (length_encList_unary_iterate_kahnStep_le G.n (digraphAdjNat G) i).2
    _ ≤ 3 * (encDigraph G).length ^ 2 := by nlinarith

/-- `topPosDigraph` is computable in polynomial time into framed unary lists `encList encUnary`. -/
theorem computableInPolyTime_topPosDigraph_unary :
    ComputableInPolyTime topPosDigraph encDigraph (encList encUnary) := by
  refine (kahnOrder_and_kahnPosList_poly (encV := encUnary)
    (V := fun G ↦ List.range G.n) (adj := digraphAdjNat)
    (by fun_prop)
    computableInPolyTime_digraphAdjNat
    (bound := fun G ↦ 3 * (encDigraph G).length ^ 2)
    (PolyBounded.of_forall_le 3 2 fun G ↦ by gcongr; exact Nat.le_succ _)
    fun G i _ ↦ ?_).2
  have hlen : G.n ≤ (encDigraph G).length := by
    rw [encDigraph_apply, G.length_encode]; omega
  calc (encList encUnary ((kahnStep (List.range G.n) (digraphAdjNat G))^[i] [])).length
      ≤ 3 * G.n ^ 2 := (length_encList_unary_iterate_kahnStep_le G.n (digraphAdjNat G) i).2
    _ ≤ 3 * (encDigraph G).length ^ 2 := by nlinarith

/-- `topOrderDigraph` is computable in polynomial time into framed binary lists `encList encNat`. -/
theorem computableInPolyTime_topOrderDigraph :
    ComputableInPolyTime topOrderDigraph encDigraph (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      computableInPolyTime_topOrderDigraph_unary

/-- `topPosDigraph` is computable in polynomial time into framed binary lists `encList encNat`. -/
theorem computableInPolyTime_topPosDigraph :
    ComputableInPolyTime topPosDigraph encDigraph (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      computableInPolyTime_topPosDigraph_unary

/-- `topOrderFinDigraph` is computable in polynomial time into framed unary lists
`encList encUnary`. -/
theorem computableInPolyTime_topOrderFinDigraph_unary :
    ComputableInPolyTime topOrderFinDigraph encFinDigraph (encList encUnary) := by
  refine (kahnOrder_and_kahnPosList_poly (encV := encUnary)
    (V := fun I ↦ List.range I.fst) (adj := finDigraphAdjNat)
    (by fun_prop)
    computableInPolyTime_finDigraphAdjNat
    (bound := fun I ↦ 3 * (encFinDigraph I).length ^ 2)
    (PolyBounded.of_forall_le 3 2 fun I ↦ by gcongr; exact Nat.le_succ _)
    fun I i _ ↦ ?_).1
  have hlen : I.fst ≤ (encFinDigraph I).length := by
    rw [encFinDigraph_apply, Digraph.length_encodeFinDigraph]
    rcases Nat.eq_zero_or_pos I.fst with h0 | hpos
    · simp [h0]
    · exact Nat.le_mul_self I.fst
  calc (encList encUnary ((kahnStep (List.range I.fst) (finDigraphAdjNat I))^[i] [])).length
      ≤ 3 * I.fst ^ 2 := (length_encList_unary_iterate_kahnStep_le I.fst (finDigraphAdjNat I) i).2
    _ ≤ 3 * (encFinDigraph I).length ^ 2 := by nlinarith

/-- `topPosFinDigraph` is computable in polynomial time into framed unary lists
`encList encUnary`. -/
theorem computableInPolyTime_topPosFinDigraph_unary :
    ComputableInPolyTime topPosFinDigraph encFinDigraph (encList encUnary) := by
  refine (kahnOrder_and_kahnPosList_poly (encV := encUnary)
    (V := fun I ↦ List.range I.fst) (adj := finDigraphAdjNat)
    (by fun_prop)
    computableInPolyTime_finDigraphAdjNat
    (bound := fun I ↦ 3 * (encFinDigraph I).length ^ 2)
    (PolyBounded.of_forall_le 3 2 fun I ↦ by gcongr; exact Nat.le_succ _)
    fun I i _ ↦ ?_).2
  have hlen : I.fst ≤ (encFinDigraph I).length := by
    rw [encFinDigraph_apply, Digraph.length_encodeFinDigraph]
    rcases Nat.eq_zero_or_pos I.fst with h0 | hpos
    · simp [h0]
    · exact Nat.le_mul_self I.fst
  calc (encList encUnary ((kahnStep (List.range I.fst) (finDigraphAdjNat I))^[i] [])).length
      ≤ 3 * I.fst ^ 2 := (length_encList_unary_iterate_kahnStep_le I.fst (finDigraphAdjNat I) i).2
    _ ≤ 3 * (encFinDigraph I).length ^ 2 := by nlinarith

/-- `topOrderFinDigraph` is computable in polynomial time into framed binary lists
`encList encNat`. -/
theorem computableInPolyTime_topOrderFinDigraph :
    ComputableInPolyTime topOrderFinDigraph encFinDigraph (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      computableInPolyTime_topOrderFinDigraph_unary

/-- `topPosFinDigraph` is computable in polynomial time into framed binary lists
`encList encNat`. -/
theorem computableInPolyTime_topPosFinDigraph :
    ComputableInPolyTime topPosFinDigraph encFinDigraph (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      computableInPolyTime_topPosFinDigraph_unary

private lemma idxOf_range_of_lt {n i : ℕ} (hi : i < n) :
    (List.range n).idxOf i = i := by
  have h := List.Nodup.idxOf_getElem List.nodup_range i (by simpa [List.length_range] using hi)
  simpa [List.getElem_range] using h

private lemma isAcyclic_fin_iff_induced_range {n : ℕ} (D : Digraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ D.Adj u v) :
    D.IsAcyclic ↔ (inducedDigraph (List.range n) adj).IsAcyclic := by
  let φ : D.Iso (inducedDigraph (List.range n) adj) :=
    { toFun := fun v ↦ ⟨v.val, List.mem_range.mpr v.isLt⟩
      invFun := fun v ↦ ⟨v.val, List.mem_range.mp v.property⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {u v} ↦ hadj u v }
  exact φ.isAcyclic_iff

private lemma digraphAdjNat_iff (G : DigraphInstance) (u v : Fin G.n) :
    digraphAdjNat G u.val v.val = true ↔ G.Adj u v := by
  simp [digraphAdjNat, u.isLt, v.isLt, DigraphInstance.Adj]

private lemma finDigraphAdjNat_iff (I : Digraph.FinDigraph) (u v : Fin I.fst) :
    finDigraphAdjNat I u.val v.val = true ↔ I.snd.Adj u v := by
  simp [finDigraphAdjNat, u.isLt, v.isLt]

private lemma topOrder_fin_perm {n : ℕ} {D : Digraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ D.Adj u v) (hacyc : D.IsAcyclic) :
    (kahnOrder (List.range n) adj).Perm (List.range n) :=
  kahnOrder_perm_of_isAcyclic List.nodup_range
    ((isAcyclic_fin_iff_induced_range D adj hadj).mp hacyc)

private lemma topPos_fin_perm {n : ℕ} {D : Digraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ D.Adj u v) (hacyc : D.IsAcyclic) :
    (kahnPosList (List.range n) adj).Perm (List.range n) := by
  simpa [List.length_range] using
    kahnPosList_perm_range List.nodup_range ((isAcyclic_fin_iff_induced_range D adj hadj).mp hacyc)

private def topPosEquivFinAux {n : ℕ} {D : Digraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ D.Adj u v) (hacyc : D.IsAcyclic) :
    Fin n ≃ Fin n :=
  let hInd := (isAcyclic_fin_iff_induced_range D adj hadj).mp hacyc
  let e : Fin n ≃ {k : ℕ // k ∈ List.range n} :=
    { toFun := fun v ↦ ⟨v.val, List.mem_range.mpr v.isLt⟩
      invFun := fun v ↦ ⟨v.val, List.mem_range.mp v.property⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  (e.trans (kahnPosEquiv List.nodup_range hInd)).trans (finCongr List.length_range)

/-- When `G : DigraphInstance` is acyclic, `topOrderDigraph G` is a permutation of `List.range G.n`
(and has length `G.n`). -/
theorem topOrderDigraph_perm_of_isAcyclic {G : DigraphInstance}
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) :
    (topOrderDigraph G).Perm (List.range G.n) :=
  topOrder_fin_perm (digraphAdjNat_iff G) hacyc

/-- When `G : DigraphInstance` is acyclic, `topPosDigraph G` is a permutation of `List.range G.n`
(and has length `G.n`). -/
theorem topPosDigraph_perm_of_isAcyclic {G : DigraphInstance}
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) :
    (topPosDigraph G).Perm (List.range G.n) :=
  topPos_fin_perm (digraphAdjNat_iff G) hacyc

/-- Bijective topological position map `Fin G.n ≃ Fin G.n` produced by Kahn's algorithm on an
acyclic `DigraphInstance`. -/
def topPosEquivDigraph (G : DigraphInstance)
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) :
    Fin G.n ≃ Fin G.n :=
  topPosEquivFinAux (digraphAdjNat_iff G) hacyc

/-- `topPosEquivDigraph` reads the position `topPosDigraph[v.val]`. -/
@[simp] theorem topPosEquivDigraph_apply (G : DigraphInstance)
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) (v : Fin G.n) :
    (topPosEquivDigraph G hacyc v).val =
      (topPosDigraph G)[v.val]'(by
        rw [topPosDigraph, length_kahnPosList, List.length_range]; exact v.isLt) := by
  simp [topPosEquivDigraph, topPosEquivFinAux, topPosDigraph, kahnPosList]

/-- `(topPosEquivDigraph G hacyc).symm` reads the vertex `topOrderDigraph[i.val]`. -/
@[simp] theorem topPosEquivDigraph_symm_apply (G : DigraphInstance)
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) (i : Fin G.n) :
    ((topPosEquivDigraph G hacyc).symm i).val =
      (topOrderDigraph G)[i.val]'(by
        rw [(topOrderDigraph_perm_of_isAcyclic hacyc).length_eq, List.length_range]
        exact i.isLt) := by
  simp [topPosEquivDigraph, topPosEquivFinAux, topOrderDigraph]

/-- Every arc `G.Adj u v` strictly increases `topPosEquivDigraph`. -/
theorem topPosEquivDigraph_lt_of_adj {G : DigraphInstance}
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) {u v : Fin G.n} (huv : G.Adj u v) :
    topPosEquivDigraph G hacyc u < topPosEquivDigraph G hacyc v := by
  rw [Fin.lt_def, topPosEquivDigraph_apply, topPosEquivDigraph_apply]
  exact kahnPosList_lt_of_adj List.nodup_range
    ((isAcyclic_fin_iff_induced_range _ _ (digraphAdjNat_iff G)).mp hacyc)
    (List.mem_range.mpr u.isLt) (List.mem_range.mpr v.isLt)
    ((digraphAdjNat_iff G u v).mpr huv) |> fun h ↦ by
      simpa [topPosDigraph, idxOf_range_of_lt u.isLt, idxOf_range_of_lt v.isLt] using h

/-- Equivalently, `(topPosEquivDigraph G hacyc).symm` admits no backward arcs. -/
theorem topPosEquivDigraph_symm_not_adj {G : DigraphInstance}
    (hacyc : (digraphInstanceToDigraph G).IsAcyclic) {i j : Fin G.n} (hij : i < j) :
    ¬ G.Adj ((topPosEquivDigraph G hacyc).symm j) ((topPosEquivDigraph G hacyc).symm i) := by
  intro hadj
  have hlt := topPosEquivDigraph_lt_of_adj hacyc hadj
  simp only [Equiv.apply_symm_apply] at hlt
  exact lt_asymm hij hlt

/-- Exact acyclicity characterization for `decIsAcyclicDigraph`. -/
theorem decIsAcyclicDigraph_eq_true_iff (G : DigraphInstance) :
    decIsAcyclicDigraph G = true ↔ (digraphInstanceToDigraph G).IsAcyclic := by
  rw [decIsAcyclicDigraph, beq_iff_eq, isAcyclic_fin_iff_induced_range _ _ (digraphAdjNat_iff G),
    isAcyclic_inducedDigraph_iff_length_kahnOrder List.nodup_range, topOrderDigraph,
    List.length_range]

/-- `decIsAcyclicDigraph` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decIsAcyclicDigraph :
    ComputableInPolyTime decIsAcyclicDigraph encDigraph encBool := by
  have hord := computableInPolyTime_topOrderDigraph_unary
  have hn := computableInPolyTime_digraphInstance_n
  unfold decIsAcyclicDigraph
  fun_prop

/-- Acyclic matrix-encoded digraphs (`encDigraph`) belong to `Cslib.Complexity.P`. -/
theorem isAcyclicDigraph_mem_P :
    {G : DigraphInstance | (digraphInstanceToDigraph G).IsAcyclic} ∈
      Cslib.Complexity.P encDigraph :=
  ⟨decIsAcyclicDigraph, computableInPolyTime_decIsAcyclicDigraph,
    fun G ↦ (decIsAcyclicDigraph_eq_true_iff G).symm⟩

/-- Multi-stack transfer: acyclic matrix-encoded digraphs belong to `Computability.InP`. -/
theorem isAcyclicDigraph_inP :
    _root_.Computability.InP encDigraph
      {G : DigraphInstance | (digraphInstanceToDigraph G).IsAcyclic} :=
  _root_.Computability.inP_iff.mpr
    ⟨decIsAcyclicDigraph, fun G ↦ (decIsAcyclicDigraph_eq_true_iff G).symm,
      computableInPolyTime_of_cslib computableInPolyTime_decIsAcyclicDigraph⟩

/-- When `I : Digraph.FinDigraph` is acyclic, `topOrderFinDigraph I` is a permutation of
`List.range I.fst`. -/
theorem topOrderFinDigraph_perm_of_isAcyclic {I : Digraph.FinDigraph}
    (hacyc : I.snd.IsAcyclic) :
    (topOrderFinDigraph I).Perm (List.range I.fst) :=
  topOrder_fin_perm (finDigraphAdjNat_iff I) hacyc

/-- When `I : Digraph.FinDigraph` is acyclic, `topPosFinDigraph I` is a permutation of
`List.range I.fst`. -/
theorem topPosFinDigraph_perm_of_isAcyclic {I : Digraph.FinDigraph}
    (hacyc : I.snd.IsAcyclic) :
    (topPosFinDigraph I).Perm (List.range I.fst) :=
  topPos_fin_perm (finDigraphAdjNat_iff I) hacyc

/-- Bijective topological position map `Fin I.fst ≃ Fin I.fst` produced by Kahn's algorithm on
an acyclic `Digraph.FinDigraph`. -/
noncomputable def topPosEquivFinDigraph (I : Digraph.FinDigraph)
    (hacyc : I.snd.IsAcyclic) :
    Fin I.fst ≃ Fin I.fst :=
  topPosEquivFinAux (finDigraphAdjNat_iff I) hacyc

/-- `topPosEquivFinDigraph` reads the position `topPosFinDigraph[v.val]`. -/
@[simp] theorem topPosEquivFinDigraph_apply (I : Digraph.FinDigraph) (hacyc : I.snd.IsAcyclic)
    (v : Fin I.fst) :
    (topPosEquivFinDigraph I hacyc v).val =
      (topPosFinDigraph I)[v.val]'(by
        rw [topPosFinDigraph, length_kahnPosList, List.length_range]; exact v.isLt) := by
  simp [topPosEquivFinDigraph, topPosEquivFinAux, topPosFinDigraph, kahnPosList]

/-- `(topPosEquivFinDigraph I hacyc).symm` reads the vertex `topOrderFinDigraph[i.val]`. -/
@[simp] theorem topPosEquivFinDigraph_symm_apply (I : Digraph.FinDigraph)
    (hacyc : I.snd.IsAcyclic) (i : Fin I.fst) :
    ((topPosEquivFinDigraph I hacyc).symm i).val =
      (topOrderFinDigraph I)[i.val]'(by
        rw [(topOrderFinDigraph_perm_of_isAcyclic hacyc).length_eq, List.length_range]
        exact i.isLt) := by
  simp [topPosEquivFinDigraph, topPosEquivFinAux, topOrderFinDigraph]

/-- Every arc `I.snd.Adj u v` strictly increases `topPosEquivFinDigraph`. -/
theorem topPosEquivFinDigraph_lt_of_adj {I : Digraph.FinDigraph} (hacyc : I.snd.IsAcyclic)
    {u v : Fin I.fst} (huv : I.snd.Adj u v) :
    topPosEquivFinDigraph I hacyc u < topPosEquivFinDigraph I hacyc v := by
  rw [Fin.lt_def, topPosEquivFinDigraph_apply, topPosEquivFinDigraph_apply]
  exact kahnPosList_lt_of_adj List.nodup_range
    ((isAcyclic_fin_iff_induced_range _ _ (finDigraphAdjNat_iff I)).mp hacyc)
    (List.mem_range.mpr u.isLt) (List.mem_range.mpr v.isLt)
    ((finDigraphAdjNat_iff I u v).mpr huv) |> fun h ↦ by
      simpa [topPosFinDigraph, idxOf_range_of_lt u.isLt, idxOf_range_of_lt v.isLt] using h

/-- Equivalently, `(topPosEquivFinDigraph I hacyc).symm` admits no backward arcs. -/
theorem topPosEquivFinDigraph_symm_not_adj {I : Digraph.FinDigraph} (hacyc : I.snd.IsAcyclic)
    {i j : Fin I.fst} (hij : i < j) :
    ¬ I.snd.Adj ((topPosEquivFinDigraph I hacyc).symm j)
      ((topPosEquivFinDigraph I hacyc).symm i) := by
  intro hadj
  have hlt := topPosEquivFinDigraph_lt_of_adj hacyc hadj
  simp only [Equiv.apply_symm_apply] at hlt
  exact lt_asymm hij hlt

/-- Exact acyclicity characterization for `decIsAcyclicFinDigraph`. -/
theorem decIsAcyclicFinDigraph_eq_true_iff (I : Digraph.FinDigraph) :
    decIsAcyclicFinDigraph I = true ↔ I.snd.IsAcyclic := by
  rw [decIsAcyclicFinDigraph, beq_iff_eq,
    isAcyclic_fin_iff_induced_range _ _ (finDigraphAdjNat_iff I),
    isAcyclic_inducedDigraph_iff_length_kahnOrder List.nodup_range, topOrderFinDigraph,
    List.length_range]

/-- `decIsAcyclicFinDigraph` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decIsAcyclicFinDigraph :
    ComputableInPolyTime decIsAcyclicFinDigraph encFinDigraph encBool := by
  have hord := computableInPolyTime_topOrderFinDigraph_unary
  have hn := computableInPolyTime_finDigraph_fst
  unfold decIsAcyclicFinDigraph
  fun_prop

/-- Acyclic plain matrix-encoded digraphs (`encFinDigraph`) belong to `Cslib.Complexity.P`. -/
theorem isAcyclicFinDigraph_mem_P :
    {I : Digraph.FinDigraph | I.snd.IsAcyclic} ∈ Cslib.Complexity.P encFinDigraph :=
  ⟨decIsAcyclicFinDigraph, computableInPolyTime_decIsAcyclicFinDigraph,
    fun I ↦ (decIsAcyclicFinDigraph_eq_true_iff I).symm⟩

/-- Multi-stack transfer: acyclic plain matrix-encoded digraphs belong to `Computability.InP`. -/
theorem isAcyclicFinDigraph_inP :
    _root_.Computability.InP encFinDigraph {I : Digraph.FinDigraph | I.snd.IsAcyclic} :=
  _root_.Computability.inP_iff.mpr
    ⟨decIsAcyclicFinDigraph, fun I ↦ (decIsAcyclicFinDigraph_eq_true_iff I).symm,
      computableInPolyTime_of_cslib computableInPolyTime_decIsAcyclicFinDigraph⟩

end MatrixRepresentations

/-! ### 3. Polynomial-Time Topological Ordering on Vertex-and-Edge-List Digraphs -/

section GraphRepresentation

/-- Boolean directed-edge test `(u, v) ∈ G.edges` for `G : Cslib.Complexity.Graph`. -/
@[expose] def dirAdjBool (G : Graph) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ G.edges)

/-- Kahn topological vertex ordering on `G.distinctVertices` for `G : Cslib.Complexity.Graph`. -/
@[expose] def topOrderGraph (G : Graph) : List ℕ :=
  kahnOrder G.distinctVertices (dirAdjBool G)

/-- Kahn topological position list on `G.distinctVertices` for `G : Cslib.Complexity.Graph`. -/
@[expose] def topPosGraph (G : Graph) : List ℕ :=
  kahnPosList G.distinctVertices (dirAdjBool G)

/-- Boolean acyclicity decider for `G : Cslib.Complexity.Graph`. -/
@[expose] def decIsDirAcyclic (G : Graph) : Bool :=
  (topOrderGraph G).length == G.distinctVertices.length

private lemma length_encList_perm_eq {α : Type*} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  have heq : ∀ l : List α,
      (encList enc l).length = (l.map fun x ↦ (frame (enc x)).length).sum := by
    intro l
    induction l with
    | nil => simp only [encList_nil, List.length_nil, List.map_nil, List.sum_nil]
    | cons a t ih => simp only [encList_cons, List.length_append, List.map_cons, List.sum_cons, ih]
  rw [heq l₁, heq l₂]
  exact (h.map _).sum_eq

private lemma selectDistinct_sublist {γ : Type*} [DecidableEq γ] (l : List γ) (w : List Bool) :
    (selectDistinct l w).Sublist l := by
  have hsub : (l.zipIdx.filter fun e ↦ w.getD e.2 false && decide (l.idxOf e.1 = e.2)).Sublist
      l.zipIdx := List.filter_sublist
  simpa [selectDistinct, List.zipIdx_map_fst] using hsub.map Prod.fst

private lemma computableInPolyTime_dirAdjBool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ dirAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold dirAdjBool
  have hedges : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.1.1.edges)
      (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat)) := by fun_prop
  have helem : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ (p.1.2, p.2))
      (encPair (encPair encGraph encNat) encNat) (encPair encNat encNat) := by fun_prop
  exact ComputableInPolyTime.decide_mem hedges helem

private lemma graph_kahnStep_size_bound (G : Graph) (t : ℕ) :
    (encList encNat ((kahnStep G.distinctVertices (dirAdjBool G))^[t] [])).length ≤
      (encGraph G).length := by
  let acc := (kahnStep G.distinctVertices (dirAdjBool G))^[t] []
  obtain ⟨hinv, _⟩ := kahnInv_iterate_kahnStep G.distinctVertices (dirAdjBool G) t
  let L := G.distinctVertices.filter (fun v ↦ decide (v ∈ acc))
  have hLnodup : L.Nodup := G.nodup_distinctVertices.filter _
  have hperm : acc.Perm L := by
    refine (List.perm_iff_count.mpr fun a ↦ ?_)
    have ha : a ∈ acc ↔ a ∈ L := by
      simp only [L, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨hinv.subset a h, h⟩, fun h ↦ h.2⟩
    by_cases hmem : a ∈ acc
    · rw [List.count_eq_one_of_mem hinv.nodup hmem, List.count_eq_one_of_mem hLnodup (ha.mp hmem)]
    · rw [List.count_eq_zero_of_not_mem hmem,
        List.count_eq_zero_of_not_mem (fun h ↦ hmem (ha.mpr h))]
  calc (encList encNat acc).length
      = (encList encNat L).length := length_encList_perm_eq encNat hperm
    _ ≤ (encList encNat G.distinctVertices).length :=
        Turing.MultiTapeTM.length_encList_sublist encNat List.filter_sublist
    _ ≤ (encList encNat G.vertices).length :=
        Turing.MultiTapeTM.length_encList_sublist encNat (selectDistinct_sublist G.vertices _)
    _ ≤ (encGraph G).length := encGraph_vertices_length_le G

/-- `topOrderGraph` is computable in polynomial time into `encList encNat`. -/
theorem computableInPolyTime_topOrderGraph :
    ComputableInPolyTime topOrderGraph encGraph (encList encNat) :=
  (kahnOrder_and_kahnPosList_poly (encV := encNat)
    (V := Graph.distinctVertices) (adj := dirAdjBool)
    Graph.computableInPolyTime_distinctVertices
    computableInPolyTime_dirAdjBool
    PolyBounded.self
    fun G i _ ↦ graph_kahnStep_size_bound G i).1

/-- `topPosGraph` is computable in polynomial time into framed unary lists `encList encUnary`. -/
theorem computableInPolyTime_topPosGraph_unary :
    ComputableInPolyTime topPosGraph encGraph (encList encUnary) :=
  (kahnOrder_and_kahnPosList_poly (encV := encNat)
    (V := Graph.distinctVertices) (adj := dirAdjBool)
    Graph.computableInPolyTime_distinctVertices
    computableInPolyTime_dirAdjBool
    PolyBounded.self
    fun G i _ ↦ graph_kahnStep_size_bound G i).2

/-- `topPosGraph` is computable in polynomial time into framed binary lists `encList encNat`. -/
theorem computableInPolyTime_topPosGraph :
    ComputableInPolyTime topPosGraph encGraph (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      computableInPolyTime_topPosGraph_unary

private lemma isDirAcyclic_iff_induced_distinctVertices (G : Graph) :
    G.IsDirAcyclic ↔ (inducedDigraph G.distinctVertices (dirAdjBool G)).IsAcyclic := by
  rw [Graph.isDirAcyclic_iff_acyclic, Relation.acyclic_iff_forall_nodup_not_cycle_chain]
  constructor
  · intro h ⟨v, hv⟩ hwalk
    have htr : Relation.TransGen G.DirAdj v v := by
      have hlift : ∀ {w : {x : ℕ // x ∈ G.distinctVertices}},
          Relation.TransGen (inducedDigraph G.distinctVertices (dirAdjBool G)).Adj ⟨v, hv⟩ w →
            Relation.TransGen G.DirAdj v w.val := by
        intro w hw
        induction hw with
        | @single b' hstep =>
          exact Relation.TransGen.single
            ⟨G.mem_distinctVertices.mp hv, G.mem_distinctVertices.mp b'.property,
              by simpa [dirAdjBool] using hstep⟩
        | @tail b c _ hstep ih =>
          exact ih.tail ⟨G.mem_distinctVertices.mp b.property, G.mem_distinctVertices.mp c.property,
            by simpa [dirAdjBool] using hstep⟩
      exact hlift hwalk
    obtain ⟨l, hlmem, hch⟩ := Relation.exists_cycle_chain_of_transGen htr
    obtain ⟨c, hcne, hcnodup, _, hcch⟩ :=
      Relation.exists_nodup_of_cycle_chain (List.ne_nil_of_mem hlmem) hch
    exact h c hcne hcnodup hcch
  · intro hacyc c hcne hcnodup hcch
    have hmem : ∀ x ∈ c, x ∈ G.distinctVertices := by
      intro x hx
      have htr := Relation.transGen_of_cycle_chain hcch hx
      cases htr with
      | single hxx => exact G.mem_distinctVertices.mpr hxx.1
      | tail _ hbx => exact G.mem_distinctVertices.mpr hbx.2.1
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil c hcne
    have htr : Relation.TransGen G.DirAdj v₀ v₀ := Relation.transGen_of_cycle_chain hcch hv₀
    have hwalk : Relation.TransGen (inducedDigraph G.distinctVertices (dirAdjBool G)).Adj
        ⟨v₀, hmem v₀ hv₀⟩ ⟨v₀, hmem v₀ hv₀⟩ := by
      have htr' : ∀ {a b : ℕ} (ha : a ∈ G.distinctVertices) (hb : b ∈ G.distinctVertices),
          Relation.TransGen G.DirAdj a b →
            Relation.TransGen (inducedDigraph G.distinctVertices (dirAdjBool G)).Adj
              ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b ha hb hab
        induction hab with
        | single hstep =>
          exact Relation.TransGen.single (by simpa [dirAdjBool] using hstep.2.2)
        | @tail b' c' _ hbc ih =>
          have hb' : b' ∈ G.distinctVertices := G.mem_distinctVertices.mpr hbc.1
          exact (ih hb').tail (by simpa [dirAdjBool] using hbc.2.2)
      exact htr' (hmem v₀ hv₀) (hmem v₀ hv₀) htr
    exact hacyc ⟨v₀, hmem v₀ hv₀⟩ hwalk

/-- When `G.IsDirAcyclic` holds, `topOrderGraph G` is a permutation of `G.distinctVertices`. -/
theorem topOrderGraph_perm_of_isDirAcyclic {G : Graph} (hacyc : G.IsDirAcyclic) :
    (topOrderGraph G).Perm G.distinctVertices :=
  kahnOrder_perm_of_isAcyclic G.nodup_distinctVertices
    ((isDirAcyclic_iff_induced_distinctVertices G).mp hacyc)

/-- Bijective topological position map `{v : ℕ // v ∈ G.vertices} ≃ Fin G.distinctVertices.length`
produced by Kahn's algorithm on an acyclic `Cslib.Complexity.Graph`. -/
def topPosEquivGraph (G : Graph) (hacyc : G.IsDirAcyclic) :
    {v : ℕ // v ∈ G.vertices} ≃ Fin G.distinctVertices.length :=
  (Equiv.subtypeEquivRight fun _ ↦ G.mem_distinctVertices.symm).trans
    (kahnPosEquiv G.nodup_distinctVertices
      ((isDirAcyclic_iff_induced_distinctVertices G).mp hacyc))

/-- `topPosEquivGraph` sends `v` to `(topOrderGraph G).idxOf v.val`. -/
@[simp] theorem topPosEquivGraph_apply (G : Graph) (hacyc : G.IsDirAcyclic)
    (v : {v : ℕ // v ∈ G.vertices}) :
    (topPosEquivGraph G hacyc v).val = (topOrderGraph G).idxOf v.val := by
  simp [topPosEquivGraph, topOrderGraph]

/-- `(topPosEquivGraph G hacyc).symm` sends `i` to `(topOrderGraph G)[i.val]`. -/
@[simp] theorem topPosEquivGraph_symm_apply (G : Graph) (hacyc : G.IsDirAcyclic)
    (i : Fin G.distinctVertices.length) :
    ((topPosEquivGraph G hacyc).symm i).val =
      (topOrderGraph G)[i.val]'(by
        rw [(topOrderGraph_perm_of_isDirAcyclic hacyc).length_eq]; exact i.isLt) := by
  simp [topPosEquivGraph, topOrderGraph]

/-- Every directed arc `G.DirAdj u.val v.val` strictly increases `topPosEquivGraph`. -/
theorem topPosEquivGraph_lt_of_dirAdj {G : Graph} (hacyc : G.IsDirAcyclic)
    {u v : {v : ℕ // v ∈ G.vertices}} (huv : G.DirAdj u.val v.val) :
    topPosEquivGraph G hacyc u < topPosEquivGraph G hacyc v :=
  kahnPosEquiv_lt_of_adj G.nodup_distinctVertices
    ((isDirAcyclic_iff_induced_distinctVertices G).mp hacyc)
    (u := ⟨u.val, G.mem_distinctVertices.mpr u.property⟩)
    (v := ⟨v.val, G.mem_distinctVertices.mpr v.property⟩)
    (by simpa [dirAdjBool] using huv.2.2)

/-- When `G.IsDirAcyclic` holds, `topPosGraph G` is a permutation of
`List.range G.distinctVertices.length`. -/
theorem topPosGraph_perm_of_isDirAcyclic {G : Graph} (hacyc : G.IsDirAcyclic) :
    (topPosGraph G).Perm (List.range G.distinctVertices.length) :=
  kahnPosList_perm_range G.nodup_distinctVertices
    ((isDirAcyclic_iff_induced_distinctVertices G).mp hacyc)

/-- When `G.IsDirAcyclic` holds, every arc `G.DirAdj u v` satisfies
`(topPosGraph G)[G.distinctVertices.idxOf u] < (topPosGraph G)[G.distinctVertices.idxOf v]`. -/
theorem topPosGraph_lt_of_dirAdj {G : Graph} (hacyc : G.IsDirAcyclic) {u v : ℕ}
    (huv : G.DirAdj u v) :
    (topPosGraph G)[G.distinctVertices.idxOf u]'(by
      rw [topPosGraph, length_kahnPosList]
      exact List.idxOf_lt_length_of_mem (G.mem_distinctVertices.mpr huv.1)) <
      (topPosGraph G)[G.distinctVertices.idxOf v]'(by
        rw [topPosGraph, length_kahnPosList]
        exact List.idxOf_lt_length_of_mem (G.mem_distinctVertices.mpr huv.2.1)) :=
  kahnPosList_lt_of_adj G.nodup_distinctVertices
    ((isDirAcyclic_iff_induced_distinctVertices G).mp hacyc)
    (G.mem_distinctVertices.mpr huv.1) (G.mem_distinctVertices.mpr huv.2.1)
    (by simpa [dirAdjBool] using huv.2.2)

/-- Exact acyclicity characterization for `decIsDirAcyclic`. -/
theorem decIsDirAcyclic_eq_true_iff (G : Graph) :
    decIsDirAcyclic G = true ↔ G.IsDirAcyclic := by
  rw [decIsDirAcyclic, beq_iff_eq, isDirAcyclic_iff_induced_distinctVertices G,
    isAcyclic_inducedDigraph_iff_length_kahnOrder G.nodup_distinctVertices, topOrderGraph]

/-- `decIsDirAcyclic` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decIsDirAcyclic :
    ComputableInPolyTime decIsDirAcyclic encGraph encBool := by
  have hord := computableInPolyTime_topOrderGraph
  have hdist := Graph.computableInPolyTime_distinctVertices
  unfold decIsDirAcyclic
  fun_prop

/-- Directed acyclic graphs (`Cslib.Complexity.Graph.IsDirAcyclic`) belong to `Cslib.Complexity.P`
under `encGraph`. -/
theorem dirAcyclic_mem_P :
    {G : Graph | G.IsDirAcyclic} ∈ Cslib.Complexity.P encGraph :=
  ⟨decIsDirAcyclic, computableInPolyTime_decIsDirAcyclic,
    fun G ↦ (decIsDirAcyclic_eq_true_iff G).symm⟩

/-- Multi-stack transfer: directed acyclic graphs belong to `Computability.InP` under `encGraph`.
-/
theorem dirAcyclic_inP :
    _root_.Computability.InP encGraph {G : Graph | G.IsDirAcyclic} :=
  _root_.Computability.inP_iff.mpr
    ⟨decIsDirAcyclic, fun G ↦ (decIsDirAcyclic_eq_true_iff G).symm,
      computableInPolyTime_of_cslib computableInPolyTime_decIsDirAcyclic⟩

end GraphRepresentation

/-! ### 4. Boundary Cases and Degenerate Regimes -/

section BoundaryWitnesses

private def emptyDigraphWitness : DigraphInstance := ⟨0, fun i _ ↦ Fin.elim0 i⟩
private def looplessSingletonWitness : DigraphInstance := ⟨1, fun _ _ ↦ false⟩
private def loopSingletonWitness : DigraphInstance := ⟨1, fun _ _ ↦ true⟩
private def disconnectedDagWitness : DigraphInstance :=
  ⟨4, fun a b ↦ (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 3)⟩
private def pathThreeWitness : DigraphInstance :=
  ⟨3, fun a b ↦ (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 2)⟩
private def cycleThreeWitness : DigraphInstance :=
  ⟨3, fun a b ↦ decide (b.val = (a.val + 1) % 3)⟩

example :
    topOrderDigraph emptyDigraphWitness = [] ∧
      decIsAcyclicDigraph emptyDigraphWitness = true ∧
      topOrderDigraph looplessSingletonWitness = [0] ∧
      decIsAcyclicDigraph looplessSingletonWitness = true ∧
      topOrderDigraph loopSingletonWitness = [] ∧
      decIsAcyclicDigraph loopSingletonWitness = false ∧
      topOrderDigraph disconnectedDagWitness = [0, 1, 2, 3] ∧
      decIsAcyclicDigraph disconnectedDagWitness = true ∧
      topOrderDigraph pathThreeWitness = [0, 1, 2] ∧
      decIsAcyclicDigraph pathThreeWitness = true ∧
      topOrderDigraph cycleThreeWitness = [] ∧
      decIsAcyclicDigraph cycleThreeWitness = false := by
  decide

private def pathGraphWitness : Graph := ⟨[10, 20, 10, 30], [(10, 20), (20, 30)]⟩
private def cycleGraphWitness : Graph := ⟨[10, 20, 30], [(10, 20), (20, 30), (30, 10)]⟩

example :
    topOrderGraph pathGraphWitness = [10, 20, 30] ∧
      decIsDirAcyclic pathGraphWitness = true ∧
      topOrderGraph cycleGraphWitness = [] ∧
      decIsDirAcyclic cycleGraphWitness = false := by
  decide

end BoundaryWitnesses

end PaperLib.Computability
