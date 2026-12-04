/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.SurfaceEmbedding.CycleDoubleCover
public import Mathlib.Data.Multiset.Filter
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Graph.Simple

/-!
# Cycle Subgraphs and Cycle Double Covers of Multigraphs

This module develops cycle subgraphs (`PaperLib.CycleDoubleCover.IsCycleSubgraph`) and cycle
double covers (`PaperLib.CycleDoubleCover.HasCycleDoubleCover`) directly on Mathlib's multigraph
carrier `Graph α β`, supporting loops and parallel edges:

1. **Loopless regularity vs. valency
   (`PaperLib.CycleDoubleCover.isRegularOfDegree_iff_forall_degree_eq`)**:
   under `[G.Loopless]` and `[Finite E(G)]`, `k`-regularity (`G.IsRegularOfDegree k`, defined via
   `incidenceSet`) coincides with `∀ x ∈ V(G), G.degree x = k`. Loops separate the two notions:
   a single-loop bouquet has `degree = 2` while `incidenceSet` has cardinality `1`.
2. **Cycle subgraphs (`PaperLib.CycleDoubleCover.IsCycleSubgraph`)**:
   connected multigraphs whose vertices all have finite incidence set and valency `2`,
   including single-loop bouquets and two-edge parallel digons. We establish unfolding lemmas,
   multigraph isomorphism invariance (`PaperLib.CycleDoubleCover.Iso.isCycleSubgraph_iff`),
   equivalence of vertex and edge finiteness
   (`PaperLib.CycleDoubleCover.IsCycleSubgraph.finite_vertexSet_iff_finite_edgeSet`), and the
   exact correspondence with closed cycle walks via `Graph.walkGraph`
   (`PaperLib.CycleDoubleCover.Walk.IsCycle.isCycleSubgraph_walkGraph` and
   `PaperLib.CycleDoubleCover.IsCycleSubgraph.exists_isCycle`).
3. **Multigraph cycle double covers (`PaperLib.CycleDoubleCover.HasCycleDoubleCover`)**:
   finite families of cycle walks covering every actual edge of `G` with multiplicity `2`. We
   establish `_def`, `_iff`, `_iff_card_filter`, edge-set finiteness, multigraph isomorphism
   invariance (`PaperLib.CycleDoubleCover.Iso.hasCycleDoubleCover_iff`), equivalence with finite
   multisets of cycle subgraphs (`PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset`,
   `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset_of_finite_vertexSet`,
   `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset_finite`), agreement with
   `SimpleGraph.HasCycleDoubleCover` under `Graph.ofSimpleGraph`
   (`PaperLib.CycleDoubleCover.hasCycleDoubleCover_ofSimpleGraph_iff`) and for simple multigraphs
   (`PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_toSimpleGraph`), and the bridge obstruction
   (`PaperLib.CycleDoubleCover.not_hasCycleDoubleCover_of_isBridge`).
4. **Concrete positive, negative, and sharpness witnesses**:
   edgeless multigraphs (`PaperLib.CycleDoubleCover.hasCycleDoubleCover_noEdge`), finite bouquets
   (`PaperLib.CycleDoubleCover.hasCycleDoubleCover_bouquet`), the `Fin 2` parallel-edge digon
   (`PaperLib.CycleDoubleCover.hasCycleDoubleCover_banana_two`), the `Fin 1` bridge graph
   (`PaperLib.CycleDoubleCover.not_hasCycleDoubleCover_banana_one`), and the bi-infinite line on
   `ℤ` (`PaperLib.CycleDoubleCover.exists_isCycleSubgraph_not_exists_isCycle`) showing that
   finiteness is sharp in `PaperLib.CycleDoubleCover.IsCycleSubgraph.exists_isCycle` and
   `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset`.

## Main declarations

* `PaperLib.CycleDoubleCover.isRegularOfDegree_iff_forall_degree_eq`
* `PaperLib.CycleDoubleCover.IsCycleSubgraph`, `PaperLib.CycleDoubleCover.isCycleSubgraph_def`,
  `PaperLib.CycleDoubleCover.isCycleSubgraph_iff`,
  `PaperLib.CycleDoubleCover.Iso.isCycleSubgraph_iff`,
  `PaperLib.CycleDoubleCover.Walk.IsCycle.isCycleSubgraph_walkGraph`,
  `PaperLib.CycleDoubleCover.IsCycleSubgraph.exists_isCycle`,
  `PaperLib.CycleDoubleCover.IsCycleSubgraph.exists_isCycle_of_finite_edgeSet`
* `PaperLib.CycleDoubleCover.HasCycleDoubleCover`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_def`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_card_filter`,
  `PaperLib.CycleDoubleCover.Iso.hasCycleDoubleCover_iff`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset_of_finite_vertexSet`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset_finite`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_ofSimpleGraph_iff`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_toSimpleGraph`,
  `PaperLib.CycleDoubleCover.IsBridge.not_hasCycleDoubleCover`,
  `PaperLib.CycleDoubleCover.not_hasCycleDoubleCover_of_isBridge`
* `PaperLib.CycleDoubleCover.hasCycleDoubleCover_noEdge`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_bot`,
  `PaperLib.CycleDoubleCover.isCycleSubgraph_bouquet_singleton`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_bouquet`,
  `PaperLib.CycleDoubleCover.isCycleSubgraph_banana_pair`,
  `PaperLib.CycleDoubleCover.hasCycleDoubleCover_banana_two`,
  `PaperLib.CycleDoubleCover.not_hasCycleDoubleCover_banana_one`,
  `PaperLib.CycleDoubleCover.exists_isCycleSubgraph_not_exists_isCycle`
-/

public section

open Set
open scoped Graph

universe u v u' v'

namespace PaperLib.CycleDoubleCover

open _root_.Graph

/-! ### Regularity and Valency on Loopless Multigraphs -/

section Regularity

variable {α : Type u} {β : Type v} {G : Graph α β} {k : ℕ}

/-- On a loopless multigraph with finitely many edges, `k`-regularity (`G.IsRegularOfDegree k`)
is equivalent to every actual vertex having valency `G.degree x = k`. -/
theorem isRegularOfDegree_iff_forall_degree_eq [G.Loopless] [Finite E(G)] :
    G.IsRegularOfDegree k ↔ ∀ x ∈ V(G), G.degree x = k := by
  rw [isRegularOfDegree_iff_incidenceCount_eq fun x _ ↦ G.finite_incidenceSet x]
  simp_rw [G.degree_eq_incidenceCount]

end Regularity

/-! ### Cycle Subgraphs and Closed Cycle Walks -/

section CycleSubgraph

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G C D : Graph α β} {H : Graph α' β'}

/-- A multigraph `C` is a *cycle subgraph* if it is connected and every actual vertex has finite
incidence set and valency `2`. Because `Graph.degree` counts loops twice, both single-loop bouquets
and two-edge parallel digons satisfy `IsCycleSubgraph`. -/
def IsCycleSubgraph (C : Graph α β) : Prop :=
  C.Connected ∧ ∀ v ∈ V(C), (C.incidenceSet v).Finite ∧ C.degree v = 2

/-- Unfolding characterization of `PaperLib.CycleDoubleCover.IsCycleSubgraph`. -/
theorem isCycleSubgraph_def (C : Graph α β) :
    IsCycleSubgraph C =
      (C.Connected ∧ ∀ v ∈ V(C), (C.incidenceSet v).Finite ∧ C.degree v = 2) := (rfl)

/-- Equivalence characterization of `PaperLib.CycleDoubleCover.IsCycleSubgraph`. -/
@[grind =]
theorem isCycleSubgraph_iff (C : Graph α β) :
    IsCycleSubgraph C ↔ C.Connected ∧ ∀ v ∈ V(C), (C.incidenceSet v).Finite ∧ C.degree v = 2 :=
  Iff.rfl

/-- Every cycle subgraph is connected. -/
theorem IsCycleSubgraph.connected (hC : IsCycleSubgraph C) : C.Connected := hC.1

/-- Every cycle subgraph has at least one actual vertex. -/
theorem IsCycleSubgraph.nonempty (hC : IsCycleSubgraph C) : V(C).Nonempty :=
  hC.connected.nonempty

/-- In a cycle subgraph, every actual vertex has finite incidence set. -/
theorem IsCycleSubgraph.finite_incidenceSet (hC : IsCycleSubgraph C) {v : α} (hv : v ∈ V(C)) :
    (C.incidenceSet v).Finite :=
  (hC.2 v hv).1

/-- In a cycle subgraph, every actual vertex has valency `2`. -/
theorem IsCycleSubgraph.degree_eq (hC : IsCycleSubgraph C) {v : α} (hv : v ∈ V(C)) :
    C.degree v = 2 :=
  (hC.2 v hv).2

/-- Every cycle subgraph is an even multigraph. -/
theorem IsCycleSubgraph.isEven (hC : IsCycleSubgraph C) : C.IsEven :=
  (C.isEven_def).mpr fun _ hv ↦ ⟨hC.finite_incidenceSet hv, (hC.degree_eq hv) ▸ even_two⟩

/-- The empty multigraph `⊥` is not a cycle subgraph. -/
theorem not_isCycleSubgraph_bot : ¬ IsCycleSubgraph (⊥ : Graph α β) :=
  fun hC ↦ not_connected_bot hC.connected

/-- No edgeless multigraph `Graph.noEdge X β` is a cycle subgraph. -/
theorem not_isCycleSubgraph_noEdge (X : Set α) : ¬ IsCycleSubgraph (Graph.noEdge X β) := by
  intro hC
  obtain ⟨v, hv⟩ := hC.nonempty
  have hdeg := hC.degree_eq hv
  rw [degree_noEdge] at hdeg
  omega

/-- Every cycle subgraph with finitely many actual vertices has finitely many actual edges. -/
theorem IsCycleSubgraph.finite_edgeSet [Finite V(C)] (hC : IsCycleSubgraph C) : E(C).Finite := by
  have hsub : E(C) ⊆ ⋃ v : V(C), C.incidenceSet v.1 := by
    intro e he
    obtain ⟨x, _, hxy⟩ := C.exists_isLink_of_mem_edgeSet he
    exact mem_iUnion.mpr ⟨⟨x, hxy.left_mem⟩, hxy.inc_left⟩
  exact (Set.finite_iUnion fun v : V(C) ↦ hC.finite_incidenceSet v.2).subset hsub

/-- Every cycle subgraph with finitely many actual edges has finitely many actual vertices. -/
theorem IsCycleSubgraph.finite_vertexSet [Finite E(C)] (hC : IsCycleSubgraph C) : V(C).Finite := by
  have hsub : V(C) ⊆ ⋃ e : E(C), {v : α | C.Inc e.1 v} := by
    intro v hv
    have hne : (C.incidenceSet v).Nonempty := Set.nonempty_iff_ne_empty.mpr <| by
      intro hemp
      have h0 := (C.degree_eq_zero_iff (hC.finite_incidenceSet hv)).mpr hemp
      rw [hC.degree_eq hv] at h0
      omega
    obtain ⟨e, he⟩ := hne
    exact mem_iUnion.mpr ⟨⟨e, he.edge_mem⟩, he⟩
  refine (Set.finite_iUnion fun e : E(C) ↦ ?_).subset hsub
  obtain ⟨x, y, hxy⟩ := C.exists_isLink_of_mem_edgeSet e.2
  refine ((Set.finite_singleton y).insert x).subset fun v hv ↦ ?_
  exact hv.eq_or_eq_of_isLink hxy

/-- For a cycle subgraph `C`, finiteness of `V(C)` and finiteness of `E(C)` are equivalent. -/
theorem IsCycleSubgraph.finite_vertexSet_iff_finite_edgeSet (hC : IsCycleSubgraph C) :
    V(C).Finite ↔ E(C).Finite :=
  ⟨fun hV ↦ by have _ := hV.to_subtype; exact hC.finite_edgeSet,
    fun hE ↦ by have _ := hE.to_subtype; exact hC.finite_vertexSet⟩

/-- Every finite cycle subgraph has no bridges. -/
theorem IsCycleSubgraph.not_isBridge [Finite V(C)] (hC : IsCycleSubgraph C) (e : β) :
    ¬ C.IsBridge e := by
  have _ : Finite E(C) := hC.finite_edgeSet.to_subtype
  exact hC.isEven.not_isBridge e

private theorem Iso.connected_of_iso {G₁ : Graph α β} {G₂ : Graph α' β'} (Φ : G₁.Iso G₂)
    (h₁ : G₁.Connected) : G₂.Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := h₁.nonempty
  refine ⟨⟨(Φ.vertexEquiv ⟨x₀, hx₀⟩).1, (Φ.vertexEquiv ⟨x₀, hx₀⟩).2⟩, fun x y hx hy ↦ ?_⟩
  let x' : V(G₁) := Φ.vertexEquiv.symm ⟨x, hx⟩
  let y' : V(G₁) := Φ.vertexEquiv.symm ⟨y, hy⟩
  simpa [x', y'] using (Φ.reachable_iff x' y').mpr (h₁.reachable x'.2 y'.2)

private theorem Iso.isCycleSubgraph_of_iso {G₁ : Graph α β} {G₂ : Graph α' β'} (Φ : G₁.Iso G₂)
    (h₁ : IsCycleSubgraph G₁) : IsCycleSubgraph G₂ := by
  refine ⟨Iso.connected_of_iso Φ h₁.connected, fun v hv ↦ ?_⟩
  let v' : V(G₁) := Φ.vertexEquiv.symm ⟨v, hv⟩
  have hv' : (Φ.vertexEquiv v' : α') = v := by simp [v']
  rw [← hv']
  exact ⟨(Φ.incidenceSetEquiv v').finite_iff.mp (h₁.finite_incidenceSet v'.2),
    (Φ.degree_eq v').trans (h₁.degree_eq v'.2)⟩

/-- Being a cycle subgraph is invariant under multigraph isomorphism across arbitrary universes. -/
theorem Iso.isCycleSubgraph_iff (Φ : C.Iso H) : IsCycleSubgraph C ↔ IsCycleSubgraph H :=
  ⟨Iso.isCycleSubgraph_of_iso Φ, Iso.isCycleSubgraph_of_iso Φ.symm⟩

private theorem dropLast_append_of_ne_nil {γ : Type*} (l₁ : List γ) {l₂ : List γ}
    (hl₂ : l₂ ≠ []) : (l₁ ++ l₂).dropLast = l₁ ++ l₂.dropLast := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    have hne : l₁ ++ l₂ ≠ [] := by simp [hl₂]
    rw [List.cons_append, List.dropLast_cons_of_ne_nil hne, ih, List.cons_append]

private theorem Walk.IsCycle.rotate_start {u v : α} {p : G.Walk u u} (hp : p.IsCycle)
    (hv : v ∈ p.support) :
    ∃ q : G.Walk v v, q.IsCycle ∧ G.walkGraph q = G.walkGraph p := by
  classical
  by_cases huv : u = v
  · subst huv; exact ⟨p, hp, rfl⟩
  · let t := p.takeUntil v hv
    let d := p.dropUntil v hv
    let q : G.Walk v v := d.append t
    have htd : t.append d = p := p.takeUntil_append_dropUntil hv
    have hedges_perm : q.edges.Perm p.edges := by
      have he := congrArg Walk.edges htd
      rw [Walk.edges_append] at he
      rw [Walk.edges_append, ← he]
      exact List.perm_append_comm
    have hdrop_perm : q.support.dropLast.Perm p.support.dropLast := by
      have hs := congrArg Walk.support htd
      rw [Walk.support_append_eq_support_dropLast_append] at hs
      have hpd : p.support.dropLast = t.support.dropLast ++ d.support.dropLast := by
        rw [← hs, dropLast_append_of_ne_nil _ d.support_ne_nil]
      have hqd : q.support.dropLast = d.support.dropLast ++ t.support.dropLast := by
        rw [Walk.support_append_eq_support_dropLast_append,
          dropLast_append_of_ne_nil _ t.support_ne_nil]
      rw [hqd, hpd]
      exact List.perm_append_comm
    have htail_perm : q.support.tail.Perm p.support.tail :=
      q.tail_support_perm_dropLast_support.trans
        (hdrop_perm.trans p.tail_support_perm_dropLast_support.symm)
    have hq_ne : q ≠ .nil := by
      intro hq
      have hlen := hedges_perm.length_eq
      rw [hq, Walk.edges_nil, List.length_nil, Walk.length_edges] at hlen
      exact hp.ne_nil (Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hlen.symm))
    have hq_cyc : q.IsCycle := (Walk.isCycle_def q).mpr
      ⟨hq_ne, hedges_perm.nodup_iff.mpr ((Walk.isTrail_def p).mp hp.isTrail),
        htail_perm.nodup_iff.mpr hp.support_tail_nodup⟩
    have hsup_mem : ∀ a : α, a ∈ q.support ↔ a ∈ p.support := by
      have mem_iff_tail : ∀ {w : α} {r : G.Walk w w}, r ≠ .nil →
          ∀ a : α, a ∈ r.support ↔ a ∈ r.support.tail := fun {w} {r} hr a ↦ by
        cases r with
        | nil => exact (hr rfl).elim
        | cons e h r' =>
          rw [Walk.support_cons, List.tail_cons, List.mem_cons, or_iff_right_iff_imp]
          rintro rfl
          exact r'.end_mem_support
      intro a
      rw [mem_iff_tail hq_ne, mem_iff_tail hp.ne_nil, htail_perm.mem_iff]
    refine ⟨q, hq_cyc, Graph.ext ?_ fun e a b ↦ ?_⟩
    · ext a; simp only [Walk.vertexSet_walkGraph, mem_ofPred_eq, hsup_mem a]
    · simp only [Walk.walkGraph_isLink, hedges_perm.mem_iff]

private theorem Walk.IsCycle.degree_walkGraph_start {v : α} {q : G.Walk v v} (hq : q.IsCycle) :
    (G.walkGraph q).degree v = 2 := by
  classical
  let C := G.walkGraph q
  have hfinE : Finite E(C) := by
    rw [Walk.edgeSet_walkGraph]
    exact q.edges.toFinset.finite_toSet.subset (by simp) |>.to_subtype
  cases q with
  | nil => exact (hq.ne_nil rfl).elim
  | @cons _ y _ e₁ h₁ r =>
    cases r with
    | nil =>
      have hinc : C.incidenceSet v = {e₁} := by
        ext e
        simp only [mem_incidenceSet, Inc, C, Walk.walkGraph_isLink, Walk.edges_cons,
          Walk.edges_nil, List.mem_singleton, mem_singleton_iff]
        refine ⟨fun ⟨_, _, he⟩ ↦ he, ?_⟩
        rintro rfl; exact ⟨v, h₁, rfl⟩
      have hloop : C.loopSet v = {e₁} := by
        ext e
        simp only [mem_loopSet, IsLoopAt, C, Walk.walkGraph_isLink, Walk.edges_cons,
          Walk.edges_nil, List.mem_singleton, mem_singleton_iff]
        refine ⟨fun ⟨_, he⟩ ↦ he, ?_⟩
        rintro rfl; exact ⟨h₁, rfl⟩
      rw [C.degree_eq_ncard_add_ncard_of_finite, hinc, hloop, ncard_singleton]
    | @cons _ z _ e' h' r' =>
      let r := Walk.cons e' h' r'
      obtain ⟨hr_path, he₁r⟩ := (Walk.cons_isCycle_iff e₁ h₁ r).mp hq
      have hy_ne : y ≠ v := fun hy ↦ by
        subst hy
        have hnil := Walk.isPath_iff_nil.mp hr_path
        exact Walk.not_nil_cons hnil
      cases hrr : r.reverse with
      | nil => exact (hy_ne rfl).elim
      | @cons _ w _ e₂ h₂ r'' =>
        have hr''_path : (Walk.cons e₂ h₂ r'').IsPath := by
          rw [← hrr]; exact (Walk.isPath_reverse r).mpr hr_path
        obtain ⟨_, hv_not_r''⟩ := (Walk.isPath_cons e₂ h₂ r'').mp hr''_path
        have hw_ne : w ≠ v := fun hw ↦ hv_not_r'' (hw ▸ r''.start_mem_support)
        have he₂r : e₂ ∈ r.edges := by
          rw [← List.mem_reverse, ← Walk.edges_reverse, hrr, Walk.edges_cons]
          exact List.mem_cons_self
        have he₁₂ : e₁ ≠ e₂ := fun heq ↦ he₁r (heq ▸ he₂r)
        have hinc : C.incidenceSet v = {e₁, e₂} := by
          ext e
          simp only [mem_incidenceSet, Inc, C, Walk.walkGraph_isLink, Walk.edges_cons,
            List.mem_cons, mem_insert_iff, mem_singleton_iff]
          refine ⟨fun ⟨u, hu, he⟩ ↦ ?_, ?_⟩
          · rcases he with rfl | rfl | he
            · exact .inl rfl
            · have he' : e ∈ r.edges := by simp [r]
              rw [← List.mem_reverse, ← Walk.edges_reverse, hrr, Walk.edges_cons,
                List.mem_cons] at he'
              rcases he' with rfl | he_r''
              · exact .inr rfl
              · exact False.elim (hv_not_r'' (r''.mem_support_of_isLink_of_mem_edges hu he_r''))
            · have he_r : e ∈ r.edges := by simp [r, he]
              rw [← List.mem_reverse, ← Walk.edges_reverse, hrr, Walk.edges_cons,
                List.mem_cons] at he_r
              rcases he_r with rfl | he_r''
              · exact .inr rfl
              · exact False.elim (hv_not_r'' (r''.mem_support_of_isLink_of_mem_edges hu he_r''))
          · rintro (rfl | he)
            · exact ⟨y, h₁, .inl rfl⟩
            · subst he
              have he₂_cons : e = e' ∨ e ∈ r'.edges := by simpa [r] using he₂r
              exact ⟨w, h₂, .inr he₂_cons⟩
        have hloop : C.loopSet v = ∅ := by
          refine eq_empty_of_forall_notMem fun e he ↦ ?_
          have he_inc : e ∈ C.incidenceSet v := C.loopSet_subset_incidenceSet v he
          rw [hinc, mem_insert_iff, mem_singleton_iff] at he_inc
          simp only [mem_loopSet, IsLoopAt, C, Walk.walkGraph_isLink] at he
          rcases he_inc with rfl | rfl
          · exact hy_ne (h₁.right_unique he.1)
          · exact hw_ne (h₂.right_unique he.1)
        rw [C.degree_eq_ncard_add_ncard_of_finite, hinc, hloop, ncard_empty, add_zero,
          ncard_pair he₁₂]

/-- The multigraph traced by any closed cycle walk `p : G.Walk u u` is a cycle subgraph. -/
theorem Walk.IsCycle.isCycleSubgraph_walkGraph {u : α} {p : G.Walk u u} (hp : p.IsCycle) :
    IsCycleSubgraph (G.walkGraph p) := by
  classical
  refine ⟨p.connected_walkGraph, fun v hv ↦ ?_⟩
  have hfinE : Finite E(G.walkGraph p) := by
    rw [Walk.edgeSet_walkGraph]
    exact p.edges.toFinset.finite_toSet.subset (by simp) |>.to_subtype
  refine ⟨(G.walkGraph p).finite_incidenceSet v, ?_⟩
  have hv' : v ∈ p.support := by simpa only [Walk.vertexSet_walkGraph, mem_ofPred_eq] using hv
  obtain ⟨q, hq, hwg⟩ := Walk.IsCycle.rotate_start hp hv'
  rw [← hwg]
  exact Walk.IsCycle.degree_walkGraph_start hq

private def walkHitDeg [DecidableEq α] {C : Graph α β} (x : α) : {a b : α} → C.Walk a b → ℕ
  | _, _, .nil => 0
  | a, _, @Walk.cons _ _ _ _ y _ _ _ q =>
    (if a = x then 1 else 0) + (if y = x then 1 else 0) + walkHitDeg x q

private theorem walkHitDeg_add [DecidableEq α] {C : Graph α β} (x : α) :
    ∀ {a b : α} (p : C.Walk a b),
      walkHitDeg x p + (if a = x then 1 else 0) + (if b = x then 1 else 0) =
        2 * p.support.count x
  | a, _, .nil => by
    simp only [walkHitDeg, Walk.support_nil, List.count_cons, List.count_nil, zero_add, beq_iff_eq]
    split_ifs <;> omega
  | a, b, @Walk.cons _ _ _ _ y _ e h q => by
    have ih := walkHitDeg_add x q
    rw [walkHitDeg, Walk.support_cons, List.count_cons]
    simp only [beq_iff_eq]
    split_ifs at ih ⊢ <;> omega

private theorem walkHitDeg_closed [DecidableEq α] {C : Graph α β} (x : α) {u : α}
    (p : C.Walk u u) : walkHitDeg x p = 2 * p.support.tail.count x := by
  have h := walkHitDeg_add x p
  have hsup : p.support.count x = p.support.tail.count x + if u = x then 1 else 0 := by
    conv_lhs => rw [← p.cons_tail_support, List.count_cons]
    by_cases hux : u = x <;> simp [hux, Nat.add_comm]
  rw [hsup] at h
  omega

private theorem walkHitDeg_eq_filter_length [DecidableEq α] {C : Graph α β} (x : α)
    [DecidablePred (· ∈ C.incidenceSet x)] [DecidablePred (· ∈ C.loopSet x)] :
    ∀ {a b : α} (p : C.Walk a b),
      walkHitDeg x p =
        (p.edges.filter (· ∈ C.incidenceSet x)).length +
          (p.edges.filter (· ∈ C.loopSet x)).length
  | _, _, .nil => by simp [walkHitDeg]
  | a, _, @Walk.cons _ _ _ _ y _ e h q => by
    have ih := walkHitDeg_eq_filter_length x q
    have hinc : e ∈ C.incidenceSet x ↔ a = x ∨ y = x := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun hax ↦ hax ▸ h.inc_left)
        (fun hyx ↦ hyx ▸ h.inc_right)⟩
      rcases hx.eq_or_eq_of_isLink h with rfl | rfl <;> simp
    have hloop : e ∈ C.loopSet x ↔ a = x ∧ y = x := by
      refine ⟨fun hx ↦ ?_, fun ⟨hax, hyx⟩ ↦ by subst hax; subst hyx; exact h⟩
      exact ⟨(hx.eq_of_inc h.inc_left).symm, (hx.eq_of_inc h.inc_right).symm⟩
    rw [walkHitDeg, ih, Walk.edges_cons, List.filter_cons, List.filter_cons]
    by_cases h1 : a = x <;> by_cases h2 : y = x
    · have hi : e ∈ C.incidenceSet x := hinc.mpr (.inl h1)
      have hl : e ∈ C.loopSet x := hloop.mpr ⟨h1, h2⟩
      simp [h1, h2, hi, hl]
      omega
    · have hi : e ∈ C.incidenceSet x := hinc.mpr (.inl h1)
      have hl : e ∉ C.loopSet x := fun hmem ↦ h2 (hloop.mp hmem).2
      simp [h1, h2, hi, hl]
      omega
    · have hi : e ∈ C.incidenceSet x := hinc.mpr (.inr h2)
      have hl : e ∉ C.loopSet x := fun hmem ↦ h1 (hloop.mp hmem).1
      simp [h1, h2, hi, hl]
      omega
    · have hi : e ∉ C.incidenceSet x := fun hmem ↦ (hinc.mp hmem).elim h1 h2
      have hl : e ∉ C.loopSet x := fun hmem ↦ h1 (hloop.mp hmem).1
      simp [h1, h2, hi, hl]

private theorem list_filter_length_le_ncard {γ : Type*} {l : List γ} (hl : l.Nodup)
    {S : Set γ} (hS : S.Finite) [DecidablePred (· ∈ S)] :
    (l.filter (· ∈ S)).length ≤ S.ncard := by
  classical
  have hnodup : (l.filter (· ∈ S)).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup hnodup, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx ↦ ?_) hS
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

/-- Every finite cycle subgraph `C` (`Finite V(C)`) is traced by a closed cycle walk: there exist
`u ∈ V(C)` and `c : C.Walk u u` with `c.IsCycle` and `C.walkGraph c = C`. -/
theorem IsCycleSubgraph.exists_isCycle [Finite V(C)] (hC : IsCycleSubgraph C) :
    ∃ u ∈ V(C), ∃ c : C.Walk u u, c.IsCycle ∧ C.walkGraph c = C := by
  classical
  have _ : Finite E(C) := hC.finite_edgeSet.to_subtype
  have hcir : C.HasEulerianCircuit :=
    C.hasEulerianCircuit_iff.mpr ⟨hC.nonempty, hC.connected.isActiveConnected, hC.isEven⟩
  obtain ⟨u, hu, c, hc_eul⟩ := (C.hasEulerianCircuit_def).mp hcir
  obtain ⟨hc_trail, hc_cov⟩ := (Walk.isEulerianTrail_def c).mp hc_eul
  have hne_nil : c ≠ .nil := by
    have hne_inc : (C.incidenceSet u).Nonempty := Set.nonempty_iff_ne_empty.mpr <| by
      intro hemp
      have h0 := (C.degree_eq_zero_iff (hC.finite_incidenceSet hu)).mpr hemp
      rw [hC.degree_eq hu] at h0
      omega
    obtain ⟨e, he⟩ := hne_inc
    have hec : e ∈ c.edges := hc_cov he.edge_mem
    intro hnil
    subst hnil
    simp at hec
  have htail_nodup : c.support.tail.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    by_cases hxV : x ∈ V(C)
    · have hfin_inc : (C.incidenceSet x).Finite := hC.finite_incidenceSet hxV
      have hfin_loop : (C.loopSet x).Finite := hfin_inc.subset (C.loopSet_subset_incidenceSet x)
      have h1 := walkHitDeg_closed x c
      rw [walkHitDeg_eq_filter_length x c] at h1
      have h2 := list_filter_length_le_ncard ((Walk.isTrail_def c).mp hc_trail) hfin_inc
      have h3 := list_filter_length_le_ncard ((Walk.isTrail_def c).mp hc_trail) hfin_loop
      have hdeg := C.degree_eq_ncard_add_ncard hfin_inc
      rw [hC.degree_eq hxV] at hdeg
      omega
    · have hx_not_mem : x ∉ c.support := fun hxs ↦ hxV (c.support_subset_vertexSet hu x hxs)
      have hx_not_tail : x ∉ c.support.tail := fun hxt ↦ hx_not_mem (List.mem_of_mem_tail hxt)
      rw [List.count_eq_zero.mpr hx_not_tail]
      omega
  have hc_cyc : c.IsCycle :=
    (Walk.isCycle_def c).mpr ⟨hne_nil, (Walk.isTrail_def c).mp hc_trail, htail_nodup⟩
  refine ⟨u, hu, c, hc_cyc, ?_⟩
  refine (c.walkGraph_le hu).compatible.ext ?_ ?_
  · rw [Walk.vertexSet_walkGraph]
    refine Subset.antisymm (fun a ha ↦ c.support_subset_vertexSet hu a ha) fun a ha ↦ ?_
    have hne_inc : (C.incidenceSet a).Nonempty := Set.nonempty_iff_ne_empty.mpr <| by
      intro hemp
      have h0 := (C.degree_eq_zero_iff (hC.finite_incidenceSet ha)).mpr hemp
      rw [hC.degree_eq ha] at h0
      omega
    obtain ⟨e, b, hab⟩ := hne_inc
    exact c.mem_support_of_isLink_of_mem_edges hab (hc_cov hab.edge_mem)
  · rw [Walk.edgeSet_walkGraph]
    exact Subset.antisymm (fun _ he ↦ c.edges_subset_edgeSet he) fun _ he ↦ hc_cov he

/-- Edge-finite variant of `PaperLib.CycleDoubleCover.IsCycleSubgraph.exists_isCycle`. -/
theorem IsCycleSubgraph.exists_isCycle_of_finite_edgeSet [Finite E(C)] (hC : IsCycleSubgraph C) :
    ∃ u ∈ V(C), ∃ c : C.Walk u u, c.IsCycle ∧ C.walkGraph c = C := by
  have _ : Finite V(C) := hC.finite_vertexSet.to_subtype
  exact hC.exists_isCycle

end CycleSubgraph

/-! ### Multigraph Cycle Double Covers -/

section CycleDoubleCover

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph `G` has a *cycle double cover* (CDC) if there exists a finite family of cycle
walks in `G` such that every actual edge of `G` belongs to the edge list of exactly `2` cycles in
the family. -/
def HasCycleDoubleCover (G : Graph α β) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
    (∀ i, (cyc i).IsCycle) ∧ ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2

/-- Unfolding characterization of `PaperLib.CycleDoubleCover.HasCycleDoubleCover`. -/
theorem hasCycleDoubleCover_def (G : Graph α β) :
    HasCycleDoubleCover G =
      (∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2) := (rfl)

/-- Equivalence characterization of `PaperLib.CycleDoubleCover.HasCycleDoubleCover`. -/
@[grind =]
theorem hasCycleDoubleCover_iff (G : Graph α β) :
    HasCycleDoubleCover G ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧ ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2 :=
  Iff.rfl

/-- Characterization of `PaperLib.CycleDoubleCover.HasCycleDoubleCover` using
`(Finset.univ.filter ...).card` when `[DecidableEq β]` is available. -/
theorem hasCycleDoubleCover_iff_card_filter [DecidableEq β] (G : Graph α β) :
    HasCycleDoubleCover G ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ E(G), (Finset.univ.filter fun i ↦ e ∈ (cyc i).edges).card = 2 := by
  simp only [hasCycleDoubleCover_iff]
  refine exists_congr fun ι ↦ exists_congr fun _ ↦ exists_congr fun base ↦
    exists_congr fun cyc ↦ and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every multigraph admitting a cycle double cover has finitely many actual edges. -/
theorem HasCycleDoubleCover.finite_edgeSet (hG : HasCycleDoubleCover G) : E(G).Finite := by
  classical
  obtain ⟨ι, _, base, cyc, _, hcov⟩ := (hasCycleDoubleCover_iff G).mp hG
  have hsub : E(G) ⊆ ⋃ i : ι, {e : β | e ∈ (cyc i).edges} := by
    intro e he
    have hpos : 0 < Nat.card {i : ι // e ∈ (cyc i).edges} := by rw [hcov e he]; omega
    obtain ⟨⟨i, hi⟩⟩ := Nat.card_pos_iff.mp hpos
    exact mem_iUnion.mpr ⟨i, hi⟩
  exact (Set.finite_iUnion fun i : ι ↦ (cyc i).edges.toFinset.finite_toSet.subset (by simp)).subset
    hsub

private theorem Walk.IsCycle.start_mem_vertexSet {u : α} {p : G.Walk u u} (hp : p.IsCycle) :
    u ∈ V(G) := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ hp.not_nil (Walk.length_eq_zero_iff.mp h0)
  exact p.support_subset_vertexSet_of_pos hpos u p.start_mem_support

private theorem hasCycleDoubleCover_map_iso {G₁ : Graph α β} {G₂ : Graph α' β'} (Φ : G₁.Iso G₂)
    (h₁ : HasCycleDoubleCover G₁) : HasCycleDoubleCover G₂ := by
  obtain ⟨ι, hfin, base, cyc, hcyc, hcov⟩ := (hasCycleDoubleCover_iff G₁).mp h₁
  have hbase : ∀ i : ι, base i ∈ V(G₁) := fun i ↦ Walk.IsCycle.start_mem_vertexSet (hcyc i)
  let base' : ι → α' := fun i ↦ (Φ.vertexEquiv ⟨base i, hbase i⟩).1
  let psub : ∀ i : ι, G₁.Walk (⟨base i, hbase i⟩ : V(G₁)) (⟨base i, hbase i⟩ : V(G₁)) :=
    fun i ↦ cyc i
  let cyc' : ∀ i : ι, G₂.Walk (base' i) (base' i) := fun i ↦ Φ.mapWalk (psub i)
  refine (hasCycleDoubleCover_iff G₂).mpr ⟨ι, hfin, base', cyc', fun i ↦ ?_, fun e he ↦ ?_⟩
  · exact (Φ.isCycle_mapWalk (psub i)).mpr (hcyc i)
  · let e₀ : E(G₁) := Φ.edgeEquiv.symm ⟨e, he⟩
    have he₀ : (Φ.edgeEquiv e₀ : β') = e := by simp [e₀]
    have hmem : ∀ i : ι, e ∈ (cyc' i).edges ↔ (e₀ : β) ∈ (cyc i).edges := fun i ↦ by
      rw [← he₀]; exact Φ.edgeEquiv_mem_edges_mapWalk_iff (psub i) e₀
    exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans (hcov e₀.1 e₀.2)

/-- Existence of a cycle double cover is invariant under multigraph isomorphism across arbitrary
universes. -/
theorem Iso.hasCycleDoubleCover_iff (Φ : G.Iso H) :
    HasCycleDoubleCover G ↔ HasCycleDoubleCover H :=
  ⟨hasCycleDoubleCover_map_iso Φ, hasCycleDoubleCover_map_iso Φ.symm⟩

private theorem list_fin_card_filter_eq_multiset {γ : Type*} (L : List γ) (p : γ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun i : Fin L.length ↦ p L[i]).card =
      ((L : Multiset γ).filter p).card := by
  rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter]
  induction L with
  | nil => simp
  | cons a t ih =>
    have hsum : (∑ i : Fin (a :: t).length, if p (a :: t)[i] then 1 else 0) =
        ∑ i : Fin (t.length + 1), if p (a :: t)[i.1] then 1 else 0 :=
      Fintype.sum_equiv (finCongr List.length_cons) _ _ fun _ ↦ rfl
    rw [List.countP_cons, Finset.card_filter, hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      ← Finset.card_filter, decide_eq_true_eq]
    rw [show (Finset.univ.filter fun i : Fin t.length ↦ p t[i.1]) =
        Finset.univ.filter fun i : Fin t.length ↦ p t[i] from rfl, ih]
    by_cases hpa : p a <;> simp [hpa, Nat.add_comm]

/-- Multiset characterization of cycle double covers for arbitrary multigraphs (explicitly requiring
each cycle subgraph in the multiset to have finite vertex set). -/
theorem hasCycleDoubleCover_iff_multiset_finite (G : Graph α β) :
    HasCycleDoubleCover G ↔
      ∃ M : Multiset (Graph α β),
        (∀ C ∈ M, C ≤ G ∧ V(C).Finite ∧ IsCycleSubgraph C) ∧
        ∀ e ∈ E(G), (by classical exact (M.filter fun C ↦ e ∈ E(C)).card) = 2 := by
  classical
  constructor
  · intro hG
    obtain ⟨ι, hfin, base, cyc, hcyc, hcov⟩ := (hasCycleDoubleCover_iff G).mp hG
    let M : Multiset (Graph α β) := Finset.univ.val.map fun i ↦ G.walkGraph (cyc i)
    refine ⟨M, ?_, fun e he ↦ ?_⟩
    · intro C hC
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hC
      refine ⟨(cyc i).walkGraph_le (Walk.IsCycle.start_mem_vertexSet (hcyc i)), ?_,
        Walk.IsCycle.isCycleSubgraph_walkGraph (hcyc i)⟩
      rw [Walk.vertexSet_walkGraph]
      exact (cyc i).support.toFinset.finite_toSet.subset (by simp)
    · have heq : (M.filter fun C ↦ e ∈ E(C)).card =
          (Finset.univ.filter fun i : ι ↦ e ∈ (cyc i).edges).card := by
        simp only [M, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
        refine congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ ?_)
        exact (cyc i).mem_edgeSet_walkGraph e
      rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hcov e he
  · rintro ⟨M, hM, hcov⟩
    obtain ⟨L, rfl⟩ := Quotient.exists_rep M
    have hL : ∀ i : Fin L.length,
        ∃ u ∈ V(L[i]), ∃ c : L[i].Walk u u, c.IsCycle ∧ L[i].walkGraph c = L[i] := fun i ↦ by
      have hmem : L[i] ∈ (L : Multiset (Graph α β)) := List.getElem_mem _
      obtain ⟨_, hfinV, hcyc⟩ := hM L[i] hmem
      have _ : Finite V(L[i]) := hfinV.to_subtype
      exact hcyc.exists_isCycle
    let base : Fin L.length → α := fun i ↦ Classical.choose (hL i)
    let cyc : ∀ i : Fin L.length, G.Walk (base i) (base i) := fun i ↦
      have hmem : L[i] ∈ (L : Multiset (Graph α β)) := List.getElem_mem _
      (Classical.choose (Classical.choose_spec (hL i)).2).mapLe (hM L[i] hmem).1
    refine (hasCycleDoubleCover_iff G).mpr ⟨Fin L.length, inferInstance, base, cyc, fun i ↦ ?_,
      fun e he ↦ ?_⟩
    · have hmem : L[i] ∈ (L : Multiset (Graph α β)) := List.getElem_mem _
      have hc := (Classical.choose_spec (Classical.choose_spec (hL i)).2).1
      exact (Walk.isCycle_mapLe (hM L[i] hmem).1 _).mpr hc
    · have hmem_iff : ∀ i : Fin L.length, e ∈ (cyc i).edges ↔ e ∈ E(L[i]) := fun i ↦ by
        have hwg := (Classical.choose_spec (Classical.choose_spec (hL i)).2).2
        simp only [cyc, Walk.edges_mapLe_eq_edges]
        rw [← (Classical.choose (Classical.choose_spec (hL i)).2).mem_edgeSet_walkGraph, hwg]
      have hcard : (Finset.univ.filter fun i : Fin L.length ↦ e ∈ (cyc i).edges).card =
          (Finset.univ.filter fun i : Fin L.length ↦ e ∈ E(L[i])).card :=
        congrArg Finset.card (Finset.filter_congr fun i _ ↦ hmem_iff i)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hcard,
        list_fin_card_filter_eq_multiset L (fun C ↦ e ∈ E(C))]
      exact hcov e he

/-- **Multiset Characterization of Cycle Double Covers**: on a finite-edge multigraph `G`,
`HasCycleDoubleCover G` holds if and only if there is a finite multiset `M : Multiset (Graph α β)`
of cycle subgraphs `C ≤ G` covering every actual edge `e ∈ E(G)` with multiplicity `2`. -/
theorem hasCycleDoubleCover_iff_multiset [Finite E(G)] :
    HasCycleDoubleCover G ↔
      ∃ M : Multiset (Graph α β),
        (∀ C ∈ M, C ≤ G ∧ IsCycleSubgraph C) ∧
        ∀ e ∈ E(G), (by classical exact (M.filter fun C ↦ e ∈ E(C)).card) = 2 := by
  rw [hasCycleDoubleCover_iff_multiset_finite]
  refine exists_congr fun M ↦ and_congr_left fun _ ↦ forall₂_congr fun C _ ↦ ?_
  refine ⟨fun ⟨hCG, _, hC⟩ ↦ ⟨hCG, hC⟩, fun ⟨hCG, hC⟩ ↦ ?_⟩
  have hfinE : E(C).Finite := (Set.toFinite E(G)).subset hCG.edgeSet_mono
  exact ⟨hCG, hC.finite_vertexSet_iff_finite_edgeSet.mpr hfinE, hC⟩

/-- Vertex-finite variant of `PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset`. -/
theorem hasCycleDoubleCover_iff_multiset_of_finite_vertexSet [Finite V(G)] :
    HasCycleDoubleCover G ↔
      ∃ M : Multiset (Graph α β),
        (∀ C ∈ M, C ≤ G ∧ IsCycleSubgraph C) ∧
        ∀ e ∈ E(G), (by classical exact (M.filter fun C ↦ e ∈ E(C)).card) = 2 := by
  rw [hasCycleDoubleCover_iff_multiset_finite]
  refine exists_congr fun M ↦ and_congr_left fun _ ↦ forall₂_congr fun C _ ↦ ?_
  exact ⟨fun ⟨hCG, _, hC⟩ ↦ ⟨hCG, hC⟩,
    fun ⟨hCG, hC⟩ ↦ ⟨hCG, (Set.toFinite V(G)).subset hCG.vertexSet_mono, hC⟩⟩

/-- For any simple graph `H` on an arbitrary vertex type `V`, its associated multigraph
`Graph.ofSimpleGraph H` admits a multigraph cycle double cover if and only if `H` admits a
simple-graph cycle double cover (`SimpleGraph.HasCycleDoubleCover`). -/
theorem hasCycleDoubleCover_ofSimpleGraph_iff {V : Type u} (H : SimpleGraph V) :
    HasCycleDoubleCover (Graph.ofSimpleGraph H) ↔ H.HasCycleDoubleCover := by
  rw [hasCycleDoubleCover_iff, SimpleGraph.hasCycleDoubleCover_iff]
  constructor
  · rintro ⟨ι, hfin, base, cyc, hcyc, hcov⟩
    refine ⟨ι, hfin, base, fun i ↦ (cyc i).toSimpleGraph,
      fun i ↦ (Graph.Walk.isCycle_toSimpleGraph_iff (cyc i)).mpr (hcyc i), fun e he ↦ ?_⟩
    have hmem : ∀ i : ι, e ∈ (cyc i).toSimpleGraph.edges ↔ e ∈ (cyc i).edges := fun i ↦ by
      rw [Graph.Walk.edges_toSimpleGraph]
    exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans (hcov e (by simpa using he))
  · rintro ⟨ι, hfin, base, cyc, hcyc, hcov⟩
    refine ⟨ι, hfin, base, fun i ↦ (cyc i).toGraph,
      fun i ↦ (SimpleGraph.Walk.isCycle_toGraph_iff (cyc i)).mpr (hcyc i), fun e he ↦ ?_⟩
    have hmem : ∀ i : ι, e ∈ (cyc i).toGraph.edges ↔ e ∈ (cyc i).edges := fun i ↦ by
      rw [SimpleGraph.Walk.edges_toGraph]
    exact (Nat.card_congr (Equiv.subtypeEquivRight hmem)).trans (hcov e (by simpa using he))

/-- A simple multigraph admits a multigraph cycle double cover if and only if its underlying simple
graph `G.toSimpleGraph` admits a simple-graph cycle double cover. -/
theorem hasCycleDoubleCover_iff_toSimpleGraph [G.Simple] :
    HasCycleDoubleCover G ↔ G.toSimpleGraph.HasCycleDoubleCover := by
  rw [← Iso.hasCycleDoubleCover_iff G.ofSimpleGraphToSimpleGraphIso,
    hasCycleDoubleCover_ofSimpleGraph_iff]

/-- A multigraph possessing a bridge admits no cycle double cover. -/
theorem IsBridge.not_hasCycleDoubleCover {e : β} (he : G.IsBridge e) :
    ¬ HasCycleDoubleCover G := by
  rintro hG
  obtain ⟨ι, _, base, cyc, hcyc, hcov⟩ := (hasCycleDoubleCover_iff G).mp hG
  have hpos : 0 < Nat.card {i : ι // e ∈ (cyc i).edges} := by
    rw [hcov e he.mem_edgeSet]; omega
  obtain ⟨⟨i, hi⟩⟩ := Nat.card_pos_iff.mp hpos
  exact he.notMem_edges_of_isCycle (hcyc i) hi

/-- If `G` has at least one bridge, then `G` admits no cycle double cover. -/
theorem not_hasCycleDoubleCover_of_isBridge (h : ∃ e, G.IsBridge e) :
    ¬ HasCycleDoubleCover G :=
  let ⟨_, he⟩ := h
  IsBridge.not_hasCycleDoubleCover he

end CycleDoubleCover

/-! ### Concrete Positive, Negative, and Sharpness Witnesses -/

section Witnesses

variable {α : Type u} {β : Type v}

/-- Positive witness: every edgeless multigraph `Graph.noEdge X β` vacuously admits a cycle double
cover (the empty cycle family). -/
theorem hasCycleDoubleCover_noEdge (X : Set α) : HasCycleDoubleCover (Graph.noEdge X β) :=
  (hasCycleDoubleCover_iff _).mpr
    ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun _ he ↦ by simp at he⟩

/-- Positive witness: the empty multigraph `⊥` admits a cycle double cover. -/
theorem hasCycleDoubleCover_bot : HasCycleDoubleCover (⊥ : Graph α β) :=
  noEdge_empty (α := α) (β := β) ▸ hasCycleDoubleCover_noEdge ∅

/-- Positive witness: a single-loop bouquet `Graph.bouquet v {e}` is a cycle subgraph (since
`Graph.degree` counts the loop twice). -/
theorem isCycleSubgraph_bouquet_singleton (v : α) (e : β) :
    IsCycleSubgraph (Graph.bouquet v {e}) := by
  have hloop : (Graph.bouquet v {e}).IsLink e v v := by simp
  have hwg : (Graph.bouquet v {e}).walkGraph hloop.toWalk = Graph.bouquet v {e} := by
    apply Graph.ext
    · ext a; simp [eq_comm]
    · intro f a b
      simp only [Walk.walkGraph_isLink, IsLink.edges_toWalk, List.mem_singleton, bouquet_isLink,
        mem_singleton_iff]
      tauto
  rw [← hwg]
  exact Walk.IsCycle.isCycleSubgraph_walkGraph hloop.isCycle_toWalk

/-- Positive witness: every finite bouquet `Graph.bouquet v F` admits a cycle double cover,
obtained by taking each loop twice. -/
theorem hasCycleDoubleCover_bouquet (v : α) {F : Set β} (hF : F.Finite) :
    HasCycleDoubleCover (Graph.bouquet v F) := by
  classical
  let eF : Fin (Fintype.card hF.toFinset) ≃ hF.toFinset := (Fintype.equivFin hF.toFinset).symm
  let ι := Fin (Fintype.card hF.toFinset) × Bool
  let cyc : ∀ _ : ι, (Graph.bouquet v F).Walk v v := fun p ↦
    ((bouquet_isLink v F).mpr ⟨hF.mem_toFinset.mp (eF p.1).2, rfl, rfl⟩).toWalk
  refine (hasCycleDoubleCover_iff _).mpr ⟨ι, inferInstance, fun _ ↦ v, cyc,
    fun _ ↦ IsLink.isCycle_toWalk _, fun e he ↦ ?_⟩
  have heF : e ∈ F := by simpa using he
  let k₀ : Fin (Fintype.card hF.toFinset) := eF.symm ⟨e, hF.mem_toFinset.mpr heF⟩
  have heFk₀ : (eF k₀).1 = e := by simp [k₀]
  have hbij : {p : ι // e ∈ (cyc p).edges} ≃ Bool :=
    { toFun := fun p ↦ p.1.2
      invFun := fun b ↦ ⟨(k₀, b), by simp [cyc, k₀]⟩
      left_inv := fun ⟨⟨k, b⟩, hk⟩ ↦ by
        apply Subtype.ext
        have hk' : (eF k).1 = e := by simpa [cyc, eq_comm] using hk
        have hkeq : k = k₀ := eF.injective (Subtype.ext (hk'.trans heFk₀.symm))
        simp [hkeq]
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Positive witness: two distinct vertices joined by two distinct parallel edges form a cycle
subgraph. -/
theorem isCycleSubgraph_banana_pair {u v : α} (huv : u ≠ v) {e₁ e₂ : β} (he : e₁ ≠ e₂) :
    IsCycleSubgraph (Graph.banana u v {e₁, e₂}) := by
  let G := Graph.banana u v {e₁, e₂}
  have h1 : G.IsLink e₁ u v := by simp [G]
  have h2 : G.IsLink e₂ v u := by simp [G]
  let p : G.Walk u u := .cons e₁ h1 (.cons e₂ h2 .nil)
  have hp : p.IsCycle :=
    (Walk.isCycle_def p).mpr ⟨by simp [p], by simp [p, he], by simp [p, huv.symm]⟩
  have hwg : G.walkGraph p = G := by
    apply Graph.ext
    · ext a; simp [G, p, or_comm]
    · intro f a b
      simp only [Walk.walkGraph_isLink, G, p, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, banana_isLink, mem_insert_iff, mem_singleton_iff]
      tauto
  change IsCycleSubgraph G
  rw [← hwg]
  exact Walk.IsCycle.isCycleSubgraph_walkGraph hp

/-- Positive witness: the `Fin 2` parallel-edge digon `Graph.banana u v Set.univ` admits a cycle
double cover. -/
theorem hasCycleDoubleCover_banana_two {u v : α} :
    HasCycleDoubleCover (Graph.banana u v (Set.univ : Set (Fin 2))) := by
  by_cases huv : u = v
  · subst huv; exact hasCycleDoubleCover_bouquet u Set.finite_univ
  · let G := Graph.banana u v (Set.univ : Set (Fin 2))
    have h0 : G.IsLink 0 u v := by simp [G]
    have h1 : G.IsLink 1 v u := by simp [G]
    let c : G.Walk u u := .cons 0 h0 (.cons 1 h1 .nil)
    have hc : c.IsCycle :=
      (Walk.isCycle_def c).mpr ⟨by simp [c], by simp [c], by simp [c, Ne.symm huv]⟩
    refine (hasCycleDoubleCover_iff G).mpr ⟨Fin 2, inferInstance, fun _ ↦ u, fun _ ↦ c,
      fun _ ↦ hc, fun e _ ↦ ?_⟩
    have he : e ∈ c.edges := by fin_cases e <;> simp [c]
    have hbij : {i : Fin 2 // e ∈ c.edges} ≃ Fin 2 :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, he⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Negative witness: two distinct vertices joined by a single `Fin 1` edge have a bridge and
therefore admit no cycle double cover. -/
theorem not_hasCycleDoubleCover_banana_one {u v : α} (huv : u ≠ v) :
    ¬ HasCycleDoubleCover (Graph.banana u v (Set.univ : Set (Fin 1))) := by
  have huniv : (Set.univ : Set (Fin 1)) = {0} := by
    ext x; fin_cases x; simp
  rw [huniv]
  exact not_hasCycleDoubleCover_of_isBridge ⟨0, isBridge_banana_singleton huv 0⟩

private def intLineGraph : Graph ℤ ℤ where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm _ _ := { symm _ _ h := h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩) }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

private theorem intLineGraph_reachable_of_le : ∀ (n : ℕ) (a b : ℤ),
    a ≤ b → (b - a).toNat = n → intLineGraph.Reachable a b
  | 0, a, b, hab, hn => by
    have heq : a = b := by omega
    subst heq; exact Reachable.refl trivial
  | n + 1, a, b, hab, hn => by
    have hstep : intLineGraph.Reachable a (a + 1) :=
      IsLink.reachable (e := a) (show intLineGraph.IsLink a a (a + 1) from .inl ⟨rfl, rfl⟩)
    exact hstep.trans (intLineGraph_reachable_of_le n (a + 1) b (by omega) (by omega))

/-- Sharpness witness on `ℤ`: the bi-infinite line satisfies `IsCycleSubgraph` (`Connected`,
locally finite, degree `2` everywhere), yet contains no closed cycle walk and admits no cycle
double cover. This shows finiteness is indispensable in
`PaperLib.CycleDoubleCover.IsCycleSubgraph.exists_isCycle` and
`PaperLib.CycleDoubleCover.hasCycleDoubleCover_iff_multiset`. -/
theorem exists_isCycleSubgraph_not_exists_isCycle :
    ∃ C : Graph ℤ ℤ, IsCycleSubgraph C ∧
      ¬ (∃ u ∈ V(C), ∃ c : C.Walk u u, c.IsCycle) ∧ ¬ HasCycleDoubleCover C := by
  have hconn : intLineGraph.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
    rcases le_total x y with hxy | hyx
    · exact intLineGraph_reachable_of_le (y - x).toNat x y hxy rfl
    · exact (intLineGraph_reachable_of_le (x - y).toNat y x hyx rfl).symm
  have hinc : ∀ v : ℤ, intLineGraph.incidenceSet v = {v - 1, v} := fun v ↦ by
    ext e
    simp only [mem_incidenceSet, Inc, intLineGraph, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact .inr rfl; exact .inl (by omega)]
    · rintro (he | he)
      · exact ⟨v - 1, .inr ⟨by omega, he.symm⟩⟩
      · exact ⟨v + 1, .inl ⟨he.symm, by rw [he]⟩⟩
  have hloop : ∀ v : ℤ, intLineGraph.loopSet v = ∅ := fun v ↦ by
    refine eq_empty_of_forall_notMem fun e he ↦ ?_
    simp only [mem_loopSet, IsLoopAt, intLineGraph] at he
    omega
  have hcycSub : IsCycleSubgraph intLineGraph := by
    refine ⟨hconn, fun v _ ↦ ?_⟩
    have hfin : (intLineGraph.incidenceSet v).Finite := by
      rw [hinc v]; exact (finite_singleton _).insert _
    refine ⟨hfin, ?_⟩
    rw [intLineGraph.degree_eq_ncard_add_ncard hfin, hinc v, hloop v, ncard_empty, add_zero,
      ncard_pair (by omega)]
  have hbridge : ∀ e : ℤ, intLineGraph.IsBridge e := fun e ↦ by
    refine isEdgeCut_iff.mpr ⟨{z : ℤ | z ≤ e}, ?_⟩
    ext f
    simp only [mem_edgeCut_iff, intLineGraph, mem_ofPred_eq, not_le, mem_singleton_iff]
    refine ⟨fun ⟨u, v, hlink, hu, hv⟩ ↦ ?_, fun hfe ↦ ?_⟩
    · rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · subst hfe; exact ⟨f, f + 1, .inl ⟨rfl, rfl⟩, le_rfl, by omega⟩
  have hforest : intLineGraph.IsForest := isForest_iff_forall_isBridge.mpr fun e _ ↦ hbridge e
  exact ⟨intLineGraph, hcycSub, fun ⟨u, _, c, hc⟩ ↦ (isForest_def.mp hforest) c hc,
    not_hasCycleDoubleCover_of_isBridge ⟨0, hbridge 0⟩⟩

end Witnesses

end PaperLib.CycleDoubleCover
