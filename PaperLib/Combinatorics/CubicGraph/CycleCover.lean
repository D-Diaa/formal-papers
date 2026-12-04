/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Algebra.BigOperators.Fin

/-!
# Cycle Covers, Parity Subgraphs, $H$-Colorings, and Perfect-Matching Covers of Cubic Multigraphs

This module develops cycle subgraphs (`Graph.IsPositiveEvenSubgraph`), parity subgraphs
(`Graph.IsParitySubgraph`), cycle covers (`Graph.IsCycleCover`), cycle cover length and edge depth
(`Graph.cycleCoverLength`, `Graph.edgeDepth`, `Graph.cycleCoverDepth`), shortest and bounded-size
shortest cycle cover lengths (`Graph.shortestCycleCoverLength`, `Graph.shortestKCycleCoverLength`),
$k$-cycle double covers (`Graph.IsKCycleDoubleCover`, `Graph.HasKCycleDoubleCover`), covers by $k$
perfect matchings (`Graph.IsCoverableByPerfectMatchings`), and Jaeger--Steffen edge $H$-colorings
(`Graph.IsHColoring`, `Graph.AdmitsHColoring`) on multigraphs. It proves the Hou--Lai--Zhang /
Steffen equivalence between $5$-cycle double covers and $\{1, 2\}$-bounded covers by four parity
subgraphs, together with Steffen's universal $\frac{4}{3} |E(G)|$ cycle-cover length lower bound,
its equality characterization via depth-$2$ perfect matchings, and the equivalence between
$4$-perfect-matching coverability and $\mathrm{scc}_4(G) = \frac{4}{3} |E(G)|$ on finite loopless
cubic multigraphs.

## Main declarations

* `Graph.IsPositiveEvenSubgraph`, `Graph.cycleSubgraphOfEdgeSet`: cycle subgraphs and canonical
  reconstruction from even edge-restricted subgraphs.
* `Graph.IsParitySubgraph`: spanning subgraphs whose complement in `E(G)` is even, characterized via
  mod-$2$ degree congruence and $\{1, 3\}$-valency on loopless cubic multigraphs.
* `Graph.IsCycleCover`, `Graph.cycleCoverLength`, `Graph.edgeDepth`, `Graph.cycleCoverDepth`,
  `Graph.shortestCycleCoverLength`, `Graph.shortestKCycleCoverLength`: cycle covers, total length,
  edge coverage multiplicity, depth, and shortest cycle cover invariants.
* `Graph.exists_isCycleCover_of_bridgeless`: every finite bridgeless multigraph admits a cycle
  cover.
* `Graph.IsKCycleDoubleCover`, `Graph.HasKCycleDoubleCover`, `Graph.IsCoverableByPerfectMatchings`:
  $k$-cycle double covers and coverability by $k$ perfect matchings.
* `Graph.IsHColoring`, `Graph.AdmitsHColoring`,
  `Graph.admitsHColoring_completeGraph_fin4_completeBipartite`: incidence-bijective edge colorings
  by a target multigraph $H$, preorder laws, and the explicit witness $K_4 \prec K_{3,3}$.
* `Graph.hasKCycleDoubleCover_five_iff_exists_paritySubgraph_cover`: Hou--Lai--Zhang / Steffen
  equivalence between $5$-cycle double covers and $\{1, 2\}$-covers by $4$ parity subgraphs.
* `Graph.four_mul_ncard_edgeSet_le_three_mul_cycleCoverLength`,
  `Graph.four_mul_ncard_edgeSet_eq_three_mul_cycleCoverLength_iff`,
  `Graph.isCoverableByPerfectMatchings_four_iff_shortestKCycleCoverLength`,
  `Graph.IsCoverableByPerfectMatchings.three_mul_shortestCycleCoverLength_eq`:
  Steffen's $\frac{4}{3}$ bound, equality characterization, and $4$-perfect-matching cover theorem.
-/

public section

open Set Function symmDiff
open scoped Graph Sym2

universe u v u' v' u'' v''

namespace Graph

/-! ### Cycle Subgraphs and Bridge to Even Multigraphs -/

section CycleSubgraph

variable {α : Type u} {β : Type v} {G C : Graph α β}

/-- `C` is a cycle subgraph of `G` if `C ≤ G` and every `v ∈ V(C)` has positive even degree. -/
def IsPositiveEvenSubgraph (G C : Graph α β) : Prop :=
  C ≤ G ∧ ∀ v ∈ V(C), 0 < C.degree v ∧ Even (C.degree v)

/-- Unfolding characterization of `Graph.IsPositiveEvenSubgraph`. -/
theorem isPositiveEvenSubgraph_def (G C : Graph α β) :
    G.IsPositiveEvenSubgraph C ↔ C ≤ G ∧ ∀ v ∈ V(C), 0 < C.degree v ∧ Even (C.degree v) := Iff.rfl

@[simp, grind =] theorem isPositiveEvenSubgraph_iff :
    G.IsPositiveEvenSubgraph C ↔ C ≤ G ∧ ∀ v ∈ V(C), 0 < C.degree v ∧ Even (C.degree v) := Iff.rfl

/-- The empty multigraph `⊥` is vacuously a cycle subgraph of every multigraph `G`. -/
theorem isPositiveEvenSubgraph_bot (G : Graph α β) : G.IsPositiveEvenSubgraph ⊥ :=
  ⟨bot_le, fun _ hv ↦ absurd hv (notMem_empty _)⟩

/-- Every cycle subgraph of `G` is a subgraph of `G`. -/
theorem IsPositiveEvenSubgraph.le (h : G.IsPositiveEvenSubgraph C) : C ≤ G := h.1

/-- Every edge of a cycle subgraph of `G` belongs to `E(G)`. -/
theorem IsPositiveEvenSubgraph.edgeSet_subset
    (h : G.IsPositiveEvenSubgraph C) : E(C) ⊆ E(G) := h.1.edgeSet_mono

private theorem incidenceSet_restrict_of_le (hCG : C ≤ G) (v : α) :
    (G.restrict E(C)).incidenceSet v = C.incidenceSet v := by
  ext e; simp only [mem_incidenceSet, restrict_inc]
  exact ⟨fun ⟨hinc, he⟩ ↦ (hCG.inc_congr he).mpr hinc, fun hinc ↦ ⟨hinc.mono hCG, hinc.edge_mem⟩⟩

private theorem loopSet_restrict_of_le (hCG : C ≤ G) (v : α) :
    (G.restrict E(C)).loopSet v = C.loopSet v := by
  ext e; simp only [mem_loopSet, restrict_isLoopAt]
  exact ⟨fun ⟨hl, he⟩ ↦ (hCG.isLoopAt_congr he).mpr hl, fun hl ↦ ⟨hl.mono hCG, hl.edge_mem⟩⟩

private theorem degree_restrict_of_le (hCG : C ≤ G) (v : α) :
    (G.restrict E(C)).degree v = C.degree v := by
  rw [degree_def, degree_def, eDegree_def, eDegree_def,
    incidenceSet_restrict_of_le hCG v, loopSet_restrict_of_le hCG v]

/-- Restricting `G` to `E(C)` for a cycle subgraph `C` recovers `E(C)`. -/
theorem IsPositiveEvenSubgraph.edgeSet_restrict_eq (h : G.IsPositiveEvenSubgraph C) :
    E(G.restrict E(C)) = E(C) := by rw [edgeSet_restrict, inter_eq_right.mpr h.edgeSet_subset]

/-- For `[Finite E(G)]`, restricting `G` to `E(C)` for a cycle subgraph `C` yields an even
spanning subgraph of `G`. -/
theorem IsPositiveEvenSubgraph.isEven_restrict [Finite E(G)] (h : G.IsPositiveEvenSubgraph C) :
    (G.restrict E(C)).IsEven := by
  have _ : Finite E(G.restrict E(C)) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  rw [isEven_iff_forall_even_degree]; intro v _; rw [degree_restrict_of_le h.le v]
  by_cases hv : v ∈ V(C)
  · exact (h.2 v hv).2
  · rw [C.degree_eq_zero_of_notMem hv]; exact Even.zero

/-- Canonical isolated-vertex-free subgraph of `G` with edge set `E(G) ∩ F`, obtained by inducing
`G.restrict F` on its active vertex set. -/
def cycleSubgraphOfEdgeSet (G : Graph α β) (F : Set β) : Graph α β :=
  (G.restrict F).induce (G.restrict F).activeVertexSet

/-- Unfolding characterization of `Graph.cycleSubgraphOfEdgeSet`. -/
theorem cycleSubgraphOfEdgeSet_def (G : Graph α β) (F : Set β) :
    G.cycleSubgraphOfEdgeSet F = (G.restrict F).induce (G.restrict F).activeVertexSet := (rfl)

@[simp, grind =] theorem vertexSet_cycleSubgraphOfEdgeSet (G : Graph α β) (F : Set β) :
    V(G.cycleSubgraphOfEdgeSet F) = (G.restrict F).activeVertexSet := (rfl)

@[simp, grind =] theorem cycleSubgraphOfEdgeSet_isLink {F : Set β} {e : β} {x y : α} :
    (G.cycleSubgraphOfEdgeSet F).IsLink e x y ↔ e ∈ F ∧ G.IsLink e x y := by
  rw [cycleSubgraphOfEdgeSet_def, induce_isLink, restrict_isLink]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, mem_activeVertexSet_iff.mpr ⟨e, restrict_inc.mpr ⟨h.2.inc_left, h.1⟩⟩,
      mem_activeVertexSet_iff.mpr ⟨e, restrict_inc.mpr ⟨h.2.inc_right, h.1⟩⟩⟩⟩

@[simp, grind =] theorem edgeSet_cycleSubgraphOfEdgeSet (G : Graph α β) (F : Set β) :
    E(G.cycleSubgraphOfEdgeSet F) = E(G) ∩ F := by
  ext e; rw [(G.cycleSubgraphOfEdgeSet F).edge_mem_iff_exists_isLink e]
  simp only [cycleSubgraphOfEdgeSet_isLink, mem_inter_iff]
  exact ⟨fun ⟨_, _, heF, hxy⟩ ↦ ⟨hxy.edge_mem, heF⟩,
    fun ⟨heG, heF⟩ ↦ let ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG; ⟨x, y, heF, hxy⟩⟩

/-- When `F ⊆ E(G)`, the edge set of `G.cycleSubgraphOfEdgeSet F` is `F`. -/
theorem edgeSet_cycleSubgraphOfEdgeSet_of_subset {F : Set β} (hF : F ⊆ E(G)) :
    E(G.cycleSubgraphOfEdgeSet F) = F := by
  rw [edgeSet_cycleSubgraphOfEdgeSet, inter_eq_right.mpr hF]

/-- `G.cycleSubgraphOfEdgeSet F` is always a subgraph of `G`. -/
theorem cycleSubgraphOfEdgeSet_le (G : Graph α β) (F : Set β) : G.cycleSubgraphOfEdgeSet F ≤ G :=
  ((G.restrict F).induce_le (G.restrict F).activeVertexSet_subset_vertexSet).trans restrict_le

/-- Whenever `(G.restrict F).IsEven`, `G.cycleSubgraphOfEdgeSet F` is a cycle subgraph of `G`. -/
theorem isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet {F : Set β} (h : (G.restrict F).IsEven) :
    G.IsPositiveEvenSubgraph (G.cycleSubgraphOfEdgeSet F) := by
  refine ⟨G.cycleSubgraphOfEdgeSet_le F, fun v hv ↦ ?_⟩
  rw [vertexSet_cycleSubgraphOfEdgeSet] at hv
  obtain ⟨hfin, heven⟩ := (isEven_def _).mp h v ((G.restrict F).activeVertexSet_subset_vertexSet hv)
  rw [← degree_restrict_of_le (G.cycleSubgraphOfEdgeSet_le F) v,
    edgeSet_cycleSubgraphOfEdgeSet, restrict_edgeSet_inter]
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ (mem_activeVertexSet_iff.mp hv).ne_empty
    (((G.restrict F).degree_eq_zero_iff hfin).mp h0), heven⟩

end CycleSubgraph

/-! ### Parity Subgraphs -/

section ParitySubgraph

variable {α : Type u} {β : Type v} {G J : Graph α β}

/-- `J` is a parity subgraph of `G` if `J ≤s G` and `G.deleteEdges E(J)` is even. -/
def IsParitySubgraph (G J : Graph α β) : Prop := J ≤s G ∧ (G.deleteEdges E(J)).IsEven

/-- Unfolding characterization of `Graph.IsParitySubgraph`. -/
theorem isParitySubgraph_def (G J : Graph α β) :
    G.IsParitySubgraph J ↔ J ≤s G ∧ (G.deleteEdges E(J)).IsEven := Iff.rfl

@[grind =] theorem isParitySubgraph_iff :
    G.IsParitySubgraph J ↔ J ≤s G ∧ (G.deleteEdges E(J)).IsEven := Iff.rfl

/-- Every multigraph `G` is unconditionally a parity subgraph of itself. -/
@[simp] theorem isParitySubgraph_self (G : Graph α β) : G.IsParitySubgraph G := by
  refine ⟨IsSpanningSubgraph.rfl, ?_⟩
  have hno : G.deleteEdges E(G) = Graph.noEdge V(G) β := by
    simpa only [vertexSet_deleteEdges] using
      edgeSet_eq_empty.mp (by simp : E(G.deleteEdges E(G)) = ∅)
  exact hno ▸ isEven_noEdge V(G)

private theorem degree_deleteEdges_add_degree_of_le (hJG : J ≤ G) {v : α}
    (hfin : (G.incidenceSet v).Finite) :
    (G.deleteEdges E(J)).degree v + J.degree v = G.degree v := by
  have hincJ : G.incidenceSet v ∩ E(J) = J.incidenceSet v := by
    rw [← incidenceSet_restrict_of_le hJG v]; ext e; simp [restrict_inc]
  have hloopJ : G.loopSet v ∩ E(J) = J.loopSet v := by
    rw [← loopSet_restrict_of_le hJG v]; ext e; simp [restrict_isLoopAt]
  have hdel := G.degree_deleteEdges_add_ncard_inter E(J) hfin
  rwa [add_assoc, hincJ, hloopJ,
    ← J.degree_eq_ncard_add_ncard (hincJ ▸ hfin.subset inter_subset_left)] at hdel

/-- On a finite-edge multigraph, `J` is a parity subgraph of `G` iff `J ≤s G` and
`J.degree v ≡ G.degree v [MOD 2]` at every `v ∈ V(G)`. -/
theorem isParitySubgraph_iff_degree_modEq [Finite E(G)] :
    G.IsParitySubgraph J ↔ J ≤s G ∧ ∀ v ∈ V(G), J.degree v ≡ G.degree v [MOD 2] := by
  rw [isParitySubgraph_iff]; refine and_congr_right fun hJG ↦ ?_
  have _ : Finite E(G.deleteEdges E(J)) := (Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono
  rw [isEven_iff_forall_even_degree]; simp only [vertexSet_deleteEdges]
  refine forall₂_congr fun v _ ↦ ?_
  have hadd := degree_deleteEdges_add_degree_of_le hJG.le (G.finite_incidenceSet v)
  rw [Nat.ModEq]
  exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun hmod ↦ ⟨(G.degree v - J.degree v) / 2, by omega⟩⟩

/-- On a loopless $3$-regular multigraph `G`, `J` is a parity subgraph of `G` iff `J ≤s G` and
every `v ∈ V(G)` has degree `1` or `3` in `J`. -/
theorem IsRegularOfDegree.isParitySubgraph_iff [G.Loopless] (hcub : G.IsRegularOfDegree 3) :
    G.IsParitySubgraph J ↔ J ≤s G ∧ ∀ v ∈ V(G), J.degree v = 1 ∨ J.degree v = 3 := by
  rw [Graph.isParitySubgraph_iff]; refine and_congr_right fun hJG ↦ ?_
  rw [isEven_def]; simp only [vertexSet_deleteEdges]
  refine forall₂_congr fun v hv ↦ ?_
  have hfin : (G.incidenceSet v).Finite :=
    encard_lt_top_iff.mp (by rw [(isRegularOfDegree_def.mp hcub) v hv]; exact ENat.natCast_lt_top 3)
  have hfin_del : ((G.deleteEdges E(J)).incidenceSet v).Finite :=
    G.incidenceSet_deleteEdges E(J) v ▸ hfin.sdiff
  have hadd := degree_deleteEdges_add_degree_of_le hJG.le hfin
  rw [G.degree_eq_incidenceCount, hcub.incidenceCount_eq hv] at hadd
  exact ⟨fun ⟨_, k, hk⟩ ↦ by omega, fun h13 ↦ ⟨hfin_del, ⟨(3 - J.degree v) / 2, by omega⟩⟩⟩

end ParitySubgraph

/-! ### Cycle Covers, Lengths, Edge Depths, and Cycle Double Covers -/

section CycleCoverAndDepth

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- `L` is a cycle cover of `G` if every `C ∈ L` is a cycle subgraph of `G` and every `e ∈ E(G)`
belongs to `E(C)` for some `C ∈ L`. -/
def IsCycleCover (G : Graph α β) (L : List (Graph α β)) : Prop :=
  (∀ C ∈ L, G.IsPositiveEvenSubgraph C) ∧ ∀ e ∈ E(G), ∃ C ∈ L, e ∈ E(C)

/-- Unfolding characterization of `Graph.IsCycleCover`. -/
theorem isCycleCover_def (G : Graph α β) (L : List (Graph α β)) :
    G.IsCycleCover L ↔
      (∀ C ∈ L, G.IsPositiveEvenSubgraph C) ∧ ∀ e ∈ E(G), ∃ C ∈ L, e ∈ E(C) := Iff.rfl

@[simp, grind =] theorem isCycleCover_iff {L : List (Graph α β)} :
    G.IsCycleCover L ↔
      (∀ C ∈ L, G.IsPositiveEvenSubgraph C) ∧ ∀ e ∈ E(G), ∃ C ∈ L, e ∈ E(C) := Iff.rfl

/-- Total length `∑_{C ∈ L} |E(C)|` of a list `L` of subgraphs. -/
noncomputable def cycleCoverLength (L : List (Graph α β)) : ℕ := (L.map fun C ↦ E(C).ncard).sum

/-- Unfolding characterization of `Graph.cycleCoverLength`. -/
theorem cycleCoverLength_def (L : List (Graph α β)) :
    cycleCoverLength L = (L.map fun C ↦ E(C).ncard).sum := (rfl)

@[simp, grind =]
theorem cycleCoverLength_nil : cycleCoverLength ([] : List (Graph α β)) = 0 := (rfl)

@[simp, grind =] theorem cycleCoverLength_cons (C : Graph α β) (L : List (Graph α β)) :
    cycleCoverLength (C :: L) = E(C).ncard + cycleCoverLength L := by simp [cycleCoverLength_def]

/-- Coverage multiplicity (depth) of an edge `e` across a list `L` of subgraphs. -/
noncomputable def edgeDepth (L : List (Graph α β)) (e : β) : ℕ :=
  (L.map fun C ↦ E(C).indicator (fun _ ↦ (1 : ℕ)) e).sum

/-- Unfolding characterization of `Graph.edgeDepth`. -/
theorem edgeDepth_def (L : List (Graph α β)) (e : β) :
    edgeDepth L e = (L.map fun C ↦ E(C).indicator (fun _ ↦ (1 : ℕ)) e).sum := (rfl)

@[simp, grind =] theorem edgeDepth_nil (e : β) : edgeDepth ([] : List (Graph α β)) e = 0 := (rfl)

@[simp, grind =] theorem edgeDepth_cons (C : Graph α β) (L : List (Graph α β)) (e : β) :
    edgeDepth (C :: L) e = E(C).indicator (fun _ ↦ 1) e + edgeDepth L e := by simp [edgeDepth_def]

private theorem sum_indicator_one_eq_ncard_inter {S : Set β} (hS : S.Finite) (T : Set β) :
    ∑ e ∈ hS.toFinset, T.indicator (fun _ ↦ (1 : ℕ)) e = (S ∩ T).ncard := by
  classical
  have hST : (S ∩ T).Finite := hS.subset inter_subset_left
  have hsub : hST.toFinset ⊆ hS.toFinset := fun e he ↦
    hS.mem_toFinset.mpr (hST.mem_toFinset.mp he).1
  rw [← Finset.sum_subset hsub fun e heS heST ↦
    indicator_of_notMem (fun heT ↦ heST (hST.mem_toFinset.mpr ⟨hS.mem_toFinset.mp heS, heT⟩)) _]
  rw [Finset.sum_congr rfl (fun e he ↦ indicator_of_mem (hST.mem_toFinset.mp he).2 _),
    Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset, hST.coe_toFinset]

/-- Double-counting identity: when every `C ∈ L` has `E(C) ⊆ E(G)` and `E(G)` is finite,
`cycleCoverLength L` equals the sum of `edgeDepth L e` over `e ∈ E(G)`. -/
theorem cycleCoverLength_eq_sum_edgeDepth {L : List (Graph α β)}
    (hL : ∀ C ∈ L, E(C) ⊆ E(G)) (hfin : E(G).Finite) :
    cycleCoverLength L = ∑ e ∈ hfin.toFinset, edgeDepth L e := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [cycleCoverLength_cons, edgeDepth_cons, Finset.sum_add_distrib]
    rw [sum_indicator_one_eq_ncard_inter hfin E(C),
      inter_eq_right.mpr (hL C List.mem_cons_self),
      ih (fun D hD ↦ hL D (List.mem_cons_of_mem C hD))]

private theorem one_le_edgeDepth_of_mem {L : List (Graph α β)} {C : Graph α β} {e : β}
    (hCL : C ∈ L) (heC : e ∈ E(C)) : 1 ≤ edgeDepth L e := by
  induction L with
  | nil => cases hCL
  | cons D L ih =>
    rw [edgeDepth_cons]
    rcases List.mem_cons.mp hCL with rfl | hCL'
    · rw [indicator_of_mem heC]; omega
    · have h := ih hCL'; omega

/-- Every actual edge `e ∈ E(G)` has depth at least `1` in any cycle cover `L` of `G`. -/
theorem IsCycleCover.one_le_edgeDepth {L : List (Graph α β)} (hL : G.IsCycleCover L)
    {e : β} (he : e ∈ E(G)) : 1 ≤ edgeDepth L e :=
  let ⟨_, hCL, heC⟩ := hL.2 e he; one_le_edgeDepth_of_mem hCL heC

/-- Maximum edge coverage multiplicity `sSup (edgeDepth L '' E(G))` of `L` on `G`. -/
noncomputable def cycleCoverDepth (G : Graph α β) (L : List (Graph α β)) : ℕ :=
  sSup (edgeDepth L '' E(G))

/-- Unfolding characterization of `Graph.cycleCoverDepth`. -/
theorem cycleCoverDepth_def (G : Graph α β) (L : List (Graph α β)) :
    G.cycleCoverDepth L = sSup (edgeDepth L '' E(G)) := (rfl)

/-- On a finite-edge multigraph, `G.cycleCoverDepth L ≤ d` iff every `e ∈ E(G)` has
`edgeDepth L e ≤ d`. -/
theorem cycleCoverDepth_le_iff [Finite E(G)] {L : List (Graph α β)} {d : ℕ} :
    G.cycleCoverDepth L ≤ d ↔ ∀ e ∈ E(G), edgeDepth L e ≤ d := by
  rw [cycleCoverDepth_def]
  rcases E(G).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · rw [csSup_le_iff ((Set.toFinite E(G)).image (edgeDepth L)).bddAbove (hne.image (edgeDepth L))]
    simp

/-- Shortest cycle cover length `scc(G)` over all cycle covers `L` of `G`. -/
noncomputable def shortestCycleCoverLength (G : Graph α β) : ℕ :=
  sInf {k : ℕ | ∃ L, G.IsCycleCover L ∧ cycleCoverLength L = k}

/-- Unfolding characterization of `Graph.shortestCycleCoverLength`. -/
theorem shortestCycleCoverLength_def (G : Graph α β) :
    G.shortestCycleCoverLength = sInf {k : ℕ | ∃ L, G.IsCycleCover L ∧ cycleCoverLength L = k} :=
  (rfl)

/-- Every cycle cover `L` of `G` has `G.shortestCycleCoverLength ≤ cycleCoverLength L`. -/
theorem IsCycleCover.shortestCycleCoverLength_le {L : List (Graph α β)} (hL : G.IsCycleCover L) :
    G.shortestCycleCoverLength ≤ cycleCoverLength L := Nat.sInf_le ⟨L, hL, rfl⟩

/-- Whenever `G` admits a cycle cover, some cycle cover achieves `G.shortestCycleCoverLength`. -/
theorem exists_isCycleCover_eq_shortestCycleCoverLength (h : ∃ L, G.IsCycleCover L) :
    ∃ L, G.IsCycleCover L ∧ cycleCoverLength L = G.shortestCycleCoverLength :=
  let ⟨L₀, hL₀⟩ := h
  Nat.sInf_mem (s := {k : ℕ | ∃ L, G.IsCycleCover L ∧ cycleCoverLength L = k})
    ⟨cycleCoverLength L₀, L₀, hL₀, rfl⟩

private theorem restrict_edgeCut (G : Graph α β) (F : Set β) (S : Set α) :
    (G.restrict F).edgeCut S = F ∩ G.edgeCut S := by
  ext e; simp only [mem_edgeCut_iff, restrict_isLink, mem_inter_iff]
  exact ⟨fun ⟨x, y, ⟨heF, hxy⟩, hx, hy⟩ ↦ ⟨heF, x, y, hxy, hx, hy⟩,
    fun ⟨heF, x, y, hxy, hx, hy⟩ ↦ ⟨x, y, ⟨heF, hxy⟩, hx, hy⟩⟩

/-- Every finite bridgeless multigraph admits a cycle cover. -/
theorem exists_isCycleCover_of_bridgeless [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) : ∃ L, G.IsCycleCover L := by
  classical
  cases nonempty_fintype E(G)
  have hex : ∀ e : E(G), ∃ C, G.IsPositiveEvenSubgraph C ∧ e.1 ∈ E(C) := fun e ↦ by
    have hnb := (isBridge_iff_forall_cycle_notMem e.2).not.mp (hbr e.1); push Not at hnb
    obtain ⟨_, p, hp, hep⟩ := hnb
    let F : Set β := {f | f ∈ p.edges}
    have _ : Finite V(G.restrict F) := by rw [vertexSet_restrict]; infer_instance
    have _ : Finite E(G.restrict F) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
    have heven : (G.restrict F).IsEven := isEven_iff_forall_even_ncard_edgeCut.mpr fun S ↦ by
      rw [G.restrict_edgeCut F S]; exact hp.even_ncard_setOf_mem_edges_inter_edgeCut S
    refine ⟨G.cycleSubgraphOfEdgeSet F, isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet heven, ?_⟩
    rwa [edgeSet_cycleSubgraphOfEdgeSet_of_subset fun _ hf ↦ p.edges_subset_edgeSet hf]
  choose Cfun hCfun using hex
  refine ⟨Finset.univ.toList.map Cfun,
    fun C hC ↦ let ⟨e, _, hr⟩ := List.mem_map.mp hC; hr ▸ (hCfun e).1, fun b hb ↦ ?_⟩
  exact ⟨Cfun ⟨b, hb⟩, List.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
    (hCfun ⟨b, hb⟩).2⟩

/-- Every finite bridgeless multigraph admits a cycle cover achieving
`G.shortestCycleCoverLength`. -/
theorem exists_shortestCycleCoverLength_of_bridgeless [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ L, G.IsCycleCover L ∧ cycleCoverLength L = G.shortestCycleCoverLength :=
  exists_isCycleCover_eq_shortestCycleCoverLength (G.exists_isCycleCover_of_bridgeless hbr)

/-- Shortest $k$-cycle cover length `scc_k(G) : ℕ∞` (`⊤` when no cycle cover of length `≤ k`
exists). -/
noncomputable def shortestKCycleCoverLength (G : Graph α β) (k : ℕ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ L, (G.IsCycleCover L ∧ L.length ≤ k) ∧ (cycleCoverLength L : ℕ∞) = n}

/-- Unfolding characterization of `Graph.shortestKCycleCoverLength`. -/
theorem shortestKCycleCoverLength_def (G : Graph α β) (k : ℕ) :
    G.shortestKCycleCoverLength k =
      sInf {n : ℕ∞ | ∃ L, (G.IsCycleCover L ∧ L.length ≤ k) ∧ (cycleCoverLength L : ℕ∞) = n} :=
  (rfl)

/-- Upper bound on `G.shortestKCycleCoverLength k` from any cycle cover of at most `k` cycles. -/
theorem shortestKCycleCoverLength_le {L : List (Graph α β)} {k : ℕ}
    (hL : G.IsCycleCover L) (hk : L.length ≤ k) :
    G.shortestKCycleCoverLength k ≤ (cycleCoverLength L : ℕ∞) := sInf_le ⟨L, ⟨hL, hk⟩, rfl⟩

/-- `(G.shortestCycleCoverLength : ℕ∞)` is bounded above by `G.shortestKCycleCoverLength k`. -/
theorem cast_shortestCycleCoverLength_le_shortestKCycleCoverLength (G : Graph α β) (k : ℕ) :
    (G.shortestCycleCoverLength : ℕ∞) ≤ G.shortestKCycleCoverLength k := by
  rw [shortestKCycleCoverLength_def, le_sInf_iff]
  rintro _ ⟨L, ⟨hL, _⟩, rfl⟩; exact Nat.cast_le.mpr hL.shortestCycleCoverLength_le

/-- `C : Fin k → Graph α β` is a $k$-cycle double cover of `G` if each `C i` is a cycle subgraph
and each `e ∈ E(G)` belongs to `E(C i)` for exactly two indices `i`. -/
def IsKCycleDoubleCover (G : Graph α β) (k : ℕ) (C : Fin k → Graph α β) : Prop :=
  (∀ i, G.IsPositiveEvenSubgraph (C i)) ∧ ∀ e ∈ E(G), {i : Fin k | e ∈ E(C i)}.ncard = 2

/-- Unfolding characterization of `Graph.IsKCycleDoubleCover`. -/
theorem isKCycleDoubleCover_def (G : Graph α β) (k : ℕ) (C : Fin k → Graph α β) :
    G.IsKCycleDoubleCover k C ↔
      (∀ i, G.IsPositiveEvenSubgraph (C i)) ∧
        ∀ e ∈ E(G), {i : Fin k | e ∈ E(C i)}.ncard = 2 := Iff.rfl

@[simp, grind =] theorem isKCycleDoubleCover_iff {k : ℕ} {C : Fin k → Graph α β} :
    G.IsKCycleDoubleCover k C ↔
      (∀ i, G.IsPositiveEvenSubgraph (C i)) ∧
        ∀ e ∈ E(G), {i : Fin k | e ∈ E(C i)}.ncard = 2 := Iff.rfl

/-- `G` admits a $k$-cycle double cover if `G.IsKCycleDoubleCover k C` holds for some `C`. -/
def HasKCycleDoubleCover (G : Graph α β) (k : ℕ) : Prop := ∃ C, G.IsKCycleDoubleCover k C

/-- Unfolding characterization of `Graph.HasKCycleDoubleCover`. -/
theorem hasKCycleDoubleCover_def (G : Graph α β) (k : ℕ) :
    G.HasKCycleDoubleCover k ↔ ∃ C, G.IsKCycleDoubleCover k C := Iff.rfl

@[simp, grind =] theorem hasKCycleDoubleCover_iff {k : ℕ} :
    G.HasKCycleDoubleCover k ↔ ∃ C, G.IsKCycleDoubleCover k C := Iff.rfl

/-- `G` is coverable by `k` perfect matchings if `k` perfect matchings of `G` cover `E(G)`. -/
def IsCoverableByPerfectMatchings (G : Graph α β) (k : ℕ) : Prop :=
  ∃ M : Fin k → Set E(G), (∀ i, G.IsPerfectMatching (M i)) ∧ ⋃ i, M i = Set.univ

/-- Unfolding characterization of `Graph.IsCoverableByPerfectMatchings`. -/
theorem isCoverableByPerfectMatchings_def (G : Graph α β) (k : ℕ) :
    G.IsCoverableByPerfectMatchings k ↔
      ∃ M : Fin k → Set E(G), (∀ i, G.IsPerfectMatching (M i)) ∧ ⋃ i, M i = Set.univ := Iff.rfl

@[simp, grind =] theorem isCoverableByPerfectMatchings_iff {k : ℕ} :
    G.IsCoverableByPerfectMatchings k ↔
      ∃ M : Fin k → Set E(G), (∀ i, G.IsPerfectMatching (M i)) ∧ ⋃ i, M i = Set.univ := Iff.rfl

end CycleCoverAndDepth

/-! ### Edge $H$-Colorings and Preorder Properties -/

section HColoring

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {α'' : Type u''} {β'' : Type v''}
variable {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}

/-- `φ : E(G) → E(H)` is an $H$-coloring of `G` if at every `v ∈ V(G)` the image of the incident
edges of `v` equals `H.incidenceSet w` for some `w ∈ V(H)`. -/
def IsHColoring (H : Graph α' β') (G : Graph α β) (φ : E(G) → E(H)) : Prop :=
  ∀ v ∈ V(G), ∃ w ∈ V(H), Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet w

/-- Unfolding characterization of `Graph.IsHColoring`. -/
theorem isHColoring_def (H : Graph α' β') (G : Graph α β) (φ : E(G) → E(H)) :
    IsHColoring H G φ ↔
      ∀ v ∈ V(G), ∃ w ∈ V(H), Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet w :=
  Iff.rfl

@[simp, grind =] theorem isHColoring_iff {φ : E(G) → E(H)} :
    IsHColoring H G φ ↔
      ∀ v ∈ V(G), ∃ w ∈ V(H), Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet w :=
  Iff.rfl

/-- `G` admits an $H$-coloring ($H \prec G$) if `IsHColoring H G φ` holds for some `φ`. -/
def AdmitsHColoring (H : Graph α' β') (G : Graph α β) : Prop := ∃ φ, IsHColoring H G φ

/-- Unfolding characterization of `Graph.AdmitsHColoring`. -/
theorem admitsHColoring_def (H : Graph α' β') (G : Graph α β) :
    AdmitsHColoring H G ↔ ∃ φ, IsHColoring H G φ := Iff.rfl

@[simp, grind =] theorem admitsHColoring_iff :
    AdmitsHColoring H G ↔ ∃ φ, IsHColoring H G φ := Iff.rfl

private theorem image_val_inc_eq_incidenceSet (G : Graph α β) (v : α) :
    Subtype.val '' {e : E(G) | G.Inc e.1 v} = G.incidenceSet v := by
  ext b; exact ⟨fun ⟨_, he, hval⟩ ↦ hval ▸ he, fun hb ↦ ⟨⟨b, hb.edge_mem⟩, hb, rfl⟩⟩

/-- The identity map on `E(G)` is a $G$-coloring of `G`. -/
theorem IsHColoring.id (G : Graph α β) : IsHColoring G G _root_.id :=
  fun v hv ↦ ⟨v, hv, by rw [image_id, image_val_inc_eq_incidenceSet]⟩

/-- Composition of an $H$-coloring `φ` of `G` with a $K$-coloring `ψ` of `H` yields a $K$-coloring
of `G`. -/
theorem IsHColoring.comp {ψ : E(H) → E(K)} {φ : E(G) → E(H)}
    (hψ : IsHColoring K H ψ) (hφ : IsHColoring H G φ) : IsHColoring K G (ψ ∘ φ) := by
  intro v hv; obtain ⟨w, hw, hvw⟩ := hφ v hv; obtain ⟨u, hu, hwu⟩ := hψ w hw
  have himg : φ '' {e : E(G) | G.Inc e.1 v} = {f : E(H) | H.Inc f.1 w} :=
    Subtype.val_injective.image_injective (by rw [hvw, image_val_inc_eq_incidenceSet])
  exact ⟨u, hu, by rw [image_comp ψ φ, himg, hwu]⟩

/-- Reflexivity of the $H$-coloring preorder `AdmitsHColoring`. -/
theorem AdmitsHColoring.refl (G : Graph α β) : AdmitsHColoring G G := ⟨_root_.id, IsHColoring.id G⟩

/-- Transitivity of the $H$-coloring preorder `AdmitsHColoring`. -/
theorem AdmitsHColoring.trans (hKH : AdmitsHColoring K H) (hHG : AdmitsHColoring H G) :
    AdmitsHColoring K G := let ⟨ψ, hψ⟩ := hKH; let ⟨φ, hφ⟩ := hHG; ⟨ψ ∘ φ, hψ.comp hφ⟩

private def k33EdgeColor : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Fin 3
  | .inl i, .inr j => i + j
  | .inr j, .inl i => i + j
  | _, _ => 0

private theorem k33EdgeColor_symm (x y : Fin 3 ⊕ Fin 3) : k33EdgeColor x y = k33EdgeColor y x := by
  rcases x with i | i <;> rcases y with j | j <;> rfl

/-- Explicit $H$-coloring witness establishing $K_4 \prec K_{3,3}$ on `Graph.ofSimpleGraph`. -/
theorem admitsHColoring_completeGraph_fin4_completeBipartite :
    AdmitsHColoring (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))
      (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))) := by
  let H := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  let G := Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))
  let star : Fin 3 → E(H) := fun c ↦ ⟨s(0, c.succ), by simp [H, (Fin.succ_ne_zero c).symm]⟩
  let φ : E(G) → E(H) := fun e ↦ star (Sym2.lift ⟨k33EdgeColor, k33EdgeColor_symm⟩ e.1)
  refine ⟨φ, fun v _ ↦ ⟨0, trivial, ?_⟩⟩
  ext f; simp only [mem_image, mem_ofPred_eq, mem_incidenceSet]
  refine ⟨fun ⟨_, ⟨e, _, hr1⟩, hr2⟩ ↦ hr2 ▸ hr1 ▸
    (inc_ofSimpleGraph _).mpr ⟨(φ e).2, Sym2.mem_mk_left _ _⟩, fun ⟨x, hfx⟩ ↦ ?_⟩
  obtain ⟨rfl, h0x_mem⟩ := (ofSimpleGraph_isLink ..).mp hfx
  have h0x : (0 : Fin 4) ≠ x := by
    rwa [SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj] at h0x_mem
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr h0x.symm
  rcases v with i | j
  · let e₀ : E(G) := ⟨s(Sum.inl i, Sum.inr (c - i)), by simp [G]⟩
    exact ⟨φ e₀, ⟨e₀, (inc_ofSimpleGraph _).mpr ⟨e₀.2, Sym2.mem_mk_left _ _⟩, rfl⟩,
      by simp [φ, star, e₀, k33EdgeColor]⟩
  · let e₀ : E(G) := ⟨s(Sum.inl (c - j), Sum.inr j), by simp [G]⟩
    exact ⟨φ e₀, ⟨e₀, (inc_ofSimpleGraph _).mpr ⟨e₀.2, Sym2.mem_mk_right _ _⟩, rfl⟩,
      by simp [φ, star, e₀, k33EdgeColor]⟩

end HColoring

/-! ### Hou--Lai--Zhang / Steffen Parity Subgraph Equivalence -/

section HouLaiZhang

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem ncard_symmDiff_add_two_mul_inter {I : Set β} (hI : I.Finite) (F₁ F₂ : Set β) :
    (I ∩ symmDiff F₁ F₂).ncard + 2 * (I ∩ (F₁ ∩ F₂)).ncard =
      (I ∩ F₁).ncard + (I ∩ F₂).ncard := by
  let A := I ∩ F₁; let B := I ∩ F₂
  have hA : A.Finite := hI.subset inter_subset_left
  have hB : B.Finite := hI.subset inter_subset_left
  have hsd : I ∩ symmDiff F₁ F₂ = (A \ B) ∪ (B \ A) := by
    ext e; simp only [A, B, mem_inter_iff, mem_symmDiff, mem_union, mem_sdiff]; tauto
  have hAB : I ∩ (F₁ ∩ F₂) = A ∩ B := by ext e; simp only [A, B, mem_inter_iff]; tauto
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hu := Set.ncard_union_eq hdisj hA.sdiff hB.sdiff
  have ha := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have hb := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  have hab : (B ∩ A).ncard = (A ∩ B).ncard := by rw [inter_comm]
  rw [hsd, hAB, hu]; dsimp only [A, B] at ha hb hab ⊢; omega

private theorem degree_restrict_symmDiff_add [Finite E(G)] (F₁ F₂ : Set β) (v : α) :
    (G.restrict (symmDiff F₁ F₂)).degree v +
        2 * ((G.incidenceSet v ∩ (F₁ ∩ F₂)).ncard + (G.loopSet v ∩ (F₁ ∩ F₂)).ncard) =
      (G.restrict F₁).degree v + (G.restrict F₂).degree v := by
  have hinc (F : Set β) : (G.restrict F).incidenceSet v = G.incidenceSet v ∩ F := by
    ext e; simp [restrict_inc]
  have hloop (F : Set β) : (G.restrict F).loopSet v = G.loopSet v ∩ F := by
    ext e; simp [restrict_isLoopAt]
  have hfin (F : Set β) : ((G.restrict F).incidenceSet v).Finite :=
    hinc F ▸ (G.finite_incidenceSet v).subset inter_subset_left
  rw [(G.restrict _).degree_eq_ncard_add_ncard (hfin _),
    (G.restrict F₁).degree_eq_ncard_add_ncard (hfin F₁),
    (G.restrict F₂).degree_eq_ncard_add_ncard (hfin F₂), hinc, hinc, hinc, hloop, hloop, hloop]
  have h1 := ncard_symmDiff_add_two_mul_inter (G.finite_incidenceSet v) F₁ F₂
  have h2 := ncard_symmDiff_add_two_mul_inter (G.finite_loopSet v) F₁ F₂
  omega

/-- Symmetric difference of edge sets preserves evenness of edge-restricted subgraphs. -/
theorem IsEven.restrict_symmDiff [Finite E(G)] {F₁ F₂ : Set β}
    (h₁ : (G.restrict F₁).IsEven) (h₂ : (G.restrict F₂).IsEven) :
    (G.restrict (symmDiff F₁ F₂)).IsEven := by
  have _ : Finite E(G.restrict F₁) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  have _ : Finite E(G.restrict F₂) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  have _ : Finite E(G.restrict (symmDiff F₁ F₂)) :=
    (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  rw [isEven_iff_forall_even_degree] at h₁ h₂ ⊢; intro v hv
  obtain ⟨k₁, hk₁⟩ := h₁ v hv; obtain ⟨k₂, hk₂⟩ := h₂ v hv
  have hdeg := degree_restrict_symmDiff_add (G := G) F₁ F₂ v
  exact ⟨k₁ + k₂ - ((G.incidenceSet v ∩ (F₁ ∩ F₂)).ncard + (G.loopSet v ∩ (F₁ ∩ F₂)).ncard),
    by omega⟩

private theorem symmDiff_subset_of_subset {A B U : Set β} (hA : A ⊆ U) (hB : B ⊆ U) :
    symmDiff A B ⊆ U := fun _ h ↦ h.elim (fun h1 ↦ hA h1.1) (fun h2 ↦ hB h2.1)

private theorem ncard_fin_eq_card_filter_decide {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    {i : Fin k | P i}.ncard = (Finset.univ.filter fun i : Fin k ↦ decide (P i) = true).card := by
  rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)

private theorem five_cdc_to_four_parity_bits :
    ∀ r : Fin 5 → Bool, (Finset.univ.filter fun i : Fin 5 ↦ r i = true).card = 2 →
      1 ≤ (Finset.univ.filter fun j : Fin 4 ↦ (!(xor (r 0) (r j.succ))) = true).card ∧
        (Finset.univ.filter fun j : Fin 4 ↦ (!(xor (r 0) (r j.succ))) = true).card ≤ 2 := by decide

private def fourParityToFiveBits (p : Fin 4 → Bool) : Fin 5 → Bool :=
  Fin.cons (xor (xor (!p 0) (!p 1)) (xor (!p 2) (!p 3)))
    fun j ↦ xor (xor (xor (!p 0) (!p 1)) (xor (!p 2) (!p 3))) (!p j)

private theorem four_parity_to_five_cdc_bits :
    ∀ p : Fin 4 → Bool,
      1 ≤ (Finset.univ.filter fun j : Fin 4 ↦ p j = true).card ∧
        (Finset.univ.filter fun j : Fin 4 ↦ p j = true).card ≤ 2 →
          (Finset.univ.filter fun i : Fin 5 ↦ fourParityToFiveBits p i = true).card = 2 := by decide

private theorem decide_mem_symmDiff {S T : Set β} {e : β}
    [Decidable (e ∈ S)] [Decidable (e ∈ T)] [Decidable (e ∈ symmDiff S T)] :
    decide (e ∈ symmDiff S T) = xor (decide (e ∈ S)) (decide (e ∈ T)) := by
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp [mem_symmDiff, hS, hT]

/-- **Hou--Lai--Zhang / Steffen Parity Subgraph Equivalence**: on a finite-edge multigraph `G`,
`G` admits a $5$-cycle double cover iff `G` admits four parity subgraphs covering every edge of
`G` at least once and at most twice. -/
theorem hasKCycleDoubleCover_five_iff_exists_paritySubgraph_cover [Finite E(G)] :
    G.HasKCycleDoubleCover 5 ↔
      ∃ J : Fin 4 → Graph α β,
        (∀ i, G.IsParitySubgraph (J i)) ∧
          ∀ e ∈ E(G), 1 ≤ {i : Fin 4 | e ∈ E(J i)}.ncard ∧ {i : Fin 4 | e ∈ E(J i)}.ncard ≤ 2 := by
  classical
  refine ⟨fun ⟨C, hCcyc, hCcov⟩ ↦ ?_, fun ⟨J, hJpar, hJcov⟩ ↦ ?_⟩
  · let Eset : Fin 4 → Set β := fun j ↦ symmDiff E(C 0) E(C j.succ)
    refine ⟨fun j ↦ G.deleteEdges (Eset j), fun j ↦ ⟨G.deleteEdges_isSpanningSubgraph (Eset j), ?_⟩,
      fun e he ↦ ?_⟩
    · rw [edgeSet_deleteEdges, ← G.restrict_eq_deleteEdges (Eset j)]
      exact (hCcyc 0).isEven_restrict.restrict_symmDiff (hCcyc j.succ).isEven_restrict
    · have hc5 := hCcov e he; rw [ncard_fin_eq_card_filter_decide] at hc5 ⊢
      have hbits := five_cdc_to_four_parity_bits (fun i ↦ decide (e ∈ E(C i))) hc5
      have heq : (Finset.univ.filter
          fun j : Fin 4 ↦ decide (e ∈ E(G.deleteEdges (Eset j))) = true) =
          Finset.univ.filter fun j : Fin 4 ↦
            (!(xor (decide (e ∈ E(C 0))) (decide (e ∈ E(C j.succ))))) = true := by
        ext j; simp [edgeSet_deleteEdges, he, ← decide_mem_symmDiff, Eset]
      rwa [heq]
  · let B : Fin 4 → Set β := fun j ↦ E(G) \ E(J j)
    have hBeven : ∀ j, (G.restrict (B j)).IsEven := fun j ↦ by
      rw [G.restrict_edgeSet_sdiff_eq_deleteEdges]; exact (hJpar j).2
    have hBsub : ∀ j, B j ⊆ E(G) := fun _ ↦ sdiff_subset
    let F₀ : Set β := symmDiff (symmDiff (B 0) (B 1)) (symmDiff (B 2) (B 3))
    have hF₀even : (G.restrict F₀).IsEven :=
      ((hBeven 0).restrict_symmDiff (hBeven 1)).restrict_symmDiff
        ((hBeven 2).restrict_symmDiff (hBeven 3))
    have hF₀sub : F₀ ⊆ E(G) :=
      symmDiff_subset_of_subset (symmDiff_subset_of_subset (hBsub 0) (hBsub 1))
        (symmDiff_subset_of_subset (hBsub 2) (hBsub 3))
    let F : Fin 5 → Set β := Fin.cons F₀ fun j ↦ symmDiff F₀ (B j)
    have hFeven : ∀ i, (G.restrict (F i)).IsEven :=
      Fin.cases hF₀even fun j ↦ hF₀even.restrict_symmDiff (hBeven j)
    have hFsub : ∀ i, F i ⊆ E(G) :=
      Fin.cases hF₀sub fun j ↦ symmDiff_subset_of_subset hF₀sub (hBsub j)
    refine ⟨fun i ↦ G.cycleSubgraphOfEdgeSet (F i),
      fun i ↦ isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet (hFeven i), fun e he ↦ ?_⟩
    have hj4 := hJcov e he; rw [ncard_fin_eq_card_filter_decide] at hj4 ⊢
    have hbits := four_parity_to_five_cdc_bits (fun j ↦ decide (e ∈ E(J j))) hj4
    have hBdec : ∀ j : Fin 4, decide (e ∈ B j) = !decide (e ∈ E(J j)) := fun j ↦ by simp [B, he]
    have hFdec : ∀ i : Fin 5, decide (e ∈ E(G.cycleSubgraphOfEdgeSet (F i))) =
        fourParityToFiveBits (fun j ↦ decide (e ∈ E(J j))) i := fun i ↦ by
      rw [edgeSet_cycleSubgraphOfEdgeSet_of_subset (hFsub i)]
      exact Fin.cases (by simp [F, F₀, fourParityToFiveBits, decide_mem_symmDiff, hBdec])
        (fun j ↦ by simp [F, F₀, fourParityToFiveBits, decide_mem_symmDiff, hBdec]) i
    simpa only [hFdec] using hbits

end HouLaiZhang

/-! ### Steffen's $4$-Perfect-Matching Cover Theorem -/

section SteffenFourMatching

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem IsRegularOfDegree.finite_edgeSet [Finite V(G)] {k : ℕ}
    (h : G.IsRegularOfDegree k) : E(G).Finite := by
  have hsub : E(G) ⊆ ⋃ v ∈ V(G), G.incidenceSet v := fun e he ↦
    let ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he; mem_biUnion hxy.left_mem hxy.inc_left
  refine ((Set.toFinite V(G)).biUnion fun v hv ↦ ?_).subset hsub
  exact encard_lt_top_iff.mp (by rw [isRegularOfDegree_def.mp h v hv]; exact ENat.natCast_lt_top k)

private theorem three_mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) : 3 * V(G).ncard = 2 * E(G).ncard := by
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hcongr : ∀ v ∈ (Set.toFinite V(G)).toFinset, G.degree v = 3 := fun v hv ↦ by
    rw [G.degree_eq_incidenceCount, hcub.incidenceCount_eq ((Set.toFinite V(G)).mem_toFinset.mp hv)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset, (Set.toFinite V(G)).coe_toFinset] at hsum
  exact hsum

private theorem sum_sum_incidenceSet_eq_two_mul_sum [Finite V(G)] [Finite E(G)] [G.Loopless]
    (w : β → ℕ) :
    ∑ v ∈ (Set.toFinite V(G)).toFinset, ∑ e ∈ (G.finite_incidenceSet v).toFinset, w e =
      2 * ∑ e ∈ (Set.toFinite E(G)).toFinset, w e := by
  classical
  let Vfin := (Set.toFinite V(G)).toFinset; let Efin := (Set.toFinite E(G)).toFinset
  have hrow : ∀ v ∈ Vfin, ∑ e ∈ (G.finite_incidenceSet v).toFinset, w e =
      ∑ e ∈ Efin.filter (G.Inc · v), w e := fun v _ ↦ Finset.sum_congr (by
    ext e; simp only [Set.Finite.mem_toFinset, mem_incidenceSet, Finset.mem_filter, Efin]
    exact ⟨fun h ↦ ⟨h.edge_mem, h⟩, And.right⟩) fun _ _ ↦ rfl
  have hcomm : ∑ v ∈ Vfin, ∑ e ∈ Efin.filter (G.Inc · v), w e =
      ∑ e ∈ Efin, ∑ v ∈ Vfin.filter (G.Inc e ·), w e :=
    Finset.sum_comm' fun _ _ ↦ by simp only [Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl hrow, hcomm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet ((Set.toFinite E(G)).mem_toFinset.mp he)
  have hpair : Vfin.filter (G.Inc e ·) = {x, y} := by
    ext z; simp only [Finset.mem_filter, Vfin, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, hz⟩ ↦ hz.eq_or_eq_of_isLink hxy,
      fun h ↦ h.elim (fun r ↦ r ▸ ⟨hxy.left_mem, hxy.inc_left⟩)
        (fun r ↦ r ▸ ⟨hxy.right_mem, hxy.inc_right⟩)⟩
  rw [hpair, Finset.sum_pair hxy.ne, two_mul]

private theorem sum_incidenceSet_edgeDepth_eq [Finite E(G)] [G.Loopless]
    {L : List (Graph α β)} (hL : ∀ C ∈ L, G.IsPositiveEvenSubgraph C) (v : α) :
    ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e =
      (L.map fun C ↦ (G.restrict E(C)).degree v).sum := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [edgeDepth_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih (fun D hD ↦ hL D (List.mem_cons_of_mem C hD))]; congr 1
    have _ : (G.restrict E(C)).Loopless := Loopless.anti restrict_le
    rw [(G.restrict E(C)).degree_eq_incidenceCount, incidenceCount_def,
      sum_indicator_one_eq_ncard_inter (G.finite_incidenceSet v) E(C)]
    exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [restrict_inc])

private theorem even_sum_incidenceSet_edgeDepth [Finite E(G)] [G.Loopless]
    {L : List (Graph α β)} (hL : ∀ C ∈ L, G.IsPositiveEvenSubgraph C) {v : α} (hv : v ∈ V(G)) :
    Even (∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e) := by
  rw [sum_incidenceSet_edgeDepth_eq hL v]
  induction L with
  | nil => exact Even.zero
  | cons C L ih =>
    simp only [List.map_cons, List.sum_cons]
    have _ : Finite E(G.restrict E(C)) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
    exact (((G.restrict E(C)).isEven_iff_forall_even_degree.mp
      (hL C List.mem_cons_self).isEven_restrict) v hv).add
      (ih (fun D hD ↦ hL D (List.mem_cons_of_mem C hD)))

private theorem four_le_sum_card_three {S : Finset β} {f : β → ℕ}
    (hcard : S.card = 3) (hpos : ∀ e ∈ S, 1 ≤ f e) (heven : Even (∑ e ∈ S, f e)) :
    4 ≤ ∑ e ∈ S, f e := by
  have hge3 : 3 ≤ ∑ e ∈ S, f e := by
    calc 3 = ∑ _ ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
      _ ≤ ∑ e ∈ S, f e := Finset.sum_le_sum hpos
  obtain ⟨k, hk⟩ := heven; omega

private theorem sum_card_three_eq_four_iff {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    (hcard : S.card = 3) (hpos : ∀ e ∈ S, 1 ≤ f e) :
    ∑ e ∈ S, f e = 4 ↔ (∀ e ∈ S, f e = 1 ∨ f e = 2) ∧ ∃! e, e ∈ S ∧ f e = 2 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard; rw [hS] at hpos ⊢
  have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  refine ⟨fun hsum ↦ ⟨fun e he ↦ ?_, ?_⟩, fun ⟨h12, e, ⟨heS, he2⟩, huniq⟩ ↦ ?_⟩
  · rcases (by simpa using he : e = a ∨ e = b ∨ e = c) with rfl | rfl | rfl <;> omega
  · rcases (by omega : f a = 2 ∨ f b = 2 ∨ f c = 2) with h2 | h2 | h2
    · exact ⟨a, ⟨by simp, h2⟩, fun e ⟨he, he2⟩ ↦ by
        rcases (by simpa using he : e = a ∨ e = b ∨ e = c) with rfl | rfl | rfl <;>
          first | rfl | omega⟩
    · exact ⟨b, ⟨by simp, h2⟩, fun e ⟨he, he2⟩ ↦ by
        rcases (by simpa using he : e = a ∨ e = b ∨ e = c) with rfl | rfl | rfl <;>
          first | rfl | omega⟩
    · exact ⟨c, ⟨by simp, h2⟩, fun e ⟨he, he2⟩ ↦ by
        rcases (by simpa using he : e = a ∨ e = b ∨ e = c) with rfl | rfl | rfl <;>
          first | rfl | omega⟩
  · have ha12 := h12 a (by simp); have hb12 := h12 b (by simp); have hc12 := h12 c (by simp)
    rcases (by simpa using heS : e = a ∨ e = b ∨ e = c) with rfl | rfl | rfl
    · have := hb12.resolve_right fun h ↦ hab (huniq b ⟨by simp, h⟩).symm
      have := hc12.resolve_right fun h ↦ hac (huniq c ⟨by simp, h⟩).symm; omega
    · have := ha12.resolve_right fun h ↦ hab (huniq a ⟨by simp, h⟩)
      have := hc12.resolve_right fun h ↦ hbc (huniq c ⟨by simp, h⟩).symm; omega
    · have := ha12.resolve_right fun h ↦ hac (huniq a ⟨by simp, h⟩)
      have := hb12.resolve_right fun h ↦ hbc (huniq b ⟨by simp, h⟩); omega

private theorem isPerfectMatching_iff_existsUnique_of_loopless [G.Loopless] {M : Set E(G)} :
    G.IsPerfectMatching M ↔ ∀ v : V(G), ∃! e : E(G), e ∈ M ∧ G.Inc e.1 v.1 := by
  refine ⟨fun hM v ↦ hM.existsUnique_inc v, fun h ↦ ?_⟩
  rw [isPerfectMatching_def, isMatching_def]
  exact ⟨⟨fun e _ x ↦ G.not_isLoopAt e.1 x, fun e he f hf hef x ⟨hex, hfx⟩ ↦
      hef ((h ⟨x, hex.vertex_mem⟩).unique ⟨he, hex⟩ ⟨hf, hfx⟩)⟩,
    fun v ↦ let ⟨e, he, _⟩ := h v; ⟨e, he.1, he.2⟩⟩

private theorem steffen_vertex_double_count [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) {L : List (Graph α β)} (hL : G.IsCycleCover L) :
    (∀ v ∈ V(G), (G.finite_incidenceSet v).toFinset.card = 3) ∧
      (∀ v ∈ (Set.toFinite V(G)).toFinset,
        4 ≤ ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e) ∧
      ∑ v ∈ (Set.toFinite V(G)).toFinset,
        ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e = 2 * cycleCoverLength L := by
  have hcard : ∀ v ∈ V(G), (G.finite_incidenceSet v).toFinset.card = 3 := fun v hv ↦ by
    rw [← Set.ncard_coe_finset, (G.finite_incidenceSet v).coe_toFinset,
      ← incidenceCount_def, hcub.incidenceCount_eq hv]
  refine ⟨hcard, fun v hv ↦ ?_, ?_⟩
  · have hvG := (Set.toFinite V(G)).mem_toFinset.mp hv
    exact four_le_sum_card_three (hcard v hvG)
      (fun e he ↦ hL.one_le_edgeDepth (((G.finite_incidenceSet v).mem_toFinset.mp he).edge_mem))
      (even_sum_incidenceSet_edgeDepth hL.1 hvG)
  · rw [G.sum_sum_incidenceSet_eq_two_mul_sum (edgeDepth L),
      ← cycleCoverLength_eq_sum_edgeDepth (fun C hC ↦ (hL.1 C hC).edgeSet_subset)
        (Set.toFinite E(G))]

private theorem four_mul_ncard_edgeSet_eq_iff_forall_sum_eq_four [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hcub : G.IsRegularOfDegree 3) {L : List (Graph α β)} (hL : G.IsCycleCover L) :
    4 * E(G).ncard = 3 * cycleCoverLength L ↔
      ∀ v ∈ V(G), ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e = 4 := by
  have hhand := three_mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet hcub
  obtain ⟨_, hv4, hdbl⟩ := steffen_vertex_double_count hcub hL
  let Vfin := (Set.toFinite V(G)).toFinset
  have hsum_const : ∑ _ ∈ Vfin, 4 = 4 * V(G).ncard := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
      (Set.toFinite V(G)).coe_toFinset]
  calc 4 * E(G).ncard = 3 * cycleCoverLength L
      ↔ ∑ _ ∈ Vfin, 4 = ∑ v ∈ Vfin,
          ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e := by rw [hsum_const, hdbl]; omega
    _ ↔ ∀ v ∈ Vfin, 4 = ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e :=
        Finset.sum_eq_sum_iff_of_le hv4
    _ ↔ ∀ v ∈ V(G), ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e = 4 := by
        simp only [Vfin, Set.Finite.mem_toFinset, eq_comm]

/-- **Steffen's $\frac{4}{3}$ Cycle-Cover Lower Bound**: for every cycle cover `L` of a finite
loopless $3$-regular multigraph `G`, `4 * E(G).ncard ≤ 3 * cycleCoverLength L`. -/
theorem four_mul_ncard_edgeSet_le_three_mul_cycleCoverLength [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) {L : List (Graph α β)} (hL : G.IsCycleCover L) :
    4 * E(G).ncard ≤ 3 * cycleCoverLength L := by
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  have hhand := three_mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet hcub
  obtain ⟨_, hv4, hdbl⟩ := steffen_vertex_double_count hcub hL
  have hsum4 : 4 * V(G).ncard ≤ 2 * cycleCoverLength L := by
    calc 4 * V(G).ncard = ∑ _ ∈ (Set.toFinite V(G)).toFinset, 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm,
            ← Set.ncard_coe_finset, (Set.toFinite V(G)).coe_toFinset]
      _ ≤ _ := Finset.sum_le_sum hv4
      _ = 2 * cycleCoverLength L := hdbl
  omega

/-- **Equality Characterization for Steffen's $\frac{4}{3}$ Bound**: `4 * E(G).ncard =
3 * cycleCoverLength L` holds iff the depth-$2$ edges form a perfect matching and every edge of `G`
has depth `1` or `2`. -/
theorem four_mul_ncard_edgeSet_eq_three_mul_cycleCoverLength_iff [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) {L : List (Graph α β)} (hL : G.IsCycleCover L) :
    4 * E(G).ncard = 3 * cycleCoverLength L ↔
      G.IsPerfectMatching {e : E(G) | edgeDepth L e.1 = 2} ∧
        ∀ e ∈ E(G), edgeDepth L e = 1 ∨ edgeDepth L e = 2 := by
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  obtain ⟨hcard_inc, _, _⟩ := steffen_vertex_double_count hcub hL
  rw [four_mul_ncard_edgeSet_eq_iff_forall_sum_eq_four hcub hL,
    isPerfectMatching_iff_existsUnique_of_loopless]
  refine ⟨fun hv ↦ ⟨fun ⟨v, hvG⟩ ↦ ?_, fun e he ↦ ?_⟩, fun ⟨hpm, h12⟩ v hvG ↦ ?_⟩
  · obtain ⟨_, b, ⟨hbS, hb2⟩, huniq⟩ := (sum_card_three_eq_four_iff (hcard_inc v hvG)
      (fun e he ↦ hL.one_le_edgeDepth
        (((G.finite_incidenceSet v).mem_toFinset.mp he).edge_mem))).mp (hv v hvG)
    have hbinc : G.Inc b v := (G.finite_incidenceSet v).mem_toFinset.mp hbS
    exact ⟨⟨b, hbinc.edge_mem⟩, ⟨hb2, hbinc⟩, fun f ⟨hf2, hfinc⟩ ↦ Subtype.ext
      (huniq f.1 ⟨(G.finite_incidenceSet v).mem_toFinset.mpr hfinc, hf2⟩)⟩
  · obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ((sum_card_three_eq_four_iff (hcard_inc x hxy.left_mem)
      (fun f hf ↦ hL.one_le_edgeDepth
        (((G.finite_incidenceSet x).mem_toFinset.mp hf).edge_mem))).mp
      (hv x hxy.left_mem)).1 e ((G.finite_incidenceSet x).mem_toFinset.mpr hxy.inc_left)
  · refine (sum_card_three_eq_four_iff (hcard_inc v hvG)
      (fun e he ↦ hL.one_le_edgeDepth
        (((G.finite_incidenceSet v).mem_toFinset.mp he).edge_mem))).mpr
      ⟨fun e he ↦ h12 e (((G.finite_incidenceSet v).mem_toFinset.mp he).edge_mem), ?_⟩
    obtain ⟨e, ⟨he2, heinc⟩, huniq⟩ := hpm ⟨v, hvG⟩
    exact ⟨e.1, ⟨(G.finite_incidenceSet v).mem_toFinset.mpr heinc, he2⟩, fun b ⟨hbS, hb2⟩ ↦
      congrArg Subtype.val (huniq ⟨b, ((G.finite_incidenceSet v).mem_toFinset.mp hbS).edge_mem⟩
        ⟨hb2, (G.finite_incidenceSet v).mem_toFinset.mp hbS⟩)⟩

private theorem isEven_restrict_symmDiff_isPerfectMatching [Finite E(G)] [G.Loopless]
    {M₁ M₂ : Set E(G)} (h₁ : G.IsPerfectMatching M₁) (h₂ : G.IsPerfectMatching M₂) :
    (G.restrict (Subtype.val '' symmDiff M₁ M₂)).IsEven := by
  rw [Set.image_symmDiff Subtype.val_injective M₁ M₂]
  have _ : Finite E(G.restrict (symmDiff (Subtype.val '' M₁) (Subtype.val '' M₂))) :=
    (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  rw [isEven_iff_forall_even_degree]; intro v hv
  have hdeg := degree_restrict_symmDiff_add (G := G) (Subtype.val '' M₁) (Subtype.val '' M₂) v
  have hd (M : Set E(G)) (hM : G.IsPerfectMatching M) :
      (G.restrict (Subtype.val '' M)).degree v = 1 := by
    have _ : (G.restrict (Subtype.val '' M)).Loopless := Loopless.anti restrict_le
    rw [(G.restrict _).degree_eq_incidenceCount, incidenceCount_def]
    have hinc : (G.restrict (Subtype.val '' M)).incidenceSet v =
        G.incidenceSet v ∩ Subtype.val '' M := by ext e; simp [restrict_inc]
    rw [hinc]; exact hM.ncard_incidenceSet_inter ⟨v, hv⟩
  rw [hd M₁ h₁, hd M₂ h₂] at hdeg
  exact ⟨(1 + 1 - 2 * ((G.incidenceSet v ∩ (Subtype.val '' M₁ ∩ Subtype.val '' M₂)).ncard +
    (G.loopSet v ∩ (Subtype.val '' M₁ ∩ Subtype.val '' M₂)).ncard)) / 2, by omega⟩

private theorem edgeDepth_ofFn {k : ℕ} (Z : Fin k → Graph α β) (e : β) :
    edgeDepth (List.ofFn Z) e = {i : Fin k | e ∈ E(Z i)}.ncard := by
  classical
  rw [edgeDepth_def, List.map_ofFn, List.sum_ofFn]; dsimp only [Function.comp_def]
  have hsum : (∑ i : Fin k, E(Z i).indicator (fun _ ↦ (1 : ℕ)) e) =
      ∑ i : Fin k, if e ∈ E(Z i) then 1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : e ∈ E(Z i) <;> simp [h]
  rw [hsum, Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)

private theorem exists_of_three_mul_shortestKCycleCoverLength_eq {k m : ℕ}
    (h : 3 * G.shortestKCycleCoverLength k = (m : ℕ∞)) :
    ∃ L, G.IsCycleCover L ∧ L.length ≤ k ∧ 3 * cycleCoverLength L = m := by
  let S : Set ℕ := {d : ℕ | ∃ L, G.IsCycleCover L ∧ L.length ≤ k ∧ cycleCoverLength L = d}
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hset_emp : {n : ℕ∞ | ∃ L, (G.IsCycleCover L ∧ L.length ≤ k) ∧
        (cycleCoverLength L : ℕ∞) = n} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨L, ⟨hL, hk⟩, _⟩ ↦ by
        have hmS : cycleCoverLength L ∈ S := ⟨L, hL, hk, rfl⟩; rw [hemp] at hmS; exact hmS
    rw [shortestKCycleCoverLength_def, hset_emp, sInf_empty] at h
    exact ENat.natCast_ne_top m h.symm
  let d₀ : ℕ := sInf S
  obtain ⟨L, hL, hk, hd⟩ : d₀ ∈ S := Nat.sInf_mem hSne
  have hsInf : G.shortestKCycleCoverLength k = (d₀ : ℕ∞) := le_antisymm
    (hd ▸ G.shortestKCycleCoverLength_le hL hk)
    (by rw [shortestKCycleCoverLength_def, le_sInf_iff]
        rintro _ ⟨L', ⟨hL', hk'⟩, rfl⟩
        exact Nat.cast_le.mpr (Nat.sInf_le (s := S) ⟨L', hL', hk', rfl⟩))
  rw [hsInf, ← hd] at h
  exact ⟨L, hL, hk, Nat.cast_inj.mp (by simpa using h : ((3 * cycleCoverLength L : ℕ) : ℕ∞) = m)⟩

private theorem steffen_four_matching_forward [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (hcov : G.IsCoverableByPerfectMatchings 4) :
    3 * G.shortestKCycleCoverLength 4 = (4 * E(G).ncard : ℕ∞) := by
  classical
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  cases nonempty_fintype E(G)
  obtain ⟨M, hM, hMcov⟩ := hcov
  let c : E(G) → ℕ := fun e ↦ {r : Fin 4 | e ∈ M r}.ncard
  have hc_pos : ∀ e : E(G), 1 ≤ c e := fun e ↦
    let ⟨r, hr⟩ := mem_iUnion.mp (hMcov.symm ▸ mem_univ e)
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr⟩
  have hv_sum : ∀ v : V(G),
      ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 v.1), c e = 4 := fun v ↦ by
    have hc_eq : ∀ e : E(G), c e = ∑ r : Fin 4, if e ∈ M r then 1 else 0 := fun e ↦ by
      rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)
    simp_rw [hc_eq]; rw [Finset.sum_comm]
    have hr1 : ∀ r : Fin 4, (∑ x ∈ Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 v.1),
        if x ∈ M r then 1 else 0) = 1 := fun r ↦ by
      obtain ⟨e₀, ⟨he₀M, he₀inc⟩, huniq⟩ := (hM r).existsUnique_inc v
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
      exact Finset.card_eq_one.mpr ⟨e₀, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀inc, he₀M⟩, fun f hf ↦
          let ⟨_, hfinc, hfM⟩ := Finset.mem_filter.mp hf; huniq f ⟨hfM, hfinc⟩⟩⟩
    simp [hr1]
  have hcard3 : ∀ v : V(G),
      (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1).card = 3 := fun v ↦ by
    rw [← Set.ncard_coe_finset]
    calc (↑(Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v.1) : Set E(G)).ncard
        = (G.incidenceSet v.1 ∩ E(G)).ncard :=
          (congrArg Set.ncard (Set.ext fun _ ↦ by simp)).trans
            (Set.ncard_subtype (· ∈ E(G)) (G.incidenceSet v.1))
      _ = 3 := by rw [inter_eq_left.mpr (G.incidenceSet_subset_edgeSet v.1),
                    ← incidenceCount_def, hcub.incidenceCount_eq v.2]
  let Mstar : Set E(G) := {e : E(G) | c e = 2}
  have hMstar : G.IsPerfectMatching Mstar := isPerfectMatching_iff_existsUnique_of_loopless.mpr
    fun v ↦ let ⟨_, e₀, ⟨he₀S, he₀2⟩, huniq⟩ :=
      (sum_card_three_eq_four_iff (hcard3 v) (fun e _ ↦ hc_pos e)).mp (hv_sum v)
    ⟨e₀, ⟨he₀2, (Finset.mem_filter.mp he₀S).2⟩, fun f ⟨hf2, hfinc⟩ ↦
      huniq f ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinc⟩, hf2⟩⟩
  have hc12 : ∀ e : E(G), c e = 1 ∨ c e = 2 := fun e ↦
    let ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    ((sum_card_three_eq_four_iff (hcard3 ⟨x, hxy.left_mem⟩)
      (fun f _ ↦ hc_pos f)).mp (hv_sum ⟨x, hxy.left_mem⟩)).1 e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.inc_left⟩)
  let Z : Fin 4 → Graph α β :=
    fun r ↦ G.cycleSubgraphOfEdgeSet (Subtype.val '' symmDiff (M r) Mstar)
  have hZcyc : ∀ r, G.IsPositiveEvenSubgraph (Z r) := fun r ↦
    isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet
      (isEven_restrict_symmDiff_isPerfectMatching (hM r) hMstar)
  have hZedge : ∀ r, E(Z r) = Subtype.val '' symmDiff (M r) Mstar := fun r ↦
    edgeSet_cycleSubgraphOfEdgeSet_of_subset (by rintro _ ⟨e, _, rfl⟩; exact e.2)
  let L := List.ofFn Z
  have hdepth : ∀ e : E(G), edgeDepth L e.1 = if e ∈ Mstar then 2 else 1 := fun e ↦ by
    rw [edgeDepth_ofFn]
    have hmem : ∀ r : Fin 4, e.1 ∈ E(Z r) ↔ e ∈ symmDiff (M r) Mstar := fun r ↦ by
      rw [hZedge r]; exact Subtype.val_injective.mem_set_image
    simp_rw [hmem]
    by_cases heM : e ∈ Mstar
    · simp only [heM, ↓reduceIte]
      have heq : {r : Fin 4 | e ∈ symmDiff (M r) Mstar} = {r : Fin 4 | e ∈ M r}ᶜ := by
        ext r; simp [mem_symmDiff, heM]
      have hadd := Set.ncard_add_ncard_compl {r : Fin 4 | e ∈ M r}
      have hc2 : {r : Fin 4 | e ∈ M r}.ncard = 2 := heM
      rw [heq]; simp only [Nat.card_fin] at hadd; omega
    · simp only [heM, ↓reduceIte]
      have heq : {r : Fin 4 | e ∈ symmDiff (M r) Mstar} = {r : Fin 4 | e ∈ M r} := by
        ext r; simp [mem_symmDiff, heM]
      exact heq ▸ (hc12 e).resolve_right heM
  have hLcov : G.IsCycleCover L := by
    refine ⟨fun C hC ↦ let ⟨r, hr⟩ := List.mem_ofFn.mp hC; hr ▸ hZcyc r, fun b hb ↦ ?_⟩
    have hpos : 1 ≤ edgeDepth L b := by
      have hd := hdepth ⟨b, hb⟩
      by_cases hMb : (⟨b, hb⟩ : E(G)) ∈ Mstar <;> simp only [hMb, ↓reduceIte] at hd <;> omega
    by_contra hno; push Not at hno
    have hemp : {r : Fin 4 | b ∈ E(Z r)} = ∅ :=
      eq_empty_of_forall_notMem fun r hr ↦ hno (Z r) (List.mem_ofFn.mpr ⟨r, rfl⟩) hr
    rw [edgeDepth_ofFn, hemp, ncard_empty] at hpos; omega
  have hLlen : 3 * cycleCoverLength L = 4 * E(G).ncard :=
    ((G.four_mul_ncard_edgeSet_eq_three_mul_cycleCoverLength_iff hcub hLcov).mpr
      ⟨by
         convert hMstar using 1; ext e
         rw [mem_ofPred_eq, hdepth e]; split_ifs with h <;> simp [h],
       fun b hb ↦ by
         have hd := hdepth ⟨b, hb⟩
         by_cases hMb : (⟨b, hb⟩ : E(G)) ∈ Mstar <;> simp only [hMb, ↓reduceIte] at hd
         exacts [.inr hd, .inl hd]⟩).symm
  apply le_antisymm
  · calc 3 * G.shortestKCycleCoverLength 4 ≤ 3 * (cycleCoverLength L : ℕ∞) := by
          gcongr; exact G.shortestKCycleCoverLength_le hLcov (by simp [L])
      _ = (4 * E(G).ncard : ℕ∞) := by exact_mod_cast hLlen
  · obtain ⟨L', hL', hL'eq⟩ := exists_isCycleCover_eq_shortestCycleCoverLength ⟨L, hLcov⟩
    have hlb : (4 * E(G).ncard : ℕ∞) ≤ 3 * (G.shortestCycleCoverLength : ℕ∞) := by
      have hnat := G.four_mul_ncard_edgeSet_le_three_mul_cycleCoverLength hcub hL'
      rw [hL'eq] at hnat; exact_mod_cast hnat
    refine hlb.trans ?_; gcongr
    exact G.cast_shortestCycleCoverLength_le_shortestKCycleCoverLength 4

private theorem steffen_four_matching_backward [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3)
    (h4 : 3 * G.shortestKCycleCoverLength 4 = (4 * E(G).ncard : ℕ∞)) :
    G.IsCoverableByPerfectMatchings 4 := by
  classical
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  obtain ⟨L₀, hL₀, hL₀len, hL₀eq⟩ := exists_of_three_mul_shortestKCycleCoverLength_eq h4
  let L₁ := L₀ ++ List.replicate (4 - L₀.length) ⊥
  have hL₁len : L₁.length = 4 := by rw [List.length_append, List.length_replicate]; omega
  have hL₁cov : G.IsCycleCover L₁ :=
    ⟨fun C hC ↦ (List.mem_append.mp hC).elim (hL₀.1 C)
      (fun h2 ↦ List.eq_of_mem_replicate h2 ▸ G.isPositiveEvenSubgraph_bot),
     fun e he ↦ let ⟨C, hC, heC⟩ := hL₀.2 e he; ⟨C, List.mem_append_left _ hC, heC⟩⟩
  have hL₁ccl : cycleCoverLength L₁ = cycleCoverLength L₀ := by
    simp [L₁, cycleCoverLength_def, List.map_append]
  let Z : Fin 4 → Graph α β := fun r ↦ L₁[r.1]'(by omega)
  have hofFn : List.ofFn Z = L₁ := List.ext_getElem (by simp [hL₁len])
    fun i hi _ ↦ match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hZcyc : ∀ r, G.IsPositiveEvenSubgraph (Z r) :=
    fun r ↦ hL₁cov.1 (Z r) (hofFn ▸ List.mem_ofFn.mpr ⟨r, rfl⟩)
  have h4eq : 4 * E(G).ncard = 3 * cycleCoverLength (List.ofFn Z) := by rw [hofFn, hL₁ccl, hL₀eq]
  obtain ⟨hMstar, h12⟩ :=
    (G.four_mul_ncard_edgeSet_eq_three_mul_cycleCoverLength_iff hcub (hofFn ▸ hL₁cov)).mp h4eq
  let Mstar : Set E(G) := {e : E(G) | edgeDepth (List.ofFn Z) e.1 = 2}
  let M : Fin 4 → Set E(G) := fun r ↦ symmDiff {e : E(G) | e.1 ∈ E(Z r)} Mstar
  refine ⟨M, fun r ↦ isPerfectMatching_iff_existsUnique_of_loopless.mpr fun v ↦ ?_, ?_⟩
  · let d : Fin 4 → ℕ := fun s ↦ (G.restrict E(Z s)).degree v.1
    have hd_ncard : ∀ s : Fin 4, {e : E(G) | e.1 ∈ E(Z s) ∧ G.Inc e.1 v.1}.ncard = d s := fun s ↦ by
      have _ : (G.restrict E(Z s)).Loopless := Loopless.anti restrict_le
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      change _ = (G.restrict E(Z s)).degree v.1
      rw [(G.restrict E(Z s)).degree_eq_incidenceCount, incidenceCount_def]
      refine congrArg Set.ncard (Set.ext fun b ↦ ?_)
      simp only [mem_image, mem_ofPred_eq, mem_incidenceSet, restrict_inc]
      exact ⟨fun ⟨e, ⟨heZ, heinc⟩, hval⟩ ↦ hval ▸ ⟨heinc, heZ⟩,
        fun ⟨hbinc, hbZ⟩ ↦ ⟨⟨b, hbinc.edge_mem⟩, ⟨hbZ, hbinc⟩, rfl⟩⟩
    have hd_even : ∀ s : Fin 4, Even (d s) := fun s ↦ by
      have _ : Finite E(G.restrict E(Z s)) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
      exact ((G.restrict E(Z s)).isEven_iff_forall_even_degree.mp
        (hZcyc s).isEven_restrict) v.1 v.2
    have hd_sum : ∑ s : Fin 4, d s = 4 := by
      rw [← List.sum_ofFn]
      have hmap : List.ofFn d = (List.ofFn Z).map fun C ↦ (G.restrict E(C)).degree v.1 := by
        rw [List.map_ofFn]; rfl
      rw [hmap, ← sum_incidenceSet_edgeDepth_eq (hofFn ▸ hL₁cov.1) v.1]
      exact (four_mul_ncard_edgeSet_eq_iff_forall_sum_eq_four hcub (hofFn ▸ hL₁cov)).mp h4eq v.1 v.2
    obtain ⟨m_v, ⟨hm_M, hm_inc⟩, hm_uniq⟩ := hMstar.existsUnique_inc v
    obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp (by rw [← edgeDepth_ofFn]; exact hm_M)
    have ha_ge : 2 ≤ d a := by
      have h1 : 1 ≤ d a := hd_ncard a ▸ (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨m_v, (hpair.symm ▸ mem_insert a {b} : a ∈ {s | m_v.1 ∈ E(Z s)}), hm_inc⟩
      obtain ⟨k, hk⟩ := hd_even a; omega
    have hb_ge : 2 ≤ d b := by
      have h1 : 1 ≤ d b := hd_ncard b ▸ (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨m_v, (hpair.symm ▸ mem_insert_of_mem a (mem_singleton b) : b ∈ {s | m_v.1 ∈ E(Z s)}),
          hm_inc⟩
      obtain ⟨k, hk⟩ := hd_even b; omega
    have hsum_ab := Finset.sum_add_sum_compl ({a, b} : Finset (Fin 4)) d
    rw [Finset.sum_pair hab, hd_sum] at hsum_ab
    have hcompl_zero : ∀ s ∉ ({a, b} : Finset (Fin 4)), d s = 0 := fun s hs ↦ by
      have hle := Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_compl.mpr hs)
      omega
    let IZ : Set E(G) := {e : E(G) | e.1 ∈ E(Z r) ∧ G.Inc e.1 v.1}
    have hM_inc : {e : E(G) | e ∈ M r ∧ G.Inc e.1 v.1} = symmDiff IZ {m_v} := by
      ext e; simp only [M, IZ, mem_ofPred_eq, mem_symmDiff, mem_singleton_iff]
      exact ⟨fun ⟨h1, hinc⟩ ↦ h1.elim
          (fun ⟨heZ, hnM⟩ ↦ .inl ⟨⟨heZ, hinc⟩, fun hem ↦ hnM (hem ▸ hm_M)⟩)
          (fun ⟨heM, hnZ⟩ ↦ .inr ⟨hm_uniq e ⟨heM, hinc⟩, fun ⟨heZ, _⟩ ↦ hnZ heZ⟩),
        fun h1 ↦ h1.elim
          (fun ⟨⟨heZ, hinc⟩, hne⟩ ↦ ⟨.inl ⟨heZ, fun heM ↦ hne (hm_uniq e ⟨heM, hinc⟩)⟩, hinc⟩)
          (fun ⟨hrfl, hnIZ⟩ ↦ ⟨.inr ⟨hrfl ▸ hm_M, fun heZ ↦
            hnIZ ⟨hrfl ▸ heZ, hrfl ▸ hm_inc⟩⟩, hrfl ▸ hm_inc⟩)⟩
    have hncard1 : {e : E(G) | e ∈ M r ∧ G.Inc e.1 v.1}.ncard = 1 := by
      rw [hM_inc]
      by_cases hrab : r ∈ ({a, b} : Finset (Fin 4))
      · have hmIZ : m_v ∈ IZ :=
          ⟨(hpair ▸ (by simpa using hrab : r ∈ ({a, b} : Set (Fin 4))) : r ∈ {s | m_v.1 ∈ E(Z s)}),
            hm_inc⟩
        have hdr2 : IZ.ncard = 2 := by
          rw [hd_ncard r]
          rcases Finset.mem_insert.mp hrab with rfl | hrb
          · omega
          · obtain rfl := Finset.mem_singleton.mp hrb; omega
        have hadd := Set.ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hmIZ)
          (Set.toFinite IZ)
        rw [symmDiff_of_ge (singleton_subset_iff.mpr hmIZ)]
        rw [ncard_singleton, hdr2] at hadd; omega
      · have hemp : IZ = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite IZ)).mp
          (by rw [hd_ncard r]; exact hcompl_zero r hrab)
        rw [hemp, bot_eq_empty.symm, bot_symmDiff, ncard_singleton]
    obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp hncard1
    have he₀_mem : e₀ ∈ {e : E(G) | e ∈ M r ∧ G.Inc e.1 v.1} := he₀ ▸ mem_singleton e₀
    exact ⟨e₀, he₀_mem, fun f hf ↦ mem_singleton_iff.mp (he₀ ▸ hf)⟩
  · ext e; simp only [mem_iUnion, mem_univ, iff_true, M, mem_symmDiff, mem_ofPred_eq]
    by_cases heM : e ∈ Mstar
    · have hc2 : {r : Fin 4 | e.1 ∈ E(Z r)}.ncard = 2 := by rw [← edgeDepth_ofFn]; exact heM
      have hcompl : {r : Fin 4 | e.1 ∈ E(Z r)}ᶜ.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hadd := Set.ncard_add_ncard_compl {r : Fin 4 | e.1 ∈ E(Z r)}
        simp only [Nat.card_fin] at hadd; omega
      obtain ⟨r, hr⟩ := hcompl; exact ⟨r, .inr ⟨heM, hr⟩⟩
    · have hc1 : {r : Fin 4 | e.1 ∈ E(Z r)}.ncard = 1 := by
        rw [← edgeDepth_ofFn]; exact (h12 e.1 e.2).resolve_right heM
      obtain ⟨r, hr⟩ :=
        (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < {r | e.1 ∈ E(Z r)}.ncard)
      exact ⟨r, .inl ⟨hr, heM⟩⟩

/-- **Steffen's $4$-Perfect-Matching Cover Theorem**: a finite loopless $3$-regular multigraph `G`
is coverable by $4$ perfect matchings iff
`3 * G.shortestKCycleCoverLength 4 = (4 * E(G).ncard : ℕ∞)`. -/
theorem isCoverableByPerfectMatchings_four_iff_shortestKCycleCoverLength
    [Finite V(G)] [G.Loopless] (hcub : G.IsRegularOfDegree 3) :
    G.IsCoverableByPerfectMatchings 4 ↔
      3 * G.shortestKCycleCoverLength 4 = (4 * E(G).ncard : ℕ∞) :=
  ⟨steffen_four_matching_forward hcub, steffen_four_matching_backward hcub⟩

/-- Every finite loopless $3$-regular multigraph coverable by $4$ perfect matchings has shortest
cycle cover length satisfying `3 * G.shortestCycleCoverLength = 4 * E(G).ncard`. -/
theorem IsCoverableByPerfectMatchings.three_mul_shortestCycleCoverLength_eq
    [Finite V(G)] [G.Loopless] (hcub : G.IsRegularOfDegree 3)
    (hcov : G.IsCoverableByPerfectMatchings 4) :
    3 * G.shortestCycleCoverLength = 4 * E(G).ncard := by
  have h4 := (G.isCoverableByPerfectMatchings_four_iff_shortestKCycleCoverLength hcub).mp hcov
  obtain ⟨L, hL, _, _⟩ := exists_of_three_mul_shortestKCycleCoverLength_eq h4
  obtain ⟨L', hL', hL'eq⟩ := exists_isCycleCover_eq_shortestCycleCoverLength ⟨L, hL⟩
  have hlb := G.four_mul_ncard_edgeSet_le_three_mul_cycleCoverLength hcub hL'
  rw [hL'eq] at hlb
  have hub : ((3 * G.shortestCycleCoverLength : ℕ) : ℕ∞) ≤ (4 * E(G).ncard : ℕ∞) := by
    push_cast; rw [← h4]; gcongr
    exact G.cast_shortestCycleCoverLength_le_shortestKCycleCoverLength 4
  have hub_nat : 3 * G.shortestCycleCoverLength ≤ 4 * E(G).ncard := Nat.cast_le.mp hub
  omega

end SteffenFourMatching

end Graph
