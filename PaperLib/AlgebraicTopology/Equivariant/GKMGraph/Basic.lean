/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Abstract GKM Graphs with Legs, Subgraph Lattices, and Connection Uniqueness

This module develops the combinatorial and linear-algebraic foundation of abstract
Goresky–Kottwitz–MacPherson (GKM) graphs allowing semi-edges (legs), extending the Guillemin–Zara
connection/axial-function formalism to graphs with outgoing half-lines following Kuroki and Uma:

1. **Terminal vertices and generalized graph connectivity (`PaperLib.SemiEdgeGraph.term`,
   `PaperLib.SemiEdgeGraph.Connected`)**: terminal endpoint `G.term d = G.inc (G.mate d)` of a
   dart, underlying simple-graph connectivity, and edge-walk induction along non-semi-edge darts.
2. **Subgraphs with legs (`PaperLib.SemiEdgeGraph.LegSubgraph`)**: vertex-dart subgraphs closed
   under initial incidence (allowing ordinary darts whose mates are omitted to become legs in the
   subgraph), complete lattice structure under componentwise inclusion, vertex dart neighborhoods
   `PaperLib.SemiEdgeGraph.LegSubgraph.dartSetAt`, internal edges
   `PaperLib.SemiEdgeGraph.LegSubgraph.IsEdge` versus legs
   `PaperLib.SemiEdgeGraph.LegSubgraph.IsLeg`, canonical realization
   `PaperLib.SemiEdgeGraph.LegSubgraph.toSemiEdgeGraph`, subgraph regularity, and subgraph
   connectivity with edge induction.
3. **Connections, axial functions, and GKM graphs (`PaperLib.SemiEdgeGraph.Connection`,
   `PaperLib.SemiEdgeGraph.IsPairwiseIndependent`, `PaperLib.SemiEdgeGraph.IsThreeIndependent`,
   `PaperLib.SemiEdgeGraph.IsAxialFunction`, `PaperLib.SemiEdgeGraph.GKMGraph`)**: parallel
   transport equivalences along non-semi-edge darts, connection-closed subgraphs and connection
   restriction, pairwise and triple linear independence of incident dart weights, looplessness of
   graphs carrying an axial function over a nontrivial commutative ring, uniqueness of connections
   under `3`-independence, and an explicit connected `2`-valent GKM graph witness with two legs
   over `ℤ`.

## Main definitions

* `PaperLib.SemiEdgeGraph.term`, `PaperLib.SemiEdgeGraph.Connected`
* `PaperLib.SemiEdgeGraph.LegSubgraph`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.instCompleteLattice`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.dartSetAt`, `PaperLib.SemiEdgeGraph.LegSubgraph.IsEdge`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.IsLeg`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.toSemiEdgeGraph`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.IsRegularOfDegree`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.Connected`
* `PaperLib.SemiEdgeGraph.Connection`, `PaperLib.SemiEdgeGraph.LegSubgraph.IsConnClosed`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.restrictConnection`
* `PaperLib.SemiEdgeGraph.IsPairwiseIndependent`, `PaperLib.SemiEdgeGraph.IsThreeIndependent`,
  `PaperLib.SemiEdgeGraph.IsAxialFunction`, `PaperLib.SemiEdgeGraph.GKMGraph`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.toGKMGraph`,
  `PaperLib.SemiEdgeGraph.twoValentLegWitness`

## Main results

* `PaperLib.SemiEdgeGraph.Connected.induction_on_edges`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.Connected.induction_on_edges`
* `PaperLib.SemiEdgeGraph.LegSubgraph.eq_bot_iff_verts_eq_empty`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.ne_bot_iff_verts_nonempty`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.iInf_eq_bot_iff`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.biInf_eq_bot_iff`
* `PaperLib.SemiEdgeGraph.LegSubgraph.restrictIsAxialFunction`
* `PaperLib.SemiEdgeGraph.IsAxialFunction.loopless`,
  `PaperLib.SemiEdgeGraph.Connection.eq_of_isThreeIndependent`
* `PaperLib.SemiEdgeGraph.connected_twoValentLegWitness`,
  `PaperLib.SemiEdgeGraph.isRegularOfDegree_twoValentLegWitness`,
  `PaperLib.SemiEdgeGraph.isThreeIndependent_twoValentLegWitness`,
  `PaperLib.SemiEdgeGraph.not_noSemiEdges_twoValentLegWitness`

## References

* Goresky, M., Kottwitz, R., & MacPherson, R. (1998). Equivariant cohomology, Koszul duality, and
  the localization theorem. *Inventiones mathematicae*, 131(1), 25–83.
  DOI: `10.1007/s002220050197`.
* Guillemin, V. W., & Sternberg, S. (1999). *Supersymmetry and Equivariant de Rham Theory*.
  Springer. DOI: `10.1007/978-3-662-03992-2`.
* Guillemin, V., & Zara, C. (2001). 1-skeleta, Betti numbers, and equivariant cohomology. *Duke
  Mathematical Journal*, 107(2), 283–349. DOI: `10.1215/s0012-7094-01-10724-2`.
* Kuroki, S., & Uma, V. (2024). GKM graph locally modeled by $T^n \times S^1$-action on
  $T^*\mathbb{C}^n$ and its graph equivariant cohomology. *Torus Actions in Topology and
  Combinatorics*. DOI: `10.1007/978-3-031-57204-3_11`.
-/

public section

namespace PaperLib

universe u v w z

namespace SemiEdgeGraph

/-! ### 1. Terminal vertices and generalized graph connectivity -/

section Connectivity

variable {V : Type u} {D : Type v}

/-- The terminal vertex `G.inc (G.mate d)` of a dart `d` in a generalized graph `G`. -/
@[expose] def term (G : SemiEdgeGraph V D) (d : D) : V := G.inc (G.mate d)

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.term`. -/
theorem term_def (G : SemiEdgeGraph V D) (d : D) : G.term d = G.inc (G.mate d) := rfl

/-- The terminal vertex of `G.mate d` is the initial vertex of `d`. -/
@[simp, grind =] theorem term_mate (G : SemiEdgeGraph V D) (d : D) :
    G.term (G.mate d) = G.inc d := by rw [term_def, G.mate_mate]

/-- For a semi-edge `d`, its terminal vertex coincides with its initial vertex. -/
theorem term_eq_inc_of_isSemiEdge {G : SemiEdgeGraph V D} {d : D} (h : G.IsSemiEdge d) :
    G.term d = G.inc d := by rw [term_def, isSemiEdge_iff.mp h]

/-- A dart is ordinary if and only if its terminal and initial vertices are distinct. -/
theorem isOrdinaryDart_iff_term_ne_inc {G : SemiEdgeGraph V D} {d : D} :
    G.IsOrdinaryDart d ↔ G.term d ≠ G.inc d := Iff.rfl

/-- Connectivity of a generalized graph `G`, defined as connectivity of `G.toSimpleGraph`. -/
@[expose] def Connected (G : SemiEdgeGraph V D) : Prop := G.toSimpleGraph.Connected

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.Connected`. -/
theorem connected_def (G : SemiEdgeGraph V D) : G.Connected = G.toSimpleGraph.Connected := rfl

/-- `G` is connected if and only if `G.toSimpleGraph` is connected. -/
@[simp, grind =] theorem connected_iff {G : SemiEdgeGraph V D} :
    G.Connected ↔ G.toSimpleGraph.Connected := Iff.rfl

/-- A connected generalized graph has at least one vertex. -/
theorem Connected.nonempty {G : SemiEdgeGraph V D} (hG : G.Connected) : Nonempty V :=
  SimpleGraph.Connected.nonempty hG

/-- The underlying simple graph of a connected generalized graph is preconnected. -/
theorem Connected.preconnected {G : SemiEdgeGraph V D} (hG : G.Connected) :
    G.toSimpleGraph.Preconnected := SimpleGraph.Connected.preconnected hG

/-- Every generalized graph on a nonempty subsingleton vertex type is connected. -/
theorem connected_of_subsingleton {G : SemiEdgeGraph V D} [Nonempty V] [Subsingleton V] :
    G.Connected := SimpleGraph.Connected.of_subsingleton

/-- Edge-walk induction on a connected generalized graph: if `P` holds at some vertex `p` and is
preserved along every non-semi-edge dart from `G.inc e` to `G.term e`, then `P` holds everywhere. -/
theorem Connected.induction_on_edges {G : SemiEdgeGraph V D} (hG : G.Connected) {P : V → Prop}
    {p : V} (hp : P p) (hstep : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → P (G.inc e) → P (G.term e))
    (q : V) : P q := by
  obtain ⟨w⟩ := hG.preconnected p q
  induction w with
  | nil => exact hp
  | @cons u v _ hadj _ ih =>
    obtain ⟨hne, e, heu, hev⟩ := toSimpleGraph_adj.mp hadj
    have hns : ¬ G.IsSemiEdge e := fun hs ↦ by
      rw [← heu, ← hev, isSemiEdge_iff.mp hs] at hne; exact hne rfl
    exact ih (hev ▸ hstep hns (heu.symm ▸ hp))

end Connectivity

/-! ### 2. Subgraphs with legs and their complete lattice -/

/-- A subgraph with legs of a generalized graph `G`, consisting of a vertex subset `verts`, a dart
subset `darts`, and closure under initial incidence `G.inc`. When `d ∈ darts` has
`G.mate d ∉ darts`, `d` becomes a leg in `H.toSemiEdgeGraph`. -/
@[ext]
structure LegSubgraph {V : Type u} {D : Type v} (G : SemiEdgeGraph V D) where
  /-- The subset of vertices belonging to the subgraph. -/
  verts : Set V
  /-- The subset of darts belonging to the subgraph. -/
  darts : Set D
  /-- Every dart in the subgraph is incident to a vertex in the subgraph. -/
  inc_mem : ∀ ⦃d : D⦄, d ∈ darts → G.inc d ∈ verts

namespace LegSubgraph

section Lattice

variable {V : Type u} {D : Type v} {G : SemiEdgeGraph V D}

/-- Componentwise inclusion ordering on `LegSubgraph G`. -/
@[expose, instance_reducible]
def instLE (G : SemiEdgeGraph V D) : LE (LegSubgraph G) where
  le H₁ H₂ := H₁.verts ⊆ H₂.verts ∧ H₁.darts ⊆ H₂.darts

attribute [instance] instLE

/-- Inclusion of leg subgraphs holds if and only if both vertex and dart sets are included. -/
theorem le_iff {H₁ H₂ : LegSubgraph G} :
    H₁ ≤ H₂ ↔ H₁.verts ⊆ H₂.verts ∧ H₁.darts ⊆ H₂.darts := Iff.rfl

/-- Partial order on `LegSubgraph G` by componentwise subset inclusion. -/
@[expose, instance_reducible]
def instPartialOrder (G : SemiEdgeGraph V D) : PartialOrder (LegSubgraph G) where
  le := (· ≤ ·)
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    LegSubgraph.ext (Set.Subset.antisymm h₁₂.1 h₂₁.1) (Set.Subset.antisymm h₁₂.2 h₂₁.2)

attribute [instance] instPartialOrder

/-- Complete lattice structure on `LegSubgraph G` in which all joins and meets are computed
componentwise on `verts` and `darts`. -/
@[expose, instance_reducible]
def instCompleteLattice (G : SemiEdgeGraph V D) : CompleteLattice (LegSubgraph G) where
  __ := instPartialOrder G
  bot := ⟨∅, ∅, fun _ hd ↦ False.elim hd⟩
  bot_le _ := ⟨Set.empty_subset _, Set.empty_subset _⟩
  top := ⟨Set.univ, Set.univ, fun _ _ ↦ Set.mem_univ _⟩
  le_top _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  sup H₁ H₂ := ⟨H₁.verts ∪ H₂.verts, H₁.darts ∪ H₂.darts,
    fun _ hd ↦ hd.elim (fun h ↦ Or.inl (H₁.inc_mem h)) (fun h ↦ Or.inr (H₂.inc_mem h))⟩
  le_sup_left _ _ := ⟨Set.subset_union_left, Set.subset_union_left⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, Set.subset_union_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.union_subset h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩
  inf H₁ H₂ := ⟨H₁.verts ∩ H₂.verts, H₁.darts ∩ H₂.darts,
    fun _ hd ↦ ⟨H₁.inc_mem hd.1, H₂.inc_mem hd.2⟩⟩
  inf_le_left _ _ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩
  sSup S := ⟨⋃ H ∈ S, H.verts, ⋃ H ∈ S, H.darts, fun _ hd ↦
    let ⟨H, hH, hdH⟩ := Set.mem_iUnion₂.mp hd; Set.mem_iUnion₂.mpr ⟨H, hH, H.inc_mem hdH⟩⟩
  isLUB_sSup _ := ⟨fun _ hH ↦ ⟨Set.subset_biUnion_of_mem hH, Set.subset_biUnion_of_mem hH⟩,
    fun _ hU ↦ ⟨Set.iUnion₂_subset fun _ hH ↦ (hU hH).1, Set.iUnion₂_subset fun _ hH ↦ (hU hH).2⟩⟩
  sInf S := ⟨⋂ H ∈ S, H.verts, ⋂ H ∈ S, H.darts,
    fun _ hd ↦ Set.mem_iInter₂.mpr fun H hH ↦ H.inc_mem (Set.mem_iInter₂.mp hd H hH)⟩
  isGLB_sInf _ := ⟨fun _ hH ↦ ⟨Set.biInter_subset_of_mem hH, Set.biInter_subset_of_mem hH⟩,
    fun _ hL ↦ ⟨Set.subset_iInter₂ fun _ hH ↦ (hL hH).1, Set.subset_iInter₂ fun _ hH ↦ (hL hH).2⟩⟩

attribute [instance] instCompleteLattice

/-- The bottom leg subgraph has empty vertex set. -/
@[simp] theorem verts_bot : (⊥ : LegSubgraph G).verts = ∅ := rfl

/-- The bottom leg subgraph has empty dart set. -/
@[simp] theorem darts_bot : (⊥ : LegSubgraph G).darts = ∅ := rfl

/-- The top leg subgraph contains all vertices. -/
@[simp] theorem verts_top : (⊤ : LegSubgraph G).verts = Set.univ := rfl

/-- The top leg subgraph contains all darts. -/
@[simp] theorem darts_top : (⊤ : LegSubgraph G).darts = Set.univ := rfl

/-- Vertex set of the binary join of two leg subgraphs. -/
@[simp] theorem verts_sup (H₁ H₂ : LegSubgraph G) : (H₁ ⊔ H₂).verts = H₁.verts ∪ H₂.verts := rfl

/-- Dart set of the binary join of two leg subgraphs. -/
@[simp] theorem darts_sup (H₁ H₂ : LegSubgraph G) : (H₁ ⊔ H₂).darts = H₁.darts ∪ H₂.darts := rfl

/-- Vertex set of the binary meet of two leg subgraphs. -/
@[simp] theorem verts_inf (H₁ H₂ : LegSubgraph G) : (H₁ ⊓ H₂).verts = H₁.verts ∩ H₂.verts := rfl

/-- Dart set of the binary meet of two leg subgraphs. -/
@[simp] theorem darts_inf (H₁ H₂ : LegSubgraph G) : (H₁ ⊓ H₂).darts = H₁.darts ∩ H₂.darts := rfl

/-- Vertex set of the supremum of a set of leg subgraphs. -/
@[simp] theorem verts_sSup (S : Set (LegSubgraph G)) : (sSup S).verts = ⋃ H ∈ S, H.verts := rfl

/-- Dart set of the supremum of a set of leg subgraphs. -/
@[simp] theorem darts_sSup (S : Set (LegSubgraph G)) : (sSup S).darts = ⋃ H ∈ S, H.darts := rfl

/-- Vertex set of the infimum of a set of leg subgraphs. -/
@[simp] theorem verts_sInf (S : Set (LegSubgraph G)) : (sInf S).verts = ⋂ H ∈ S, H.verts := rfl

/-- Dart set of the infimum of a set of leg subgraphs. -/
@[simp] theorem darts_sInf (S : Set (LegSubgraph G)) : (sInf S).darts = ⋂ H ∈ S, H.darts := rfl

/-- Vertex set of an indexed supremum of leg subgraphs. -/
@[simp] theorem verts_iSup {ι : Sort*} (f : ι → LegSubgraph G) :
    (⨆ i, f i).verts = ⋃ i, (f i).verts := by simp [iSup]

/-- Dart set of an indexed supremum of leg subgraphs. -/
@[simp] theorem darts_iSup {ι : Sort*} (f : ι → LegSubgraph G) :
    (⨆ i, f i).darts = ⋃ i, (f i).darts := by simp [iSup]

/-- Vertex set of an indexed infimum of leg subgraphs. -/
@[simp] theorem verts_iInf {ι : Sort*} (f : ι → LegSubgraph G) :
    (⨅ i, f i).verts = ⋂ i, (f i).verts := by simp [iInf]

/-- Dart set of an indexed infimum of leg subgraphs. -/
@[simp] theorem darts_iInf {ι : Sort*} (f : ι → LegSubgraph G) :
    (⨅ i, f i).darts = ⋂ i, (f i).darts := by simp [iInf]

/-- A leg subgraph equals `⊥` if and only if its vertex set is empty. -/
@[simp] theorem eq_bot_iff_verts_eq_empty {H : LegSubgraph G} : H = ⊥ ↔ H.verts = ∅ :=
  ⟨fun h ↦ h ▸ rfl, fun hv ↦ LegSubgraph.ext hv
    (Set.eq_empty_iff_forall_notMem.mpr fun _ hd ↦ Set.notMem_empty _ (hv ▸ H.inc_mem hd))⟩

/-- A leg subgraph is non-bottom if and only if its vertex set is nonempty. -/
theorem ne_bot_iff_verts_nonempty {H : LegSubgraph G} : H ≠ ⊥ ↔ H.verts.Nonempty :=
  eq_bot_iff_verts_eq_empty.not.trans Set.nonempty_iff_ne_empty.symm

/-- An indexed infimum of leg subgraphs is `⊥` if and only if the intersection of their vertex sets
is empty. -/
theorem iInf_eq_bot_iff {ι : Sort*} {f : ι → LegSubgraph G} :
    (⨅ i, f i) = ⊥ ↔ (⋂ i, (f i).verts) = ∅ := by rw [eq_bot_iff_verts_eq_empty, verts_iInf]

/-- A bounded infimum of leg subgraphs is `⊥` if and only if the bounded intersection of their
vertex sets is empty. -/
theorem biInf_eq_bot_iff {ι : Type*} {s : Set ι} {f : ι → LegSubgraph G} :
    (⨅ i ∈ s, f i) = ⊥ ↔ (⋂ i ∈ s, (f i).verts) = ∅ := by simp

end Lattice

/-! ### 3. Subgraph dart neighborhoods, internal edges, legs, and induced generalized graph -/

section SubgraphStructure

variable {V : Type u} {D : Type v} {G : SemiEdgeGraph V D}

/-- The set of darts in `H` outgoing from a vertex `v : V`. -/
@[expose] def dartSetAt (H : LegSubgraph G) (v : V) : Set D := G.dartSet v ∩ H.darts

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.LegSubgraph.dartSetAt`. -/
theorem dartSetAt_def (H : LegSubgraph G) (v : V) : H.dartSetAt v = G.dartSet v ∩ H.darts := rfl

/-- Membership characterization for `H.dartSetAt v`. -/
@[simp, grind =] theorem mem_dartSetAt {H : LegSubgraph G} {v : V} {d : D} :
    d ∈ H.dartSetAt v ↔ G.inc d = v ∧ d ∈ H.darts := Iff.rfl

/-- At any vertex outside `H.verts`, `H.dartSetAt v` is empty. -/
theorem dartSetAt_eq_empty_of_notMem {H : LegSubgraph G} {v : V} (hv : v ∉ H.verts) :
    H.dartSetAt v = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hd ↦ hv (hd.1 ▸ H.inc_mem hd.2)

/-- Dart neighborhood in the top leg subgraph agrees with `G.dartSet v`. -/
@[simp] theorem dartSetAt_top (v : V) : (⊤ : LegSubgraph G).dartSetAt v = G.dartSet v :=
  Set.inter_univ _

/-- Dart neighborhood in the bottom leg subgraph is empty. -/
@[simp] theorem dartSetAt_bot (v : V) : (⊥ : LegSubgraph G).dartSetAt v = ∅ := Set.inter_empty _

/-- Dart neighborhood in the binary meet of two leg subgraphs. -/
@[simp] theorem dartSetAt_inf (H₁ H₂ : LegSubgraph G) (v : V) :
    (H₁ ⊓ H₂).dartSetAt v = H₁.dartSetAt v ∩ H₂.dartSetAt v := by ext d; simp; tauto

/-- Dart neighborhood in the binary join of two leg subgraphs. -/
@[simp] theorem dartSetAt_sup (H₁ H₂ : LegSubgraph G) (v : V) :
    (H₁ ⊔ H₂).dartSetAt v = H₁.dartSetAt v ∪ H₂.dartSetAt v := Set.inter_union_distrib_left _ _ _

/-- Dart neighborhood in a nonempty indexed infimum of leg subgraphs. -/
@[simp] theorem dartSetAt_iInf {ι : Sort*} [Nonempty ι] (f : ι → LegSubgraph G) (v : V) :
    (⨅ i, f i).dartSetAt v = ⋂ i, (f i).dartSetAt v := by
  rw [dartSetAt_def, darts_iInf, Set.inter_iInter]; rfl

/-- Dart neighborhood in an indexed supremum of leg subgraphs. -/
@[simp] theorem dartSetAt_iSup {ι : Sort*} (f : ι → LegSubgraph G) (v : V) :
    (⨆ i, f i).dartSetAt v = ⋃ i, (f i).dartSetAt v := by
  rw [dartSetAt_def, darts_iSup, Set.inter_iUnion]; rfl

/-- A dart `d` is an internal edge dart of `H` if `d ∈ H.darts`, `d` is not a semi-edge of `G`, and
`G.mate d ∈ H.darts`. -/
@[expose] def IsEdge (H : LegSubgraph G) (d : D) : Prop :=
  d ∈ H.darts ∧ ¬ G.IsSemiEdge d ∧ G.mate d ∈ H.darts

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.LegSubgraph.IsEdge`. -/
theorem isEdge_def (H : LegSubgraph G) (d : D) :
    H.IsEdge d = (d ∈ H.darts ∧ ¬ G.IsSemiEdge d ∧ G.mate d ∈ H.darts) := rfl

/-- Characterization of `PaperLib.SemiEdgeGraph.LegSubgraph.IsEdge` in terms of `G.mate`. -/
@[grind =] theorem isEdge_iff {H : LegSubgraph G} {d : D} :
    H.IsEdge d ↔ d ∈ H.darts ∧ ¬ G.mate d = d ∧ G.mate d ∈ H.darts := Iff.rfl

/-- A dart `d` is a leg of `H` if `d ∈ H.darts` and either `G.IsSemiEdge d` or
`G.mate d ∉ H.darts`. -/
@[expose] def IsLeg (H : LegSubgraph G) (d : D) : Prop :=
  d ∈ H.darts ∧ (G.IsSemiEdge d ∨ G.mate d ∉ H.darts)

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.LegSubgraph.IsLeg`. -/
theorem isLeg_def (H : LegSubgraph G) (d : D) :
    H.IsLeg d = (d ∈ H.darts ∧ (G.IsSemiEdge d ∨ G.mate d ∉ H.darts)) := rfl

/-- Characterization of `PaperLib.SemiEdgeGraph.LegSubgraph.IsLeg` in terms of `G.mate`. -/
@[grind =] theorem isLeg_iff {H : LegSubgraph G} {d : D} :
    H.IsLeg d ↔ d ∈ H.darts ∧ (G.mate d = d ∨ G.mate d ∉ H.darts) := Iff.rfl

/-- The terminal vertex of every internal edge dart of `H` belongs to `H.verts`. -/
theorem IsEdge.term_mem {H : LegSubgraph G} {d : D} (hd : H.IsEdge d) : G.term d ∈ H.verts :=
  H.inc_mem hd.2.2

/-- Internal edge darts of `H` are closed under `G.mate`. -/
theorem IsEdge.mate {H : LegSubgraph G} {d : D} (hd : H.IsEdge d) : H.IsEdge (G.mate d) :=
  ⟨hd.2.2, mt isSemiEdge_mate.mp hd.2.1, by rw [G.mate_mate]; exact hd.1⟩

/-- When `H.darts` is mate-closed in `G`, internal edge darts of `H` are precisely the non-semi-edge
darts of `G` lying in `H.darts`. -/
theorem isEdge_iff_of_isMateClosed {H : LegSubgraph G} (hM : G.IsMateClosed H.darts) {d : D} :
    H.IsEdge d ↔ d ∈ H.darts ∧ ¬ G.IsSemiEdge d :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hd, hns⟩ ↦ ⟨hd, hns, hM hd⟩⟩

/-- View a leg subgraph `H : LegSubgraph G` as a standalone generalized graph on `H.verts` and
`H.darts`, where darts whose mates lie outside `H.darts` become fixed points (legs). -/
@[expose] noncomputable def toSemiEdgeGraph (H : LegSubgraph G) :
    SemiEdgeGraph H.verts H.darts :=
  have hinv : Function.Involutive (fun d : H.darts ↦
      @dite _ (G.mate d.1 ∈ H.darts) (Classical.propDecidable _)
        (fun hm ↦ ⟨G.mate d.1, hm⟩) fun _ ↦ d) := fun d ↦ by
    dsimp only
    by_cases hm : G.mate d.1 ∈ H.darts
    · have h1 : (@dite H.darts (G.mate d.1 ∈ H.darts) (Classical.propDecidable _)
          (fun hm ↦ ⟨G.mate d.1, hm⟩) fun _ ↦ d) = ⟨G.mate d.1, hm⟩ := dite_eq_left hm
      have h2 : G.mate (⟨G.mate d.1, hm⟩ : H.darts).1 ∈ H.darts := by
        simpa only [G.mate_mate] using d.2
      rw [h1]; exact (dite_eq_left h2).trans (Subtype.ext (G.mate_mate d.1))
    · have h1 : (@dite H.darts (G.mate d.1 ∈ H.darts) (Classical.propDecidable _)
          (fun hm ↦ ⟨G.mate d.1, hm⟩) fun _ ↦ d) = d := dite_eq_right hm
      rw [h1, h1]
  { inc := fun d ↦ ⟨G.inc d.1, H.inc_mem d.2⟩
    mate :=
      { toFun := fun d ↦ @dite _ (G.mate d.1 ∈ H.darts) (Classical.propDecidable _)
          (fun hm ↦ ⟨G.mate d.1, hm⟩) fun _ ↦ d
        invFun := fun d ↦ @dite _ (G.mate d.1 ∈ H.darts) (Classical.propDecidable _)
          (fun hm ↦ ⟨G.mate d.1, hm⟩) fun _ ↦ d
        left_inv := hinv
        right_inv := hinv }
    mate_involutive := hinv }

/-- Initial vertex coercion for `H.toSemiEdgeGraph`. -/
@[simp, grind =] theorem toSemiEdgeGraph_inc_coe (H : LegSubgraph G) (d : H.darts) :
    (H.toSemiEdgeGraph.inc d : V) = G.inc d.1 := rfl

/-- Underlying dart of `H.toSemiEdgeGraph.mate d` when `G.mate d.1 ∈ H.darts`. -/
@[simp] theorem toSemiEdgeGraph_mate_coe_of_mem (H : LegSubgraph G) (d : H.darts)
    (hm : G.mate d.1 ∈ H.darts) : (H.toSemiEdgeGraph.mate d : D) = G.mate d.1 :=
  congrArg Subtype.val (dite_eq_left hm)

/-- `H.toSemiEdgeGraph.mate` fixes `d` whenever `G.mate d.1 ∉ H.darts`. -/
@[simp] theorem toSemiEdgeGraph_mate_of_notMem (H : LegSubgraph G) (d : H.darts)
    (hm : G.mate d.1 ∉ H.darts) : H.toSemiEdgeGraph.mate d = d := dite_eq_right hm

/-- A dart `d : H.darts` is a semi-edge in `H.toSemiEdgeGraph` if and only if `d.1` is a leg of
`H`. -/
theorem isSemiEdge_toSemiEdgeGraph_iff {H : LegSubgraph G} {d : H.darts} :
    H.toSemiEdgeGraph.IsSemiEdge d ↔ H.IsLeg d.1 := by
  rw [isSemiEdge_iff, isLeg_def]
  by_cases hm : G.mate d.1 ∈ H.darts
  · refine ⟨fun h ↦ ⟨d.2, Or.inl ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · rw [isSemiEdge_iff, ← H.toSemiEdgeGraph_mate_coe_of_mem d hm, h]
    · exact h.elim (fun hs ↦ Subtype.ext
        ((H.toSemiEdgeGraph_mate_coe_of_mem d hm).trans (isSemiEdge_iff.mp hs))) (absurd hm)
  · exact ⟨fun _ ↦ ⟨d.2, Or.inr hm⟩, fun _ ↦ H.toSemiEdgeGraph_mate_of_notMem d hm⟩

/-- Fixed-point characterization of `H.toSemiEdgeGraph.mate`. -/
@[simp] theorem mate_toSemiEdgeGraph_eq_self_iff {H : LegSubgraph G} {d : H.darts} :
    H.toSemiEdgeGraph.mate d = d ↔ G.mate d.1 = d.1 ∨ G.mate d.1 ∉ H.darts := by
  simpa [isSemiEdge_iff, isLeg_iff, d.2] using isSemiEdge_toSemiEdgeGraph_iff (H := H) (d := d)

/-- A dart `d : H.darts` is not a semi-edge in `H.toSemiEdgeGraph` if and only if `d.1` is an
internal edge dart of `H`. -/
theorem not_isSemiEdge_toSemiEdgeGraph_iff {H : LegSubgraph G} {d : H.darts} :
    ¬ H.toSemiEdgeGraph.IsSemiEdge d ↔ H.IsEdge d.1 := by
  rw [isSemiEdge_toSemiEdgeGraph_iff, isLeg_def, isEdge_def]; have hd := d.2; tauto

/-- Canonical equivalence between `H.toSemiEdgeGraph.dartSet v` and `H.dartSetAt v.1`. -/
@[expose] def dartSetToSemiEdgeGraphEquiv (H : LegSubgraph G) (v : H.verts) :
    H.toSemiEdgeGraph.dartSet v ≃ H.dartSetAt v.1 where
  toFun d := ⟨d.1.1, congrArg Subtype.val d.2, d.1.2⟩
  invFun d := ⟨⟨d.1, d.2.2⟩, Subtype.ext d.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward underlying-dart evaluation of `dartSetToSemiEdgeGraphEquiv`. -/
@[simp] theorem dartSetToSemiEdgeGraphEquiv_apply_coe (H : LegSubgraph G) (v : H.verts)
    (d : H.toSemiEdgeGraph.dartSet v) : (H.dartSetToSemiEdgeGraphEquiv v d : D) = d.1.1 := rfl

/-- Inverse underlying-dart evaluation of `dartSetToSemiEdgeGraphEquiv`. -/
@[simp] theorem dartSetToSemiEdgeGraphEquiv_symm_apply_coe (H : LegSubgraph G) (v : H.verts)
    (d : H.dartSetAt v.1) :
    (((H.dartSetToSemiEdgeGraphEquiv v).symm d : H.toSemiEdgeGraph.dartSet v).1 : D) = d.1 := rfl

/-- Extended vertex degree in `H.toSemiEdgeGraph` equals `(H.dartSetAt v.1).encard`. -/
@[simp] theorem eDegree_toSemiEdgeGraph (H : LegSubgraph G) (v : H.verts) :
    H.toSemiEdgeGraph.eDegree v = (H.dartSetAt v.1).encard := by
  rw [eDegree_def, Set.encard, Set.encard]
  exact ENat.card_congr (H.dartSetToSemiEdgeGraphEquiv v)

/-- Natural vertex degree in `H.toSemiEdgeGraph` equals `(H.dartSetAt v.1).ncard`. -/
@[simp] theorem degree_toSemiEdgeGraph (H : LegSubgraph G) (v : H.verts) :
    H.toSemiEdgeGraph.degree v = (H.dartSetAt v.1).ncard := by
  rw [degree_def, Set.ncard_def, ← eDegree_def, eDegree_toSemiEdgeGraph, ← Set.ncard_def]

/-- A leg subgraph `H` is regular of degree `k` if `H.toSemiEdgeGraph` is regular of degree `k`. -/
@[expose] def IsRegularOfDegree (H : LegSubgraph G) (k : ℕ) : Prop :=
  H.toSemiEdgeGraph.IsRegularOfDegree k

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.LegSubgraph.IsRegularOfDegree`. -/
theorem isRegularOfDegree_def (H : LegSubgraph G) (k : ℕ) :
    H.IsRegularOfDegree k = H.toSemiEdgeGraph.IsRegularOfDegree k := rfl

/-- `H` is regular of degree `k` if and only if `(H.dartSetAt v).encard = k` for all `v ∈ H.verts`.
-/
theorem isRegularOfDegree_iff_encard {H : LegSubgraph G} {k : ℕ} :
    H.IsRegularOfDegree k ↔ ∀ v ∈ H.verts, (H.dartSetAt v).encard = k := by
  rw [isRegularOfDegree_def, SemiEdgeGraph.isRegularOfDegree_iff, Subtype.forall]
  exact forall₂_congr fun v _ ↦ by rw [← eDegree_def, eDegree_toSemiEdgeGraph]

/-- On a finite dart type `D`, `H` is regular of degree `k` if and only if
`(H.dartSetAt v).ncard = k` for all `v ∈ H.verts`. -/
theorem isRegularOfDegree_iff_ncard [Finite D] {H : LegSubgraph G} {k : ℕ} :
    H.IsRegularOfDegree k ↔ ∀ v ∈ H.verts, (H.dartSetAt v).ncard = k := by
  rw [isRegularOfDegree_iff_encard]
  exact forall₂_congr fun v _ ↦ by rw [← Set.coe_ncard_eq_encard (H.dartSetAt v), Nat.cast_inj]

/-- Connectivity of a leg subgraph `H`, defined as connectivity of `H.toSemiEdgeGraph`. -/
@[expose] def Connected (H : LegSubgraph G) : Prop := H.toSemiEdgeGraph.Connected

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.LegSubgraph.Connected`. -/
theorem connected_def (H : LegSubgraph G) : H.Connected = H.toSemiEdgeGraph.Connected := rfl

/-- The bottom leg subgraph is never connected. -/
@[simp] theorem not_connected_bot : ¬ (⊥ : LegSubgraph G).Connected := fun h ↦
  let ⟨⟨_, hv⟩⟩ := h.nonempty; hv

/-- Graph isomorphism between `(⊤ : LegSubgraph G).toSemiEdgeGraph.toSimpleGraph` and
`G.toSimpleGraph`. -/
noncomputable def topSimpleGraphIso (G : SemiEdgeGraph V D) :
    (⊤ : LegSubgraph G).toSemiEdgeGraph.toSimpleGraph ≃g G.toSimpleGraph where
  toFun v := v.1
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, toSimpleGraph_adj, ne_eq, Subtype.ext_iff, Subtype.exists,
      darts_top, Set.mem_univ, exists_true_left, toSemiEdgeGraph_inc_coe]
    refine and_congr_right fun _ ↦ exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
    rw [toSemiEdgeGraph_mate_coe_of_mem _ ⟨d, Set.mem_univ d⟩ (Set.mem_univ _)]

/-- The top leg subgraph is connected if and only if `G` is connected. -/
theorem connected_top_iff : (⊤ : LegSubgraph G).Connected ↔ G.Connected :=
  (topSimpleGraphIso G).connected_iff

/-- Every connected leg subgraph has a nonempty vertex set. -/
theorem Connected.verts_nonempty {H : LegSubgraph G} (hH : H.Connected) : H.verts.Nonempty :=
  Set.nonempty_coe_sort.mp hH.nonempty

/-- Any leg subgraph whose vertex set is a singleton `{p}` is connected. -/
theorem connected_singleton_vert {H : LegSubgraph G} {p : V} (hp : H.verts = {p}) :
    H.Connected := by
  have hne : Nonempty H.verts := ⟨⟨p, hp ▸ Set.mem_singleton p⟩⟩
  have hsub : Subsingleton H.verts := ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext <|
    (Set.mem_singleton_iff.mp (hp ▸ hx)).trans (Set.mem_singleton_iff.mp (hp ▸ hy)).symm⟩
  exact SemiEdgeGraph.connected_of_subsingleton

/-- Edge-walk induction on a connected leg subgraph `H`: if `P` holds at `p ∈ H.verts` and is
preserved along every internal edge dart `H.IsEdge e` from `G.inc e` to `G.term e`, then `P` holds
at every vertex `q ∈ H.verts`. -/
theorem Connected.induction_on_edges {H : LegSubgraph G} (hH : H.Connected) {P : V → Prop} {p : V}
    (hp_mem : p ∈ H.verts) (hp : P p)
    (hstep : ∀ ⦃e : D⦄, H.IsEdge e → P (G.inc e) → P (G.term e)) ⦃q : V⦄
    (hq_mem : q ∈ H.verts) : P q := by
  refine SemiEdgeGraph.Connected.induction_on_edges hH (P := fun v : H.verts ↦ P v.1)
    (p := ⟨p, hp_mem⟩) hp (fun e he hpe ↦ ?_) ⟨q, hq_mem⟩
  have heE : H.IsEdge e.1 := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
  have hterm : (H.toSemiEdgeGraph.term e : V) = G.term e.1 := by
    rw [SemiEdgeGraph.term_def, toSemiEdgeGraph_inc_coe,
      toSemiEdgeGraph_mate_coe_of_mem H e heE.2.2, SemiEdgeGraph.term_def]
  exact hterm.symm ▸ hstep heE hpe

end SubgraphStructure

end LegSubgraph

/-! ### 4. Connections, axial functions, and abstract GKM graphs -/

/-- A connection on a generalized graph `G`, assigning to each non-semi-edge dart `e` a bijection
`transport he : G.dartSet (G.inc e) ≃ G.dartSet (G.term e)` sending `e` to `G.mate e` and inverting
along `G.mate e`. -/
@[ext]
structure Connection {V : Type u} {D : Type v} (G : SemiEdgeGraph V D) where
  /-- Parallel transport of incident darts along a non-semi-edge dart `e`. -/
  transport : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (G.dartSet (G.inc e) ≃ G.dartSet (G.term e))
  /-- Parallel transport along `e` carries `e` to its opposite dart `G.mate e`. -/
  transport_self : ∀ ⦃e : D⦄ (he : ¬ G.IsSemiEdge e), transport he ⟨e, rfl⟩ = ⟨G.mate e, rfl⟩
  /-- Parallel transport along `G.mate e` is inverse to parallel transport along `e` on underlying
  darts. -/
  transport_mate : ∀ ⦃e : D⦄ (he : ¬ G.IsSemiEdge e) (d : G.dartSet (G.inc e)),
    (transport (mt isSemiEdge_mate.mp he) (transport he d)).1 = d.1

namespace Connection

variable {V : Type u} {D : Type v} {G : SemiEdgeGraph V D}

/-- Underlying dart of `conn.transport he ⟨e, rfl⟩` is `G.mate e`. -/
@[simp] theorem transport_self_coe (conn : G.Connection) {e : D} (he : ¬ G.IsSemiEdge e) :
    (conn.transport he ⟨e, rfl⟩ : D) = G.mate e := congrArg Subtype.val (conn.transport_self he)

/-- Transporting `d` along `e` and then along `G.mate e` recovers `d.1`. -/
@[simp] theorem transport_mate_apply (conn : G.Connection) {e : D} (he : ¬ G.IsSemiEdge e)
    (d : G.dartSet (G.inc e)) :
    (conn.transport (mt isSemiEdge_mate.mp he) (conn.transport he d) : D) = d.1 :=
  conn.transport_mate he d

/-- Inverse parallel transport along `e` agrees on underlying darts with forward transport along
`G.mate e`. -/
theorem transport_symm_coe (conn : G.Connection) {e : D} (he : ¬ G.IsSemiEdge e)
    (d : G.dartSet (G.term e)) :
    ((conn.transport he).symm d : D) = (conn.transport (mt isSemiEdge_mate.mp he) d : D) := by
  simpa using (conn.transport_mate he ((conn.transport he).symm d)).symm

/-- Underlying-dart congruence for `Connection.transport` across equal edge and dart witnesses. -/
theorem transport_congr_edge (conn : G.Connection) {e₁ e₂ : D} (he : e₁ = e₂)
    (he₁ : ¬ G.IsSemiEdge e₁) (he₂ : ¬ G.IsSemiEdge e₂)
    {d₁ : G.dartSet (G.inc e₁)} {d₂ : G.dartSet (G.inc e₂)} (hd : d₁.1 = d₂.1) :
    (conn.transport he₁ d₁ : D) = (conn.transport he₂ d₂ : D) := by
  subst he; congr 2; exact Subtype.ext hd

end Connection

namespace LegSubgraph

variable {V : Type u} {D : Type v} {G : SemiEdgeGraph V D}

/-- A leg subgraph `H` is closed under a connection `conn` if parallel transport along every
internal edge dart `e` of `H` maps `H.dartSetAt (G.inc e)` into `H.dartSetAt (G.term e)`. -/
@[expose] def IsConnClosed (H : LegSubgraph G) (conn : G.Connection) : Prop :=
  ∀ ⦃e : D⦄ (he : H.IsEdge e) ⦃d : D⦄ (hd : d ∈ H.dartSetAt (G.inc e)),
    (conn.transport he.2.1 ⟨d, hd.1⟩).1 ∈ H.dartSetAt (G.term e)

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.LegSubgraph.IsConnClosed`. -/
theorem isConnClosed_def (H : LegSubgraph G) (conn : G.Connection) :
    H.IsConnClosed conn = ∀ ⦃e : D⦄ (he : H.IsEdge e) ⦃d : D⦄ (hd : d ∈ H.dartSetAt (G.inc e)),
      (conn.transport he.2.1 ⟨d, hd.1⟩).1 ∈ H.dartSetAt (G.term e) := rfl

/-- Restrict a connection `conn` on `G` to a connection-closed leg subgraph `H`, yielding a
connection on `H.toSemiEdgeGraph`. -/
@[expose] noncomputable def restrictConnection {H : LegSubgraph G} {conn : G.Connection}
    (hH : H.IsConnClosed conn) : H.toSemiEdgeGraph.Connection where
  transport {e} he :=
    have hterm : G.inc (H.toSemiEdgeGraph.mate e).1 = G.term e.1 := by
      have heE := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
      rw [toSemiEdgeGraph_mate_coe_of_mem H e heE.2.2, SemiEdgeGraph.term_def]
    { toFun := fun d ↦
        let heE := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
        let img := conn.transport heE.2.1 ⟨d.1.1, congrArg Subtype.val d.2⟩
        ⟨⟨img.1, (hH heE ⟨congrArg Subtype.val d.2, d.1.2⟩).2⟩,
          Subtype.ext (img.2.trans hterm.symm)⟩
      invFun := fun d' ↦
        let heE := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
        let hd'_inc : G.inc d'.1.1 = G.term e.1 := (congrArg Subtype.val d'.2).trans hterm
        let pre := (conn.transport heE.2.1).symm ⟨d'.1.1, hd'_inc⟩
        ⟨⟨pre.1, by
            rw [conn.transport_symm_coe heE.2.1 ⟨d'.1.1, hd'_inc⟩]
            exact (hH heE.mate ⟨hd'_inc, d'.1.2⟩).2⟩, Subtype.ext pre.2⟩
      left_inv := fun d ↦ by
        refine Subtype.ext (Subtype.ext ?_); dsimp only
        exact congrArg Subtype.val <|
          (conn.transport (not_isSemiEdge_toSemiEdgeGraph_iff.mp he).2.1).symm_apply_apply
            ⟨d.1.1, congrArg Subtype.val d.2⟩
      right_inv := fun d' ↦ by
        refine Subtype.ext (Subtype.ext ?_); dsimp only
        exact congrArg Subtype.val <|
          (conn.transport (not_isSemiEdge_toSemiEdgeGraph_iff.mp he).2.1).apply_symm_apply
            ⟨d'.1.1, (congrArg Subtype.val d'.2).trans hterm⟩ }
  transport_self {e} he := by
    have heE := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
    refine Subtype.ext (Subtype.ext ?_); dsimp only
    exact (conn.transport_self_coe heE.2.1).trans
      (toSemiEdgeGraph_mate_coe_of_mem H e heE.2.2).symm
  transport_mate {e} he d := by
    have heE := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
    have he' : ¬ H.toSemiEdgeGraph.IsSemiEdge (H.toSemiEdgeGraph.mate e) :=
      mt isSemiEdge_mate.mp he
    have heE' := not_isSemiEdge_toSemiEdgeGraph_iff.mp he'
    have hmate_eq : (H.toSemiEdgeGraph.mate e : D) = G.mate e.1 :=
      toSemiEdgeGraph_mate_coe_of_mem H e heE.2.2
    let img := conn.transport heE.2.1 ⟨d.1.1, congrArg Subtype.val d.2⟩
    have hterm : G.inc (H.toSemiEdgeGraph.mate e).1 = G.term e.1 := by
      rw [hmate_eq, SemiEdgeGraph.term_def]
    refine Subtype.ext ?_; dsimp only
    exact (conn.transport_congr_edge hmate_eq heE'.2.1 (mt isSemiEdge_mate.mp heE.2.1)
      (d₁ := ⟨img.1, img.2.trans hterm.symm⟩) (d₂ := img) rfl).trans
      (conn.transport_mate heE.2.1 ⟨d.1.1, congrArg Subtype.val d.2⟩)

/-- Underlying-dart evaluation of `(H.restrictConnection hH).transport`. -/
@[simp] theorem restrictConnection_transport_coe {H : LegSubgraph G} {conn : G.Connection}
    (hH : H.IsConnClosed conn) {e : H.darts} (he : ¬ H.toSemiEdgeGraph.IsSemiEdge e)
    (d : H.toSemiEdgeGraph.dartSet (H.toSemiEdgeGraph.inc e)) :
    (((H.restrictConnection hH).transport he d :
        H.toSemiEdgeGraph.dartSet (H.toSemiEdgeGraph.term e)).1 : D) =
      (conn.transport (not_isSemiEdge_toSemiEdgeGraph_iff.mp he).2.1
        ⟨d.1.1, congrArg Subtype.val d.2⟩ : D) := rfl

end LegSubgraph

section AxialAndGKM

variable {V : Type u} {D : Type v}

/-- Pairwise linear independence of dart weights at every vertex of a generalized graph `G`. -/
@[expose] def IsPairwiseIndependent (G : SemiEdgeGraph V D) (R : Type*) [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (α : D → M) : Prop :=
  ∀ (v : V) ⦃d₁ d₂ : D⦄, d₁ ∈ G.dartSet v → d₂ ∈ G.dartSet v → d₁ ≠ d₂ →
    LinearIndependent R ![α d₁, α d₂]

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.IsPairwiseIndependent`. -/
theorem isPairwiseIndependent_def (G : SemiEdgeGraph V D) (R : Type*) [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (α : D → M) :
    G.IsPairwiseIndependent R α =
      ∀ (v : V) ⦃d₁ d₂ : D⦄, d₁ ∈ G.dartSet v → d₂ ∈ G.dartSet v → d₁ ≠ d₂ →
        LinearIndependent R ![α d₁, α d₂] := rfl

/-- Triple (`3`-) linear independence of dart weights at every vertex of a generalized graph `G`. -/
@[expose] def IsThreeIndependent (G : SemiEdgeGraph V D) (R : Type*) [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (α : D → M) : Prop :=
  ∀ (v : V) ⦃d₁ d₂ d₃ : D⦄,
    d₁ ∈ G.dartSet v → d₂ ∈ G.dartSet v → d₃ ∈ G.dartSet v →
    d₁ ≠ d₂ → d₁ ≠ d₃ → d₂ ≠ d₃ → LinearIndependent R ![α d₁, α d₂, α d₃]

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.IsThreeIndependent`. -/
theorem isThreeIndependent_def (G : SemiEdgeGraph V D) (R : Type*) [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (α : D → M) :
    G.IsThreeIndependent R α =
      ∀ (v : V) ⦃d₁ d₂ d₃ : D⦄,
        d₁ ∈ G.dartSet v → d₂ ∈ G.dartSet v → d₃ ∈ G.dartSet v →
        d₁ ≠ d₂ → d₁ ≠ d₃ → d₂ ≠ d₃ → LinearIndependent R ![α d₁, α d₂, α d₃] := rfl

/-- Guillemin–Zara / Kuroki–Uma axial function predicate on a generalized graph `G` equipped with a
connection `conn`, requiring opposite-edge weights to agree up to sign, incident dart weights at
each vertex to be pairwise `R`-linearly independent, and parallel transport along `e` to preserve
weights modulo `R • α e`. -/
structure IsAxialFunction (G : SemiEdgeGraph V D) (conn : G.Connection) (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (α : D → M) : Prop where
  /-- Every non-semi-edge dart `e` satisfies `α (G.mate e) = α e` or `α (G.mate e) = -α e`. -/
  mate_eq_or_neg : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α (G.mate e) = α e ∨ α (G.mate e) = -α e
  /-- Weights of distinct darts sharing an initial vertex are pairwise `R`-linearly independent. -/
  pairwiseIndependent : G.IsPairwiseIndependent R α
  /-- Parallel transport along any non-semi-edge dart `e` preserves weights modulo `R • α e`. -/
  congruent : ∀ ⦃e : D⦄ (he : ¬ G.IsSemiEdge e) (d : G.dartSet (G.inc e)),
    ∃ c : R, α d.1 - α (conn.transport he d).1 = c • α e

/-- An abstract GKM graph (possibly with legs) over a commutative ring `R` with weight module `M`,
bundling a generalized graph `graph`, a connection `conn`, and an axial function `axial`. -/
structure GKMGraph (V : Type u) (D : Type v) (R : Type w) [CommRing R]
    (M : Type z) [AddCommGroup M] [Module R M] where
  /-- The underlying generalized graph (allowing semi-edges as legs). -/
  graph : SemiEdgeGraph V D
  /-- The connection transporting incident darts along non-semi-edge darts. -/
  conn : graph.Connection
  /-- The axial weight assignment on darts. -/
  axial : D → M
  /-- Proof that `axial` is an axial function with respect to `conn`. -/
  isAxial : graph.IsAxialFunction conn R axial

namespace LegSubgraph

/-- Restricting an axial function `α` along a connection-closed leg subgraph `H` yields an axial
function on `H.toSemiEdgeGraph` with respect to `H.restrictConnection hH`. -/
theorem restrictIsAxialFunction {G : SemiEdgeGraph V D} {conn : G.Connection} {R : Type*}
    [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {α : D → M}
    (hα : G.IsAxialFunction conn R α) {H : LegSubgraph G} (hH : H.IsConnClosed conn) :
    H.toSemiEdgeGraph.IsAxialFunction (H.restrictConnection hH) R (fun d ↦ α d.1) where
  mate_eq_or_neg {e} he := by
    have heE : H.IsEdge e.1 := not_isSemiEdge_toSemiEdgeGraph_iff.mp he
    rw [toSemiEdgeGraph_mate_coe_of_mem H e heE.2.2]; exact hα.mate_eq_or_neg heE.2.1
  pairwiseIndependent v d₁ d₂ hd₁ hd₂ hne :=
    hα.pairwiseIndependent v.1 (congrArg Subtype.val hd₁) (congrArg Subtype.val hd₂)
      (fun h ↦ hne (Subtype.ext h))
  congruent {_} he d :=
    hα.congruent (not_isSemiEdge_toSemiEdgeGraph_iff.mp he).2.1 ⟨d.1.1, congrArg Subtype.val d.2⟩

/-- Canonical GKM subgraph induced by a connection-closed leg subgraph `H` of a GKM graph `𝒢`. -/
@[expose] noncomputable def toGKMGraph {R : Type w} [CommRing R] {M : Type z} [AddCommGroup M]
    [Module R M] (𝒢 : GKMGraph V D R M) (H : 𝒢.graph.LegSubgraph) (hH : H.IsConnClosed 𝒢.conn) :
    GKMGraph H.verts H.darts R M where
  graph := H.toSemiEdgeGraph
  conn := H.restrictConnection hH
  axial d := 𝒢.axial d.1
  isAxial := restrictIsAxialFunction 𝒢.isAxial hH

/-- Underlying generalized graph of `H.toGKMGraph 𝒢 hH`. -/
@[simp] theorem toGKMGraph_graph {R : Type w} [CommRing R] {M : Type z} [AddCommGroup M]
    [Module R M] (𝒢 : GKMGraph V D R M) (H : 𝒢.graph.LegSubgraph) (hH : H.IsConnClosed 𝒢.conn) :
    (H.toGKMGraph 𝒢 hH).graph = H.toSemiEdgeGraph := rfl

/-- Underlying connection of `H.toGKMGraph 𝒢 hH`. -/
@[simp] theorem toGKMGraph_conn {R : Type w} [CommRing R] {M : Type z} [AddCommGroup M]
    [Module R M] (𝒢 : GKMGraph V D R M) (H : 𝒢.graph.LegSubgraph) (hH : H.IsConnClosed 𝒢.conn) :
    (H.toGKMGraph 𝒢 hH).conn = H.restrictConnection hH := rfl

/-- Axial weight evaluation on `H.toGKMGraph 𝒢 hH`. -/
@[simp] theorem toGKMGraph_axial {R : Type w} [CommRing R] {M : Type z} [AddCommGroup M]
    [Module R M] (𝒢 : GKMGraph V D R M) (H : 𝒢.graph.LegSubgraph) (hH : H.IsConnClosed 𝒢.conn)
    (d : H.darts) : (H.toGKMGraph 𝒢 hH).axial d = 𝒢.axial d.1 := rfl

end LegSubgraph

/-- Every generalized graph carrying an axial function over a nontrivial commutative ring is
loopless: a loop dart `d` and its mate `G.mate d` would be distinct darts at `G.inc d` with
collinear weights `α (G.mate d) = ± α d`. -/
theorem IsAxialFunction.loopless {G : SemiEdgeGraph V D} {conn : G.Connection} {R : Type*}
    [CommRing R] [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M] {α : D → M}
    (h : G.IsAxialFunction conn R α) : G.Loopless := by
  intro d hl
  have hli := h.pairwiseIndependent (G.inc d) (G.inc_mem_dartSet d)
    (mem_dartSet.mpr hl.2) hl.1.symm
  rcases h.mate_eq_or_neg hl.not_isSemiEdge with hpos | hneg
  · have hrel : ∑ i : Fin 2, (![(1 : R), -1] i) • (![α d, α (G.mate d)] i) =
        ∑ i : Fin 2, (0 : Fin 2 → R) i • (![α d, α (G.mate d)] i) := by
      simp [Fin.sum_univ_two, hpos]
    exact one_ne_zero (Fintype.linearIndependent_iffₛ.mp hli ![(1 : R), -1] 0 hrel 0)
  · have hrel : ∑ i : Fin 2, (![(1 : R), 1] i) • (![α d, α (G.mate d)] i) =
        ∑ i : Fin 2, (0 : Fin 2 → R) i • (![α d, α (G.mate d)] i) := by
      simp [Fin.sum_univ_two, hneg]
    exact one_ne_zero (Fintype.linearIndependent_iffₛ.mp hli ![(1 : R), 1] 0 hrel 0)

/-- Guillemin–Zara / Kuroki–Uma connection uniqueness: over any nontrivial commutative ring `R`, if
the dart weights `α` of `G` are `3`-linearly independent at every vertex, then at most one
connection on `G` makes `α` an axial function. -/
theorem Connection.eq_of_isThreeIndependent {G : SemiEdgeGraph V D} {conn₁ conn₂ : G.Connection}
    {R : Type*} [CommRing R] [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M] {α : D → M}
    (h3 : G.IsThreeIndependent R α) (h₁ : G.IsAxialFunction conn₁ R α)
    (h₂ : G.IsAxialFunction conn₂ R α) : conn₁ = conn₂ := by
  refine Connection.ext <| funext₂ fun e he ↦ Equiv.ext fun d ↦ Subtype.ext ?_
  by_cases hde : d = ⟨e, G.inc_mem_dartSet e⟩
  · subst hde; exact (conn₁.transport_self_coe he).trans (conn₂.transport_self_coe he).symm
  · by_contra hne
    set d₁ := conn₁.transport he d
    set d₂ := conn₂.transport he d
    have hd₁m : d₁.1 ≠ G.mate e := fun hm ↦ hde <| (conn₁.transport he).injective <|
      Subtype.ext (hm.trans (conn₁.transport_self_coe he).symm)
    have hd₂m : d₂.1 ≠ G.mate e := fun hm ↦ hde <| (conn₂.transport he).injective <|
      Subtype.ext (hm.trans (conn₂.transport_self_coe he).symm)
    have hli := h3 (G.term e) d₁.2 d₂.2 (G.inc_mem_dartSet (G.mate e)) hne hd₁m hd₂m
    obtain ⟨c₁, hc₁⟩ := h₁.congruent he d
    obtain ⟨c₂, hc₂⟩ := h₂.congruent he d
    have hdiff : -α d₁.1 + α d₂.1 = (c₁ - c₂) • α e :=
      calc
        -α d₁.1 + α d₂.1 = α d₂.1 - α d₁.1 := (sub_eq_neg_add (α d₂.1) (α d₁.1)).symm
        _ = (α d.1 - α d₁.1) - (α d.1 - α d₂.1) := (sub_sub_sub_cancel_left _ _ _).symm
        _ = c₁ • α e - c₂ • α e := by rw [hc₁, hc₂]
        _ = (c₁ - c₂) • α e := (sub_smul c₁ c₂ (α e)).symm
    have hex : ∃ c₃ : R, -α d₁.1 + α d₂.1 + c₃ • α (G.mate e) = 0 := by
      rcases h₁.mate_eq_or_neg he with hpos | hneg
      · exact ⟨-(c₁ - c₂), by rw [hpos, hdiff, neg_smul, add_neg_cancel]⟩
      · exact ⟨c₁ - c₂, by rw [hneg, smul_neg, hdiff, add_neg_cancel]⟩
    obtain ⟨c₃, hc₃⟩ := hex
    have hrel : ∑ i : Fin 3, (![(-1 : R), 1, c₃] i) • (![α d₁.1, α d₂.1, α (G.mate e)] i) =
        ∑ i : Fin 3, (0 : Fin 3 → R) i • (![α d₁.1, α d₂.1, α (G.mate e)] i) := by
      simpa [Fin.sum_univ_three, add_assoc] using hc₃
    exact one_ne_zero (Fintype.linearIndependent_iffₛ.mp hli ![(-1 : R), 1, c₃] 0 hrel 1)

end AxialAndGKM

/-! ### 5. Concrete `2`-valent GKM graph witness with two legs -/

section Witness

private lemma linearIndependent_pair_unit_upper (a c : ℤ) (ha : a = 1 ∨ a = -1) :
    LinearIndependent ℤ ![![a, 0], ![c, 1]] ∧ LinearIndependent ℤ ![![c, 1], ![a, 0]] := by
  constructor
  · rw [Fintype.linearIndependent_iffₛ]; intro f g hsum
    have h0 : f 0 * a + f 1 * c = g 0 * a + g 1 * c := by
      simpa [Fin.sum_univ_two] using congrFun hsum 0
    have h1 : f 1 = g 1 := by simpa [Fin.sum_univ_two] using congrFun hsum 1
    rw [h1] at h0; rw [Fin.forall_fin_two]; rcases ha with rfl | rfl <;> omega
  · rw [Fintype.linearIndependent_iffₛ]; intro f g hsum
    have h0 : f 0 * c + f 1 * a = g 0 * c + g 1 * a := by
      simpa [Fin.sum_univ_two] using congrFun hsum 0
    have h1 : f 0 = g 0 := by simpa [Fin.sum_univ_two] using congrFun hsum 1
    rw [h1] at h0; rw [Fin.forall_fin_two]; rcases ha with rfl | rfl <;> omega

/-- Explicit connected `2`-valent GKM graph on `Bool` and `Fin 4` over `ℤ` with weight module
`Fin 2 → ℤ` (modeling the $T^1 \times S^1$-action on $T^*\mathbb{C}P^1$), having one ordinary edge
pair (`0 ↔ 1` with weights `± ![1, 0]`) and two legs (`2` at `false` with weight `![-1, 1]` and `3`
at `true` with weight `![1, 1]`). -/
@[expose] def twoValentLegWitness : GKMGraph Bool (Fin 4) ℤ (Fin 2 → ℤ) where
  graph :=
    { inc := ![false, true, false, true]
      mate :=
        { toFun := ![(1 : Fin 4), 0, 2, 3]
          invFun := ![(1 : Fin 4), 0, 2, 3]
          left_inv := by simp [Function.LeftInverse, Fin.forall_fin_succ]
          right_inv := by simp [Function.RightInverse, Function.LeftInverse, Fin.forall_fin_succ] }
      mate_involutive := by simp [Function.Involutive, Fin.forall_fin_succ] }
  conn :=
    { transport := fun {e} _ ↦
        { toFun := fun d ↦ ⟨![(1 : Fin 4), 0, 3, 2] d.1, by
            obtain ⟨d, hd⟩ := d; revert e d
            simp [isSemiEdge_iff, mem_dartSet, SemiEdgeGraph.term_def, Fin.forall_fin_succ]⟩
          invFun := fun d ↦ ⟨![(1 : Fin 4), 0, 3, 2] d.1, by
            obtain ⟨d, hd⟩ := d; revert e d
            simp [isSemiEdge_iff, mem_dartSet, SemiEdgeGraph.term_def, Fin.forall_fin_succ]⟩
          left_inv := fun d ↦ Subtype.ext ((by decide :
            ∀ x : Fin 4, ![(1 : Fin 4), 0, 3, 2] (![(1 : Fin 4), 0, 3, 2] x) = x) d.1)
          right_inv := fun d ↦ Subtype.ext ((by decide :
            ∀ x : Fin 4, ![(1 : Fin 4), 0, 3, 2] (![(1 : Fin 4), 0, 3, 2] x) = x) d.1) }
      transport_self := fun {e} _ ↦ Subtype.ext (by
        revert e; simp [isSemiEdge_iff, Fin.forall_fin_succ])
      transport_mate := fun {_} _ d ↦ (by decide :
        ∀ x : Fin 4, ![(1 : Fin 4), 0, 3, 2] (![(1 : Fin 4), 0, 3, 2] x) = x) d.1 }
  axial := ![![1, 0], ![-1, 0], ![-1, 1], ![1, 1]]
  isAxial :=
    { mate_eq_or_neg := by simp [isSemiEdge_iff, Fin.forall_fin_succ, funext_iff]
      pairwiseIndependent := by
        have hp1 := linearIndependent_pair_unit_upper 1 (-1) (Or.inl rfl)
        have hp2 := linearIndependent_pair_unit_upper (-1) 1 (Or.inr rfl)
        intro v d₁ d₂ hd₁ hd₂ hne; revert v d₁ d₂
        simp [mem_dartSet, Bool.forall_bool, Fin.forall_fin_succ, hp1.1, hp1.2, hp2.1, hp2.2]
      congruent := by
        intro e he ⟨d, hd⟩
        rcases e with ⟨_ | _ | _ | _ | _, _⟩ <;> rcases d with ⟨_ | _ | _ | _ | _, _⟩ <;>
          first | exact absurd rfl he | (cases hd; done) | omega |
            (refine ⟨2, funext fun j ↦ ?_⟩; rcases j with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; omega]) |
            (refine ⟨-2, funext fun j ↦ ?_⟩; rcases j with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; omega]) }

/-- The underlying generalized graph of `twoValentLegWitness` is connected. -/
theorem connected_twoValentLegWitness : (twoValentLegWitness.graph).Connected := by
  rw [connected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨false, fun w ↦ ?_⟩
  cases w
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ⟨Bool.false_ne_true, 0, rfl, rfl⟩

private lemma dartSet_twoValentLegWitness_false :
    twoValentLegWitness.graph.dartSet false = {(0 : Fin 4), 2} := by
  ext d; simp only [mem_dartSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert d; simp [twoValentLegWitness, Fin.forall_fin_succ]

private lemma dartSet_twoValentLegWitness_true :
    twoValentLegWitness.graph.dartSet true = {(1 : Fin 4), 3} := by
  ext d; simp only [mem_dartSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert d; simp [twoValentLegWitness, Fin.forall_fin_succ]

/-- The underlying generalized graph of `twoValentLegWitness` is `2`-regular. -/
theorem isRegularOfDegree_twoValentLegWitness :
    (twoValentLegWitness.graph).IsRegularOfDegree 2 := by
  intro v; cases v
  · rw [dartSet_twoValentLegWitness_false]; exact Set.encard_pair (by decide)
  · rw [dartSet_twoValentLegWitness_true]; exact Set.encard_pair (by decide)

/-- The axial function of `twoValentLegWitness` satisfies `IsThreeIndependent ℤ`. -/
theorem isThreeIndependent_twoValentLegWitness :
    (twoValentLegWitness.graph).IsThreeIndependent ℤ twoValentLegWitness.axial := by
  intro v d₁ d₂ d₃ hd₁ hd₂ hd₃ h12 h13 h23
  cases v
  · rw [dartSet_twoValentLegWitness_false] at hd₁ hd₂ hd₃
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;> rcases hd₃ with rfl | rfl <;> tauto
  · rw [dartSet_twoValentLegWitness_true] at hd₁ hd₂ hd₃
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;> rcases hd₃ with rfl | rfl <;> tauto

/-- `twoValentLegWitness` genuinely contains legs (semi-edges). -/
theorem not_noSemiEdges_twoValentLegWitness : ¬ (twoValentLegWitness.graph).NoSemiEdges :=
  fun h ↦ h 2 rfl

end Witness

end SemiEdgeGraph

end PaperLib
