module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Component-Wise Degeneracy Edge Bounds and Graph Class Closure Properties

This module establishes the minimum-degree subgraph characterization of `d`-degeneracy,
component-adjusted edge bounds for `2`-degenerate finite simple graphs, structural closure
predicates for graph classes (isomorphism-invariance, heredity, monotonicity, disjoint-union
closure, and bridge-addability), their instantiation on bipartite graphs, and concrete tightness
and separation witnesses (`cycleGraph 3` and `completeGraph (Fin 4)`).

## Main declarations

- `SimpleGraph.isSubgraphDegenerate_iff_forall_induce_not_minDegree_ge`,
  `SimpleGraph.isSubgraphDegenerate_iff_forall_subgraph_not_minDegree_ge`,
  `SimpleGraph.isDegenerate_iff_forall_induce_not_minDegree_ge`,
  `SimpleGraph.isDegenerate_iff_forall_subgraph_not_minDegree_ge`
- `SimpleGraph.IsDegeneracyOrdering.card_edgeFinset_add_three_le`,
  `SimpleGraph.IsDegeneracyOrdering.card_edgeFinset_le_two_mul_sub_three`,
  `SimpleGraph.IsSubgraphDegenerate.card_edgeFinset_le_two_mul_sub_three`
- `SimpleGraph.isolatedVertexFinset`, `SimpleGraph.mem_isolatedVertexFinset`,
  `SimpleGraph.IsSubgraphDegenerate.card_edgeFinset_add_three_mul_le`,
  `SimpleGraph.IsSubgraphDegenerate.int_card_edgeFinset_le`,
  `SimpleGraph.IsDegenerate.card_edgeFinset_add_three_mul_le`,
  `SimpleGraph.IsDegenerate.int_card_edgeFinset_le`
- `SimpleGraph.IsIsoInvariantClass`, `SimpleGraph.IsInducedClosedClass`,
  `SimpleGraph.IsMonotoneClass`, `SimpleGraph.IsUnionClosedClass`,
  `SimpleGraph.IsBridgeAddableClass` (with `_def` and `_iff` characterization lemmas)
- `SimpleGraph.isBipartite_isIsoInvariantClass`, `SimpleGraph.isBipartite_isInducedClosedClass`,
  `SimpleGraph.isBipartite_isMonotoneClass`, `SimpleGraph.isBipartite_isUnionClosedClass`,
  `SimpleGraph.isBipartite_isBridgeAddableClass`
- `SimpleGraph.cycleGraph_three_component_edge_bound_tight`,
  `SimpleGraph.not_isSubgraphDegenerate_two_completeGraph_four`
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### Subgraph Characterization of Degeneracy -/

section SubgraphCharacterization

variable {V : Type*}

/-- A graph `G` is `d`-subgraph-degenerate if and only if no nonempty finite induced subgraph
`G[S]` has minimum degree at least `d + 1`. -/
theorem isSubgraphDegenerate_iff_forall_induce_not_minDegree_ge {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → ¬ d + 1 ≤ (G.induce (S : Set V)).minDegree := by
  rw [isSubgraphDegenerate_iff_forall_induce_minDegree]
  refine forall₂_congr fun S _ ↦ ?_
  omega

/-- A finite graph `G` is `d`-subgraph-degenerate if and only if `G` contains no nonempty subgraph
`H` in which every vertex has at least `d + 1` neighbors in `H`. -/
theorem isSubgraphDegenerate_iff_forall_subgraph_not_minDegree_ge [Finite V]
    {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ¬ ∃ H : G.Subgraph,
        Nonempty H.verts ∧ ∀ v : H.verts, d + 1 ≤ (H.coe.neighborSet v).ncard := by
  constructor
  · rintro hG ⟨H, ⟨v₀, hv₀⟩, hmin⟩
    obtain ⟨v, hv, hcard⟩ := hG H.verts (Set.toFinite H.verts) ⟨v₀, hv₀⟩
    have hsub : Subtype.val '' H.coe.neighborSet ⟨v, hv⟩ ⊆ {w ∈ H.verts | G.Adj v w} := by
      rintro _ ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, H.adj_sub hadj⟩
    have hle : (H.coe.neighborSet ⟨v, hv⟩).ncard ≤ {w ∈ H.verts | G.Adj v w}.ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hvmin := hmin ⟨v, hv⟩
    omega
  · intro hno S hSfin hSne
    by_contra! hgt
    refine hno ⟨(⊤ : G.Subgraph).induce S, hSne.to_subtype, fun v ↦ ?_⟩
    have himg : Subtype.val '' ((⊤ : G.Subgraph).induce S).coe.neighborSet v =
        {w ∈ S | G.Adj v.1 w} := by
      ext w
      exact ⟨fun ⟨⟨_, hw⟩, hadj, rfl⟩ ↦ ⟨hw, hadj.2.2⟩,
        fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, ⟨v.2, hw, hadj⟩, rfl⟩⟩
    have hncard : (((⊤ : G.Subgraph).induce S).coe.neighborSet v).ncard =
        {w ∈ S | G.Adj v.1 w}.ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hncard]
    exact hgt v.1 v.2

/-- A finite graph `G` is `d`-degenerate if and only if no nonempty finite induced subgraph `G[S]`
has minimum degree at least `d + 1`. -/
theorem isDegenerate_iff_forall_induce_not_minDegree_ge [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → ¬ d + 1 ≤ (G.induce (S : Set V)).minDegree :=
  isSubgraphDegenerate_iff_isDegenerate.symm.trans
    isSubgraphDegenerate_iff_forall_induce_not_minDegree_ge

/-- A finite graph `G` is `d`-degenerate if and only if `G` contains no nonempty subgraph `H` in
which every vertex has at least `d + 1` neighbors in `H`. -/
theorem isDegenerate_iff_forall_subgraph_not_minDegree_ge [Finite V]
    {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔
      ¬ ∃ H : G.Subgraph,
        Nonempty H.verts ∧ ∀ v : H.verts, d + 1 ≤ (H.coe.neighborSet v).ncard :=
  isSubgraphDegenerate_iff_isDegenerate.symm.trans
    isSubgraphDegenerate_iff_forall_subgraph_not_minDegree_ge

end SubgraphCharacterization

/-! ### Component-Adjusted Edge Bounds for `2`-Degenerate Graphs -/

section ComponentEdgeBounds

variable {V : Type*}

/-- Additive edge bound from a `2`-degeneracy ordering on `n ≥ 2` vertices:
`#G.edgeFinset + 3 ≤ 2 * n`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_add_three_le {G : SimpleGraph V}
    [Fintype G.edgeSet] {n : ℕ} {ord : Fin n ≃ V}
    (hn : 2 ≤ n) (h : G.IsDegeneracyOrdering 2 ord) :
    #G.edgeFinset + 3 ≤ 2 * n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord]
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : #(G.earlierNeighborFinset ord 0) = 0 :=
    Nat.eq_zero_of_le_zero (G.card_earlierNeighborFinset_le ord 0)
  have h1 : #(G.earlierNeighborFinset ord (Fin.succ 0)) ≤ 1 := by
    simpa using G.card_earlierNeighborFinset_le ord (Fin.succ 0)
  have hrest : ∑ i : Fin m, #(G.earlierNeighborFinset ord i.succ.succ) ≤ 2 * m := by
    calc ∑ i : Fin m, #(G.earlierNeighborFinset ord i.succ.succ)
        ≤ ∑ _ : Fin m, 2 := Finset.sum_le_sum fun i _ ↦ hord i.succ.succ
      _ = 2 * m := by simp [mul_comm]
  omega

/-- Edge bound from a `2`-degeneracy ordering on `n ≥ 2` vertices: `#G.edgeFinset ≤ 2 * n - 3`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le_two_mul_sub_three {G : SimpleGraph V}
    [Fintype G.edgeSet] {n : ℕ} {ord : Fin n ≃ V}
    (hn : 2 ≤ n) (h : G.IsDegeneracyOrdering 2 ord) :
    #G.edgeFinset ≤ 2 * n - 3 :=
  Nat.le_sub_of_add_le (h.card_edgeFinset_add_three_le hn)

/-- Edge bound for a finite `2`-subgraph-degenerate graph on at least `2` vertices:
`#G.edgeFinset ≤ 2 * Fintype.card V - 3`. -/
theorem IsSubgraphDegenerate.card_edgeFinset_le_two_mul_sub_three [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    (h : G.IsSubgraphDegenerate 2) (hn : 2 ≤ Fintype.card V) :
    #G.edgeFinset ≤ 2 * Fintype.card V - 3 := by
  obtain ⟨ord, hord⟩ := h.isDegenerate
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  exact hcard ▸ hord.card_edgeFinset_le_two_mul_sub_three (hcard ▸ hn)

/-- The finset of isolated vertices of a finite simple graph `G`. -/
noncomputable def isolatedVertexFinset {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter G.IsIsolated

/-- Membership characterization of `SimpleGraph.isolatedVertexFinset`. -/
@[simp, grind =]
theorem mem_isolatedVertexFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ G.isolatedVertexFinset ↔ G.IsIsolated v := by
  classical
  simp [isolatedVertexFinset]

/-- Component-adjusted edge bound in `ℕ` for a finite `2`-subgraph-degenerate graph: if `G` has
at least `κ` connected components and at most `ι` isolated vertices, then
`#G.edgeFinset + 3 * κ ≤ 2 * Fintype.card V + ι`. -/
theorem IsSubgraphDegenerate.card_edgeFinset_add_three_mul_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (h : G.IsSubgraphDegenerate 2) {κ ι : ℕ}
    (hκ : κ ≤ Fintype.card G.ConnectedComponent)
    (hι : #G.isolatedVertexFinset ≤ ι) :
    #G.edgeFinset + 3 * κ ≤ 2 * Fintype.card V + ι := by
  classical
  have hcomp : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard + 3 ≤
        2 * Fintype.card c + if Fintype.card c = 1 then 1 else 0 := by
    intro c
    have hpos : 0 < Fintype.card c := Fintype.card_pos_iff.mpr ⟨⟨c.out, c.out_eq⟩⟩
    split_ifs with hc1
    · have hsub : Subsingleton c := Fintype.card_le_one_iff_subsingleton.mp hc1.le
      have hempty : c.toSimpleGraph.edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
          intro hadj
          exact c.toSimpleGraph.loopless.irrefl u (Subsingleton.elim u v ▸ hadj)
      rw [hempty, Set.ncard_empty, hc1]
    · have hc2 : 2 ≤ Fintype.card c := by omega
      have hdeg : c.toSimpleGraph.IsSubgraphDegenerate 2 := h.induce c.supp
      obtain ⟨ord, hord⟩ := hdeg.isDegenerate
      have hcard : Nat.card c = Fintype.card c := Nat.card_eq_fintype_card
      have hedge : #c.toSimpleGraph.edgeFinset + 3 ≤ 2 * Fintype.card c :=
        hcard ▸ hord.card_edgeFinset_add_three_le (hcard ▸ hc2)
      rwa [← coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G.ConnectedComponent))
    fun c _ ↦ hcomp c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hedgesum : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = #G.edgeFinset := by
    rw [G.sum_connectedComponent_ncard_edgeSet, ← coe_edgeFinset, Set.ncard_coe_finset]
  have hvertsum : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    have hnc : ∀ c : G.ConnectedComponent, Fintype.card c = c.supp.ncard := fun c ↦ by
      rw [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card]
    simp_rw [hnc, G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
  have hisosum : (∑ c : G.ConnectedComponent, if Fintype.card c = 1 then 1 else 0) ≤
      #G.isolatedVertexFinset := by
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn (fun c ↦ c.out) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_)
    · have hc1 : Fintype.card c = 1 := (Finset.mem_filter.mp hc).2
      have hsub : Subsingleton c := Fintype.card_le_one_iff_subsingleton.mp hc1.le
      rw [Finset.mem_coe, mem_isolatedVertexFinset]
      intro w hadj
      have hw : w ∈ c := (c.mem_supp_congr_adj hadj).mp c.out_eq
      have hsame : Quot.out c = w :=
        congrArg Subtype.val (Subsingleton.elim (⟨c.out, c.out_eq⟩ : c) ⟨w, hw⟩)
      exact G.loopless.irrefl w (hsame ▸ (hadj : G.Adj (Quot.out c) w))
    · exact c₁.out_eq.symm.trans ((congrArg G.connectedComponentMk heq).trans c₂.out_eq)
  have hconst : ∑ _ : G.ConnectedComponent, 3 = 3 * Fintype.card G.ConnectedComponent := by
    simp [mul_comm]
  rw [hedgesum, hconst, ← Finset.mul_sum, hvertsum] at hsum
  omega

/-- Component-adjusted edge bound in `ℤ` for a finite `2`-subgraph-degenerate graph: if `G` has
at least `κ` connected components and at most `ι` isolated vertices, then
`(G.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) - 3 * (κ : ℤ) + (ι : ℤ)`. -/
theorem IsSubgraphDegenerate.int_card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (h : G.IsSubgraphDegenerate 2) {κ ι : ℕ}
    (hκ : κ ≤ Fintype.card G.ConnectedComponent)
    (hι : #G.isolatedVertexFinset ≤ ι) :
    (#G.edgeFinset : ℤ) ≤ 2 * (Fintype.card V : ℤ) - 3 * (κ : ℤ) + (ι : ℤ) := by
  have hnat := h.card_edgeFinset_add_three_mul_le hκ hι
  omega

/-- Component-adjusted edge bound in `ℕ` for a finite `2`-degenerate graph: if `G` has at least
`κ` connected components and at most `ι` isolated vertices, then
`#G.edgeFinset + 3 * κ ≤ 2 * Fintype.card V + ι`. -/
theorem IsDegenerate.card_edgeFinset_add_three_mul_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (h : G.IsDegenerate 2) {κ ι : ℕ}
    (hκ : κ ≤ Fintype.card G.ConnectedComponent)
    (hι : #G.isolatedVertexFinset ≤ ι) :
    #G.edgeFinset + 3 * κ ≤ 2 * Fintype.card V + ι :=
  h.isSubgraphDegenerate.card_edgeFinset_add_three_mul_le hκ hι

/-- Component-adjusted edge bound in `ℤ` for a finite `2`-degenerate graph: if `G` has at least
`κ` connected components and at most `ι` isolated vertices, then
`(G.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) - 3 * (κ : ℤ) + (ι : ℤ)`. -/
theorem IsDegenerate.int_card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    (h : G.IsDegenerate 2) {κ ι : ℕ}
    (hκ : κ ≤ Fintype.card G.ConnectedComponent)
    (hι : #G.isolatedVertexFinset ≤ ι) :
    (#G.edgeFinset : ℤ) ≤ 2 * (Fintype.card V : ℤ) - 3 * (κ : ℤ) + (ι : ℤ) :=
  h.isSubgraphDegenerate.int_card_edgeFinset_le hκ hι

end ComponentEdgeBounds

/-! ### Structural Closure Properties of Graph Classes -/

section GraphClasses

universe u

/-- A class `F` of simple graphs is *isomorphism-invariant* if `F G` and `G ≃g H` imply `F H`. -/
@[expose] def IsIsoInvariantClass (F : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, F G → G ≃g H → F H

/-- Definitional expansion of `SimpleGraph.IsIsoInvariantClass`. -/
theorem isIsoInvariantClass_def (F : ∀ {W : Type u}, SimpleGraph W → Prop) :
    IsIsoInvariantClass F =
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, F G → G ≃g H → F H := rfl

/-- Logical characterization of `SimpleGraph.IsIsoInvariantClass`. -/
@[simp, grind =]
theorem isIsoInvariantClass_iff {F : ∀ {W : Type u}, SimpleGraph W → Prop} :
    IsIsoInvariantClass F ↔
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, F G → G ≃g H → F H := Iff.rfl

/-- A class `F` of simple graphs is *hereditary* if `F G` implies `F (G.induce S)` for every
vertex subset `S : Set V`. -/
@[expose] def IsInducedClosedClass (F : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V}, F G → ∀ S : Set V, F (G.induce S)

/-- Definitional expansion of `SimpleGraph.IsInducedClosedClass`. -/
theorem isInducedClosedClass_def (F : ∀ {W : Type u}, SimpleGraph W → Prop) :
    IsInducedClosedClass F =
      ∀ {V : Type u} {G : SimpleGraph V}, F G → ∀ S : Set V, F (G.induce S) := rfl

/-- Logical characterization of `SimpleGraph.IsInducedClosedClass`. -/
@[simp, grind =]
theorem isInducedClosedClass_iff {F : ∀ {W : Type u}, SimpleGraph W → Prop} :
    IsInducedClosedClass F ↔
      ∀ {V : Type u} {G : SimpleGraph V}, F G → ∀ S : Set V, F (G.induce S) := Iff.rfl

/-- A class `F` of simple graphs is *monotone* if `F G` and `H ≤ G` imply `F H`. -/
@[expose] def IsMonotoneClass (F : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {V : Type u} {G H : SimpleGraph V}, F G → H ≤ G → F H

/-- Definitional expansion of `SimpleGraph.IsMonotoneClass`. -/
theorem isMonotoneClass_def (F : ∀ {W : Type u}, SimpleGraph W → Prop) :
    IsMonotoneClass F =
      ∀ {V : Type u} {G H : SimpleGraph V}, F G → H ≤ G → F H := rfl

/-- Logical characterization of `SimpleGraph.IsMonotoneClass`. -/
@[simp, grind =]
theorem isMonotoneClass_iff {F : ∀ {W : Type u}, SimpleGraph W → Prop} :
    IsMonotoneClass F ↔
      ∀ {V : Type u} {G H : SimpleGraph V}, F G → H ≤ G → F H := Iff.rfl

/-- A class `F` of simple graphs is *closed under disjoint unions* if `F G` and `F H` imply
`F (G ⊕g H)`. -/
@[expose] def IsUnionClosedClass (F : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, F G → F H → F (G ⊕g H)

/-- Definitional expansion of `SimpleGraph.IsUnionClosedClass`. -/
theorem isUnionClosedClass_def (F : ∀ {W : Type u}, SimpleGraph W → Prop) :
    IsUnionClosedClass F =
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, F G → F H → F (G ⊕g H) := rfl

/-- Logical characterization of `SimpleGraph.IsUnionClosedClass`. -/
@[simp, grind =]
theorem isUnionClosedClass_iff {F : ∀ {W : Type u}, SimpleGraph W → Prop} :
    IsUnionClosedClass F ↔
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, F G → F H → F (G ⊕g H) := Iff.rfl

/-- A class `F` of simple graphs is *bridge-addable* if whenever `F G` holds and `u, v` lie in
distinct connected components of `G`, adding the edge `u-v` yields `F (G ⊔ edge u v)`. -/
@[expose] def IsBridgeAddableClass (F : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} {u v : V},
    F G → G.connectedComponentMk u ≠ G.connectedComponentMk v → F (G ⊔ edge u v)

/-- Definitional expansion of `SimpleGraph.IsBridgeAddableClass`. -/
theorem isBridgeAddableClass_def (F : ∀ {W : Type u}, SimpleGraph W → Prop) :
    IsBridgeAddableClass F =
      ∀ {V : Type u} {G : SimpleGraph V} {u v : V},
        F G → G.connectedComponentMk u ≠ G.connectedComponentMk v → F (G ⊔ edge u v) := rfl

/-- Logical characterization of `SimpleGraph.IsBridgeAddableClass`. -/
@[simp, grind =]
theorem isBridgeAddableClass_iff {F : ∀ {W : Type u}, SimpleGraph W → Prop} :
    IsBridgeAddableClass F ↔
      ∀ {V : Type u} {G : SimpleGraph V} {u v : V},
        F G → G.connectedComponentMk u ≠ G.connectedComponentMk v → F (G ⊔ edge u v) := Iff.rfl

/-- The class of bipartite simple graphs is isomorphism-invariant. -/
theorem isBipartite_isIsoInvariantClass : IsIsoInvariantClass IsBipartite :=
  fun hG e ↦ hG.of_hom e.symm.toHom

/-- The class of bipartite simple graphs is hereditary. -/
theorem isBipartite_isInducedClosedClass : IsInducedClosedClass IsBipartite :=
  fun hG S ↦ hG.of_hom (Embedding.induce S).toHom

/-- The class of bipartite simple graphs is monotone. -/
theorem isBipartite_isMonotoneClass : IsMonotoneClass IsBipartite :=
  fun hG hHG ↦ hG.of_hom (Hom.ofLE hHG)

/-- The class of bipartite simple graphs is closed under disjoint unions. -/
theorem isBipartite_isUnionClosedClass : IsUnionClosedClass IsBipartite := by
  rintro V W G H ⟨C₁⟩ ⟨C₂⟩
  refine ⟨Coloring.mk (Sum.elim C₁ C₂) ?_⟩
  rintro (a | a) (b | b) hadj
  · exact C₁.valid (sum_adj_inl.mp hadj)
  · simp at hadj
  · simp at hadj
  · exact C₂.valid (sum_adj_inr.mp hadj)

/-- The class of bipartite simple graphs is bridge-addable: adding an edge between distinct
connected components preserves `2`-colorability by flipping the two colors on one component if
necessary. -/
theorem isBipartite_isBridgeAddableClass : IsBridgeAddableClass IsBipartite := by
  classical
  rintro V G u v ⟨C⟩ huv
  by_cases hcol : C u = C v
  · let flip : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hflip_ne : ∀ a : Fin 2, a ≠ flip a := by decide
    let C' : V → Fin 2 := fun x ↦
      if G.connectedComponentMk x = G.connectedComponentMk v then flip (C x) else C x
    refine ⟨Coloring.mk C' ?_⟩
    intro x y hadj
    rcases (sup_adj G (edge u v) x y).mp hadj with hG | hedge
    · have hcc : G.connectedComponentMk x = G.connectedComponentMk y :=
        ConnectedComponent.connectedComponentMk_eq_of_adj hG
      dsimp only [C']
      rw [hcc]
      split_ifs
      · exact flip.injective.ne (C.valid hG)
      · exact C.valid hG
    · rw [edge_adj] at hedge
      have hcu : C' u = C u := ite_eq_right huv
      have hcv : C' v = flip (C v) := ite_eq_left rfl
      rcases hedge.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy, hcu, hcv, hcol]
        exact hflip_ne (C v)
      · rw [hx, hy, hcv, hcu, hcol]
        exact (hflip_ne (C v)).symm
  · refine ⟨Coloring.mk C ?_⟩
    intro x y hadj
    rcases (sup_adj G (edge u v) x y).mp hadj with hG | hedge
    · exact C.valid hG
    · rw [edge_adj] at hedge
      rcases hedge.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact hcol
      · rw [hx, hy]; exact Ne.symm hcol

end GraphClasses

/-! ### Concrete Witnesses -/

section Witnesses

/-- Tightness witness on `cycleGraph 3` (`C₃ ≃ K₃`): `C₃` is `2`-subgraph-degenerate with `3`
vertices, `3` edges, `1` connected component, and `0` isolated vertices, attaining equality
`3 + 3 * 1 = 2 * 3 + 0` in the component-adjusted edge bound. -/
theorem cycleGraph_three_component_edge_bound_tight :
    (cycleGraph 3).IsSubgraphDegenerate 2 ∧
    #(cycleGraph 3).edgeFinset = 3 ∧
    Fintype.card (cycleGraph 3).ConnectedComponent = 1 ∧
    #(cycleGraph 3).isolatedVertexFinset = 0 ∧
    #(cycleGraph 3).edgeFinset + 3 * Fintype.card (cycleGraph 3).ConnectedComponent =
      2 * Fintype.card (Fin 3) + #(cycleGraph 3).isolatedVertexFinset := by
  have hdeg : (cycleGraph 3).IsSubgraphDegenerate 2 := by
    simpa using isSubgraphDegenerate_card_sub_one_of_finite (cycleGraph 3)
  have hedge : #(cycleGraph 3).edgeFinset = 3 := by decide
  have hcomp : Fintype.card (cycleGraph 3).ConnectedComponent = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨(cycleGraph 3).connectedComponentMk 0, ConnectedComponent.ind fun v ↦
      ConnectedComponent.sound ((connected_cycleGraph_add_one (n := 2)).preconnected v 0)⟩
  have hiso : #(cycleGraph 3).isolatedVertexFinset = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_isolatedVertexFinset] at hv
    have hadj : ∀ w : Fin 3, ∃ u : Fin 3, (cycleGraph 3).Adj w u := by decide
    obtain ⟨u, hu⟩ := hadj v
    exact hv u hu
  refine ⟨hdeg, hedge, hcomp, hiso, ?_⟩
  rw [hedge, hcomp, hiso, Fintype.card_fin]

/-- Separation witness on `completeGraph (Fin 4)` (`K₄`): `K₄` has `4` vertices and
`6 > 2 * 4 - 3 = 5` edges, so `K₄` is not `2`-subgraph-degenerate. -/
theorem not_isSubgraphDegenerate_two_completeGraph_four :
    ¬ (completeGraph (Fin 4)).IsSubgraphDegenerate 2 := by
  intro h2
  have hle := h2.card_edgeFinset_le_two_mul_sub_three (by decide : 2 ≤ Fintype.card (Fin 4))
  have hcard : #(completeGraph (Fin 4)).edgeFinset = 6 := by decide
  rw [hcard, Fintype.card_fin] at hle
  omega

end Witnesses

end SimpleGraph
