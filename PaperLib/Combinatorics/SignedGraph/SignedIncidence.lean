/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.BoxProduct
public import PaperLib.Combinatorics.SignedGraph.Switching
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GraphMinor.NearEmbedding
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unbalanced Cycles, Signed OCP-Treewidth, Signed Minors, and Signed Incidence Matrices

Structural invariants, minor operations, and vertex-edge incidence matrices for signed multigraphs
`SignedGraph α β` on arbitrary vertex and edge types (proved under standard Lean axioms):

1. **Unbalanced circles (`SignedGraph.IsUnbalancedCircle`)**: circles with an odd number of
   negative edges, walk-sign characterization, and switching invariance.
2. **Unbalanced cycle packings (`SignedGraph.HasUnbalancedCyclePacking`,
   `SignedGraph.unbalancedCyclePackingNum`)**: vertex-disjoint unbalanced simple cycles, switching
   and isomorphism invariance, attainment, and `Sg.IsBalanced ↔ Sg.unbalancedCyclePackingNum = 0`.
3. **Signed OCP-treewidth (`SignedGraph.IsSignedOCPTreeDecomposition`,
   `SignedGraph.IsSignedOCPTreeDecompositionOfWidthLe`, `SignedGraph.HasSignedOCPTreewidthLe`,
   `SignedGraph.signedOCPTreewidth`)**: apex-bag tree decompositions, subgraph monotonicity,
   switching invariance, and `Sg.IsBalanced ↔ Sg.signedOCPTreewidth = 0`.
4. **Signed minors (`SignedGraph.contractEdge`, `SignedGraph.IsSignedStepMinor`,
   `SignedGraph.IsSignedMinor`)**: even non-loop edge contraction, universe-polymorphic signed
   minors, and balance preservation.
5. **Signed incidence matrices (`SignedGraph.IsSignedVertexEdgeIncidence`,
   `SignedGraph.IsSignedEdgeVertexIncidence`, `SignedGraph.switchMatrix`,
   `SignedGraph.canonicalIncidence`)**: integer incidence matrices, switching covariance, existence.
6. **Concrete witnesses**: positive and negative witnesses on `K₃` signed triangles.
-/

@[expose] public section

open Set
open scoped Graph Matrix

universe u v u' v' u₁ v₁ u₂ v₂ u₃ v₃

namespace SignedGraph

/-! ### 1. Unbalanced Circles -/

section UnbalancedCircles

variable {α : Type u} {β : Type v} {Sg Sg₁ Sg₂ : SignedGraph α β} {C : Set β}

/-- A circle `C` of `Sg.graph` is unbalanced if it contains an odd number of negative edges. -/
def IsUnbalancedCircle (Sg : SignedGraph α β) (C : Set β) : Prop :=
  Sg.graph.IsCircle C ∧ Odd (C ∩ Sg.negEdgeSet).ncard

/-- Definitional unfolding of `SignedGraph.IsUnbalancedCircle`. -/
theorem isUnbalancedCircle_def (Sg : SignedGraph α β) (C : Set β) :
    Sg.IsUnbalancedCircle C = (Sg.graph.IsCircle C ∧ Odd (C ∩ Sg.negEdgeSet).ncard) := rfl

/-- Characterization of `SignedGraph.IsUnbalancedCircle`. -/
@[simp, grind =] theorem isUnbalancedCircle_iff (Sg : SignedGraph α β) (C : Set β) :
    Sg.IsUnbalancedCircle C ↔ Sg.graph.IsCircle C ∧ Odd (C ∩ Sg.negEdgeSet).ncard := Iff.rfl

theorem IsUnbalancedCircle.isCircle (hC : Sg.IsUnbalancedCircle C) : Sg.graph.IsCircle C := hC.1

theorem IsUnbalancedCircle.subset_edgeSet (hC : Sg.IsUnbalancedCircle C) : C ⊆ E(Sg.graph) :=
  hC.1.subset_edgeSet

theorem IsUnbalancedCircle.finite (hC : Sg.IsUnbalancedCircle C) : C.Finite := hC.1.finite

/-- A circle `C` is unbalanced iff it is a circle of `Sg.graph` that is not balanced. -/
theorem isUnbalancedCircle_iff_isCircle_and_not_isBalancedCircle (Sg : SignedGraph α β)
    (C : Set β) : Sg.IsUnbalancedCircle C ↔ Sg.graph.IsCircle C ∧ ¬ Sg.IsBalancedCircle C := by
  rw [isUnbalancedCircle_def, isBalancedCircle_def, not_and, ← Nat.not_even_iff_odd]
  exact and_congr_right fun hC ↦ ⟨fun h _ ↦ h, fun h ↦ h hC⟩

/-- On any finite edge set `C`, `Sg.IsUnbalancedCircle C` is equivalent to
`Sg.graph.IsCircle C ∧ ¬ Sg.IsBalancedCircle C`. -/
theorem isUnbalancedCircle_iff_not_isBalancedCircle_of_finite (Sg : SignedGraph α β) {C : Set β}
    (_ : C.Finite) : Sg.IsUnbalancedCircle C ↔ Sg.graph.IsCircle C ∧ ¬ Sg.IsBalancedCircle C :=
  Sg.isUnbalancedCircle_iff_isCircle_and_not_isBalancedCircle C

/-- For any circle `C` of `Sg.graph`, `C` is unbalanced if and only if `C` is not balanced. -/
theorem isUnbalancedCircle_iff_not_isBalancedCircle_of_isCircle
    (hC : Sg.graph.IsCircle C) : Sg.IsUnbalancedCircle C ↔ ¬ Sg.IsBalancedCircle C := by
  rw [Sg.isUnbalancedCircle_iff_isCircle_and_not_isBalancedCircle C, and_iff_right hC]

/-- For any cycle `c`, its edge set is an unbalanced circle iff `Sg.walkSign c = .neg`. -/
theorem isUnbalancedCircle_iff_walkSign_eq_neg {u : α} {c : Sg.graph.Walk u u} (hc : c.IsCycle) :
    Sg.IsUnbalancedCircle {e | e ∈ c.edges} ↔ Sg.walkSign c = .neg := by
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hC : Sg.graph.IsCircle {e | e ∈ c.edges} := Graph.isCircle_iff_exists_isCycle.mpr
    ⟨u, c.support_subset_vertexSet_of_pos hpos u c.start_mem_support, c, hc, rfl⟩
  rw [isUnbalancedCircle_iff_not_isBalancedCircle_of_isCircle hC,
    isBalancedCircle_iff_walkSign_eq_pos hc, ← ne_eq, ← Graph.Sign.eq_neg_iff_ne_pos]

/-- Every weakly negative circle is unbalanced. -/
theorem IsWeaklyNegCircle.isUnbalancedCircle (hC : Sg.IsWeaklyNegCircle C) :
    Sg.IsUnbalancedCircle C := ⟨hC.1, by rw [(isWeaklyNegCircle_iff_ncard.mp hC).2]; exact odd_one⟩

/-- Vertex switching preserves unbalanced circles. -/
theorem isUnbalancedCircle_switch_iff (Sg : SignedGraph α β) (X : Set α) (C : Set β) :
    (Sg.switch X).IsUnbalancedCircle C ↔ Sg.IsUnbalancedCircle C := by
  simp only [isUnbalancedCircle_iff_isCircle_and_not_isBalancedCircle, graph_switch,
    isBalancedCircle_switch_iff]

/-- Switching-equivalent signed multigraphs have the same unbalanced circles. -/
theorem SwitchingEquiv.isUnbalancedCircle_iff (h : Sg₁.SwitchingEquiv Sg₂) (C : Set β) :
    Sg₁.IsUnbalancedCircle C ↔ Sg₂.IsUnbalancedCircle C := by
  obtain ⟨X, hG, hsign⟩ := h
  rw [← Sg₁.isUnbalancedCircle_switch_iff X C, isUnbalancedCircle_def, isUnbalancedCircle_def, hG]
  refine and_congr_right fun _ ↦ ?_
  have hinter : C ∩ (Sg₁.switch X).negEdgeSet = C ∩ Sg₂.negEdgeSet := by
    ext e; simp only [mem_inter_iff, mem_negEdgeSet_iff, graph_switch, hG]
    exact and_congr_right fun _ ↦ and_congr_right fun heE ↦ by rw [hsign e heE]
  rw [hinter]

/-- A signed multigraph is balanced if and only if it contains no unbalanced circle. -/
theorem isBalanced_iff_forall_not_isUnbalancedCircle (Sg : SignedGraph α β) :
    Sg.IsBalanced ↔ ∀ C : Set β, ¬ Sg.IsUnbalancedCircle C := by
  simp only [isBalanced_def, isUnbalancedCircle_iff_isCircle_and_not_isBalancedCircle, not_and,
    not_not]

end UnbalancedCircles

/-! ### 2. Unbalanced Cycle Packings and Packing Number -/

section UnbalancedCyclePacking

variable {α : Type u} {β : Type v} {Sg Sg₁ Sg₂ : SignedGraph α β}

/-- A signed multigraph `Sg` *has an unbalanced cycle packing of size `k`* if there exist `k`
simple cycles in `Sg.graph` of walk sign `.neg` whose vertex supports are pairwise disjoint. -/
def HasUnbalancedCyclePacking (Sg : SignedGraph α β) (k : ℕ) : Prop :=
  ∃ C : Fin k → Σ v : α, Sg.graph.Walk v v,
    (∀ i : Fin k, (C i).2.IsCycle ∧ Sg.walkSign (C i).2 = .neg) ∧
    Pairwise (fun i j ↦ List.Disjoint (C i).2.support (C j).2.support)

theorem hasUnbalancedCyclePacking_def (Sg : SignedGraph α β) (k : ℕ) :
    Sg.HasUnbalancedCyclePacking k = (∃ C : Fin k → Σ v : α, Sg.graph.Walk v v,
      (∀ i : Fin k, (C i).2.IsCycle ∧ Sg.walkSign (C i).2 = .neg) ∧
      Pairwise (fun i j ↦ List.Disjoint (C i).2.support (C j).2.support)) := rfl

@[simp, grind =] theorem hasUnbalancedCyclePacking_iff (Sg : SignedGraph α β) (k : ℕ) :
    Sg.HasUnbalancedCyclePacking k ↔ ∃ C : Fin k → Σ v : α, Sg.graph.Walk v v,
      (∀ i : Fin k, (C i).2.IsCycle ∧ Sg.walkSign (C i).2 = .neg) ∧
      Pairwise (fun i j ↦ List.Disjoint (C i).2.support (C j).2.support) := Iff.rfl

theorem HasUnbalancedCyclePacking.zero (Sg : SignedGraph α β) : Sg.HasUnbalancedCyclePacking 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

theorem HasUnbalancedCyclePacking.mono {m n : ℕ} (hmn : m ≤ n)
    (h : Sg.HasUnbalancedCyclePacking n) : Sg.HasUnbalancedCyclePacking m := by
  rcases h with ⟨C, hC, hdisj⟩
  exact ⟨fun i ↦ C (Fin.castLE hmn i), fun i ↦ hC (Fin.castLE hmn i),
    fun _ _ hij ↦ hdisj ((Fin.castLE_injective hmn).ne hij)⟩

theorem HasUnbalancedCyclePacking.one_iff_not_isBalanced (Sg : SignedGraph α β) :
    Sg.HasUnbalancedCyclePacking 1 ↔ ¬ Sg.IsBalanced := by
  rw [isBalanced_iff_forall_isCycle]; push Not
  refine ⟨fun ⟨C, hC, _⟩ ↦ ⟨(C 0).1, (C 0).2, (hC 0).1, Graph.Sign.eq_neg_iff_ne_pos.mp (hC 0).2⟩,
    fun ⟨v, c, hc, hne⟩ ↦ ⟨fun _ ↦ ⟨v, c⟩, fun _ ↦ ⟨hc, Graph.Sign.eq_neg_iff_ne_pos.mpr hne⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩

private lemma walkSign_mapLe_of_isSignedSubgraph {Sg₁ Sg₂ : SignedGraph α β}
    (h : Sg₁.IsSignedSubgraph Sg₂) {u v : α} (w : Sg₁.graph.Walk u v) :
    Sg₂.walkSign (w.mapLe h.1) = Sg₁.walkSign w := by
  induction w with
  | nil => simp
  | @cons _ _ _ e hxy _ ih =>
    rw [Graph.Walk.mapLe_cons, walkSign_cons, walkSign_cons, ih, h.2 e hxy.edge_mem]

theorem HasUnbalancedCyclePacking.of_isSignedSubgraph (h : Sg₁.IsSignedSubgraph Sg₂) {k : ℕ}
    (hk : Sg₁.HasUnbalancedCyclePacking k) : Sg₂.HasUnbalancedCyclePacking k := by
  rcases hk with ⟨C, hC, hdisj⟩
  exact ⟨fun i ↦ ⟨(C i).1, (C i).2.mapLe h.1⟩,
    fun i ↦ ⟨(hC i).1.mapLe h.1, (walkSign_mapLe_of_isSignedSubgraph h (C i).2).trans (hC i).2⟩,
    fun i j hij ↦ by simpa using hdisj hij⟩

theorem hasUnbalancedCyclePacking_switch_iff (Sg : SignedGraph α β) (X : Set α) (k : ℕ) :
    (Sg.switch X).HasUnbalancedCyclePacking k ↔ Sg.HasUnbalancedCyclePacking k := by
  simp only [hasUnbalancedCyclePacking_iff, graph_switch, walkSign_switch_of_closed]

private lemma exists_mem_support_homMapWalk {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G : Graph α₁ β₁} {H : Graph α₂ β₂} (φ : G.Hom H) :
    ∀ {u v : α₁} (w : G.Walk u v) (hu : u ∈ V(G)) {z : α₂}, z ∈ (φ.mapWalk w hu).support →
      ∃ (a : α₁) (ha : a ∈ V(G)), a ∈ w.support ∧ (φ.vertexFun ⟨a, ha⟩).1 = z
  | u, _, .nil, hu, _, hz => by
    simp only [Graph.Hom.mapWalk_nil, Graph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨u, hu, Graph.Walk.start_mem_support _, hz.symm⟩
  | u, _, .cons _ h p, hu, _, hz => by
    rw [Graph.Hom.mapWalk_cons, Graph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨u, hu, Graph.Walk.start_mem_support _, rfl⟩
    · obtain ⟨a, ha, hap, rfl⟩ := exists_mem_support_homMapWalk φ p h.right_mem hz
      exact ⟨a, ha, by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem u hap, rfl⟩

private lemma Iso.hasUnbalancedCyclePacking_imp {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (Φ : Sg₁.Iso Sg₂) {k : ℕ} :
    Sg₁.HasUnbalancedCyclePacking k → Sg₂.HasUnbalancedCyclePacking k := by
  rintro ⟨C, hC, hdisj⟩
  have hpos : ∀ i : Fin k, 0 < (C i).2.length := fun i ↦
    Nat.pos_of_ne_zero fun h0 ↦ (hC i).1.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  let v₀ : Fin k → V(Sg₁.graph) := fun i ↦
    ⟨(C i).1, (C i).2.support_subset_vertexSet_of_pos (hpos i) _ (C i).2.start_mem_support⟩
  let c₀ : ∀ i : Fin k, Sg₁.graph.Walk (v₀ i) (v₀ i) := fun i ↦ (C i).2
  refine ⟨fun i ↦ ⟨(Φ.toGraphIso.vertexEquiv (v₀ i)).1, Φ.toGraphIso.mapWalk (c₀ i)⟩,
    fun i ↦ ⟨(Graph.Iso.isCycle_mapWalk Φ.toGraphIso (c₀ i)).mpr (hC i).1,
      (Φ.walkSign_mapWalk (c₀ i)).trans (hC i).2⟩, fun i j hij x hxi hxj ↦ ?_⟩
  simp only [← Graph.Iso.toHom_mapWalk, Graph.Walk.support_copy] at hxi hxj
  obtain ⟨a, ha, hai, hax⟩ := exists_mem_support_homMapWalk Φ.toGraphIso.toHom (c₀ i) (v₀ i).2 hxi
  obtain ⟨b, hb, hbj, hbx⟩ := exists_mem_support_homMapWalk Φ.toGraphIso.toHom (c₀ j) (v₀ j).2 hxj
  rw [Graph.Iso.toHom_vertexFun] at hax hbx
  obtain rfl : a = b := congrArg Subtype.val
    (Φ.toGraphIso.vertexEquiv.injective (Subtype.ext (hax.trans hbx.symm)))
  exact hdisj hij hai hbj

theorem Iso.hasUnbalancedCyclePacking_iff {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂}
    {β₂ : Type v₂} {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂) (k : ℕ) :
    Sg₁.HasUnbalancedCyclePacking k ↔ Sg₂.HasUnbalancedCyclePacking k :=
  ⟨Φ.hasUnbalancedCyclePacking_imp, Φ.symm.hasUnbalancedCyclePacking_imp⟩

theorem SwitchingEquiv.hasUnbalancedCyclePacking_iff (h : Sg₁.SwitchingEquiv Sg₂) (k : ℕ) :
    Sg₁.HasUnbalancedCyclePacking k ↔ Sg₂.HasUnbalancedCyclePacking k := by
  obtain ⟨X, ⟨Φ⟩⟩ := h.exists_iso_switch
  rw [← Sg₁.hasUnbalancedCyclePacking_switch_iff X k]; exact Φ.hasUnbalancedCyclePacking_iff k

theorem HasUnbalancedCyclePacking.card_le [Finite V(Sg.graph)] {k : ℕ}
    (h : Sg.HasUnbalancedCyclePacking k) : k ≤ Nat.card V(Sg.graph) := by
  classical have _ : Fintype V(Sg.graph) := Fintype.ofFinite V(Sg.graph)
  rcases h with ⟨C, hC, hdisj⟩
  let f : Fin k → V(Sg.graph) := fun i ↦
    ⟨(C i).1, (C i).2.support_subset_vertexSet_of_pos
      (Nat.pos_of_ne_zero fun h0 ↦ (hC i).1.not_nil (Graph.Walk.length_eq_zero_iff.mp h0))
      _ (C i).2.start_mem_support⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hval : (C i).1 = (C j).1 := congrArg Subtype.val hij
    exact hdisj hne (C i).2.start_mem_support (by rw [hval]; exact (C j).2.start_mem_support)
  simpa using Fintype.card_le_of_injective f hinj

theorem bddAbove_hasUnbalancedCyclePacking (Sg : SignedGraph α β) [Finite V(Sg.graph)] :
    BddAbove {k : ℕ | Sg.HasUnbalancedCyclePacking k} :=
      ⟨Nat.card V(Sg.graph), fun _ hk ↦ hk.card_le⟩

/-- The *unbalanced cycle packing number* `Sg.unbalancedCyclePackingNum` of a signed multigraph:
the supremum of the number of pairwise vertex-disjoint unbalanced simple cycles in `Sg`. -/
noncomputable def unbalancedCyclePackingNum (Sg : SignedGraph α β) : ℕ :=
  sSup {k : ℕ | Sg.HasUnbalancedCyclePacking k}

theorem unbalancedCyclePackingNum_def (Sg : SignedGraph α β) :
    Sg.unbalancedCyclePackingNum = sSup {k : ℕ | Sg.HasUnbalancedCyclePacking k} := rfl

scoped instance instFiniteVertexSetSwitch (Sg : SignedGraph α β) [Finite V(Sg.graph)] (X : Set α) :
    Finite V((Sg.switch X).graph) := by rw [graph_switch]; infer_instance

theorem hasUnbalancedCyclePacking_unbalancedCyclePackingNum (Sg : SignedGraph α β)
    [Finite V(Sg.graph)] : Sg.HasUnbalancedCyclePacking Sg.unbalancedCyclePackingNum :=
  Nat.sSup_mem ⟨0, HasUnbalancedCyclePacking.zero Sg⟩ Sg.bddAbove_hasUnbalancedCyclePacking

theorem le_unbalancedCyclePackingNum [Finite V(Sg.graph)] {k : ℕ}
    (h : Sg.HasUnbalancedCyclePacking k) : k ≤ Sg.unbalancedCyclePackingNum :=
  le_csSup Sg.bddAbove_hasUnbalancedCyclePacking h

theorem unbalancedCyclePackingNum_le {n : ℕ}
    (h : ∀ k, Sg.HasUnbalancedCyclePacking k → k ≤ n) : Sg.unbalancedCyclePackingNum ≤ n :=
  csSup_le ⟨0, HasUnbalancedCyclePacking.zero Sg⟩ h

@[simp] theorem le_unbalancedCyclePackingNum_iff (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    (k : ℕ) : k ≤ Sg.unbalancedCyclePackingNum ↔ Sg.HasUnbalancedCyclePacking k :=
  ⟨fun hk ↦ Sg.hasUnbalancedCyclePacking_unbalancedCyclePackingNum.mono hk,
    fun h ↦ Sg.le_unbalancedCyclePackingNum h⟩

theorem unbalancedCyclePackingNum_le_card (Sg : SignedGraph α β) [Finite V(Sg.graph)] :
    Sg.unbalancedCyclePackingNum ≤ Nat.card V(Sg.graph) :=
  Sg.hasUnbalancedCyclePacking_unbalancedCyclePackingNum.card_le

theorem IsSignedSubgraph.unbalancedCyclePackingNum_le [Finite V(Sg₁.graph)] [Finite V(Sg₂.graph)]
    (h : Sg₁.IsSignedSubgraph Sg₂) : Sg₁.unbalancedCyclePackingNum ≤
      Sg₂.unbalancedCyclePackingNum :=
  (Sg₂.le_unbalancedCyclePackingNum_iff Sg₁.unbalancedCyclePackingNum).mpr
    (Sg₁.hasUnbalancedCyclePacking_unbalancedCyclePackingNum.of_isSignedSubgraph h)

@[simp] theorem unbalancedCyclePackingNum_switch (Sg : SignedGraph α β)
    (X : Set α) : (Sg.switch X).unbalancedCyclePackingNum = Sg.unbalancedCyclePackingNum := by
  simp only [unbalancedCyclePackingNum_def, hasUnbalancedCyclePacking_switch_iff]

theorem SwitchingEquiv.unbalancedCyclePackingNum_eq
    (h : Sg₁.SwitchingEquiv Sg₂) : Sg₁.unbalancedCyclePackingNum =
      Sg₂.unbalancedCyclePackingNum := by
  simp only [unbalancedCyclePackingNum_def]; congr 1; ext k; exact h.hasUnbalancedCyclePacking_iff k

theorem Iso.unbalancedCyclePackingNum_eq {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (Φ : Sg₁.Iso Sg₂) : Sg₁.unbalancedCyclePackingNum = Sg₂.unbalancedCyclePackingNum := by
  simp only [unbalancedCyclePackingNum_def]; congr 1; ext k; exact Φ.hasUnbalancedCyclePacking_iff k

/-- A finite-vertex signed multigraph is balanced if and only if its unbalanced cycle packing
number is `0`. -/
theorem isBalanced_iff_unbalancedCyclePackingNum_eq_zero (Sg : SignedGraph α β)
    [Finite V(Sg.graph)] : Sg.IsBalanced ↔ Sg.unbalancedCyclePackingNum = 0 := by
  have h1 : 1 ≤ Sg.unbalancedCyclePackingNum ↔ ¬ Sg.IsBalanced :=
    (Sg.le_unbalancedCyclePackingNum_iff 1).trans
      (HasUnbalancedCyclePacking.one_iff_not_isBalanced Sg)
  exact ⟨fun hbal ↦ by by_contra hne; exact h1.mp (Nat.pos_of_ne_zero hne) hbal,
    fun h0 ↦ by by_contra hnb; have := h1.mpr hnb; omega⟩

theorem unbalancedCyclePackingNum_pos_iff (Sg : SignedGraph α β) [Finite V(Sg.graph)] :
    0 < Sg.unbalancedCyclePackingNum ↔ ¬ Sg.IsBalanced := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← Sg.isBalanced_iff_unbalancedCyclePackingNum_eq_zero]

end UnbalancedCyclePacking

/-! ### 3. Induced Signed Subgraphs, Vertex Deletion, and Signed OCP-Treewidth -/

section SignedOCPTreewidth

variable {α : Type u} {β : Type v} {I J : Type*} {Sg Sg₁ Sg₂ : SignedGraph α β}

theorem vertexSet_induce (Sg : SignedGraph α β) (X : Set α) :
    V((Sg.induce X).graph) = X := rfl

theorem induce_isLink (Sg : SignedGraph α β) (X : Set α) (e : β) (x y : α) :
    (Sg.induce X).graph.IsLink e x y ↔ Sg.graph.IsLink e x y ∧ x ∈ X ∧ y ∈ X := Iff.rfl

@[simp] theorem induce_vertexSet (Sg : SignedGraph α β) : Sg.induce V(Sg.graph) = Sg := by
  ext <;> simp

/-- Deleting a vertex set `X` from `Sg` deletes `X` from `Sg.graph` and retains `Sg.sign`. -/
def deleteVerts (Sg : SignedGraph α β) (X : Set α) : SignedGraph α β :=
  ⟨Sg.graph.deleteVerts X, Sg.sign⟩

theorem deleteVerts_def (Sg : SignedGraph α β) (X : Set α) :
    Sg.deleteVerts X = ⟨Sg.graph.deleteVerts X, Sg.sign⟩ := rfl

@[simp] theorem graph_deleteVerts (Sg : SignedGraph α β) (X : Set α) :
    (Sg.deleteVerts X).graph = Sg.graph.deleteVerts X := rfl

@[simp] theorem sign_deleteVerts (Sg : SignedGraph α β) (X : Set α) :
    (Sg.deleteVerts X).sign = Sg.sign := rfl

theorem deleteVerts_isSignedSubgraph (Sg : SignedGraph α β) (X : Set α) :
    (Sg.deleteVerts X).IsSignedSubgraph Sg := ⟨Sg.graph.deleteVerts_le, fun _ _ ↦ rfl⟩

/-- `(T, B, A)` is a *signed OCP-tree decomposition* of `Sg` if `(T, B)` is a tree decomposition
of `Sg.graph` and each bag `B t` has an apex subset `A t ⊆ B t` such that `B t \ A t` is closed
under simple paths in `Sg.graph.deleteVerts (A t)`. -/
def IsSignedOCPTreeDecomposition (Sg : SignedGraph α β) (T : SimpleGraph I)
    (B A : I → Set α) : Prop :=
  T.IsTree ∧ (⋃ t, B t) = V(Sg.graph) ∧
    (∀ ⦃e : β⦄ ⦃u v : α⦄, Sg.graph.IsLink e u v → ∃ t : I, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v ∈ V(Sg.graph), (T.induce {t : I | v ∈ B t}).Preconnected) ∧ (∀ t : I, A t ⊆ B t) ∧
    (∀ t : I, ∀ ⦃u v : α⦄, u ∈ B t \ A t → v ∈ B t \ A t →
      ∀ ⦃p : (Sg.graph.deleteVerts (A t)).Walk u v⦄, p.IsPath →
        ∀ ⦃w : α⦄, w ∈ p.support → w ∈ B t \ A t)

theorem isSignedOCPTreeDecomposition_def (Sg : SignedGraph α β) (T : SimpleGraph I)
    (B A : I → Set α) :
    Sg.IsSignedOCPTreeDecomposition T B A =
      (T.IsTree ∧ (⋃ t, B t) = V(Sg.graph) ∧
        (∀ ⦃e : β⦄ ⦃u v : α⦄, Sg.graph.IsLink e u v → ∃ t : I, u ∈ B t ∧ v ∈ B t) ∧
        (∀ v ∈ V(Sg.graph), (T.induce {t : I | v ∈ B t}).Preconnected) ∧ (∀ t : I, A t ⊆ B t) ∧
        (∀ t : I, ∀ ⦃u v : α⦄, u ∈ B t \ A t → v ∈ B t \ A t →
          ∀ ⦃p : (Sg.graph.deleteVerts (A t)).Walk u v⦄, p.IsPath →
            ∀ ⦃w : α⦄, w ∈ p.support → w ∈ B t \ A t)) := rfl

@[simp, grind =]
theorem isSignedOCPTreeDecomposition_iff (Sg : SignedGraph α β) (T : SimpleGraph I)
    (B A : I → Set α) :
    Sg.IsSignedOCPTreeDecomposition T B A ↔
      T.IsTree ∧ (⋃ t, B t) = V(Sg.graph) ∧
        (∀ ⦃e : β⦄ ⦃u v : α⦄, Sg.graph.IsLink e u v → ∃ t : I, u ∈ B t ∧ v ∈ B t) ∧
        (∀ v ∈ V(Sg.graph), (T.induce {t : I | v ∈ B t}).Preconnected) ∧ (∀ t : I, A t ⊆ B t) ∧
        (∀ t : I, ∀ ⦃u v : α⦄, u ∈ B t \ A t → v ∈ B t \ A t →
          ∀ ⦃p : (Sg.graph.deleteVerts (A t)).Walk u v⦄, p.IsPath →
            ∀ ⦃w : α⦄, w ∈ p.support → w ∈ B t \ A t) := Iff.rfl

theorem IsSignedOCPTreeDecomposition.comap_treeIso {T : SimpleGraph I} {T' : SimpleGraph J}
    {B A : I → Set α} (h : Sg.IsSignedOCPTreeDecomposition T B A) (e : T' ≃g T) :
    Sg.IsSignedOCPTreeDecomposition T' (B ∘ e) (A ∘ e) := by
  rcases h with ⟨hT, huniv, hedge, hfib, hsub, hpath⟩
  refine ⟨e.isTree_iff.mpr hT, ?_, ?_, ?_, fun t ↦ hsub (e t), fun t ↦ hpath (e t)⟩
  · ext v; simp only [mem_iUnion, Function.comp_apply]
    refine ⟨fun ⟨t, ht⟩ ↦ huniv ▸ mem_iUnion.mpr ⟨e t, ht⟩, fun hv ↦ ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp (huniv.symm ▸ hv); exact ⟨e.symm t, by simpa using ht⟩
  · intro f u v huv; obtain ⟨t, hu, hv⟩ := hedge huv
    exact ⟨e.symm t, by simpa using hu, by simpa using hv⟩
  · intro v hv ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    obtain ⟨p⟩ := hfib v hv ⟨e t₁, ht₁⟩ ⟨e t₂, ht₂⟩
    have hmem : ∀ z : {t | v ∈ B t}, v ∈ (B ∘ e) (e.symm z.1) := fun z ↦ by
      change v ∈ B (e (e.symm z.1)); rw [e.apply_symm_apply]; exact z.2
    let φ : T.induce {t | v ∈ B t} →g T'.induce {t' | v ∈ (B ∘ e) t'} :=
      ⟨fun z ↦ ⟨e.symm z.1, hmem z⟩, fun hadj ↦ e.symm.map_rel_iff.mpr hadj⟩
    exact ⟨(p.map φ).copy (Subtype.ext (e.symm_apply_apply t₁))
      (Subtype.ext (e.symm_apply_apply t₂))⟩

/-- A signed OCP-tree decomposition `(T, B, A)` has *OCP-width at most `k`* if `(T, B)` has
adhesion at most `k` and every bag `B t` is finite with
`(A t).ncard + (Sg.induce (B t \ A t)).unbalancedCyclePackingNum ≤ k`. -/
def IsSignedOCPTreeDecompositionOfWidthLe (Sg : SignedGraph α β) (T : SimpleGraph I)
    (B A : I → Set α) (k : ℕ) : Prop :=
  Sg.IsSignedOCPTreeDecomposition T B A ∧ SimpleGraph.HasAdhesionLe T B k ∧
    ∀ t : I, (B t).Finite ∧ (A t).ncard + (Sg.induce (B t \ A t)).unbalancedCyclePackingNum ≤ k

theorem isSignedOCPTreeDecompositionOfWidthLe_def (Sg : SignedGraph α β) (T : SimpleGraph I)
    (B A : I → Set α) (k : ℕ) :
    Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k =
      (Sg.IsSignedOCPTreeDecomposition T B A ∧ SimpleGraph.HasAdhesionLe T B k ∧
        ∀ t : I, (B t).Finite ∧
          (A t).ncard + (Sg.induce (B t \ A t)).unbalancedCyclePackingNum ≤ k) := rfl

@[simp, grind =]
theorem isSignedOCPTreeDecompositionOfWidthLe_iff (Sg : SignedGraph α β) (T : SimpleGraph I)
    (B A : I → Set α) (k : ℕ) :
    Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k ↔
      Sg.IsSignedOCPTreeDecomposition T B A ∧ SimpleGraph.HasAdhesionLe T B k ∧
        ∀ t : I, (B t).Finite ∧
          (A t).ncard + (Sg.induce (B t \ A t)).unbalancedCyclePackingNum ≤ k := Iff.rfl

theorem IsSignedOCPTreeDecompositionOfWidthLe.apex_add_packingNum_le
    {T : SimpleGraph I} {B A : I → Set α} {k : ℕ}
    (h : Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k) (t : I) :
    (A t).ncard + (Sg.induce (B t \ A t)).unbalancedCyclePackingNum ≤ k := (h.2.2 t).2

/-- `Sg` *has signed OCP-treewidth at most `k`* if it admits a width-`≤ k` signed OCP-tree
decomposition on a finite tree `Fin n`. -/
def HasSignedOCPTreewidthLe (Sg : SignedGraph α β) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (B A : Fin n → Set α),
    Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k

theorem hasSignedOCPTreewidthLe_def (Sg : SignedGraph α β) (k : ℕ) :
    Sg.HasSignedOCPTreewidthLe k = (∃ (n : ℕ) (T : SimpleGraph (Fin n)) (B A : Fin n → Set α),
      Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k) := rfl

@[simp, grind =] theorem hasSignedOCPTreewidthLe_iff (Sg : SignedGraph α β) (k : ℕ) :
    Sg.HasSignedOCPTreewidthLe k ↔ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (B A : Fin n → Set α),
      Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k := Iff.rfl

theorem HasSignedOCPTreewidthLe.of_finite [Finite I] {T : SimpleGraph I} {B A : I → Set α}
    {k : ℕ} (h : Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k) :
    Sg.HasSignedOCPTreewidthLe k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, T.comap e, B ∘ e, A ∘ e,
    h.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl },
    fun _ _ hadj ↦ h.2.1 hadj, fun t ↦ h.2.2 (e t)⟩

theorem HasSignedOCPTreewidthLe.mono {m n : ℕ} (h : Sg.HasSignedOCPTreewidthLe m)
    (hmn : m ≤ n) : Sg.HasSignedOCPTreewidthLe n := by
  rcases h with ⟨N, T, B, A, hTD, hadh, hbags⟩
  exact ⟨N, T, B, A, hTD, hadh.mono hmn, fun t ↦ ⟨(hbags t).1, (hbags t).2.trans hmn⟩⟩

theorem HasSignedOCPTreewidthLe.of_isSignedSubgraph (h : Sg₁.IsSignedSubgraph Sg₂) {k : ℕ}
    (hk : Sg₂.HasSignedOCPTreewidthLe k) : Sg₁.HasSignedOCPTreewidthLe k := by
  rcases hk with ⟨n, T, B, A, ⟨hT, huniv, hedge, hfib, hsub, hpath⟩, hadh, hbags⟩
  have hV : V(Sg₁.graph) ⊆ V(Sg₂.graph) := h.1.vertexSet_mono
  let B' : Fin n → Set α := fun t ↦ B t ∩ V(Sg₁.graph)
  let A' : Fin n → Set α := fun t ↦ A t ∩ V(Sg₁.graph)
  have hB'_eq (t : Fin n) : B' t \ A' t = (B t \ A t) ∩ V(Sg₁.graph) := by
    ext x; simp [B', A']; tauto
  refine ⟨n, T, B', A', ⟨hT, ?_, ?_, ?_, fun t ↦ inter_subset_inter_left _ (hsub t), ?_⟩,
    fun s t hadj ↦ ?_, fun t ↦ ?_⟩
  · ext v; simp only [mem_iUnion, mem_inter_iff, B']
    refine ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp (huniv.symm ▸ hV hv); exact ⟨t, ht, hv⟩
  · intro e u v huv; obtain ⟨t, hu, hv⟩ := hedge (h.1.isLink_mono huv)
    exact ⟨t, ⟨hu, huv.left_mem⟩, ⟨hv, huv.right_mem⟩⟩
  · intro v hv
    have hset : {t : Fin n | v ∈ B' t} = {t : Fin n | v ∈ B t} := by ext t; simp [B', hv]
    change (T.induce {t : Fin n | v ∈ B' t}).Preconnected; rw [hset]; exact hfib v (hV hv)
  · intro t u v hu hv p hp w hw; rw [hB'_eq t] at hu hv ⊢
    cases p with
    | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu
    | @cons _ y _ e hxy q =>
      let p' : (Sg₁.graph.deleteVerts (A' t)).Walk u v := .cons e hxy q
      have hw' := p'.support_subset_vertexSet_of_pos (by simp [p']) w hw
      rw [Graph.vertexSet_deleteVerts] at hw'
      have hle_del : Sg₁.graph.deleteVerts (A' t) ≤ Sg₂.graph.deleteVerts (A t) :=
        { vertexSet_mono := fun z hz ↦ by
            rw [Graph.vertexSet_deleteVerts] at hz ⊢; exact ⟨hV hz.1, fun hzA ↦ hz.2 ⟨hzA, hz.1⟩⟩
          isLink_mono := fun _ _ _ hlink ↦ by
            rw [Graph.deleteVerts_isLink] at hlink ⊢
            exact ⟨h.1.isLink_mono hlink.1, fun hxA ↦ hlink.2.1 ⟨hxA, hlink.1.left_mem⟩,
              fun hyA ↦ hlink.2.2 ⟨hyA, hlink.1.right_mem⟩⟩ }
      exact ⟨hpath t hu.1 hv.1 (hp.mapLe hle_del) (by simpa [p'] using hw), hw'.1⟩
  · exact ⟨(hadh hadj).1.subset (inter_subset_inter inter_subset_left inter_subset_left),
      (Set.ncard_le_ncard (inter_subset_inter inter_subset_left inter_subset_left)
        (hadh hadj).1).trans (hadh hadj).2⟩
  · have hBt' : (B' t).Finite := (hbags t).1.subset inter_subset_left
    have _ : Finite V((Sg₁.induce (B' t \ A' t)).graph) := hBt'.sdiff.to_subtype
    have _ : Finite V((Sg₂.induce (B t \ A t)).graph) := (hbags t).1.sdiff.to_subtype
    have hsub_ind : (Sg₁.induce (B' t \ A' t)).IsSignedSubgraph (Sg₂.induce (B t \ A t)) :=
      ⟨{ vertexSet_mono := fun x hx ↦ by rw [vertexSet_induce, hB'_eq t] at hx; exact hx.1
         isLink_mono := fun e x y ⟨hlink, hx, hy⟩ ↦ by
           rw [hB'_eq t] at hx hy; exact ⟨h.1.isLink_mono hlink, hx.1, hy.1⟩ },
        fun e he ↦ h.2 e (Sg₁.graph.induce_le
          (by rw [hB'_eq t]; exact inter_subset_right) |>.edgeSet_mono he)⟩
    have hA_le : (A' t).ncard ≤ (A t).ncard :=
      Set.ncard_le_ncard inter_subset_left ((hbags t).1.subset (hsub t))
    exact ⟨hBt', (Nat.add_le_add hA_le hsub_ind.unbalancedCyclePackingNum_le).trans (hbags t).2⟩

private lemma unbalancedCyclePackingNum_induce_switch (Sg : SignedGraph α β) (X S : Set α) :
    ((Sg.switch X).induce S).unbalancedCyclePackingNum =
      (Sg.induce S).unbalancedCyclePackingNum := by
  have hsub : ∀ Sg' : SignedGraph α β,
      ((Sg'.switch X).induce S).IsSignedSubgraph ((Sg'.induce S).switch X) := fun Sg' ↦
    ⟨le_rfl, fun e he ↦ by
      classical
      obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
      obtain ⟨hxy', hxS, hyS⟩ := (Sg'.induce_isLink S e x y).mp hxy
      rw [sign_induce, Sg'.sign_switch_of_isLink (X := X) hxy',
        (Sg'.induce S).sign_switch_of_isLink (X := X)
          ((Sg'.induce_isLink S e x y).mpr ⟨hxy', hxS, hyS⟩), sign_induce]⟩
  simp only [unbalancedCyclePackingNum_def]; congr 1; ext k
  exact ⟨fun h ↦ (hasUnbalancedCyclePacking_switch_iff _ _ _).mp (h.of_isSignedSubgraph (hsub Sg)),
    fun h ↦ (hasUnbalancedCyclePacking_switch_iff _ _ _).mp
      (h.of_isSignedSubgraph (by simpa only [switch_idem] using hsub (Sg.switch X)))⟩

theorem isSignedOCPTreeDecomposition_switch_iff (Sg : SignedGraph α β) (X : Set α)
    (T : SimpleGraph I) (B A : I → Set α) :
    (Sg.switch X).IsSignedOCPTreeDecomposition T B A ↔ Sg.IsSignedOCPTreeDecomposition T B A := by
  simp only [isSignedOCPTreeDecomposition_def, graph_switch]

theorem isSignedOCPTreeDecompositionOfWidthLe_switch_iff (Sg : SignedGraph α β) (X : Set α)
    (T : SimpleGraph I) (B A : I → Set α) (k : ℕ) :
    (Sg.switch X).IsSignedOCPTreeDecompositionOfWidthLe T B A k ↔
      Sg.IsSignedOCPTreeDecompositionOfWidthLe T B A k := by
  simp only [isSignedOCPTreeDecompositionOfWidthLe_iff, isSignedOCPTreeDecomposition_switch_iff,
    unbalancedCyclePackingNum_induce_switch]

theorem hasSignedOCPTreewidthLe_switch_iff (Sg : SignedGraph α β) (X : Set α) (k : ℕ) :
    (Sg.switch X).HasSignedOCPTreewidthLe k ↔ Sg.HasSignedOCPTreewidthLe k := by
  simp only [hasSignedOCPTreewidthLe_def, isSignedOCPTreeDecompositionOfWidthLe_switch_iff]

theorem hasSignedOCPTreewidthLe_unbalancedCyclePackingNum (Sg : SignedGraph α β)
    [Finite V(Sg.graph)] : Sg.HasSignedOCPTreewidthLe Sg.unbalancedCyclePackingNum := by
  refine ⟨1, ⊥, fun _ ↦ V(Sg.graph), fun _ ↦ ∅,
    ⟨SimpleGraph.IsTree.of_subsingleton, Set.iUnion_const V(Sg.graph),
      fun _ _ _ h ↦ ⟨0, h.left_mem, h.right_mem⟩,
      fun _ _ ↦ SimpleGraph.Preconnected.of_subsingleton, fun _ ↦ empty_subset _,
      fun _ u v hu _ p _ w hw ↦ ⟨?_, notMem_empty _⟩⟩,
    fun _ _ h ↦ (SimpleGraph.bot_adj _ _ |>.mp h).elim,
    fun _ ↦ ⟨Set.toFinite V(Sg.graph), by simp⟩⟩
  cases p with
  | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu.1
  | cons _ _ _ =>
    exact Sg.graph.deleteVerts_le.vertexSet_mono
      (Graph.Walk.support_subset_vertexSet_of_pos _ (by simp) w hw)

/-- The *signed OCP-treewidth* `Sg.signedOCPTreewidth` of a signed multigraph `Sg`. -/
noncomputable def signedOCPTreewidth (Sg : SignedGraph α β) : ℕ :=
  sInf {k : ℕ | Sg.HasSignedOCPTreewidthLe k}

theorem signedOCPTreewidth_def (Sg : SignedGraph α β) :
    Sg.signedOCPTreewidth = sInf {k : ℕ | Sg.HasSignedOCPTreewidthLe k} := rfl

theorem hasSignedOCPTreewidthLe_signedOCPTreewidth (Sg : SignedGraph α β) [Finite V(Sg.graph)] :
    Sg.HasSignedOCPTreewidthLe Sg.signedOCPTreewidth :=
  Nat.sInf_mem (s := {k : ℕ | Sg.HasSignedOCPTreewidthLe k})
    ⟨Sg.unbalancedCyclePackingNum, Sg.hasSignedOCPTreewidthLe_unbalancedCyclePackingNum⟩

@[simp, grind =] theorem signedOCPTreewidth_le_iff (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    (k : ℕ) : Sg.signedOCPTreewidth ≤ k ↔ Sg.HasSignedOCPTreewidthLe k :=
  ⟨fun hk ↦ Sg.hasSignedOCPTreewidthLe_signedOCPTreewidth.mono hk, fun hk ↦ Nat.sInf_le hk⟩

theorem signedOCPTreewidth_le_unbalancedCyclePackingNum (Sg : SignedGraph α β)
    [Finite V(Sg.graph)] : Sg.signedOCPTreewidth ≤ Sg.unbalancedCyclePackingNum :=
  (Sg.signedOCPTreewidth_le_iff _).mpr Sg.hasSignedOCPTreewidthLe_unbalancedCyclePackingNum

theorem IsSignedSubgraph.signedOCPTreewidth_le [Finite V(Sg₁.graph)] [Finite V(Sg₂.graph)]
    (h : Sg₁.IsSignedSubgraph Sg₂) : Sg₁.signedOCPTreewidth ≤ Sg₂.signedOCPTreewidth :=
  (Sg₁.signedOCPTreewidth_le_iff _).mpr
    (Sg₂.hasSignedOCPTreewidthLe_signedOCPTreewidth.of_isSignedSubgraph h)

@[simp] theorem signedOCPTreewidth_switch (Sg : SignedGraph α β) (X : Set α) :
    (Sg.switch X).signedOCPTreewidth = Sg.signedOCPTreewidth := by
  simp only [signedOCPTreewidth_def, hasSignedOCPTreewidthLe_switch_iff]

theorem SwitchingEquiv.signedOCPTreewidth_eq [Finite V(Sg₁.graph)] [Finite V(Sg₂.graph)]
    (h : Sg₁.SwitchingEquiv Sg₂) : Sg₁.signedOCPTreewidth = Sg₂.signedOCPTreewidth := by
  obtain ⟨X, hG, hsign⟩ := h; rw [← Sg₁.signedOCPTreewidth_switch X]
  have h₁ : (Sg₁.switch X).IsSignedSubgraph Sg₂ := ⟨le_of_eq hG.symm, fun e he ↦ (hsign e he).symm⟩
  have h₂ : Sg₂.IsSignedSubgraph (Sg₁.switch X) := ⟨le_of_eq hG, fun e he ↦ hsign e (hG ▸ he)⟩
  exact le_antisymm h₁.signedOCPTreewidth_le h₂.signedOCPTreewidth_le

private lemma eq_bag_of_disjoint_adhesion {n : ℕ} {T : SimpleGraph (Fin n)} {B : Fin n → Set α}
    {G : Graph α β} (hfib : ∀ v ∈ V(G), (T.induce {t : Fin n | v ∈ B t}).Preconnected)
    (hdisj : ∀ ⦃s t : Fin n⦄, T.Adj s t → B s ∩ B t = ∅) {v : α} (hv : v ∈ V(G))
    {r s : Fin n} (hr : v ∈ B r) (hs : v ∈ B s) : r = s := by
  obtain ⟨p⟩ := hfib v hv ⟨r, hr⟩ ⟨s, hs⟩
  cases p with | nil => rfl | @cons _ y _ hadj _ => exact False.elim ((hdisj hadj).subset ⟨hr, y.2⟩)

private lemma walk_mem_bag_of_disjoint_adhesion {n : ℕ} {T : SimpleGraph (Fin n)}
    {B : Fin n → Set α} {G : Graph α β}
    (hedge : ∀ ⦃e : β⦄ ⦃u v : α⦄, G.IsLink e u v → ∃ t : Fin n, u ∈ B t ∧ v ∈ B t)
    (hfib : ∀ v ∈ V(G), (T.induce {t : Fin n | v ∈ B t}).Preconnected)
    (hdisj : ∀ ⦃s t : Fin n⦄, T.Adj s t → B s ∩ B t = ∅) {u v : α} (w : G.Walk u v) (t : Fin n)
    (hu : u ∈ B t) : ∀ z ∈ w.support, z ∈ B t := by
  induction w with
  | nil => intro z hz; simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
  | @cons _ _ _ _ hab p ih =>
    intro z hz; rw [Graph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · obtain ⟨r, har, hbr⟩ := hedge hab
      obtain rfl : t = r := eq_bag_of_disjoint_adhesion hfib hdisj hab.left_mem hu har
      exact ih hbr z hz

private def walkInduce {G : Graph α β} (S : Set α) :
    ∀ {u v : α} (w : G.Walk u v), (∀ z ∈ w.support, z ∈ S) → (G.induce S).Walk u v
  | _, _, .nil, _ => .nil
  | u, _, .cons e huv q, h => .cons e
      (by rw [G.induce_isLink]; exact ⟨huv, h u (Graph.Walk.start_mem_support _), h _ (by simp)⟩)
      (walkInduce S q fun z hz ↦ h z (by simp [hz]))

private lemma walkInduce_mapLe {G : Graph α β} {S : Set α} (hS : S ⊆ V(G)) :
    ∀ {u v : α} (w : G.Walk u v) (h : ∀ z ∈ w.support, z ∈ S),
      (walkInduce S w h).mapLe (G.induce_le hS) = w
  | _, _, .nil, _ => by rw [walkInduce, Graph.Walk.mapLe_nil]
  | _, _, .cons _ _ q, h => by rw [walkInduce, Graph.Walk.mapLe_cons, walkInduce_mapLe hS q]

/-- A finite-vertex signed multigraph is balanced iff its signed OCP-treewidth is `0`. -/
theorem isBalanced_iff_signedOCPTreewidth_eq_zero (Sg : SignedGraph α β) [Finite V(Sg.graph)] :
    Sg.IsBalanced ↔ Sg.signedOCPTreewidth = 0 := by
  refine ⟨fun hbal ↦ ?_, fun h0 ↦ ?_⟩
  · have h0 := (Sg.isBalanced_iff_unbalancedCyclePackingNum_eq_zero).mp hbal
    have hle := Sg.signedOCPTreewidth_le_unbalancedCyclePackingNum; omega
  · rcases (Sg.signedOCPTreewidth_le_iff 0).mp (le_of_eq h0) with
      ⟨n, T, B, A, ⟨_, huniv, hedge, hfib, hsub, _⟩, hadh, hbags⟩
    have hA_empty : ∀ t : Fin n, A t = ∅ := fun t ↦
      (Set.ncard_eq_zero ((hbags t).1.subset (hsub t))).mp (by have := (hbags t).2; omega)
    have hdisj : ∀ ⦃s t : Fin n⦄, T.Adj s t → B s ∩ B t = ∅ := fun s t hadj ↦
      (Set.ncard_eq_zero (hadh hadj).1).mp (by have := (hadh hadj).2; omega)
    rw [isBalanced_iff_forall_isCycle]; intro u c hc
    have huV : u ∈ V(Sg.graph) := c.support_subset_vertexSet_of_pos
      (Nat.pos_of_ne_zero fun hz ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp hz))
      u c.start_mem_support
    obtain ⟨t, hut⟩ := mem_iUnion.mp (huniv.symm ▸ huV)
    have hsupp := walk_mem_bag_of_disjoint_adhesion hedge hfib hdisj c t hut
    have hsub_ind := Sg.induce_isSignedSubgraph (huniv ▸ subset_iUnion B t)
    have hpack0 : (Sg.induce (B t)).unbalancedCyclePackingNum = 0 := by
      have hle := (hbags t).2; rw [hA_empty t, sdiff_empty] at hle; omega
    have _ : Finite V((Sg.induce (B t)).graph) := (hbags t).1.to_subtype
    have hbal_Bt : (Sg.induce (B t)).IsBalanced :=
      (isBalanced_iff_unbalancedCyclePackingNum_eq_zero _).mpr hpack0
    let c' : (Sg.induce (B t)).graph.Walk u u := walkInduce (B t) c hsupp
    have hmap : c'.mapLe hsub_ind.1 = c := walkInduce_mapLe (huniv ▸ subset_iUnion B t) c hsupp
    have hc' : c'.IsCycle := (Graph.Walk.isCycle_mapLe hsub_ind.1 c').mp (hmap ▸ hc)
    rw [← hmap, walkSign_mapLe_of_isSignedSubgraph hsub_ind c']
    exact (isBalanced_iff_forall_isCycle (Sg.induce (B t))).mp hbal_Bt c' hc'

end SignedOCPTreewidth

/-! ### 4. Even-Edge Contraction and Signed Minors -/

section SignedMinors

variable {α : Type u} {β : Type v}

/-- Contract an edge `e` of `Sg` by deleting `e` and identifying vertex `v` with vertex `u`,
retaining `Sg.sign` on all remaining edges. -/
noncomputable def contractEdge (Sg : SignedGraph α β) (e : β) (u v : α) : SignedGraph α β :=
  by classical exact ⟨(Sg.graph.deleteEdges {e}).map (Function.update id v u), Sg.sign⟩

theorem contractEdge_def (Sg : SignedGraph α β) (e : β) (u v : α) [DecidableEq α] :
    Sg.contractEdge e u v =
      ⟨(Sg.graph.deleteEdges {e}).map (Function.update id v u), Sg.sign⟩ := by
  classical
  have hfn : (@Function.update α (fun _ ↦ α) (Classical.decEq α) id v u) =
      (@Function.update α (fun _ ↦ α) ‹DecidableEq α› id v u) := by
    congr 1; exact Subsingleton.elim _ _
  dsimp only [contractEdge]
  rw [hfn]

@[simp] theorem sign_contractEdge (Sg : SignedGraph α β) (e : β) (u v : α) :
    (Sg.contractEdge e u v).sign = Sg.sign := rfl

@[simp] theorem edgeSet_contractEdge (Sg : SignedGraph α β) (e : β) (u v : α) :
    E((Sg.contractEdge e u v).graph) = E(Sg.graph) \ {e} := rfl

theorem contractEdge_isLink_iff (Sg : SignedGraph α β) (e : β) (u v : α) [DecidableEq α]
    (e' : β) (x y : α) :
    (Sg.contractEdge e u v).graph.IsLink e' x y ↔
      ∃ a b : α, (Sg.graph.IsLink e' a b ∧ e' ≠ e) ∧
        Function.update id v u a = x ∧ Function.update id v u b = y := by
  simp only [contractEdge_def, Graph.map_isLink, Relation.Map, Graph.deleteEdges_isLink,
    mem_singleton_iff]

/-- Contracting an even edge (`Sg.sign e = .pos`) preserves balance of `Sg`. -/
theorem IsBalanced.contractEdge {Sg : SignedGraph α β} (hbal : Sg.IsBalanced)
    {e : β} {u v : α} (hlink : Sg.graph.IsLink e u v) (heven : Sg.sign e = .pos) :
    (Sg.contractEdge e u v).IsBalanced := by
  classical
  obtain ⟨X, hX⟩ := Sg.isBalanced_iff_exists_switch_set.mp hbal
  have huvX : u ∈ X ↔ v ∈ X := (hX hlink).mp heven
  let f : α → α := Function.update id v u
  have hfX : ∀ z : α, f z ∈ X ↔ z ∈ X := fun z ↦ by
    by_cases hzv : z = v <;> simp [f, hzv, huvX]
  refine (Sg.contractEdge e u v).isBalanced_iff_exists_switch_set.mpr ⟨X, fun e' x y hx'y' ↦ ?_⟩
  obtain ⟨a, b, ⟨hab, _⟩, rfl, rfl⟩ := (Sg.contractEdge_isLink_iff e u v e' x y).mp hx'y'
  rw [sign_contractEdge, hX hab, hfX a, hfX b]

/-- Lift a signed multigraph to higher universe levels `(ULift.{w₁} α, ULift.{w₂} β)`. -/
def ulift.{w₁, w₂, w₃, w₄} {α : Type w₃} {β : Type w₄} (Sg : SignedGraph α β) :
    SignedGraph (ULift.{w₁} α) (ULift.{w₂} β) where
  graph :=
    { vertexSet := ULift.up '' V(Sg.graph), edgeSet := ULift.up '' E(Sg.graph)
      IsLink e x y := Sg.graph.IsLink e.down x.down y.down
      isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
        (h₁.left_eq_or_eq h₂).imp ULift.ext ULift.ext
      edge_mem_iff_exists_isLink e :=
        ⟨fun ⟨_, he', hee'⟩ ↦ by
          obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he'
          exact ⟨⟨x⟩, ⟨y⟩, by simpa [← hee'] using hxy⟩,
         fun ⟨_, _, hxy⟩ ↦ ⟨e.down, hxy.edge_mem, rfl⟩⟩
      left_mem_of_isLink _ _ _ h := ⟨_, h.left_mem, rfl⟩ }
  sign e := Sg.sign e.down

/-- Canonical isomorphism between `Sg` and `Sg.ulift`. -/
def uliftIso.{w₁, w₂, w₃, w₄} {α : Type w₃} {β : Type w₄} (Sg : SignedGraph α β) :
    Sg.Iso (Sg.ulift.{w₁, w₂}) where
  toGraphIso :=
    { vertexEquiv := ⟨fun x ↦ ⟨⟨x.1⟩, x.1, x.2, rfl⟩,
        fun y ↦ ⟨y.1.down, by obtain ⟨x, hx, h⟩ := y.2; exact h ▸ hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      edgeEquiv := ⟨fun e ↦ ⟨⟨e.1⟩, e.1, e.2, rfl⟩,
        fun e ↦ ⟨e.1.down, by obtain ⟨e', he', h⟩ := e.2; exact h ▸ he'⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_isLink_iff := fun _ _ _ ↦ Iff.rfl }
  map_sign := fun _ ↦ rfl

/-- Stepwise signed minor relation (`SignedGraph.IsSignedStepMinor`): the reflexive-transitive
closure of vertex deletion, edge deletion, vertex switching, signed isomorphism, and contracting
even non-loop edges (never contracting odd loops). -/
inductive IsSignedStepMinor :
    ∀ {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v},
      SignedGraph α₁ β₁ → SignedGraph α₂ β₂ → Prop
  | refl {α : Type u} {β : Type v} (Sg : SignedGraph α β) : IsSignedStepMinor Sg Sg
  | deleteVerts {α : Type u} {β : Type v} (Sg : SignedGraph α β) (X : Set α) :
      IsSignedStepMinor (Sg.deleteVerts X) Sg
  | deleteEdges {α : Type u} {β : Type v} (Sg : SignedGraph α β) (F : Set β) :
      IsSignedStepMinor (Sg.deleteEdges F) Sg
  | switch {α : Type u} {β : Type v} (Sg : SignedGraph α β) (X : Set α) :
      IsSignedStepMinor (Sg.switch X) Sg
  | of_iso {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
      {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂) :
      IsSignedStepMinor Sg₁ Sg₂
  | contractEvenEdge {α : Type u} {β : Type v} (Sg : SignedGraph α β) (e : β) (u v : α)
      (hne : u ≠ v) (hlink : Sg.graph.IsLink e u v) (heven : Sg.sign e = .pos) :
      IsSignedStepMinor (Sg.contractEdge e u v) Sg
  | trans {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v} {α₃ : Type u} {β₃ : Type v}
      {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} {Sg₃ : SignedGraph α₃ β₃} :
      IsSignedStepMinor Sg₁ Sg₂ → IsSignedStepMinor Sg₂ Sg₃ → IsSignedStepMinor Sg₁ Sg₃

attribute [refl] IsSignedStepMinor.refl
attribute [trans] IsSignedStepMinor.trans

/-- Every stepwise signed minor preserves balance. -/
theorem IsSignedStepMinor.isBalanced {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (h : IsSignedStepMinor Sg₁ Sg₂) (hbal : Sg₂.IsBalanced) : Sg₁.IsBalanced := by
  induction h with
  | refl => exact hbal
  | deleteVerts Sg X =>
    rw [isBalanced_iff_forall_isCycle] at hbal ⊢; intro u c hc
    rw [← walkSign_mapLe_of_isSignedSubgraph (Sg.deleteVerts_isSignedSubgraph X) c]
    exact hbal _ (hc.mapLe _)
  | deleteEdges Sg F =>
    rw [isBalanced_iff_forall_isCycle] at hbal ⊢; intro u c hc
    rw [← walkSign_mapLe_of_isSignedSubgraph (Sg.deleteEdges_isSignedSubgraph F) c]
    exact hbal _ (hc.mapLe _)
  | switch Sg X => exact (Sg.isBalanced_switch_iff X).mpr hbal
  | of_iso Φ => exact Φ.isBalanced_iff.mpr hbal
  | contractEvenEdge _ _ _ _ _ hlink heven => exact hbal.contractEdge hlink heven
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hbal)

private lemma mem_isoImage_iff {α₁ : Type u₁} {α₂ : Type u₂} {P₁ : Set α₁} {P₂ : Set α₂}
    (φ : P₁ ≃ P₂) (S : Set α₁) (x : P₁) :
    (φ x).1 ∈ {y : α₂ | ∃ hy : y ∈ P₂, (φ.symm ⟨y, hy⟩).1 ∈ S} ↔ x.1 ∈ S :=
  ⟨fun ⟨hy, hx⟩ ↦ by simpa [show (⟨(φ x).1, hy⟩ : P₂) = φ x from rfl] using hx,
    fun hx ↦ ⟨(φ x).2, by simpa using hx⟩⟩

private def iso_deleteVerts {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Ψ : Sg₁.Iso Sg₂) (X : Set α₁) :
    let X' : Set α₂ := {y | ∃ hy : y ∈ V(Sg₂.graph), (Ψ.toGraphIso.vertexEquiv.symm ⟨y, hy⟩).1 ∈ X}
    (Sg₁.deleteVerts X).Iso (Sg₂.deleteVerts X') := by
  intro X'
  let φV := Ψ.toGraphIso.vertexEquiv; let φE := Ψ.toGraphIso.edgeEquiv
  have hX' := mem_isoImage_iff φV X
  have hX's : ∀ y : V(Sg₂.graph), y.1 ∈ X' ↔ (φV.symm y).1 ∈ X := fun y ↦
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨y.2, h⟩⟩
  have hv1 : ∀ x : V((Sg₁.deleteVerts X).graph), x.1 ∈ V(Sg₁.graph) ∧ x.1 ∉ X := fun x ↦ by
    simpa [Graph.vertexSet_deleteVerts] using x.2
  have hv2 : ∀ y : V((Sg₂.deleteVerts X').graph), y.1 ∈ V(Sg₂.graph) ∧ y.1 ∉ X' := fun y ↦ by
    simpa [Graph.vertexSet_deleteVerts] using y.2
  refine
    { toGraphIso :=
        { vertexEquiv :=
            { toFun := fun x ↦ ⟨(φV ⟨x.1, (hv1 x).1⟩).1, by
                rw [graph_deleteVerts, Graph.vertexSet_deleteVerts]
                exact ⟨(φV _).2, fun h ↦ (hv1 x).2 ((hX' _).mp h)⟩⟩
              invFun := fun y ↦ ⟨(φV.symm ⟨y.1, (hv2 y).1⟩).1, by
                rw [graph_deleteVerts, Graph.vertexSet_deleteVerts]
                exact ⟨(φV.symm _).2, fun h ↦ (hv2 y).2 ((hX's _).mpr h)⟩⟩
              left_inv := fun _ ↦ Subtype.ext (by simp [φV])
              right_inv := fun _ ↦ Subtype.ext (by simp [φV]) }
          edgeEquiv :=
            { toFun := fun e ↦
                ⟨(φE ⟨e.1, Sg₁.graph.deleteVerts_le.edgeSet_mono e.2⟩).1, by
                  obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
                  have ⟨huv₁, hu, hv⟩ := (Graph.deleteVerts_isLink ..).mp huv
                  have h2 := (Ψ.toGraphIso.map_isLink_iff
                    ⟨e.1, Sg₁.graph.deleteVerts_le.edgeSet_mono e.2⟩
                    ⟨u, huv₁.left_mem⟩ ⟨v, huv₁.right_mem⟩).mpr huv₁
                  exact Graph.IsLink.edge_mem (G := (Sg₂.deleteVerts X').graph)
                    ((Graph.deleteVerts_isLink ..).mpr ⟨h2, fun h ↦ hu ((hX' _).mp h),
                      fun h ↦ hv ((hX' _).mp h)⟩)⟩
              invFun := fun e ↦
                ⟨(φE.symm ⟨e.1, Sg₂.graph.deleteVerts_le.edgeSet_mono e.2⟩).1, by
                  obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
                  have ⟨huv₁, hu, hv⟩ := (Graph.deleteVerts_isLink ..).mp huv
                  have h1 := (Ψ.toGraphIso.map_isLink_iff
                    (φE.symm ⟨e.1, Sg₂.graph.deleteVerts_le.edgeSet_mono e.2⟩)
                    (φV.symm ⟨u, huv₁.left_mem⟩) (φV.symm ⟨v, huv₁.right_mem⟩)).mp
                    (by simpa [φE, φV] using huv₁)
                  exact Graph.IsLink.edge_mem (G := (Sg₁.deleteVerts X).graph)
                    ((Graph.deleteVerts_isLink ..).mpr
                      ⟨h1, fun h ↦ hu ((hX's ⟨u, huv₁.left_mem⟩).mpr h),
                        fun h ↦ hv ((hX's ⟨v, huv₁.right_mem⟩).mpr h)⟩)⟩
              left_inv := fun _ ↦ Subtype.ext (by simp [φE])
              right_inv := fun _ ↦ Subtype.ext (by simp [φE]) }
          map_isLink_iff := fun e x y ↦ by
            simp only [graph_deleteVerts, Graph.deleteVerts_isLink]
            have h1 := Ψ.toGraphIso.map_isLink_iff
              ⟨e.1, Sg₁.graph.deleteVerts_le.edgeSet_mono e.2⟩ ⟨x.1, (hv1 x).1⟩ ⟨y.1, (hv1 y).1⟩
            exact ⟨fun h ↦ ⟨h1.mp h.1, (hv1 x).2, (hv1 y).2⟩,
              fun h ↦ ⟨h1.mpr h.1, fun hx ↦ (hv1 x).2 ((hX' _).mp hx),
                fun hy ↦ (hv1 y).2 ((hX' _).mp hy)⟩⟩ }
      map_sign := fun e ↦ Ψ.map_sign ⟨e.1, Sg₁.graph.deleteVerts_le.edgeSet_mono e.2⟩ }

private def iso_deleteEdges {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Ψ : Sg₁.Iso Sg₂) (F : Set β₁) :
    let F' : Set β₂ := {e | ∃ he : e ∈ E(Sg₂.graph), (Ψ.toGraphIso.edgeEquiv.symm ⟨e, he⟩).1 ∈ F}
    (Sg₁.deleteEdges F).Iso (Sg₂.deleteEdges F') := by
  intro F'; let φE := Ψ.toGraphIso.edgeEquiv; have hF' := mem_isoImage_iff φE F
  refine
    { toGraphIso :=
        { vertexEquiv := Ψ.toGraphIso.vertexEquiv
          edgeEquiv :=
            { toFun := fun e ↦ ⟨(φE ⟨e.1, e.2.1⟩).1, (φE _).2, fun h ↦ e.2.2 ((hF' _).mp h)⟩
              invFun := fun e ↦ ⟨(φE.symm ⟨e.1, e.2.1⟩).1, (φE.symm _).2,
                fun h ↦ e.2.2 ⟨e.2.1, h⟩⟩
              left_inv := fun _ ↦ Subtype.ext (by simp [φE])
              right_inv := fun _ ↦ Subtype.ext (by simp [φE]) }
          map_isLink_iff := fun e x y ↦ by
            simp only [graph_deleteEdges, Graph.deleteEdges_isLink]
            have h1 := Ψ.toGraphIso.map_isLink_iff ⟨e.1, e.2.1⟩ x y
            exact ⟨fun h ↦ ⟨h1.mp h.1, e.2.2⟩,
              fun h ↦ ⟨h1.mpr h.1, fun he ↦ e.2.2 ((hF' _).mp he)⟩⟩ }
      map_sign := fun e ↦ Ψ.map_sign ⟨e.1, e.2.1⟩ }

private def iso_switch {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Ψ : Sg₁.Iso Sg₂) (X : Set α₁) :
    let X' : Set α₂ := {y | ∃ hy : y ∈ V(Sg₂.graph), (Ψ.toGraphIso.vertexEquiv.symm ⟨y, hy⟩).1 ∈ X}
    (Sg₁.switch X).Iso (Sg₂.switch X') := by
  intro X'
  have hX' : ∀ x : V(Sg₁.graph), (Ψ.toGraphIso.vertexEquiv x).1 ∈ X' ↔ x.1 ∈ X :=
    mem_isoImage_iff Ψ.toGraphIso.vertexEquiv X
  refine
    { toGraphIso := ⟨Ψ.toGraphIso.vertexEquiv, Ψ.toGraphIso.edgeEquiv, Ψ.toGraphIso.map_isLink_iff⟩
      map_sign := fun e ↦ by
        classical
        let e₀ : E(Sg₁.graph) := ⟨e.1, by simpa [graph_switch] using e.2⟩
        obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet e₀.2
        have hxy' := (Ψ.toGraphIso.map_isLink_iff e₀ ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩).mpr hxy
        change (Sg₂.switch X').sign (Ψ.toGraphIso.edgeEquiv e₀).1 = (Sg₁.switch X).sign e₀.1
        rw [sign_switch_of_isLink hxy', sign_switch_of_isLink (X := X) hxy, Ψ.map_sign e₀]
        simp only [hX' ⟨x, hxy.left_mem⟩, hX' ⟨y, hxy.right_mem⟩] }

private lemma mem_vertexSet_contractEdge_iff {α : Type u} {β : Type v} (G : SignedGraph α β)
    (g : β) {a b : α} (hab : a ≠ b) (ha : a ∈ V(G.graph)) (z : α) :
    z ∈ V((G.contractEdge g a b).graph) ↔ z ∈ V(G.graph) ∧ z ≠ b := by
  classical
  rw [contractEdge_def, Graph.vertexSet_map, Graph.vertexSet_deleteEdges]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun ⟨hz, hzb⟩ ↦ ⟨z, hz, by simp [hzb]⟩⟩
  by_cases hwb : w = b
  · subst hwb; simp only [Function.update_self] at hwz; exact hwz ▸ ⟨ha, hab⟩
  · simp only [Function.update_of_ne hwb, id_eq] at hwz; exact hwz ▸ ⟨hw, hwb⟩

private lemma iso_contractEdge {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Ψ : Sg₁.Iso Sg₂)
    {e : β₁} {u v : α₁} (hne : u ≠ v) (hlink : Sg₁.graph.IsLink e u v) :
    let e' := (Ψ.toGraphIso.edgeEquiv ⟨e, hlink.edge_mem⟩).1
    let u' := (Ψ.toGraphIso.vertexEquiv ⟨u, hlink.left_mem⟩).1
    let v' := (Ψ.toGraphIso.vertexEquiv ⟨v, hlink.right_mem⟩).1
    u' ≠ v' ∧ Sg₂.graph.IsLink e' u' v' ∧ Sg₂.sign e' = Sg₁.sign e ∧
      Nonempty ((Sg₁.contractEdge e u v).Iso (Sg₂.contractEdge e' u' v')) := by
  classical
  let φV := Ψ.toGraphIso.vertexEquiv; let φE := Ψ.toGraphIso.edgeEquiv
  let e' := (φE ⟨e, hlink.edge_mem⟩).1; let u' := (φV ⟨u, hlink.left_mem⟩).1
  let v' := (φV ⟨v, hlink.right_mem⟩).1
  have hne' : u' ≠ v' := fun h ↦ hne (congrArg Subtype.val (φV.injective (Subtype.ext h)))
  have hlink' : Sg₂.graph.IsLink e' u' v' :=
    (Ψ.toGraphIso.map_isLink_iff ⟨e, hlink.edge_mem⟩ ⟨u, hlink.left_mem⟩ ⟨v, hlink.right_mem⟩).mpr
      hlink
  refine ⟨hne', hlink', Ψ.map_sign ⟨e, hlink.edge_mem⟩, ⟨?_⟩⟩
  let f : α₁ → α₁ := Function.update id v u; let f' : α₂ → α₂ := Function.update id v' u'
  have hV1 := mem_vertexSet_contractEdge_iff Sg₁ e hne hlink.left_mem
  have hV2 := mem_vertexSet_contractEdge_iff Sg₂ e' hne' hlink'.left_mem
  have hff' : ∀ a : V(Sg₁.graph), f' (φV a).1 = (φV ⟨f a.1, by
      by_cases hav : a.1 = v
      · simpa [f, hav] using hlink.left_mem
      · simp [f, hav]⟩).1 := fun a ↦ by
    by_cases hav : a.1 = v
    · have ha : a = ⟨v, hlink.right_mem⟩ := Subtype.ext hav; simp [f, f', ha, v', u']
    · have hne_v' : (φV a).1 ≠ v' :=
        fun h ↦ hav (congrArg Subtype.val (φV.injective (Subtype.ext h)))
      simp [f, f', hav, hne_v']
  refine
    { toGraphIso :=
        { vertexEquiv :=
            { toFun := fun x ↦ ⟨(φV ⟨x.1, (hV1 _).mp x.2 |>.1⟩).1,
                (hV2 _).mpr ⟨(φV _).2, fun h ↦ (hV1 _).mp x.2 |>.2
                  (congrArg Subtype.val (φV.injective (Subtype.ext h)))⟩⟩
              invFun := fun y ↦ ⟨(φV.symm ⟨y.1, (hV2 _).mp y.2 |>.1⟩).1,
                (hV1 _).mpr ⟨(φV.symm _).2, fun h ↦ (hV2 _).mp y.2 |>.2
                  (congrArg Subtype.val (φV.symm.injective (Subtype.ext
                    (h.trans (congrArg Subtype.val
                      (φV.symm_apply_apply ⟨v, hlink.right_mem⟩)).symm))))⟩⟩
              left_inv := fun _ ↦ Subtype.ext (by simp [φV])
              right_inv := fun _ ↦ Subtype.ext (by simp [φV]) }
          edgeEquiv :=
            { toFun := fun g ↦ ⟨(φE ⟨g.1, g.2.1⟩).1, (φE _).2, fun h ↦ g.2.2
                (mem_singleton_iff.mpr (congrArg Subtype.val (φE.injective (Subtype.ext
                  (mem_singleton_iff.mp h)))))⟩
              invFun := fun g ↦ ⟨(φE.symm ⟨g.1, g.2.1⟩).1, (φE.symm _).2, fun h ↦ g.2.2
                (mem_singleton_iff.mpr (congrArg Subtype.val (φE.symm.injective (Subtype.ext
                  ((mem_singleton_iff.mp h).trans (congrArg Subtype.val
                    (φE.symm_apply_apply ⟨e, hlink.edge_mem⟩)).symm)))))⟩
              left_inv := fun _ ↦ Subtype.ext (by simp [φE])
              right_inv := fun _ ↦ Subtype.ext (by simp [φE]) }
          map_isLink_iff := fun g x y ↦ by
            simp only [Equiv.coe_fn_mk]; rw [contractEdge_isLink_iff, contractEdge_isLink_iff]
            constructor
            · rintro ⟨a', b', ⟨hab', _⟩, hax, hby⟩
              let a := φV.symm ⟨a', hab'.left_mem⟩; let b := φV.symm ⟨b', hab'.right_mem⟩
              have ha' : (φV a).1 = a' := congrArg Subtype.val (φV.apply_symm_apply _)
              have hb' : (φV b).1 = b' := congrArg Subtype.val (φV.apply_symm_apply _)
              have hab : Sg₁.graph.IsLink g.1 a.1 b.1 :=
                (Ψ.toGraphIso.map_isLink_iff ⟨g.1, g.2.1⟩ a b).mp (by rwa [ha', hb'])
              have hfa : (φV ⟨f a.1, _⟩).1 = (φV ⟨x.1, (hV1 _).mp x.2 |>.1⟩).1 :=
                (hff' a).symm.trans (by rw [ha']; exact hax)
              have hfb : (φV ⟨f b.1, _⟩).1 = (φV ⟨y.1, (hV1 _).mp y.2 |>.1⟩).1 :=
                (hff' b).symm.trans (by rw [hb']; exact hby)
              exact ⟨a.1, b.1, ⟨hab, g.2.2⟩,
                congrArg Subtype.val (φV.injective (Subtype.ext hfa)),
                congrArg Subtype.val (φV.injective (Subtype.ext hfb))⟩
            · rintro ⟨a, b, ⟨hab, hge⟩, hax, hby⟩
              refine ⟨(φV ⟨a, hab.left_mem⟩).1, (φV ⟨b, hab.right_mem⟩).1,
                ⟨(Ψ.toGraphIso.map_isLink_iff ⟨g.1, g.2.1⟩ ⟨a, hab.left_mem⟩
                  ⟨b, hab.right_mem⟩).mpr hab, fun h ↦ hge
                    (congrArg Subtype.val (φE.injective (Subtype.ext h)))⟩, ?_, ?_⟩
              · change f' (φV ⟨a, hab.left_mem⟩).1 = (φV ⟨x.1, (hV1 _).mp x.2 |>.1⟩).1
                rw [hff' ⟨a, hab.left_mem⟩]; exact congrArg (fun z ↦ (φV z).1) (Subtype.ext hax)
              · change f' (φV ⟨b, hab.right_mem⟩).1 = (φV ⟨y.1, (hV1 _).mp y.2 |>.1⟩).1
                rw [hff' ⟨b, hab.right_mem⟩]; exact congrArg (fun z ↦ (φV z).1) (Subtype.ext hby) }
      map_sign := fun g ↦ Ψ.map_sign ⟨g.1, g.2.1⟩ }

private lemma IsSignedStepMinor.pullback_iso {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₁} {β₂ : Type v₁} {α' : Type u₂} {β' : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} {Sg₂' : SignedGraph α' β'}
    (h : IsSignedStepMinor Sg₁ Sg₂) (Ψ : Sg₂.Iso Sg₂') :
    ∃ Sg₁' : SignedGraph α' β', Nonempty (Sg₁.Iso Sg₁') ∧ IsSignedStepMinor Sg₁' Sg₂' := by
  induction h generalizing Sg₂' with
  | refl => exact ⟨Sg₂', ⟨Ψ⟩, IsSignedStepMinor.refl _⟩
  | deleteVerts _ X => exact ⟨_, ⟨iso_deleteVerts Ψ X⟩, IsSignedStepMinor.deleteVerts _ _⟩
  | deleteEdges _ F => exact ⟨_, ⟨iso_deleteEdges Ψ F⟩, IsSignedStepMinor.deleteEdges _ _⟩
  | switch _ X => exact ⟨_, ⟨iso_switch Ψ X⟩, IsSignedStepMinor.switch _ _⟩
  | of_iso Φ => exact ⟨Sg₂', ⟨Φ.trans Ψ⟩, IsSignedStepMinor.refl _⟩
  | contractEvenEdge _ _ _ _ hne hlink heven =>
    obtain ⟨hne', hlink', hsign', ⟨Φ⟩⟩ := iso_contractEdge Ψ hne hlink
    exact ⟨_, ⟨Φ⟩, IsSignedStepMinor.contractEvenEdge _ _ _ _ hne' hlink' (hsign'.trans heven)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_, ⟨ΨM⟩, hM₂⟩ := ih₂ Ψ; obtain ⟨Sg₁', ⟨Ψ₁⟩, h₁M⟩ := ih₁ ΨM
    exact ⟨Sg₁', ⟨Ψ₁⟩, h₁M.trans hM₂⟩

/-- Lifting `IsSignedStepMinor` to higher universe levels. -/
theorem IsSignedStepMinor.ulift {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (h : IsSignedStepMinor Sg₁ Sg₂) :
    IsSignedStepMinor (Sg₁.ulift.{u', v'}) (Sg₂.ulift.{u', v'}) := by
  obtain ⟨_, ⟨Φ⟩, h'⟩ := h.pullback_iso (uliftIso.{u', v'} Sg₂)
  exact (IsSignedStepMinor.of_iso ((uliftIso.{u', v'} Sg₁).symm.trans Φ)).trans h'

/-- The *signed minor relation* `Sg₁.IsSignedMinor Sg₂` across arbitrary universes, defined as
the reflexive-transitive closure of vertex deletion, edge deletion, switching, signed isomorphism,
and contracting even non-loop edges (never contracting odd loops). -/
def IsSignedMinor {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) : Prop :=
  IsSignedStepMinor (Sg₁.ulift.{u₂, v₂}) (Sg₂.ulift.{u₁, v₁})

theorem isSignedMinor_def {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    Sg₁.IsSignedMinor Sg₂ ↔ IsSignedStepMinor (Sg₁.ulift.{u₂, v₂}) (Sg₂.ulift.{u₁, v₁}) := Iff.rfl

theorem IsSignedStepMinor.isSignedMinor {α₁ : Type u} {β₁ : Type v}
    {α₂ : Type u} {β₂ : Type v} {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (h : IsSignedStepMinor Sg₁ Sg₂) : Sg₁.IsSignedMinor Sg₂ := h.ulift

@[simp] theorem isSignedMinor_iff_isSignedStepMinor {α₁ : Type u} {β₁ : Type v}
    {α₂ : Type u} {β₂ : Type v} (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    Sg₁.IsSignedMinor Sg₂ ↔ IsSignedStepMinor Sg₁ Sg₂ :=
  ⟨fun h ↦ ((IsSignedStepMinor.of_iso (uliftIso Sg₁)).trans h).trans
    (IsSignedStepMinor.of_iso (uliftIso Sg₂).symm), IsSignedStepMinor.isSignedMinor⟩

@[refl] theorem IsSignedMinor.refl (Sg : SignedGraph α β) : Sg.IsSignedMinor Sg :=
  IsSignedStepMinor.refl _

@[trans] theorem IsSignedMinor.trans {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {α₃ : Type u₃} {β₃ : Type v₃} {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    {Sg₃ : SignedGraph α₃ β₃} (h₁₂ : Sg₁.IsSignedMinor Sg₂) (h₂₃ : Sg₂.IsSignedMinor Sg₃) :
    Sg₁.IsSignedMinor Sg₃ := by
  obtain ⟨_, ⟨Φ₂⟩, h₂₃'⟩ := h₂₃.pullback_iso ((uliftIso.{u₂, v₂} Sg₃).symm.trans (uliftIso Sg₃))
  obtain ⟨_, ⟨Φ₁⟩, h₁₂'⟩ :=
    h₁₂.pullback_iso (((uliftIso.{u₁, v₁} Sg₂).symm.trans (uliftIso.{u₃, v₃} Sg₂)).trans Φ₂)
  exact ((IsSignedStepMinor.of_iso
    (((uliftIso.{u₃, v₃} Sg₁).symm.trans (uliftIso.{u₂, v₂} Sg₁)).trans Φ₁)).trans h₁₂').trans h₂₃'

theorem IsSignedMinor.of_iso {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (Φ : Sg₁.Iso Sg₂) :
    Sg₁.IsSignedMinor Sg₂ :=
  IsSignedStepMinor.of_iso ((uliftIso.{u₂, v₂} Sg₁).symm.trans (Φ.trans (uliftIso.{u₁, v₁} Sg₂)))

theorem IsSignedMinor.deleteVerts (Sg : SignedGraph α β) (X : Set α) :
    (Sg.deleteVerts X).IsSignedMinor Sg := (IsSignedStepMinor.deleteVerts Sg X).isSignedMinor

theorem IsSignedMinor.deleteEdges (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).IsSignedMinor Sg := (IsSignedStepMinor.deleteEdges Sg F).isSignedMinor

theorem IsSignedMinor.switch (Sg : SignedGraph α β) (X : Set α) : (Sg.switch X).IsSignedMinor Sg :=
  (IsSignedStepMinor.switch Sg X).isSignedMinor

theorem IsSignedMinor.contractEvenEdge (Sg : SignedGraph α β) (e : β) (u v : α) (hne : u ≠ v)
    (hlink : Sg.graph.IsLink e u v) (heven : Sg.sign e = .pos) :
    (Sg.contractEdge e u v).IsSignedMinor Sg :=
  (IsSignedStepMinor.contractEvenEdge Sg e u v hne hlink heven).isSignedMinor

/-- Every signed minor of a balanced signed multigraph is balanced. -/
theorem IsSignedMinor.isBalanced {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂} (h : Sg₁.IsSignedMinor Sg₂)
    (hbal : Sg₂.IsBalanced) : Sg₁.IsBalanced :=
  (uliftIso.{u₂, v₂} Sg₁).isBalanced_iff.mpr
    (IsSignedStepMinor.isBalanced h ((uliftIso.{u₁, v₁} Sg₂).isBalanced_iff.mp hbal))

end SignedMinors

/-! ### 5. Signed Vertex-Edge and Edge-Vertex Incidence Matrices -/

section IncidenceMatrices

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

/-- `A : Matrix α β ℤ` is a *signed vertex-edge incidence matrix* of `Sg`. -/
def IsSignedVertexEdgeIncidence (Sg : SignedGraph α β) (A : Matrix α β ℤ) : Prop :=
  ∀ e : β, (e ∉ E(Sg.graph) → ∀ w : α, A w e = 0) ∧
    (∀ u v : α, Sg.graph.IsLink e u v → u ≠ v → Sg.sign e = .pos →
      (A u e = 1 ∨ A u e = -1) ∧ A v e = -A u e ∧ ∀ w : α, w ≠ u → w ≠ v → A w e = 0) ∧
    (∀ u v : α, Sg.graph.IsLink e u v → u ≠ v → Sg.sign e = .neg →
      (A u e = 1 ∨ A u e = -1) ∧ A v e = A u e ∧ ∀ w : α, w ≠ u → w ≠ v → A w e = 0) ∧
    (∀ u : α, Sg.graph.IsLoopAt e u → Sg.sign e = .pos → ∀ w : α, A w e = 0) ∧
    (∀ u : α, Sg.graph.IsLoopAt e u → Sg.sign e = .neg →
      (A u e = 2 ∨ A u e = -2) ∧ ∀ w : α, w ≠ u → A w e = 0)

theorem isSignedVertexEdgeIncidence_def (Sg : SignedGraph α β) (A : Matrix α β ℤ) :
    Sg.IsSignedVertexEdgeIncidence A =
      (∀ e : β, (e ∉ E(Sg.graph) → ∀ w : α, A w e = 0) ∧
        (∀ u v : α, Sg.graph.IsLink e u v → u ≠ v → Sg.sign e = .pos →
          (A u e = 1 ∨ A u e = -1) ∧ A v e = -A u e ∧ ∀ w : α, w ≠ u → w ≠ v → A w e = 0) ∧
        (∀ u v : α, Sg.graph.IsLink e u v → u ≠ v → Sg.sign e = .neg →
          (A u e = 1 ∨ A u e = -1) ∧ A v e = A u e ∧ ∀ w : α, w ≠ u → w ≠ v → A w e = 0) ∧
        (∀ u : α, Sg.graph.IsLoopAt e u → Sg.sign e = .pos → ∀ w : α, A w e = 0) ∧
        (∀ u : α, Sg.graph.IsLoopAt e u → Sg.sign e = .neg →
          (A u e = 2 ∨ A u e = -2) ∧ ∀ w : α, w ≠ u → A w e = 0)) := rfl

@[simp, grind =] theorem isSignedVertexEdgeIncidence_iff (Sg : SignedGraph α β)
    (A : Matrix α β ℤ) : Sg.IsSignedVertexEdgeIncidence A ↔
      ∀ e : β, (e ∉ E(Sg.graph) → ∀ w : α, A w e = 0) ∧
        (∀ u v : α, Sg.graph.IsLink e u v → u ≠ v → Sg.sign e = .pos →
          (A u e = 1 ∨ A u e = -1) ∧ A v e = -A u e ∧ ∀ w : α, w ≠ u → w ≠ v → A w e = 0) ∧
        (∀ u v : α, Sg.graph.IsLink e u v → u ≠ v → Sg.sign e = .neg →
          (A u e = 1 ∨ A u e = -1) ∧ A v e = A u e ∧ ∀ w : α, w ≠ u → w ≠ v → A w e = 0) ∧
        (∀ u : α, Sg.graph.IsLoopAt e u → Sg.sign e = .pos → ∀ w : α, A w e = 0) ∧
        (∀ u : α, Sg.graph.IsLoopAt e u → Sg.sign e = .neg →
          (A u e = 2 ∨ A u e = -2) ∧ ∀ w : α, w ≠ u → A w e = 0) := Iff.rfl

/-- `A : Matrix β α ℤ` is a *signed edge-vertex incidence matrix* of `Sg` if `Aᵀ` is a signed
vertex-edge incidence matrix of `Sg`. -/
def IsSignedEdgeVertexIncidence (Sg : SignedGraph α β) (A : Matrix β α ℤ) : Prop :=
  Sg.IsSignedVertexEdgeIncidence (Aᵀ)

theorem isSignedEdgeVertexIncidence_def (Sg : SignedGraph α β) (A : Matrix β α ℤ) :
    Sg.IsSignedEdgeVertexIncidence A = Sg.IsSignedVertexEdgeIncidence (Aᵀ) := rfl

@[simp, grind =] theorem isSignedEdgeVertexIncidence_iff (Sg : SignedGraph α β)
    (A : Matrix β α ℤ) : Sg.IsSignedEdgeVertexIncidence A ↔
      Sg.IsSignedVertexEdgeIncidence (Aᵀ) := Iff.rfl

private lemma natAbs_le_one_of_ends {α : Type*} {f : α → ℤ} {u v : α}
    (hu : f u = 1 ∨ f u = -1) (hv : f v = -f u ∨ f v = f u)
    (hw : ∀ w, w ≠ u → w ≠ v → f w = 0) (w : α) : (f w).natAbs ≤ 1 := by
  by_cases hwu : w = u
  · subst hwu; rcases hu with h | h <;> simp [h]
  · by_cases hwv : w = v
    · subst hwv; rcases hu with h | h <;> rcases hv with hv | hv <;> simp [hv, h]
    · rw [hw w hwu hwv]; decide

theorem IsSignedVertexEdgeIncidence.entry_natAbs_le_two {A : Matrix α β ℤ}
    (hA : Sg.IsSignedVertexEdgeIncidence A) (w : α) (e : β) : (A w e).natAbs ≤ 2 := by
  rcases hA e with ⟨hnot, hpos, hneg, hloopPos, hloopNeg⟩
  by_cases he : e ∈ E(Sg.graph)
  · obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet he
    by_cases huv_eq : u = v
    · subst huv_eq; cases hs : Sg.sign e
      · rw [hloopPos u huv hs w]; decide
      · obtain ⟨hu, hw⟩ := hloopNeg u huv hs
        by_cases hwu : w = u
        · subst hwu; rcases hu with h | h <;> simp [h]
        · rw [hw w hwu]; decide
    · cases hs : Sg.sign e
      · obtain ⟨hu, hv, hw⟩ := hpos u v huv huv_eq hs
        exact (natAbs_le_one_of_ends (f := fun w ↦ A w e) hu (Or.inl hv) hw w).trans (by decide)
      · obtain ⟨hu, hv, hw⟩ := hneg u v huv huv_eq hs
        exact (natAbs_le_one_of_ends (f := fun w ↦ A w e) hu (Or.inr hv) hw w).trans (by decide)
  · rw [hnot he w]; decide

theorem IsSignedVertexEdgeIncidence.entry_natAbs_le_one_of_loopless
    {A : Matrix α β ℤ} (hA : Sg.IsSignedVertexEdgeIncidence A) [Sg.graph.Loopless]
    (w : α) (e : β) :
    (A w e).natAbs ≤ 1 := by
  rcases hA e with ⟨hnot, hpos, hneg, -, -⟩
  by_cases he : e ∈ E(Sg.graph)
  · obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet he
    cases hs : Sg.sign e
    · obtain ⟨hu, hv, hw⟩ := hpos u v huv huv.ne hs
      exact natAbs_le_one_of_ends (f := fun w ↦ A w e) hu (Or.inl hv) hw w
    · obtain ⟨hu, hv, hw⟩ := hneg u v huv huv.ne hs
      exact natAbs_le_one_of_ends (f := fun w ↦ A w e) hu (Or.inr hv) hw w
  · rw [hnot he w]; decide

theorem IsSignedVertexEdgeIncidence.col_support_finite_and_ncard_le_two {A : Matrix α β ℤ}
    (hA : Sg.IsSignedVertexEdgeIncidence A) (e : β) :
    {w : α | A w e ≠ 0}.Finite ∧ {w : α | A w e ≠ 0}.ncard ≤ 2 := by
  rcases hA e with ⟨hnot, hpos, hneg, hloopPos, hloopNeg⟩
  by_cases he : e ∈ E(Sg.graph)
  · obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet he
    by_cases huv_eq : u = v
    · subst huv_eq
      have hsub : {w : α | A w e ≠ 0} ⊆ {u} := fun w hw ↦ by
        by_contra hwu; cases hs : Sg.sign e
        · exact hw (hloopPos u huv hs w)
        · exact hw ((hloopNeg u huv hs).2 w hwu)
      exact ⟨(Set.finite_singleton u).subset hsub,
        (Set.ncard_le_ncard hsub (Set.finite_singleton u)).trans (by simp)⟩
    · have hsub : {w : α | A w e ≠ 0} ⊆ {u, v} := fun w hw ↦ by
        by_contra hmem; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hmem
        cases hs : Sg.sign e
        · exact hw ((hpos u v huv huv_eq hs).2.2 w hmem.1 hmem.2)
        · exact hw ((hneg u v huv huv_eq hs).2.2 w hmem.1 hmem.2)
      have hfin : ({u, v} : Set α).Finite := (Set.finite_singleton v).insert u
      exact ⟨hfin.subset hsub,
        (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_insert_le u {v}).trans (by simp))⟩
  · rw [Set.eq_empty_of_forall_notMem (s := {w : α | A w e ≠ 0}) fun w hw ↦ hw (hnot he w)]
    exact ⟨Set.finite_empty, by simp⟩

/-- Multiply every row `w ∈ X` of an integer matrix `A : Matrix α β ℤ` by `-1`. -/
noncomputable def switchMatrix (X : Set α) (A : Matrix α β ℤ) : Matrix α β ℤ :=
  by classical exact Matrix.of fun w e ↦ if w ∈ X then -A w e else A w e

@[simp, grind =]
theorem switchMatrix_apply (X : Set α) (A : Matrix α β ℤ) (w : α) (e : β) [Decidable (w ∈ X)] :
    switchMatrix X A w e = if w ∈ X then -A w e else A w e := by
  classical dsimp [switchMatrix]; split_ifs <;> rfl

theorem switchMatrix_def (X : Set α) (A : Matrix α β ℤ) [DecidablePred (· ∈ X)] :
    switchMatrix X A = Matrix.of fun w e ↦ if w ∈ X then -A w e else A w e := by
  ext w e; rw [switchMatrix_apply, Matrix.of_apply]

@[simp] theorem switchMatrix_idem (X : Set α) (A : Matrix α β ℤ) :
    switchMatrix X (switchMatrix X A) = A := by ext w e; classical by_cases hw : w ∈ X <;> simp [hw]

private lemma switch_same_pair {X : Set α} [DecidablePred (· ∈ X)] {u v : α} {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hX : u ∈ X ↔ v ∈ X) :
    ((if u ∈ X then -a else a) = 1 ∨ (if u ∈ X then -a else a) = -1) ∧
      (b = -a → (if v ∈ X then -b else b) = -(if u ∈ X then -a else a)) ∧
      (b = a → (if v ∈ X then -b else b) = if u ∈ X then -a else a) := by
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> rcases ha with rfl | rfl <;> simp_all

private lemma switch_opp_pair {X : Set α} [DecidablePred (· ∈ X)] {u v : α} {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hX : ¬ (u ∈ X ↔ v ∈ X)) :
    ((if u ∈ X then -a else a) = 1 ∨ (if u ∈ X then -a else a) = -1) ∧
      (b = a → (if v ∈ X then -b else b) = -(if u ∈ X then -a else a)) ∧
      (b = -a → (if v ∈ X then -b else b) = if u ∈ X then -a else a) := by
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> rcases ha with rfl | rfl <;> simp_all

private lemma switchMatrix_incidence_imp (Sg : SignedGraph α β) (X : Set α) (A : Matrix α β ℤ) :
    Sg.IsSignedVertexEdgeIncidence A →
      (Sg.switch X).IsSignedVertexEdgeIncidence (switchMatrix X A) := by
  intro hA e; classical
  rcases hA e with ⟨hnot, hpos, hneg, hloopPos, hloopNeg⟩
  refine ⟨fun he w ↦ by rw [graph_switch] at he; simp [hnot he w],
    fun u v huv huv_ne hs ↦ ?_, fun u v huv huv_ne hs ↦ ?_, fun u hu hs w ↦ ?_, fun u hu hs ↦ ?_⟩
  · rw [graph_switch] at huv; rw [sign_switch_of_isLink huv] at hs
    by_cases hX : u ∈ X ↔ v ∈ X
    · obtain ⟨hu, hv, hw⟩ := hpos u v huv huv_ne (by simpa [hX] using hs)
      obtain ⟨hu', hv', _⟩ := switch_same_pair (b := A v e) hu hX
      exact ⟨hu', hv' hv, fun w hwu hwv ↦ by simp [hw w hwu hwv]⟩
    · obtain ⟨hu, hv, hw⟩ := hneg u v huv huv_ne (by cases h0 : Sg.sign e <;> simp_all)
      obtain ⟨hu', hv', _⟩ := switch_opp_pair (b := A v e) hu hX
      exact ⟨hu', hv' hv, fun w hwu hwv ↦ by simp [hw w hwu hwv]⟩
  · rw [graph_switch] at huv; rw [sign_switch_of_isLink huv] at hs
    by_cases hX : u ∈ X ↔ v ∈ X
    · obtain ⟨hu, hv, hw⟩ := hneg u v huv huv_ne (by simpa [hX] using hs)
      obtain ⟨hu', _, hv'⟩ := switch_same_pair (b := A v e) hu hX
      exact ⟨hu', hv' hv, fun w hwu hwv ↦ by simp [hw w hwu hwv]⟩
    · obtain ⟨hu, hv, hw⟩ := hpos u v huv huv_ne (by cases h0 : Sg.sign e <;> simp_all)
      obtain ⟨hu', _, hv'⟩ := switch_opp_pair (b := A v e) hu hX
      exact ⟨hu', hv' hv, fun w hwu hwv ↦ by simp [hw w hwu hwv]⟩
  · rw [graph_switch] at hu
    simp [hloopPos u hu (by simpa [hs] using (sign_switch_of_isLink (X := X) hu).symm) w]
  · rw [graph_switch] at hu
    obtain ⟨hu2, hw⟩ := hloopNeg u hu (by simpa [hs] using (sign_switch_of_isLink (X := X) hu).symm)
    exact ⟨by by_cases huX : u ∈ X <;> rcases hu2 with h | h <;> simp [huX, h],
      fun w hwu ↦ by simp [hw w hwu]⟩

/-- Switching `Sg` at `X` corresponds to multiplying rows in `X` by `-1` in any signed
vertex-edge incidence matrix. -/
theorem isSignedVertexEdgeIncidence_switch_iff (Sg : SignedGraph α β) (X : Set α)
    (A : Matrix α β ℤ) : (Sg.switch X).IsSignedVertexEdgeIncidence (switchMatrix X A) ↔
      Sg.IsSignedVertexEdgeIncidence A :=
  ⟨fun h ↦ by simpa only [switch_idem, switchMatrix_idem] using
      switchMatrix_incidence_imp (Sg.switch X) X (switchMatrix X A) h,
    switchMatrix_incidence_imp Sg X A⟩

theorem IsSignedVertexEdgeIncidence.switch {A : Matrix α β ℤ}
    (hA : Sg.IsSignedVertexEdgeIncidence A) (X : Set α) :
    (Sg.switch X).IsSignedVertexEdgeIncidence (switchMatrix X A) :=
  (Sg.isSignedVertexEdgeIncidence_switch_iff X A).mpr hA

/-- Canonical signed vertex-edge incidence matrix of `Sg : SignedGraph α β`. -/
noncomputable def canonicalIncidence (Sg : SignedGraph α β) : Matrix α β ℤ := by
  classical exact Matrix.of fun w e ↦ if he : e ∈ E(Sg.graph) then
    let u := (Graph.exists_isLink_of_mem_edgeSet he).choose
    let v := (Graph.exists_isLink_of_mem_edgeSet he).choose_spec.choose
    if u = v then (if Sg.sign e = .neg ∧ w = u then 2 else 0)
    else if w = u then 1 else if w = v then (if Sg.sign e = .pos then -1 else 1) else 0
  else 0

private lemma canonicalIncidence_col_eq [DecidableEq α] {Sg : SignedGraph α β} {e : β} {a b : α}
    (hab : Sg.graph.IsLink e a b) :
    ∃ u₀ v₀ : α, ((u₀ = a ∧ v₀ = b) ∨ (u₀ = b ∧ v₀ = a)) ∧
      ∀ w : α, Sg.canonicalIncidence w e =
        if u₀ = v₀ then (if Sg.sign e = .neg ∧ w = u₀ then 2 else 0)
        else if w = u₀ then 1 else if w = v₀ then (if Sg.sign e = .pos then -1 else 1) else 0 := by
  classical
  set u₀ := (Graph.exists_isLink_of_mem_edgeSet hab.edge_mem).choose
  set v₀ := (Graph.exists_isLink_of_mem_edgeSet hab.edge_mem).choose_spec.choose
  have hu₀v₀ : Sg.graph.IsLink e u₀ v₀ :=
    (Graph.exists_isLink_of_mem_edgeSet hab.edge_mem).choose_spec.choose_spec
  refine ⟨u₀, v₀, hu₀v₀.eq_and_eq_or_eq_and_eq hab, fun w ↦ ?_⟩
  simp only [canonicalIncidence, Matrix.of_apply, hab.edge_mem, ↓reduceDIte]; split_ifs <;> rfl

/-- Every signed multigraph admits a signed vertex-edge incidence matrix. -/
theorem isSignedVertexEdgeIncidence_canonicalIncidence (Sg : SignedGraph α β) :
    Sg.IsSignedVertexEdgeIncidence Sg.canonicalIncidence := by
  intro e; classical
  refine ⟨fun he w ↦ by simp [canonicalIncidence, he], fun u v huv huv_ne hs ↦ ?_,
    fun u v huv huv_ne hs ↦ ?_, fun u hu hs w ↦ ?_, fun u hu hs ↦ ?_⟩
  · obtain ⟨u₀, v₀, hpair, hcol⟩ := canonicalIncidence_col_eq huv
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl (by simp [hcol, huv_ne]), by simp [hcol, huv_ne, huv_ne.symm, hs],
        fun w hwu hwv ↦ by simp [hcol, huv_ne, hwu, hwv]⟩
    · exact ⟨Or.inr (by simp [hcol, huv_ne, huv_ne.symm, hs]),
        by simp [hcol, huv_ne, huv_ne.symm, hs],
        fun w hwu hwv ↦ by simp [hcol, huv_ne.symm, hwu, hwv]⟩
  · obtain ⟨u₀, v₀, hpair, hcol⟩ := canonicalIncidence_col_eq huv
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl (by simp [hcol, huv_ne]), by simp [hcol, huv_ne, huv_ne.symm, hs],
        fun w hwu hwv ↦ by simp [hcol, huv_ne, hwu, hwv]⟩
    · exact ⟨Or.inl (by simp [hcol, huv_ne, huv_ne.symm, hs]),
        by simp [hcol, huv_ne, huv_ne.symm, hs],
        fun w hwu hwv ↦ by simp [hcol, huv_ne.symm, hwu, hwv]⟩
  · obtain ⟨u₀, v₀, hpair, hcol⟩ := canonicalIncidence_col_eq hu
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcol, hs]
  · obtain ⟨u₀, v₀, hpair, hcol⟩ := canonicalIncidence_col_eq hu
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl (by simp [hcol, hs]), fun w hwu ↦ by simp [hcol, hwu]⟩

end IncidenceMatrices

/-! ### 6. Concrete Positive and Negative Witnesses on `K₃` -/

section ConcreteWitnesses

private lemma graph_allNegTriangle :
    allNegTriangle.graph = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)) := rfl

private lemma sign_allNegTriangle (e : Sym2 (Fin 3)) : allNegTriangle.sign e = .neg := rfl

private lemma graph_weaklyNegTriangle :
    weaklyNegTriangle.graph = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)) := rfl

private lemma graph_balancedTriangle :
    balancedTriangle.graph = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)) := rfl

private lemma sign_balancedTriangle (e : Sym2 (Fin 3)) :
    balancedTriangle.sign e = if e = s(0, 2) then .pos else .neg := rfl

/-- Positive witness: the edge set of `allNegTriangle` is an unbalanced circle. -/
theorem isUnbalancedCircle_allNegTriangle_edgeSet :
    allNegTriangle.IsUnbalancedCircle E(allNegTriangle.graph) := by
  have h01 : allNegTriangle.graph.IsLink s(0, 1) 0 1 := by rw [graph_allNegTriangle]; simp
  have h12 : allNegTriangle.graph.IsLink s(1, 2) 1 2 := by rw [graph_allNegTriangle]; simp
  have h20 : allNegTriangle.graph.IsLink s(0, 2) 2 0 := by rw [graph_allNegTriangle]; simp
  let c : allNegTriangle.graph.Walk 0 0 := .cons s(0, 1) h01 (.cons s(1, 2) h12 h20.toWalk)
  have hc : c.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff, Graph.Walk.isPath_cons]
    exact ⟨⟨h20.isPath_toWalk_iff.mpr (by decide), by simp⟩, by simp⟩
  have hwalk : allNegTriangle.walkSign c = .neg := by
    rw [walkSign_cons, walkSign_cons, walkSign_toWalk,
      sign_allNegTriangle, sign_allNegTriangle, sign_allNegTriangle]; rfl
  have hedges : {e | e ∈ c.edges} = E(allNegTriangle.graph) := by
    have htab : ∀ a b : Fin 3,
        (s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(0, 2)) ↔ a ≠ b := by decide
    ext e; induction e using Sym2.ind with | _ a b =>
      change s(a, b) ∈ c.edges ↔
        s(a, b) ∈ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))
      dsimp [c]
      rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.edges_cons, Graph.Walk.edges_cons,
        Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons, List.mem_cons,
        List.mem_singleton, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj]
      exact htab a b
  rw [← hedges]; exact (isUnbalancedCircle_iff_walkSign_eq_neg hc).mpr hwalk

private lemma unbalancedCyclePackingNum_eq_one_of_loopless_card_three
    {β : Type v} (Sg : SignedGraph (Fin 3) β) [Sg.graph.Loopless] (hnb : ¬ Sg.IsBalanced) :
    Sg.unbalancedCyclePackingNum = 1 := by
  have hge := (Sg.le_unbalancedCyclePackingNum_iff 1).mpr
    ((HasUnbalancedCyclePacking.one_iff_not_isBalanced Sg).mpr hnb)
  have hle : Sg.unbalancedCyclePackingNum ≤ 1 := by
    refine Sg.unbalancedCyclePackingNum_le fun k hk ↦ ?_
    by_contra hlt; rcases hk.mono (by omega : 2 ≤ k) with ⟨C, hC, hdisj⟩
    have hcard : ∀ i : Fin 2, 2 ≤ (C i).2.support.tail.toFinset.card := fun i ↦ by
      rw [List.toFinset_card_of_nodup (hC i).1.support_tail_nodup,
        List.length_tail, Graph.Walk.length_support, Nat.add_sub_cancel]
      have hcyc := (hC i).1; rcases hci : C i with ⟨v, c⟩; rw [hci] at hcyc
      cases c with
      | nil => exact False.elim (hcyc.not_nil .nil)
      | @cons _ y _ e hxy q =>
        cases q with
        | nil => exact False.elim (‹Sg.graph.Loopless›.not_isLoopAt e v hxy)
        | cons _ _ _ => simp
    have hdisjS : Disjoint (C 0).2.support.tail.toFinset (C 1).2.support.tail.toFinset :=
      Finset.disjoint_left.mpr fun v hv0 hv1 ↦ hdisj (by decide : (0 : Fin 2) ≠ 1)
        (List.mem_of_mem_tail (List.mem_toFinset.mp hv0))
        (List.mem_of_mem_tail (List.mem_toFinset.mp hv1))
    have hunion : ((C 0).2.support.tail.toFinset ∪ (C 1).2.support.tail.toFinset).card ≤ 3 :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisjS] at hunion
    have h0 := hcard 0; have h1 := hcard 1; omega
  omega

theorem unbalancedCyclePackingNum_allNegTriangle : allNegTriangle.unbalancedCyclePackingNum =
    1 := by
  have _ : allNegTriangle.graph.Loopless := by rw [graph_allNegTriangle]; infer_instance
  exact unbalancedCyclePackingNum_eq_one_of_loopless_card_three
    allNegTriangle not_isBalanced_allNegTriangle

theorem unbalancedCyclePackingNum_balancedTriangle :
    balancedTriangle.unbalancedCyclePackingNum = 0 :=
  (balancedTriangle.isBalanced_iff_unbalancedCyclePackingNum_eq_zero).mp isBalanced_balancedTriangle

theorem unbalancedCyclePackingNum_weaklyNegTriangle :
    weaklyNegTriangle.unbalancedCyclePackingNum = 1 := by
  have _ : weaklyNegTriangle.graph.Loopless := by rw [graph_weaklyNegTriangle]; infer_instance
  exact unbalancedCyclePackingNum_eq_one_of_loopless_card_three
    weaklyNegTriangle not_isBalanced_weaklyNegTriangle

private lemma signedOCPTreewidth_eq_one_of_pack_one {α : Type u} {β : Type v}
    {Sg : SignedGraph α β} [Finite V(Sg.graph)] (hnb : ¬ Sg.IsBalanced)
    (hpack : Sg.unbalancedCyclePackingNum = 1) : Sg.signedOCPTreewidth = 1 := by
  have hle := Sg.signedOCPTreewidth_le_unbalancedCyclePackingNum.trans (le_of_eq hpack)
  have hne : Sg.signedOCPTreewidth ≠ 0 :=
    fun h0 ↦ hnb ((Sg.isBalanced_iff_signedOCPTreewidth_eq_zero).mpr h0)
  omega

theorem signedOCPTreewidth_balancedTriangle : balancedTriangle.signedOCPTreewidth = 0 :=
  (balancedTriangle.isBalanced_iff_signedOCPTreewidth_eq_zero).mp isBalanced_balancedTriangle

theorem signedOCPTreewidth_allNegTriangle : allNegTriangle.signedOCPTreewidth = 1 :=
  signedOCPTreewidth_eq_one_of_pack_one
    not_isBalanced_allNegTriangle unbalancedCyclePackingNum_allNegTriangle

theorem signedOCPTreewidth_weaklyNegTriangle : weaklyNegTriangle.signedOCPTreewidth = 1 :=
  signedOCPTreewidth_eq_one_of_pack_one
    not_isBalanced_weaklyNegTriangle unbalancedCyclePackingNum_weaklyNegTriangle

theorem not_isSignedMinor_allNegTriangle_balancedTriangle :
    ¬ allNegTriangle.IsSignedMinor balancedTriangle := fun h ↦
  not_isBalanced_allNegTriangle (h.isBalanced isBalanced_balancedTriangle)

theorem not_isSignedMinor_weaklyNegTriangle_balancedTriangle :
    ¬ weaklyNegTriangle.IsSignedMinor balancedTriangle := fun h ↦
  not_isBalanced_weaklyNegTriangle (h.isBalanced isBalanced_balancedTriangle)

/-- Explicit vertex-edge incidence matrix of `allNegTriangle` with `1` at both endpoints of
each edge of `K₃` and `0` elsewhere. -/
def allNegTriangleIncidence : Matrix (Fin 3) (Sym2 (Fin 3)) ℤ :=
  Matrix.of fun v e ↦ if ¬ e.IsDiag ∧ v ∈ e then 1 else 0

theorem allNegTriangleIncidence_def : allNegTriangleIncidence =
    Matrix.of fun (v : Fin 3) (e : Sym2 (Fin 3)) ↦ if ¬ e.IsDiag ∧ v ∈ e then 1 else 0 := rfl

@[simp, grind =] theorem allNegTriangleIncidence_apply (v : Fin 3) (e : Sym2 (Fin 3)) :
    allNegTriangleIncidence v e = if ¬ e.IsDiag ∧ v ∈ e then 1 else 0 := rfl

theorem isSignedVertexEdgeIncidence_allNegTriangleIncidence :
    allNegTriangle.IsSignedVertexEdgeIncidence allNegTriangleIncidence := by
  intro e; induction e using Sym2.ind with | _ a b =>
    have hloop : allNegTriangle.graph.Loopless := by rw [graph_allNegTriangle]; infer_instance
    refine ⟨fun he w ↦ ?_, fun _ _ _ _ hs ↦ (by rw [sign_allNegTriangle] at hs; cases hs),
      fun u v huv huv_ne _ ↦ ?_, fun u hu _ _ ↦ (hloop.not_isLoopAt s(a, b) u hu).elim,
      fun u hu _ ↦ (hloop.not_isLoopAt s(a, b) u hu).elim⟩
    · rw [graph_allNegTriangle, Graph.edgeSet_ofSimpleGraph,
        SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj] at he
      simp [he]
    · rw [graph_allNegTriangle, Graph.ofSimpleGraph_isLink,
        SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj] at huv
      rcases huv with ⟨hab, _⟩
      have hnd : ¬ s(a, b).IsDiag := by rw [hab, Sym2.mk_isDiag_iff]; exact huv_ne
      refine ⟨Or.inl (by simp [hnd, hab ▸ Sym2.mem_mk_left u v]),
        by simp [hnd, hab ▸ Sym2.mem_mk_left u v, hab ▸ Sym2.mem_mk_right u v], fun w hwu hwv ↦ ?_⟩
      have hw_not : w ∉ s(a, b) := by rw [hab, Sym2.mem_iff]; push Not; exact ⟨hwu, hwv⟩
      simp [hw_not]

theorem isSignedEdgeVertexIncidence_allNegTriangleIncidence_transpose :
    allNegTriangle.IsSignedEdgeVertexIncidence (allNegTriangleIncidenceᵀ) := by
  rw [isSignedEdgeVertexIncidence_iff, Matrix.transpose_transpose]
  exact isSignedVertexEdgeIncidence_allNegTriangleIncidence

theorem not_isSignedVertexEdgeIncidence_balancedTriangle_allNegTriangleIncidence :
    ¬ balancedTriangle.IsSignedVertexEdgeIncidence allNegTriangleIncidence := by
  intro h; rw [isSignedVertexEdgeIncidence_iff] at h
  have hlink : balancedTriangle.graph.IsLink s(0, 2) 0 2 := by rw [graph_balancedTriangle]; simp
  have hs : balancedTriangle.sign s(0, 2) = .pos := by rw [sign_balancedTriangle]; rfl
  have h1 := ((h s(0, 2)).2.1 0 2 hlink (by decide) hs).2.1; simp at h1

end ConcreteWitnesses
end SignedGraph
