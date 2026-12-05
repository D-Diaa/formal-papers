/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Connectivity.Bond
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
public import TauCeti.Combinatorics.Graph.Regular

import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Iso
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Delete

/-!
# Super Edge-Connectivity, Bond Deletion Splits, Optimal Multigraphs, and Cubic Prism Families

This module develops super `k`-edge-connectivity (`Graph.IsSuperEdgeConnected`) on multigraphs
`G : Graph α β`, proves the two-component deletion structure of bonds, constructs explicit
`⌊2m / n⌋`-edge-connected multigraphs, and builds cubic super-`3`-edge-connected families via
`prismGraph r`.

## Main declarations

* `Graph.IsSuperEdgeConnected`, `Graph.isSuperEdgeConnected_def`,
  `Graph.Connected.isSuperEdgeConnected_iff_forall_edgeCut`,
  `Graph.Connected.isSuperEdgeConnected_iff_forall_ncard_edgeCut`,
  `Graph.isEdgeConnected_iff_forall_{encard,ncard}_edgeCut`, `Graph.Iso.*_iff`.
* `Graph.IsBond.{exists_edgeCut_isConnectedComponentOf_deleteEdges,componentCount_deleteEdges}`,
  `Graph.IsBond.ncard_connectedComponent_deleteEdges`.
* `Graph.exists_isEdgeConnected_of_two_mul_div`, `Graph.prismGraph`,
  `Graph.exists_{cubic,simple_cubic}_isSuperEdgeConnected`,
  `Graph.prismGraph_{three,four}_witness`.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Graph

/-! ### Edge-Cut Characterizations and Isomorphism Invariance -/

section EdgeCutCharacterization

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph `G` is `k`-edge-connected if and only if every nonempty proper subset
`S ⊆ V(G)` has edge cut of extended cardinality at least `k`. -/
theorem isEdgeConnected_iff_forall_encard_edgeCut (G : Graph α β) (k : ℕ) :
    G.IsEdgeConnected k ↔
      ∀ ⦃S : Set α⦄, S ⊆ V(G) → S.Nonempty → (V(G) \ S).Nonempty →
        (k : ℕ∞) ≤ (G.edgeCut S).encard := by
  refine ⟨fun h S hSV ⟨x, hx⟩ ⟨y, hyV, hyS⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hlt
    exact G.not_reachable_deleteEdges_edgeCut hx hyS
      (isEdgeReachable_def.mp (h.isEdgeReachable (hSV hx) hyV) hlt)
  · rw [isEdgeConnected_def]; intro x hx y hy; rw [isEdgeReachable_def]; intro F hF; by_contra hnr
    let S : Set α := {z | (G.deleteEdges F).Reachable x z}
    have hSV : S ⊆ V(G) := fun _ hz ↦ deleteEdges_le.vertexSet_mono hz.right_mem
    exact ((h hSV ⟨x, Reachable.refl (by simpa using hx)⟩ ⟨y, hy, hnr⟩).trans
      (encard_le_encard (G.edgeCut_setOf_reachable_deleteEdges_subset F x)) |>.trans_lt hF).false

/-- An edge-finite multigraph `G` is `k`-edge-connected if and only if every nonempty proper
subset `S ⊆ V(G)` has edge cut of natural-number cardinality at least `k`. -/
theorem isEdgeConnected_iff_forall_ncard_edgeCut (G : Graph α β) [Finite E(G)] (k : ℕ) :
    G.IsEdgeConnected k ↔
      ∀ ⦃S : Set α⦄, S ⊆ V(G) → S.Nonempty → (V(G) \ S).Nonempty →
        k ≤ (G.edgeCut S).ncard := by
  rw [G.isEdgeConnected_iff_forall_encard_edgeCut k]; refine forall₄_congr fun S _ _ _ ↦ ?_
  rw [← ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet).cast_ncard_eq, Nat.cast_le]

private theorem Iso.simple_imp {α₁ : Type*} {β₁ : Type*} {α₂ : Type*} {β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) (hS : G₁.Simple) : G₂.Simple := by
  have : G₁.Loopless := hS.toLoopless
  have : G₂.Loopless := (PaperLib.Graph.Iso.loopless_iff Φ).mp ‹_›
  have lk {g a b} (hg : G₂.IsLink g a b) : G₁.IsLink (Φ.edgeEquiv.symm ⟨g, hg.edge_mem⟩)
      (Φ.vertexEquiv.symm ⟨a, hg.left_mem⟩) (Φ.vertexEquiv.symm ⟨b, hg.right_mem⟩) := by
    rw [← Φ.map_isLink_iff]; simpa [Φ.edgeEquiv.apply_symm_apply, Φ.vertexEquiv.apply_symm_apply]
  exact ⟨fun _ _ _ _ he hf ↦ congrArg Subtype.val
    (Φ.edgeEquiv.symm.injective (Subtype.ext (hS.eq_of_isLink (lk he) (lk hf))))⟩

/-- Multigraph isomorphisms preserve and reflect simplicity. -/
theorem Iso.simple_iff (Φ : G.Iso H) : G.Simple ↔ H.Simple := ⟨Φ.simple_imp, Φ.symm.simple_imp⟩

end EdgeCutCharacterization

/-! ### Super Edge-Connectivity and Bond Deletion Splits -/

section SuperEdgeConnected

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph `G` is super `k`-edge-connected (`G.IsSuperEdgeConnected k`) if it is
`k`-edge-connected and every bond of cardinality `k` is the singleton vertex cut `G.edgeCut {x}`
for some actual vertex `x ∈ V(G)`. -/
def IsSuperEdgeConnected (G : Graph α β) (k : ℕ) : Prop :=
  G.IsEdgeConnected k ∧
    ∀ ⦃B : Set β⦄, G.IsBond B → B.ncard = k → ∃ x ∈ V(G), B = G.edgeCut {x}

/-- Unfolding characterization of `Graph.IsSuperEdgeConnected`. -/
theorem isSuperEdgeConnected_def (G : Graph α β) (k : ℕ) :
    G.IsSuperEdgeConnected k ↔
      G.IsEdgeConnected k ∧
        ∀ ⦃B : Set β⦄, G.IsBond B → B.ncard = k → ∃ x ∈ V(G), B = G.edgeCut {x} := Iff.rfl

/-- A super `k`-edge-connected multigraph is `k`-edge-connected. -/
theorem IsSuperEdgeConnected.isEdgeConnected {k : ℕ} (h : G.IsSuperEdgeConnected k) :
    G.IsEdgeConnected k := h.1

/-- Every `k`-element bond of a super `k`-edge-connected multigraph is a singleton vertex cut. -/
theorem IsSuperEdgeConnected.exists_eq_edgeCut_singleton {k : ℕ}
    (h : G.IsSuperEdgeConnected k) {B : Set β} (hB : G.IsBond B) (hk : B.ncard = k) :
    ∃ x ∈ V(G), B = G.edgeCut {x} := h.2 hB hk

/-- Every multigraph with at most one actual vertex is vacuously super `k`-edge-connected. -/
theorem IsSuperEdgeConnected.of_subsingleton (hG : V(G).Subsingleton) (k : ℕ) :
    G.IsSuperEdgeConnected k :=
  ⟨IsEdgeConnected.of_subsingleton hG, fun _ hB _ ↦
    let ⟨_, he⟩ := hB.nonempty; let ⟨_, _, hEq⟩ := hB.isEdgeCut.exists_edgeCut
    let ⟨_, _, huv, hu, hv⟩ := mem_edgeCut_iff.mp (hEq ▸ he)
    False.elim (hv (hG huv.left_mem huv.right_mem ▸ hu))⟩

/-- A super `k`-edge-connected multigraph (`k ≠ 0`) with an actual vertex is connected. -/
theorem IsSuperEdgeConnected.connected {k : ℕ} (hk : k ≠ 0) (hV : V(G).Nonempty)
    (h : G.IsSuperEdgeConnected k) : G.Connected := h.isEdgeConnected.connected hk hV

private theorem Iso.isSuperEdgeConnected_imp {α₁ : Type*} {β₁ : Type*} {α₂ : Type*}
    {β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) {k : ℕ}
    (hG₁ : G₁.IsSuperEdgeConnected k) : G₂.IsSuperEdgeConnected k := by
  refine ⟨(Φ.isEdgeConnected_iff k).mpr hG₁.1, fun B' hB' hBcard ↦ ?_⟩
  let B : Set β₁ := Φ.symm.mapEdgeSet B'
  have hBmap : Φ.mapEdgeSet B = B' := by
    simpa [B] using Φ.symm.symm_mapEdgeSet_mapEdgeSet hB'.subset
  obtain ⟨x, hxV, hxB⟩ := hG₁.2 (Φ.symm.map_isBond hB') <| by
    have h1 := congrArg ENat.toNat (Φ.encard_mapEdgeSet (Φ.symm.mapEdgeSet_subset_edgeSet B'))
    change (Φ.mapEdgeSet B).ncard = B.ncard at h1; rw [hBmap, hBcard] at h1; exact h1.symm
  exact ⟨_, (Φ.vertexEquiv ⟨x, hxV⟩).2, by
    rw [← hBmap, show B = G₁.edgeCut {x} from hxB, Φ.mapEdgeSet_edgeCut,
      Φ.mapVertexSet_singleton ⟨x, hxV⟩]⟩

/-- Multigraph isomorphisms preserve and reflect super `k`-edge-connectivity. -/
theorem Iso.isSuperEdgeConnected_iff (Φ : G.Iso H) (k : ℕ) :
    G.IsSuperEdgeConnected k ↔ H.IsSuperEdgeConnected k :=
  ⟨Φ.isSuperEdgeConnected_imp, Φ.symm.isSuperEdgeConnected_imp⟩

private theorem induce_deleteEdges_edgeCut (G : Graph α β) (S : Set α) :
    (G.deleteEdges (G.edgeCut S)).induce S = G.induce S := Graph.ext rfl fun _ _ _ ↦ by
  simp only [induce_isLink, deleteEdges_isLink]
  exact ⟨fun ⟨⟨h, _⟩, p⟩ ↦ ⟨h, p⟩,
    fun ⟨h, p⟩ ↦ ⟨⟨h, fun hc ↦ by rw [h.mem_edgeCut_iff] at hc; tauto⟩, p⟩⟩

/-- In a connected multigraph `G`, every bond `B` equals `G.edgeCut S` for a vertex subset
`S ⊆ V(G)` whose two induced sides `G.induce S` and `G.induce (V(G) \ S)` are the connected
components of `G.deleteEdges B`. -/
theorem IsBond.exists_edgeCut_isConnectedComponentOf_deleteEdges (hG : G.Connected)
    {B : Set β} (hB : G.IsBond B) :
    ∃ S ⊆ V(G), B = G.edgeCut S ∧
      (G.induce S).IsConnectedComponentOf (G.deleteEdges B) ∧
      (G.induce (V(G) \ S)).IsConnectedComponentOf (G.deleteEdges B) := by
  obtain ⟨S, hSV, rfl⟩ := hB.isEdgeCut.exists_edgeCut
  obtain ⟨hSc, hCc⟩ := (hG.isBond_edgeCut_iff hSV).mp hB
  have mkComp {T : Set α} (hTV : T ⊆ V(G)) (hEq : G.edgeCut S = G.edgeCut T)
      (hTc : (G.induce T).Connected) :
      (G.induce T).IsConnectedComponentOf (G.deleteEdges (G.edgeCut S)) :=
    let hTcl : G.induce T ≤c G.deleteEdges (G.edgeCut S) := by
      rw [hEq, ← induce_deleteEdges_edgeCut]
      exact (edgeCut_eq_empty_iff (G := G.deleteEdges (G.edgeCut T)) (by simpa using hTV)).mp
        (by rw [edgeCut_deleteEdges, Set.sdiff_self])
    isConnectedComponentOf_iff.mpr ⟨hTcl, hTc.nonempty, fun _ hKH hKne hKC ↦
      hTc.ext_of_isClosedSubgraph (hKH.anti_right hKC hTcl.le) hKne⟩
  exact ⟨S, hSV, rfl, mkComp hSV rfl hSc, mkComp Set.sdiff_subset edgeCut_vertexSet_diff.symm hCc⟩

/-- Deleting a bond `B` from a connected multigraph `G` leaves `2` connected components. -/
theorem IsBond.componentCount_deleteEdges (hG : G.Connected) {B : Set β} (hB : G.IsBond B) :
    (G.deleteEdges B).componentCount = 2 := by
  obtain ⟨S, _, rfl, hCS, hCT⟩ := hB.exists_edgeCut_isConnectedComponentOf_deleteEdges hG
  let C₁ : (G.deleteEdges (G.edgeCut S)).ConnectedComponent := ⟨G.induce S, hCS⟩
  let C₂ : (G.deleteEdges (G.edgeCut S)).ConnectedComponent := ⟨G.induce (V(G) \ S), hCT⟩
  have hne : C₁ ≠ C₂ := fun h ↦
    let ⟨_, hx⟩ := hCS.nonempty; (show _ ∈ V(C₂.1) from h ▸ hx).2 hx
  have hf : Function.Bijective (fun b : Bool ↦ bif b then C₂ else C₁) :=
    ⟨fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact absurd h hne |
        exact absurd h.symm hne,
     fun C ↦ by
       obtain ⟨x, hxC⟩ := C.property.nonempty
       have hxV : x ∈ V(G) := by simpa using C.property.le.vertexSet_mono hxC
       by_cases hxS : x ∈ S <;> [exact ⟨false, ConnectedComponent.eq_of_mem_of_mem hxS hxC⟩;
         exact ⟨true, ConnectedComponent.eq_of_mem_of_mem ⟨hxV, hxS⟩ hxC⟩]⟩
  rw [componentCount_def, Nat.card_congr (Equiv.ofBijective _ hf).symm, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Deleting a bond `B` from a connected multigraph `G` produces a two-element set of
connected components. -/
theorem IsBond.ncard_connectedComponent_deleteEdges (hG : G.Connected) {B : Set β}
    (hB : G.IsBond B) : (Set.univ : Set (G.deleteEdges B).ConnectedComponent).ncard = 2 := by
  rw [Set.ncard_univ, ← componentCount_def, hB.componentCount_deleteEdges hG]

private theorem eq_or_eq_sdiff_of_edgeCut_eq (hG : G.Connected) {S T : Set α}
    (hS : S ⊆ V(G)) (hT : T ⊆ V(G)) (hEq : G.edgeCut S = G.edgeCut T) :
    S = T ∨ S = V(G) \ T := by
  have hSD : G.edgeCut (symmDiff S T) = ∅ := by
    rw [edgeCut_symmDiff, hEq, symmDiff_self, Set.bot_eq_empty]
  obtain ⟨v₀, hv₀⟩ := hG.nonempty
  by_cases hmem : v₀ ∈ symmDiff S T
  · right; have hall {v} (hv : v ∈ V(G)) :=
      (hG.reachable hv₀ hv).mem_of_edgeCut_eq_empty hSD hmem
    ext x; refine ⟨fun hx ↦ ⟨hS hx, fun _ ↦ ?_⟩, fun ⟨hxV, _⟩ ↦ ?_⟩ <;>
      [rcases mem_symmDiff.mp (hall (hS hx)) with h | h;
       rcases mem_symmDiff.mp (hall hxV) with h | h] <;> tauto
  · left; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> by_contra hx'
    · exact hmem ((hG.reachable (hS hx) hv₀).mem_of_edgeCut_eq_empty hSD (.inl ⟨hx, hx'⟩))
    · exact hmem ((hG.reachable (hT hx) hv₀).mem_of_edgeCut_eq_empty hSD (.inr ⟨hx, hx'⟩))

/-- A connected multigraph `G` is super `k`-edge-connected if and only if it is
`k`-edge-connected and every edge cut `G.edgeCut S` of cardinality `k` whose sides `S` and
`V(G) \ S` both induce connected subgraphs satisfies `S.ncard = 1 ∨ (V(G) \ S).ncard = 1`. -/
theorem Connected.isSuperEdgeConnected_iff_forall_edgeCut (hG : G.Connected) (k : ℕ) :
    G.IsSuperEdgeConnected k ↔
      G.IsEdgeConnected k ∧
        ∀ ⦃S : Set α⦄, S ⊆ V(G) → (G.induce S).Connected →
          (G.induce (V(G) \ S)).Connected → (G.edgeCut S).ncard = k →
          S.ncard = 1 ∨ (V(G) \ S).ncard = 1 := by
  refine ⟨fun h ↦ ⟨h.1, fun S hS hSc hCc hcard ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun B hB hcard ↦ ?_⟩⟩
  · obtain ⟨x, hxV, hxEq⟩ := h.2 ((hG.isBond_edgeCut_iff hS).mpr ⟨hSc, hCc⟩) hcard
    rcases eq_or_eq_sdiff_of_edgeCut_eq hG hS (singleton_subset_iff.mpr hxV) hxEq with rfl | hEq
    · exact Or.inl (ncard_singleton x)
    · rw [show V(G) \ S = {x} by rw [hEq, sdiff_sdiff_eq_self (singleton_subset_iff.mpr hxV)],
        ncard_singleton]; exact Or.inr rfl
  · obtain ⟨S, hSV, rfl⟩ := hB.isEdgeCut.exists_edgeCut
    obtain ⟨hSc, hCc⟩ := (hG.isBond_edgeCut_iff hSV).mp hB
    rcases h2 hSV hSc hCc hcard with hS1 | hC1
    · obtain ⟨x, rfl⟩ := ncard_eq_one.mp hS1; exact ⟨x, hSV rfl, rfl⟩
    · obtain ⟨x, hx⟩ := ncard_eq_one.mp hC1
      exact ⟨x, Set.sdiff_subset (hx ▸ mem_singleton x), by rw [← edgeCut_vertexSet_diff, hx]⟩

/-- A finite-edge connected multigraph `G` is super `k`-edge-connected if and only if every
nonempty proper subset `S ⊆ V(G)` satisfies `k ≤ (G.edgeCut S).ncard`, with equality forcing
`S.ncard = 1 ∨ (V(G) \ S).ncard = 1`. -/
theorem Connected.isSuperEdgeConnected_iff_forall_ncard_edgeCut [Finite E(G)]
    (hG : G.Connected) (k : ℕ) :
    G.IsSuperEdgeConnected k ↔
      ∀ ⦃S : Set α⦄, S ⊆ V(G) → S.Nonempty → (V(G) \ S).Nonempty →
        k ≤ (G.edgeCut S).ncard ∧
          ((G.edgeCut S).ncard = k → S.ncard = 1 ∨ (V(G) \ S).ncard = 1) := by
  rw [hG.isSuperEdgeConnected_iff_forall_edgeCut k, G.isEdgeConnected_iff_forall_ncard_edgeCut k]
  refine ⟨fun ⟨hk, hconn⟩ S hSV ⟨x, hx⟩ ⟨y, hyV, hyS⟩ ↦
      ⟨hk hSV ⟨x, hx⟩ ⟨y, hyV, hyS⟩, fun hc ↦ ?_⟩,
    fun hall ↦ ⟨fun S hSV hS hC ↦ (hall hSV hS hC).1, fun S hSV hSc hCc hc ↦
      (hall hSV ⟨_, hSc.nonempty.some_mem⟩ ⟨_, hCc.nonempty.some_mem⟩).2 hc⟩⟩
  have hbond : G.IsBond (G.edgeCut S) :=
    ⟨⟨isEdgeCut_edgeCut G S, (hG.reachable (hSV hx) hyV).edgeCut_nonempty hx hyS⟩,
     fun F ⟨hF, hFne⟩ hFS ↦ by
      obtain ⟨T, hTV, rfl⟩ := hF.exists_edgeCut
      obtain ⟨u, v, huv, huT, hvT⟩ := mem_edgeCut_iff.mp hFne.some_mem
      exact (Set.eq_of_subset_of_ncard_le hFS (hc.symm ▸ hk hTV ⟨u, huT⟩ ⟨v, huv.right_mem, hvT⟩)
        ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)).superset⟩
  have := (hG.isBond_edgeCut_iff hSV).mp hbond; exact hconn hSV this.1 this.2 hc

end SuperEdgeConnected

/-! ### Optimal `⌊2m / n⌋`-Edge-Connected Multigraph Construction -/

section OptimalEdgeConnected

private def mkEndsGraph {α : Type u} {β : Type v} (ends : β → α × α) : Graph α β where
  vertexSet := Set.univ; edgeSet := Set.univ
  IsLink e x y := s(x, y) = s((ends e).1, (ends e).2)
  isLink_symm _ _ := { symm _ _ h := by simpa [Sym2.eq_swap] using h }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨(ends e).1, (ends e).2, rfl⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

private theorem vertexSet_mkEndsGraph {α : Type*} {β : Type*} (ends : β → α × α) :
    V(mkEndsGraph ends) = Set.univ := rfl

private theorem mkEndsGraph_isLink_iff {α : Type*} {β : Type*} (ends : β → α × α) (e : β)
    (x y : α) : (mkEndsGraph ends).IsLink e x y ↔ s(x, y) = s((ends e).1, (ends e).2) := Iff.rfl

private theorem mkEndsGraph_inc_iff {α : Type*} {β : Type*} (ends : β → α × α) (e : β) (x : α) :
    (mkEndsGraph ends).Inc e x ↔ x = (ends e).1 ∨ x = (ends e).2 :=
  ⟨fun ⟨_, hy⟩ ↦ by rcases Sym2.eq_iff.mp hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto,
   fun h ↦ h.elim (fun h1 ↦ ⟨(ends e).2, h1 ▸ rfl⟩) (fun h2 ↦ ⟨(ends e).1, h2 ▸ Sym2.eq_swap⟩)⟩

private theorem mkEndsGraph_loopless {α : Type*} {β : Type*} (ends : β → α × α)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2) : (mkEndsGraph ends).Loopless := ⟨fun e _ hx ↦ by
  rw [← isLink_self_iff, mkEndsGraph_isLink_iff] at hx
  rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact hne e (by first | exact h1.symm.trans h2 | exact h2.symm.trans h1)⟩

private theorem mem_edgeCut_mkEndsGraph_iff {α : Type*} {β : Type*} (ends : β → α × α)
    (S : Set α) (e : β) : e ∈ (mkEndsGraph ends).edgeCut S ↔
      ((ends e).1 ∈ S ∧ (ends e).2 ∉ S) ∨ ((ends e).2 ∈ S ∧ (ends e).1 ∉ S) :=
  ((mkEndsGraph_isLink_iff ends e (ends e).1 (ends e).2).mpr rfl).mem_edgeCut_iff

private def finSucc {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

private def finStep {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.1 + k) % n, Nat.mod_lt _ hn⟩

private theorem finStep_zero {n : ℕ} (hn : 0 < n) (a : Fin n) : finStep hn a 0 = a :=
  Fin.ext (by simp [finStep, Nat.mod_eq_of_lt a.isLt])

private theorem finSucc_finStep {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) :
    finSucc (finStep hn a k) = finStep hn a (k + 1) :=
  Fin.ext (by simp only [finSucc, finStep]; rw [Nat.mod_add_mod, add_assoc])

private theorem finStep_self_n {n : ℕ} (hn : 0 < n) (a : Fin n) : finStep hn a n = a :=
  Fin.ext (by simp [finStep, Nat.mod_eq_of_lt a.isLt])

private theorem finSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finSucc i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [finSucc] at hv
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have := i.isLt; rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

private theorem finSucc_inj {n : ℕ} (i j : Fin n) (h : finSucc i = finSucc j) : i = j := by
  by_cases hn1 : n = 1
  · subst hn1; exact Subsingleton.elim _ _
  · have step (k : Fin n) : ((k.1 + 1) % n + (n - 1)) % n = k.1 := by
      have hk := k.isLt; rw [Nat.mod_add_mod, show k.1 + 1 + (n - 1) = k.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    exact Fin.ext (by
      rw [← step i, ← step j]; exact congrArg (fun x : Fin n ↦ (x.1 + (n - 1)) % n) h)

private theorem finStep_inj {n : ℕ} (hn : 0 < n) (a : Fin n) {k₁ k₂ : ℕ} (hk₁ : k₁ < n)
    (hk₂ : k₂ < n) (h : finStep hn a k₁ = finStep hn a k₂) : k₁ = k₂ := by
  have step (k : ℕ) (hk : k < n) : ((a.1 + k) % n + (n - a.1)) % n = k := by
    have ha := a.isLt; rw [Nat.mod_add_mod, show a.1 + k + (n - a.1) = k + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  rw [← step k₁ hk₁, ← step k₂ hk₂]; exact congrArg (fun x : Fin n ↦ (x.1 + (n - a.1)) % n) h

private theorem exists_finStep_eq {n : ℕ} (hn : 0 < n) (a x : Fin n) :
    ∃ k < n, finStep hn a k = x :=
  ⟨(x.1 + n - a.1) % n, Nat.mod_lt _ hn, Fin.ext (by
    have ha := a.isLt; have hx := x.isLt; simp only [finStep]
    rw [Nat.add_mod_mod, show a.1 + (x.1 + n - a.1) = x.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx])⟩

private theorem finStep_range_ncard {n : ℕ} (hn : 0 < n) (a : Fin n) (L : ℕ) :
    ({finStep hn a d | d < L} : Set (Fin n)).ncard ≤ L ∧
      (L < n → ({finStep hn a d | d < L} : Set (Fin n)).ncard = L) := by
  have hEq : ({finStep hn a d | d < L} : Set (Fin n)) =
      Set.range (fun d : Fin L ↦ finStep hn a d.1) :=
    Set.ext fun _ ↦ ⟨fun ⟨d, hd, hx⟩ ↦ ⟨⟨d, hd⟩, hx⟩, fun ⟨d, hx⟩ ↦ ⟨d.1, d.2, hx⟩⟩
  refine ⟨by rw [hEq, ← Set.image_univ]; exact (ncard_image_le (toFinite _)).trans (by simp),
    fun hL ↦ by rw [hEq, ncard_range_of_injective (fun d₁ d₂ h ↦ Fin.ext
      (finStep_inj hn a (d₁.2.trans hL) (d₂.2.trans hL) h)), Nat.card_eq_fintype_card,
      Fintype.card_fin]⟩

private def cycleCut (n : ℕ) (S : Set (Fin n)) : Set (Fin n) :=
  {i : Fin n | (i ∈ S ∧ finSucc i ∉ S) ∨ (finSucc i ∈ S ∧ i ∉ S)}

private theorem cycleCut_compl (n : ℕ) (S : Set (Fin n)) : cycleCut n Sᶜ = cycleCut n S := by
  ext i; simp only [cycleCut, mem_ofPred_eq, mem_compl_iff]; tauto

private theorem exists_cycleCut_between {n : ℕ} (hn : 0 < n) (a : Fin n) {A : Set (Fin n)}
    {lo hi : ℕ} (hlo : finStep hn a lo ∈ A) (hhi : finStep hn a hi ∉ A) (hlt : lo < hi) :
    ∃ d, lo < d ∧ d ≤ hi ∧ finStep hn a (d - 1) ∈ A ∧
      finSucc (finStep hn a (d - 1)) ∉ A ∧ finStep hn a d ∉ A := by
  classical
  have hex : ∃ d, lo ≤ d ∧ finStep hn a d ∉ A := ⟨hi, hlt.le, hhi⟩
  let d := Nat.find hex; have hd := Nat.find_spec hex
  have hd_gt : lo < d := lt_of_le_of_ne hd.1 fun heq ↦
    hd.2 (by change lo = Nat.find hex at heq; rw [← heq]; exact hlo)
  refine ⟨d, hd_gt, Nat.find_min' hex ⟨hlt.le, hhi⟩,
    by_contra fun hm ↦ Nat.find_min hex (by omega : d - 1 < d) ⟨by omega, hm⟩,
    by simpa only [finSucc_finStep, Nat.sub_add_cancel (by omega : 0 < d)] using hd.2, hd.2⟩

private theorem exists_cycleCut_exit {n : ℕ} (hn : 0 < n) {S : Set (Fin n)}
    (a b : Fin n) (ha : a ∈ S) (hb : b ∉ S) : ∃ i : Fin n, i ∈ S ∧ finSucc i ∉ S :=
  let ⟨k, _, hk⟩ := exists_finStep_eq hn a b
  have h0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ hb (by rw [← hk, h, finStep_zero]; exact ha)
  let ⟨d, _, _, h1, h2, _⟩ := exists_cycleCut_between hn a
    (by rw [finStep_zero]; exact ha) (hk.symm ▸ hb) h0
  ⟨finStep hn a (d - 1), h1, h2⟩

private theorem two_le_ncard_cycleCut {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n)}
    (hSne : S.Nonempty) (hCne : Sᶜ.Nonempty) : 2 ≤ (cycleCut n S).ncard := by
  obtain ⟨a, ha⟩ := hSne; obtain ⟨b, hb⟩ := hCne
  obtain ⟨i₁, hi₁S, hi₁C⟩ := exists_cycleCut_exit (by omega : 0 < n) a b ha hb
  obtain ⟨i₂, hi₂C, hi₂S⟩ := exists_cycleCut_exit (by omega : 0 < n) b a (hb : b ∈ Sᶜ) (by simpa)
  rw [← ncard_pair (fun h ↦ hi₂C (h ▸ hi₁S) : i₁ ≠ i₂)]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro _ (rfl | rfl) <;> [exact Or.inl ⟨hi₁S, hi₁C⟩; exact Or.inr ⟨by simpa using hi₂S, hi₂C⟩]

private theorem four_le_ncard_cycleCut_of_not_cyclicInterval {n : ℕ} (hn : 4 ≤ n)
    {S : Set (Fin n)} (hSne : S.Nonempty) (hCne : Sᶜ.Nonempty)
    (hnotInt : ¬ ∃ (a : Fin n) (L : ℕ), L < n ∧ S = {finStep (by omega) a d | d < L}) :
    4 ≤ (cycleCut n S).ncard := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨a₀, ha₀⟩ := hSne; obtain ⟨b, hb⟩ := hCne
  obtain ⟨p, hpNot, hpaS⟩ := exists_cycleCut_exit hn0 b a₀ hb (by simpa)
  let a := finSucc p; have haS : a ∈ S := by simpa using hpaS
  have hp_eq : finStep hn0 a (n - 1) = p :=
    finSucc_inj _ _ (by rw [finSucc_finStep, Nat.sub_add_cancel hn0, finStep_self_n])
  let L := S.ncard
  have hLlt : L < n := by simpa [ncard_univ] using ncard_lt_ncard (ssubset_iff_subset_ne.mpr
    ⟨subset_univ S, fun h ↦ hb (h ▸ mem_univ b)⟩) (toFinite _)
  obtain ⟨g, hg_lt, hg_not⟩ : ∃ d : ℕ, d < L ∧ finStep hn0 a d ∉ S := by
    by_contra! hno
    exact hnotInt ⟨a, L, hLlt, (eq_of_subset_of_ncard_le (s := {finStep hn0 a d | d < L})
      (by rintro _ ⟨d, hd, rfl⟩; exact hno d hd) ((finStep_range_ncard hn0 a L).2 hLlt).ge
      (toFinite S)).symm⟩
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ hg_not (by rw [h0, finStep_zero]; exact haS)
  obtain ⟨d₀, _, hd₀_le, hk₁_1, hk₁_2, hd₀_not⟩ := exists_cycleCut_between hn0 a
    (by rw [finStep_zero]; exact haS) hg_not hg_pos
  obtain ⟨x, hxS, hxNot⟩ : ∃ x ∈ S, x ∉ ({finStep hn0 a d | d < d₀} : Set (Fin n)) := by
    by_contra! hsub; exact absurd ((ncard_le_ncard hsub (toFinite _)).trans
      (finStep_range_ncard hn0 a d₀).1) (not_le_of_gt (hd₀_le.trans_lt hg_lt))
  obtain ⟨k, _, hkx⟩ := exists_finStep_eq hn0 a x
  have hk_gt : d₀ < k := lt_of_le_of_ne (by by_contra! hlt; exact hxNot ⟨k, hlt, hkx⟩)
    fun h ↦ hd₀_not (h ▸ hkx ▸ hxS)
  have hk_lt_pred : k < n - 1 := by
    by_contra! hge; rw [show k = n - 1 by omega, hp_eq] at hkx; exact hpNot (hkx ▸ hxS)
  obtain ⟨j₀, _, _, hk₂_1, hk₂_2, _⟩ := exists_cycleCut_between hn0 a (A := Sᶜ)
    hd₀_not (by simpa [hkx] using hxS) hk_gt
  obtain ⟨m₀, _, _, hk₃_1, hk₃_2, _⟩ := exists_cycleCut_between hn0 a
    (hkx ▸ hxS) (hp_eq.symm ▸ hpNot) hk_lt_pred
  let idx : Fin 4 → ℕ := ![d₀ - 1, j₀ - 1, m₀ - 1, n - 1]
  have hidx_lt : ∀ i, idx i < n := fun i ↦ by fin_cases i <;> simp [idx] <;> omega
  have hT_inj : Function.Injective (fun i ↦ finStep hn0 a (idx i)) := fun i j hij ↦ by
    have hidx := finStep_inj hn0 a (hidx_lt i) (hidx_lt j) hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hidx <;> first | rfl | omega
  rw [← Fintype.card_fin 4, ← Nat.card_eq_fintype_card, ← ncard_range_of_injective hT_inj]
  have h4 : finStep hn0 a (n - 1) ∈ cycleCut n S := Or.inr
    ⟨by rw [finSucc_finStep, Nat.sub_add_cancel hn0, finStep_self_n]; exact haS, by rwa [hp_eq]⟩
  refine ncard_le_ncard (Set.range_subset_iff.mpr fun i ↦ ?_) (toFinite _)
  fin_cases i <;> [exact Or.inl ⟨hk₁_1, hk₁_2⟩; exact cycleCut_compl n S ▸ Or.inl ⟨hk₂_1, hk₂_2⟩;
    exact Or.inl ⟨hk₃_1, hk₃_2⟩; exact h4]

private theorem cycle_copies_cut_emb {n m t : ℕ} (hn : 3 ≤ n) {ends : Fin m → Fin n × Fin n}
    (hcyc : ∀ (q : Fin t) (i : Fin n),
      ∃ hlt : q.1 * n + i.1 < m, ends ⟨q.1 * n + i.1, hlt⟩ = (i, finSucc i))
    (S : Set (Fin n)) (k : ℕ) (hk : k ≤ (cycleCut n S).ncard) :
    ∃ T : Set (Fin m), T ⊆ (mkEndsGraph ends).edgeCut S ∧ (∀ e ∈ T, e.1 < t * n) ∧
      t * k ≤ T.ncard := by
  let f : Fin t × cycleCut n S → Fin m := fun ⟨q, i⟩ ↦ ⟨q.1 * n + i.1.1, (hcyc q i.1).1⟩
  have hf_inj : Function.Injective f := fun ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ h ↦ by
    have hv : q₁.1 * n + i₁.1.1 = q₂.1 * n + i₂.1.1 := congrArg Fin.val h
    have hdiv (q : Fin t) (i : cycleCut n S) : (q.1 * n + i.1.1) / n = q.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt i.1.2, zero_add]
    have hq : q₁ = q₂ := Fin.ext (by rw [← hdiv q₁ i₁, ← hdiv q₂ i₂, hv])
    subst hq; exact Prod.ext rfl (Subtype.ext (Fin.ext (Nat.add_left_cancel hv)))
  refine ⟨Set.range f, fun _ ⟨⟨q, i⟩, h⟩ ↦ h ▸ (by
      rw [mem_edgeCut_mkEndsGraph_iff, (hcyc q i.1).2]; exact i.2),
    fun _ ⟨⟨q, i⟩, h⟩ ↦ h ▸ (Nat.add_lt_add_left i.1.2 _).trans_le
      ((Nat.succ_mul q.1 n).symm ▸ Nat.mul_le_mul_right n q.2), ?_⟩
  rw [ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_coe_set_eq]; exact Nat.mul_le_mul_left t hk

private theorem fin_cycle_block {n m t : ℕ} (hn0 : 0 < n) (hm : t * n ≤ m)
    (q : Fin t) (i : Fin n) : q.1 * n + i.1 < t * n ∧ q.1 * n + i.1 < m ∧
      (⟨(q.1 * n + i.1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i :=
  let hlt : q.1 * n + i.1 < t * n := (Nat.add_lt_add_left i.2 _).trans_le
    ((Nat.succ_mul q.1 n).symm ▸ Nat.mul_le_mul_right n q.2)
  ⟨hlt, hlt.trans_le hm, Fin.ext (by
    dsimp only; rw [Nat.mul_comm q.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])⟩

private theorem exists_fin_star {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : Graph (Fin n) (Fin (n - 1)),
      V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Loopless ∧ G.IsEdgeConnected 1 := by
  let ends : Fin (n - 1) → Fin n × Fin n := fun e ↦ (⟨0, by omega⟩, ⟨e.1 + 1, by omega⟩)
  refine ⟨mkEndsGraph ends, rfl, rfl, mkEndsGraph_loopless ends (fun e h ↦ by
    have := congrArg Fin.val h; simp [ends] at this), ?_⟩
  rw [isEdgeConnected_one]; intro x _ y _
  have hr (z : Fin n) : (mkEndsGraph ends).Reachable ⟨0, by omega⟩ z :=
    if hz : z.1 = 0 then (Fin.ext hz : z = ⟨0, by omega⟩) ▸ Reachable.refl (mem_univ _)
    else ((mkEndsGraph_isLink_iff ends ⟨z.1 - 1, by omega⟩ ⟨0, by omega⟩ z).mpr (by
      dsimp only [ends]; rw [show (⟨z.1 - 1 + 1, by omega⟩ : Fin n) = z from
        Fin.ext (by dsimp only; omega)])).reachable
  exact (hr x).symm.trans (hr y)

private theorem exists_fin_even_cycles {n m t : ℕ} (hn : 3 ≤ n) (hm : t * n ≤ m) :
    ∃ G : Graph (Fin n) (Fin m),
      V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Loopless ∧ G.IsEdgeConnected (2 * t) := by
  have hn0 : 0 < n := by omega
  let ends : Fin m → Fin n × Fin n := fun e ↦
    if e.1 < t * n then let r : Fin n := ⟨e.1 % n, Nat.mod_lt _ hn0⟩; (r, finSucc r)
    else (⟨0, hn0⟩, ⟨1, by omega⟩)
  have hne : ∀ e, (ends e).1 ≠ (ends e).2 := fun e ↦ by
    by_cases he : e.1 < t * n
    · simp only [ends, he, ↓reduceIte]; exact (finSucc_ne_self (by omega) _).symm
    · simp only [ends, he, ↓reduceIte]; exact Fin.ne_of_val_ne (by dsimp only; omega)
  have hcyc : ∀ (q : Fin t) (i : Fin n),
      ∃ hlt : q.1 * n + i.1 < m, ends ⟨q.1 * n + i.1, hlt⟩ = (i, finSucc i) := fun q i ↦
    let ⟨hlt1, hlt, hmod⟩ := fin_cycle_block hn0 hm q i
    ⟨hlt, by simp only [ends, hlt1, ↓reduceIte, hmod]⟩
  refine ⟨mkEndsGraph ends, rfl, rfl, mkEndsGraph_loopless ends hne, ?_⟩
  rw [(mkEndsGraph ends).isEdgeConnected_iff_forall_ncard_edgeCut]; intro S _ hSne hCne
  rw [vertexSet_mkEndsGraph, ← Set.compl_eq_univ_sdiff] at hCne
  obtain ⟨T, hTS, _, hTcard⟩ :=
    cycle_copies_cut_emb hn hcyc S 2 (two_le_ncard_cycleCut (by omega) hSne hCne)
  exact hTcard.trans' (by omega) |>.trans (ncard_le_ncard hTS (toFinite _))

private theorem chord_bounds {n j : ℕ} (hn : 3 ≤ n) (hj : j < (n + 1) / 2) :
    j < n ∧ j + n / 2 < n ∧ j ≠ j + n / 2 := by
  have : 2 * ((n + 1) / 2) ≤ n + 1 ∧ 2 * (n / 2) ≤ n := by omega
  omega

private theorem exists_fin_odd_cycles_chords {n m t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t)
    (hm : t * n + (n + 1) / 2 ≤ m) :
    ∃ G : Graph (Fin n) (Fin m),
      V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Loopless ∧ G.IsEdgeConnected (2 * t + 1) := by
  have hn0 : 0 < n := by omega
  let ends : Fin m → Fin n × Fin n := fun e ↦
    if _ : e.1 < t * n then let r : Fin n := ⟨e.1 % n, Nat.mod_lt _ hn0⟩; (r, finSucc r)
    else if _ : e.1 < t * n + (n + 1) / 2 then
      have hb := chord_bounds hn (by omega : e.1 - t * n < (n + 1) / 2)
      (⟨e.1 - t * n, hb.1⟩, ⟨e.1 - t * n + n / 2, hb.2.1⟩)
    else (⟨0, hn0⟩, ⟨1, by omega⟩)
  have hne : ∀ e, (ends e).1 ≠ (ends e).2 := fun e ↦ by
    dsimp only [ends]; split_ifs
    · exact (finSucc_ne_self (by omega) _).symm
    all_goals exact Fin.ne_of_val_ne (by dsimp only; omega)
  have hcyc : ∀ (q : Fin t) (i : Fin n),
      ∃ hlt : q.1 * n + i.1 < m, ends ⟨q.1 * n + i.1, hlt⟩ = (i, finSucc i) := fun q i ↦
    let ⟨hlt1, hlt, hmod⟩ := fin_cycle_block hn0 (by omega : t * n ≤ m) q i
    ⟨hlt, by dsimp only [ends]; split_ifs; simp only [hmod]⟩
  refine ⟨mkEndsGraph ends, rfl, rfl, mkEndsGraph_loopless ends hne, ?_⟩
  rw [(mkEndsGraph ends).isEdgeConnected_iff_forall_ncard_edgeCut]; intro S _ hSne hCne
  have hCne' : Sᶜ.Nonempty := by rwa [vertexSet_mkEndsGraph, ← Set.compl_eq_univ_sdiff] at hCne
  by_cases hch : ∃ j : Fin ((n + 1) / 2),
      ¬ ((⟨j.1, (chord_bounds hn j.2).1⟩ : Fin n) ∈ S ↔
          (⟨j.1 + n / 2, (chord_bounds hn j.2).2.1⟩ : Fin n) ∈ S)
  · obtain ⟨j, hj⟩ := hch
    obtain ⟨T, hTS, hTlt, hTcard⟩ :=
      cycle_copies_cut_emb hn hcyc S 2 (two_le_ncard_cycleCut (by omega) hSne hCne')
    let e₀ : Fin m := ⟨t * n + j.1, by omega⟩
    have he₀ : e₀ ∈ (mkEndsGraph ends).edgeCut S := by
      rw [mem_edgeCut_mkEndsGraph_iff]; dsimp only [ends]; split_ifs with h1 h2
      · exact absurd h1 (by dsimp only [e₀]; omega)
      · by_contra hnot; simp only [e₀, Nat.add_sub_cancel_left] at hnot; exact hj (by tauto)
      · exact absurd (by dsimp only [e₀]; omega) h2
    have hcard := ncard_le_ncard (insert_subset_iff.mpr ⟨he₀, hTS⟩) (toFinite _)
    rw [ncard_insert_of_notMem (fun h ↦ by have := hTlt e₀ h; simp [e₀] at this)
      (toFinite _)] at hcard; omega
  · push Not at hch
    have hstep_S : ∀ v : Fin n, ∃ s, n / 2 ≤ s ∧ s < n ∧ (finStep hn0 v s ∈ S ↔ v ∈ S) :=
        fun v ↦ by
      by_cases hv : v.1 < (n + 1) / 2
      · have hb := chord_bounds hn hv; refine ⟨n / 2, le_rfl, by omega, ?_⟩
        simpa [finStep, Nat.mod_eq_of_lt hb.2.1] using (hch ⟨v.1, hv⟩).symm
      · let j := v.1 - n / 2; have hj : j < (n + 1) / 2 := by have := v.isLt; omega
        have hb := chord_bounds hn hj; refine ⟨n - n / 2, by omega, by omega, ?_⟩
        rw [show finStep hn0 v (n - n / 2) = ⟨j, hb.1⟩ from Fin.ext (by
          simp only [finStep, j]; rw [show v.1 + (n - n / 2) = j + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]),
          show (⟨j, hb.1⟩ : Fin n) ∈ S ↔ _ from hch ⟨j, hj⟩,
          show (⟨j + n / 2, hb.2.1⟩ : Fin n) = v from Fin.ext (by simp [j]; omega)]
    have hsum : S.ncard + Sᶜ.ncard = n := by simpa [ncard_univ] using ncard_add_ncard_compl S
    have hcut_of {A : Set (Fin n)} (hAc : A.ncard ≤ n / 2) (hAne : A.Nonempty) (hAC : Aᶜ.Nonempty)
        (hs : ∀ v, ∃ s, n / 2 ≤ s ∧ s < n ∧ (finStep hn0 v s ∈ A ↔ v ∈ A)) :
        4 ≤ (cycleCut n A).ncard := by
      have hnot : ¬ ∃ (a : Fin n) (L : ℕ), L < n ∧ A = {finStep hn0 a d | d < L} := by
        rintro ⟨a, L, hLlt, hAEq⟩
        have hLpos : 0 < L :=
          Nat.pos_of_ne_zero fun h0 ↦ hAne.ne_empty (by subst h0; simpa using hAEq)
        obtain ⟨s, hs1, hs2, hsiff⟩ := hs a
        have hwA : finStep hn0 a s ∈ A := hsiff.mpr (hAEq ▸ ⟨0, hLpos, finStep_zero hn0 a⟩)
        rw [hAEq] at hwA; obtain ⟨d, hdL, hwd⟩ := hwA
        have hAL : A.ncard = L := hAEq ▸ (finStep_range_ncard hn0 a L).2 hLlt
        have := finStep_inj hn0 a hs2 (hdL.trans hLlt) hwd.symm; omega
      have hn4 : 4 ≤ n := by_contra fun hlt ↦
        let ⟨a, haEq⟩ := ncard_eq_one (s := A).mp
          (by have := (ncard_pos (toFinite A)).mpr hAne; omega)
        hnot ⟨a, 1, by omega, by rw [haEq]; ext x; simp [finStep_zero]⟩
      exact four_le_ncard_cycleCut_of_not_cyclicInterval hn4 hAne hAC hnot
    have hcutS : 4 ≤ (cycleCut n S).ncard := by
      by_cases hle : S.ncard ≤ n / 2
      · exact hcut_of hle hSne hCne' hstep_S
      · rw [← cycleCut_compl]; exact hcut_of (by omega) hCne' (by simpa) fun v ↦
          let ⟨s, hs1, hs2, hsiff⟩ := hstep_S v; ⟨s, hs1, hs2, not_congr hsiff⟩
    obtain ⟨T, hTS, _, hTcard⟩ := cycle_copies_cut_emb hn hcyc S 4 hcutS
    exact hTcard.trans' (by omega) |>.trans (ncard_le_ncard hTS (toFinite _))

/-- **Optimal `⌊2m / n⌋`-edge-connected multigraph construction.** For any `2 ≤ n` and
`n - 1 ≤ m`, there exists a loopless multigraph on `Fin n` with `Fin m` edges, full vertex and
edge sets, and edge connectivity `2 * m / n`. -/
theorem exists_isEdgeConnected_of_two_mul_div {n m : ℕ} (hn : 2 ≤ n) (hm : n - 1 ≤ m) :
    ∃ G : Graph (Fin n) (Fin m),
      V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Loopless ∧ G.IsEdgeConnected (2 * m / n) := by
  by_cases hn2 : n = 2
  · subst hn2; rw [show 2 * m / 2 = m by omega]
    refine ⟨Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin m)),
      by ext x; fin_cases x <;> simp, by simp,
      ⟨fun e x hx ↦ by simp only [banana_isLoopAt] at hx; exact absurd hx.2.2 (by decide)⟩,
      by rw [isEdgeConnected_banana_iff (by decide : (0 : Fin 2) ≠ 1)]; simp⟩
  · have hn3 : 3 ≤ n := by omega
    by_cases hm1 : m = n - 1
    · subst hm1; rw [show 2 * (n - 1) / n = 1 from Nat.le_antisymm
        (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
        ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))]; exact exists_fin_star hn3
    · have hk2 : 2 ≤ 2 * m / n := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      have hk_mul : (2 * m / n) * n ≤ 2 * m := Nat.div_mul_le_self (2 * m) n
      rcases Nat.even_or_odd (2 * m / n) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have htn : t * n ≤ m := by
          rw [ht, ← two_mul, mul_assoc] at hk_mul
          exact Nat.le_of_mul_le_mul_left hk_mul (by decide)
        rw [show 2 * m / n = 2 * t by omega]; exact exists_fin_even_cycles hn3 htn
      · have htn : t * n + (n + 1) / 2 ≤ m := by
          rw [ht, add_mul, one_mul, mul_assoc] at hk_mul; omega
        rw [ht]; exact exists_fin_odd_cycles_chords hn3 (by omega) htn

end OptimalEdgeConnected

/-! ### Prism Graphs and Cubic Super-3-Edge-Connected Constructions -/

section PrismAndCubic

private def prismEnds (r : ℕ) : Fin 3 × Fin r → (Bool × Fin r) × (Bool × Fin r)
  | (0, i) => ((false, i), (false, finSucc i))
  | (1, i) => ((true, i), (true, finSucc i))
  | (_, i) => ((false, i), (true, i))

/-- The `r`-prism graph on vertex set `Bool × Fin r` and edge set `Fin 3 × Fin r`, joining
`(false, i)` to `(false, i + 1)`, `(true, i)` to `(true, i + 1)`, and `(false, i)` to
`(true, i)` for each `i : Fin r`. -/
def prismGraph (r : ℕ) : Graph (Bool × Fin r) (Fin 3 × Fin r) := mkEndsGraph (prismEnds r)

/-- The vertex set of `prismGraph r` is `Set.univ`. -/
@[simp] theorem vertexSet_prismGraph (r : ℕ) : V(prismGraph r) = Set.univ := by ext; rfl

/-- The edge set of `prismGraph r` is `Set.univ`. -/
@[simp] theorem edgeSet_prismGraph (r : ℕ) : E(prismGraph r) = Set.univ := by ext; rfl

private theorem prismGraph_isLink_iff (r : ℕ) (e : Fin 3 × Fin r) (x y : Bool × Fin r) :
    (prismGraph r).IsLink e x y ↔ s(x, y) = s((prismEnds r e).1, (prismEnds r e).2) := Iff.rfl

/-- Characterization of `(0, i)` links in `prismGraph r`. -/
@[simp] theorem prismGraph_isLink_zero (r : ℕ) (i : Fin r) (x y : Bool × Fin r) :
    (prismGraph r).IsLink (0, i) x y ↔
      s(x, y) = s((false, i), (false, ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩)) := by
  simp [prismGraph_isLink_iff, prismEnds, finSucc]

/-- Characterization of `(1, i)` links in `prismGraph r`. -/
@[simp] theorem prismGraph_isLink_one (r : ℕ) (i : Fin r) (x y : Bool × Fin r) :
    (prismGraph r).IsLink (1, i) x y ↔
      s(x, y) = s((true, i), (true, ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩)) := by
  simp [prismGraph_isLink_iff, prismEnds, finSucc]

/-- Characterization of `(2, i)` links in `prismGraph r`. -/
@[simp] theorem prismGraph_isLink_two (r : ℕ) (i : Fin r) (x y : Bool × Fin r) :
    (prismGraph r).IsLink (2, i) x y ↔ s(x, y) = s((false, i), (true, i)) := by
  simp [prismGraph_isLink_iff, prismEnds]

private theorem exists_finSucc_eq {r : ℕ} (i : Fin r) : ∃ j : Fin r, finSucc j = i :=
  ⟨⟨(i.1 + r - 1) % r, Nat.mod_lt _ i.pos⟩, Fin.ext (by
    have := i.isLt; simp only [finSucc]; rw [Nat.mod_add_mod,
      show i.1 + r - 1 + 1 = i.1 + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this])⟩

private theorem finSucc_finSucc_ne {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    finSucc (finSucc i) ≠ i := fun h ↦ by
  have h2 : finStep i.pos i 2 = finStep i.pos i 0 := by
    rw [← finSucc_finStep, ← finSucc_finStep, finStep_zero]; exact h
  exact absurd (finStep_inj i.pos i (by omega) i.pos h2) (by decide)

/-- For `2 ≤ r`, `prismGraph r` is loopless. -/
theorem loopless_prismGraph {r : ℕ} (hr : 2 ≤ r) : (prismGraph r).Loopless :=
  mkEndsGraph_loopless (prismEnds r) fun ⟨c, i⟩ ↦ by
    fin_cases c <;> simp [prismEnds, (finSucc_ne_self hr i).symm]

/-- For `3 ≤ r`, `prismGraph r` is simple. -/
theorem simple_prismGraph {r : ℕ} (hr : 3 ≤ r) : (prismGraph r).Simple := by
  have : (prismGraph r).Loopless := loopless_prismGraph (by omega)
  refine ⟨fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ x y he hf ↦ ?_⟩
  rw [prismGraph_isLink_iff] at he hf; have h12 := he.symm.trans hf
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp only [prismEnds, Fin.reduceFinMk, Fin.isValue, Sym2.eq_iff, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_false, or_self,
      or_false, and_self] at h12
  all_goals first | exact Prod.ext rfl h12 |
    (rcases h12 with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> [exact Prod.ext rfl h1;
      exact absurd (by rw [h2, h1]) (finSucc_finSucc_ne hr i₁)])

/-- For `2 ≤ r`, `prismGraph r` is `3`-regular. -/
theorem isRegularOfDegree_prismGraph {r : ℕ} (hr : 2 ≤ r) :
    (prismGraph r).IsRegularOfDegree 3 := by
  rw [isRegularOfDegree_def]; rintro ⟨b, i⟩ _; obtain ⟨p, hp⟩ := exists_finSucc_eq i
  let c₀ : Fin 3 := if b then 1 else 0
  have hpi : i ≠ p := fun h ↦ finSucc_ne_self hr p (hp.trans h)
  have hc₀2 : c₀ ≠ 2 := by cases b <;> decide
  have hfin (j : Fin r) : i = finSucc j ↔ j = p :=
    ⟨fun h ↦ finSucc_inj j p (h.symm.trans hp.symm), fun h ↦ (h ▸ hp).symm⟩
  have hinc : (prismGraph r).incidenceSet (b, i) = {(c₀, i), (c₀, p), (2, i)} := by
    ext ⟨c, j⟩; simp only [mem_incidenceSet, prismGraph, mkEndsGraph_inc_iff,
      mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    cases b <;> fin_cases c <;> simp [c₀, prismEnds] <;> simp [hfin, @eq_comm _ i]
  have hcard : ({(c₀, i), (c₀, p), (2, i)} : Set (Fin 3 × Fin r)).ncard = 3 := by
    rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_singleton]
    · exact fun h ↦ hc₀2 (congrArg Prod.fst (mem_singleton_iff.mp h))
    · simp [hpi, hc₀2]
  rw [hinc, ← (toFinite ({(c₀, i), (c₀, p), (2, i)} : Set (Fin 3 × Fin r))).cast_ncard_eq, hcard]

/-- For `1 ≤ r`, `prismGraph r` is connected. -/
theorem connected_prismGraph {r : ℕ} (hr : 1 ≤ r) : (prismGraph r).Connected := by
  rw [connected_iff_forall_reachable]; let z0 : Fin r := ⟨0, hr⟩
  have hreach0 : ∀ i : Fin r, (prismGraph r).Reachable (false, z0) (false, i) := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact Reachable.refl (mem_univ _)
    | succ k ih => exact (ih (by omega)).trans ((prismGraph_isLink_zero r ⟨k, by omega⟩ _ _).mpr
      (by simp [Nat.mod_eq_of_lt hk])).reachable
  have hall : ∀ x : Bool × Fin r, (prismGraph r).Reachable (false, z0) x := by
    rintro ⟨_ | _, i⟩
    · exact hreach0 i
    · exact (hreach0 i).trans ((prismGraph_isLink_two r i _ _).mpr rfl).reachable
  exact ⟨⟨(false, z0), mem_univ _⟩, fun x y _ _ ↦ (hall x).symm.trans (hall y)⟩

private def prismDiff (r : ℕ) (S : Set (Bool × Fin r)) : Set (Fin r) :=
  {i | ((false, i) ∈ S ∧ (true, i) ∉ S) ∨ ((true, i) ∈ S ∧ (false, i) ∉ S)}

private theorem prismDiff_compl (r : ℕ) (S : Set (Bool × Fin r)) :
    prismDiff r Sᶜ = prismDiff r S :=
  Set.ext fun _ ↦ by simp only [prismDiff, mem_ofPred_eq, mem_compl_iff]; tauto

private theorem prismGraph_side_branch {r : ℕ} (b₀ : Bool) {S : Set (Bool × Fin r)}
    (h0c : 2 ≤ (cycleCut r {i : Fin r | (b₀, i) ∈ S}).ncard)
    (hne : {i : Fin r | (b₀, i) ∈ S}.Nonempty ∧ {i : Fin r | (b₀, i) ∈ S}ᶜ.Nonempty)
    (hother : {i : Fin r | (!b₀, i) ∈ S} = ∅ ∨ {i : Fin r | (!b₀, i) ∈ S} = Set.univ)
    (hcut : (cycleCut r {i : Fin r | (b₀, i) ∈ S}).ncard + (prismDiff r S).ncard ≤
      ((prismGraph r).edgeCut S).ncard) :
    3 ≤ ((prismGraph r).edgeCut S).ncard ∧
      (((prismGraph r).edgeCut S).ncard = 3 → S.ncard = 1 ∨ Sᶜ.ncard = 1) := by
  wlog he : {i : Fin r | (!b₀, i) ∈ S} = ∅ generalizing S with hrec
  · have hu := hother.resolve_left he
    have hcompl : (prismGraph r).edgeCut Sᶜ = (prismGraph r).edgeCut S := by
      rw [Set.compl_eq_univ_sdiff, ← vertexSet_prismGraph r, edgeCut_vertexSet_diff]
    have hS0 : {i : Fin r | (b₀, i) ∈ Sᶜ} = {i : Fin r | (b₀, i) ∈ S}ᶜ := rfl
    have he' : {i : Fin r | (!b₀, i) ∈ Sᶜ} = ∅ := Set.ext fun i ↦
      ⟨fun h ↦ h (show i ∈ {j | (!b₀, j) ∈ S} from hu.symm ▸ mem_univ i), False.elim⟩
    obtain ⟨h3, h1⟩ := hrec (S := Sᶜ) (by rw [hS0, cycleCut_compl]; exact h0c)
      ⟨hne.2, let ⟨x, hx⟩ := hne.1; ⟨x, fun h ↦ h hx⟩⟩ (Or.inl he')
      (by rw [hS0, cycleCut_compl, prismDiff_compl, hcompl]; exact hcut) he'
    exact ⟨hcompl ▸ h3, fun heq ↦ by
      simpa only [compl_compl] using (h1 (hcompl.symm ▸ heq)).symm⟩
  let T : Set (Fin r) := {i | (b₀, i) ∈ S}
  have hno (i : Fin r) : (!b₀, i) ∉ S := Set.eq_empty_iff_forall_notMem.mp he i
  have hT_le : T.ncard ≤ (prismDiff r S).ncard := ncard_le_ncard (fun i hi ↦ by
    cases b₀ <;> [exact Or.inl ⟨hi, hno i⟩; exact Or.inr ⟨hi, hno i⟩]) (toFinite _)
  have hS_eq : S.ncard = T.ncard := by
    rw [show S = Prod.mk b₀ '' T from Set.ext fun ⟨b, i⟩ ↦
      ⟨fun h ↦ by cases b₀ <;> cases b <;> first | exact ⟨i, h, rfl⟩ | exact absurd h (hno i),
       fun ⟨_, hj, hje⟩ ↦ hje ▸ hj⟩]
    exact ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have hT_pos : 1 ≤ T.ncard := Nat.succ_le_of_lt ((ncard_pos (toFinite T)).mpr hne.1)
  exact ⟨by omega, fun _ ↦ Or.inl (by omega)⟩

private theorem prismGraph_edgeCut_lower_bound {r : ℕ} (hr : 3 ≤ r) {S : Set (Bool × Fin r)}
    (hSne : S.Nonempty) (hCne : Sᶜ.Nonempty) :
    3 ≤ ((prismGraph r).edgeCut S).ncard ∧
      (4 ≤ r → ((prismGraph r).edgeCut S).ncard = 3 → S.ncard = 1 ∨ Sᶜ.ncard = 1) := by
  classical
  let S0 : Set (Fin r) := {i | (false, i) ∈ S}; let S1 : Set (Fin r) := {i | (true, i) ∈ S}
  have hsub {c : Fin 3} {T : Set (Fin r)} (h : ∀ i ∈ T, (c, i) ∈ (prismGraph r).edgeCut S) :
      Prod.mk c '' T ⊆ (prismGraph r).edgeCut S := by rintro _ ⟨i, hi, rfl⟩; exact h i hi
  have hdisj {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) {T₁ T₂ : Set (Fin r)} :
      Disjoint (Prod.mk c₁ '' T₁) (Prod.mk c₂ '' T₂) :=
    disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ hc (congrArg Prod.fst (h1.trans h2.symm))
  have him_eq (c : Fin 3) (T : Set (Fin r)) : (Prod.mk c '' T).ncard = T.ncard :=
    ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have hU_card : (cycleCut r S0).ncard + (cycleCut r S1).ncard + (prismDiff r S).ncard ≤
      ((prismGraph r).edgeCut S).ncard := by
    rw [← him_eq 0, ← him_eq 1, ← him_eq 2,
      ← ncard_union_eq (hdisj (by decide)) (toFinite _) (toFinite _),
      ← ncard_union_eq (Disjoint.union_left (hdisj (by decide)) (hdisj (by decide)))
        (toFinite _) (toFinite _)]
    exact ncard_le_ncard (union_subset (union_subset
      (hsub fun i hi ↦ ((prismGraph_isLink_zero r i _ _).mpr rfl).mem_edgeCut_iff.mpr hi)
      (hsub fun i hi ↦ ((prismGraph_isLink_one r i _ _).mpr rfl).mem_edgeCut_iff.mpr hi))
      (hsub fun i hi ↦ ((prismGraph_isLink_two r i _ _).mpr rfl).mem_edgeCut_iff.mpr hi))
      (toFinite _)
  have side {T : Set (Fin r)} (h : ¬ (T.Nonempty ∧ Tᶜ.Nonempty)) : T = ∅ ∨ T = Set.univ := by
    rwa [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty, compl_empty_iff] at h
  dsimp only [S0, S1] at hU_card
  by_cases h0ne : S0.Nonempty ∧ S0ᶜ.Nonempty
  · have h0c := two_le_ncard_cycleCut (by omega) h0ne.1 h0ne.2
    by_cases h1ne : S1.Nonempty ∧ S1ᶜ.Nonempty
    · have h1c := two_le_ncard_cycleCut (by omega) h1ne.1 h1ne.2
      dsimp only [S0, S1] at h0c h1c; exact ⟨by omega, fun _ _ ↦ by omega⟩
    · exact (prismGraph_side_branch false h0c h0ne (side h1ne) (by omega)).imp id fun h _ ↦ h
  · by_cases h1ne : S1.Nonempty ∧ S1ᶜ.Nonempty
    · have h1c := two_le_ncard_cycleCut (by omega) h1ne.1 h1ne.2
      exact (prismGraph_side_branch true h1c h1ne (side h0ne) (by omega)).imp id fun h _ ↦ h
    · have hD : (prismDiff r S).ncard = r := by
        rw [show prismDiff r S = Set.univ from Set.eq_univ_of_forall fun i ↦ ?_,
          ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rcases side h0ne with h0 | h0 <;> rcases side h1ne with h1 | h1
        · obtain ⟨⟨_ | _, i₀⟩, hx⟩ := hSne
          · exact False.elim (by have : i₀ ∈ S0 := hx; rw [h0] at this; exact this)
          · exact False.elim (by have : i₀ ∈ S1 := hx; rw [h1] at this; exact this)
        · exact Or.inr ⟨show i ∈ S1 from h1.symm ▸ mem_univ i,
            fun h ↦ by have : i ∈ S0 := h; rw [h0] at this; exact this⟩
        · exact Or.inl ⟨show i ∈ S0 from h0.symm ▸ mem_univ i,
            fun h ↦ by have : i ∈ S1 := h; rw [h1] at this; exact this⟩
        · obtain ⟨⟨_ | _, i₀⟩, hx⟩ := hCne
          · exact absurd (show i₀ ∈ S0 from h0.symm ▸ mem_univ i₀) hx
          · exact absurd (show i₀ ∈ S1 from h1.symm ▸ mem_univ i₀) hx
      exact ⟨by omega, fun _ _ ↦ by omega⟩

/-- For `3 ≤ r`, `prismGraph r` is `3`-edge-connected. -/
theorem isEdgeConnected_prismGraph {r : ℕ} (hr : 3 ≤ r) : (prismGraph r).IsEdgeConnected 3 := by
  rw [isEdgeConnected_iff_forall_ncard_edgeCut]; intro S _ hSne hCne
  rw [vertexSet_prismGraph, ← Set.compl_eq_univ_sdiff] at hCne
  exact (prismGraph_edgeCut_lower_bound hr hSne hCne).1

/-- For `4 ≤ r`, `prismGraph r` is super `3`-edge-connected. -/
theorem isSuperEdgeConnected_prismGraph {r : ℕ} (hr : 4 ≤ r) :
    (prismGraph r).IsSuperEdgeConnected 3 := by
  rw [(connected_prismGraph (by omega : 1 ≤ r)).isSuperEdgeConnected_iff_forall_ncard_edgeCut 3]
  intro S _ hSne hCne; rw [vertexSet_prismGraph, ← Set.compl_eq_univ_sdiff] at hCne ⊢
  obtain ⟨hge, huniq⟩ := prismGraph_edgeCut_lower_bound (by omega) hSne hCne
  exact ⟨hge, fun heq ↦ huniq hr heq⟩

private def relabelGraph {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    (G : Graph α β) (eV : α ≃ α') (eE : β ≃ β') : Graph α' β' where
  vertexSet := eV '' V(G); edgeSet := eE '' E(G)
  IsLink e' x' y' := G.IsLink (eE.symm e') (eV.symm x') (eV.symm y')
  isLink_symm _ _ := { symm _ _ h := h.symm }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.left_eq_or_eq h2 with h | h <;> [left; right] <;> exact eV.symm.injective h
  edge_mem_iff_exists_isLink e' :=
    ⟨fun ⟨_, he, hef⟩ ↦ let ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
      ⟨eV x, eV y, by simpa [← hef] using hxy⟩,
     fun ⟨_, _, h⟩ ↦ ⟨eE.symm e', h.edge_mem, eE.apply_symm_apply e'⟩⟩
  left_mem_of_isLink _ x' _ h := ⟨eV.symm x', h.left_mem, eV.apply_symm_apply x'⟩

private def imageEquiv {α : Type u} {α' : Type u'} (f : α ≃ α') (s : Set α) : s ≃ (f '' s) where
  toFun x := ⟨f x.1, x.1, x.2, rfl⟩
  invFun y := ⟨f.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; rw [← hxy]; simpa using hx⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)

private def relabelGraphIso {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    (G : Graph α β) (eV : α ≃ α') (eE : β ≃ β') : G.Iso (relabelGraph G eV eE) where
  vertexEquiv := imageEquiv eV V(G); edgeEquiv := imageEquiv eE E(G)
  map_isLink_iff e x y := by
    change G.IsLink (eE.symm (eE e.1)) (eV.symm (eV x.1)) (eV.symm (eV y.1)) ↔ _; simp

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun := fun b ↦ if b then 1 else 0; invFun := fun i ↦ decide (i = 1)
  left_inv := (by rintro (_ | _) <;> decide); right_inv := (by intro i; fin_cases i <;> decide)

private theorem mkEndsGraph_fin_super {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (hsimp : ∀ e f : Fin m, s((ends e).1, (ends e).2) = s((ends f).1, (ends f).2) → e = f)
    (hreg : ∀ x : Fin n,
      (Finset.univ.filter fun e : Fin m ↦ x = (ends e).1 ∨ x = (ends e).2).card = 3)
    (hconn : (mkEndsGraph ends).Connected)
    (hcut : ∀ v : Fin n → Bool,
      let k := (Finset.univ.filter fun i : Fin n ↦ v i = true).card
      let c := (Finset.univ.filter fun e : Fin m ↦ v (ends e).1 ≠ v (ends e).2).card
      0 < k → k < n → 3 ≤ c ∧ (c = 3 → k = 1 ∨ n - k = 1)) :
    ∃ G : Graph (Fin n) (Fin m), V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Simple ∧
      G.IsRegularOfDegree 3 ∧ G.IsSuperEdgeConnected 3 := by
  classical
  let G := mkEndsGraph ends; have : G.Loopless := mkEndsGraph_loopless ends hne
  refine ⟨G, rfl, rfl, ⟨fun e f x y he hf ↦ by
    rw [mkEndsGraph_isLink_iff] at he hf; exact hsimp e f (he.symm.trans hf)⟩, ?_, ?_⟩
  · rw [isRegularOfDegree_def]; intro x _; have hfin : (G.incidenceSet x).Finite := toFinite _
    have hfilt : hfin.toFinset =
        Finset.univ.filter (fun e : Fin m ↦ x = (ends e).1 ∨ x = (ends e).2) := by
      ext e; simp [mem_incidenceSet, G, mkEndsGraph_inc_iff]
    rw [← hfin.cast_ncard_eq, ncard_eq_toFinset_card _ hfin, hfilt, hreg x]
  · rw [hconn.isSuperEdgeConnected_iff_forall_ncard_edgeCut 3]; intro S _ hSne hCne
    rw [vertexSet_mkEndsGraph, ← Set.compl_eq_univ_sdiff] at hCne ⊢
    let v : Fin n → Bool := fun i ↦ decide (i ∈ S)
    have hk_eq : S.ncard = (Finset.univ.filter fun i : Fin n ↦ v i = true).card := by
      rw [ncard_eq_toFinset_card _ (toFinite _)]; congr 1; ext i; simp [v]
    have hC_eq : Sᶜ.ncard = n - S.ncard := by
      have := ncard_add_ncard_compl S
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this; omega
    have hcut_eq : (G.edgeCut S).ncard =
        (Finset.univ.filter fun e : Fin m ↦ v (ends e).1 ≠ v (ends e).2).card := by
      rw [ncard_eq_toFinset_card _ (toFinite _)]; congr 1; ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        G, mem_edgeCut_mkEndsGraph_iff, v, ne_eq, decide_eq_decide]; tauto
    rw [hcut_eq, hC_eq, hk_eq]
    exact hcut v (hk_eq ▸ (ncard_pos (toFinite S)).mpr hSne)
      (hk_eq ▸ by have := (ncard_pos (toFinite Sᶜ)).mpr hCne; omega)

private theorem exists_k4_super :
    ∃ G : Graph (Fin 4) (Fin 6), V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Simple ∧
      G.IsRegularOfDegree 3 ∧ G.IsSuperEdgeConnected 3 := by
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  refine mkEndsGraph_fin_super ends (by decide) (by decide) (by decide) ?_ ?_
  · rw [connected_iff_forall_reachable]; refine ⟨⟨0, mem_univ _⟩, fun x y _ _ ↦ ?_⟩
    have lk (e : Fin 6) := ((mkEndsGraph_isLink_iff ends e _ _).mpr rfl).reachable
    have h0 : ∀ z : Fin 4, (mkEndsGraph ends).Reachable 0 z := fun z ↦ by
      fin_cases z <;> [exact Reachable.refl (mem_univ _); exact lk 0; exact lk 1; exact lk 2]
    exact (h0 x).symm.trans (h0 y)
  · intro v; rw [show v = ![v 0, v 1, v 2, v 3] from by ext i; fin_cases i <;> rfl]
    exact (by decide : ∀ b0 b1 b2 b3 : Bool,
      let v := ![b0, b1, b2, b3]
      let k := (Finset.univ.filter fun i : Fin 4 ↦ v i = true).card
      let c := (Finset.univ.filter fun e : Fin 6 ↦ v (ends e).1 ≠ v (ends e).2).card
      0 < k → k < 4 → 3 ≤ c ∧ (c = 3 → k = 1 ∨ 4 - k = 1)) (v 0) (v 1) (v 2) (v 3)

private theorem exists_k33_super :
    ∃ G : Graph (Fin 6) (Fin 9), V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Simple ∧
      G.IsRegularOfDegree 3 ∧ G.IsSuperEdgeConnected 3 := by
  let ends : Fin 9 → Fin 6 × Fin 6 :=
    ![(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
  refine mkEndsGraph_fin_super ends (by decide) (by decide) (by decide) ?_ ?_
  · rw [connected_iff_forall_reachable]; refine ⟨⟨0, mem_univ _⟩, fun x y _ _ ↦ ?_⟩
    have lk (e : Fin 9) := ((mkEndsGraph_isLink_iff ends e _ _).mpr rfl).reachable
    have h0 : ∀ z : Fin 6, (mkEndsGraph ends).Reachable 0 z := fun z ↦ by
      fin_cases z <;> [exact Reachable.refl (mem_univ _); exact (lk 0).trans (lk 3).symm;
        exact (lk 0).trans (lk 6).symm; exact lk 0; exact lk 1; exact lk 2]
    exact (h0 x).symm.trans (h0 y)
  · intro v; rw [show v = ![v 0, v 1, v 2, v 3, v 4, v 5] from by ext i; fin_cases i <;> rfl]
    exact (by decide : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let v := ![b0, b1, b2, b3, b4, b5]
      let k := (Finset.univ.filter fun i : Fin 6 ↦ v i = true).card
      let c := (Finset.univ.filter fun e : Fin 9 ↦ v (ends e).1 ≠ v (ends e).2).card
      0 < k → k < 6 → 3 ≤ c ∧ (c = 3 → k = 1 ∨ 6 - k = 1)) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

/-- For every `r ≥ 2`, there exists a simple `3`-regular super-`3`-edge-connected graph on
`Fin (2 * r)` vertices and `Fin (3 * r)` edges with full vertex and edge sets. -/
theorem exists_simple_cubic_isSuperEdgeConnected {r : ℕ} (hr : 2 ≤ r) :
    ∃ G : Graph (Fin (2 * r)) (Fin (3 * r)), V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Simple ∧
      G.IsRegularOfDegree 3 ∧ G.IsSuperEdgeConnected 3 := by
  by_cases hr2 : r = 2
  · subst hr2; exact exists_k4_super
  · by_cases hr3 : r = 3
    · subst hr3; exact exists_k33_super
    · let eV : Bool × Fin r ≃ Fin (2 * r) :=
        (boolEquivFin2.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv
      let Φ := relabelGraphIso (prismGraph r) eV finProdFinEquiv
      refine ⟨relabelGraph (prismGraph r) eV finProdFinEquiv,
        by change eV '' V(prismGraph r) = Set.univ; simp [eV.range_eq_univ],
        by change finProdFinEquiv '' E(prismGraph r) = Set.univ
           rw [edgeSet_prismGraph, Set.image_univ, Equiv.range_eq_univ],
        Φ.simple_iff.mp (simple_prismGraph (by omega)),
        (Φ.isRegularOfDegree_iff 3).mpr (isRegularOfDegree_prismGraph (by omega)),
        (Φ.isSuperEdgeConnected_iff 3).mp (isSuperEdgeConnected_prismGraph (by omega))⟩

/-- For every `r ≥ 1`, there exists a loopless `3`-regular super-`3`-edge-connected multigraph
on `Fin (2 * r)` vertices and `Fin (3 * r)` edges with full vertex and edge sets. -/
theorem exists_cubic_isSuperEdgeConnected {r : ℕ} (hr : 1 ≤ r) :
    ∃ G : Graph (Fin (2 * r)) (Fin (3 * r)), V(G) = Set.univ ∧ E(G) = Set.univ ∧ G.Loopless ∧
      G.IsRegularOfDegree 3 ∧ G.IsSuperEdgeConnected 3 := by
  by_cases hr1 : r = 1
  · subst hr1; let G : Graph (Fin 2) (Fin 3) := Graph.banana (0 : Fin 2) 1 Set.univ
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine ⟨G, by ext x; fin_cases x <;> simp [G], by simp [G],
      ⟨fun e x hx ↦ by simp only [G, banana_isLoopAt] at hx; exact absurd hx.2.2 h01⟩, ?_, ?_⟩
    · rw [isRegularOfDegree_def]; intro x _
      fin_cases x <;> simp [G, incidenceSet_banana_left, incidenceSet_banana_right]
    · refine ⟨(isEdgeConnected_banana_iff h01).mpr (by simp), fun B _ hBcard ↦ ?_⟩
      have hBeq : B = Set.univ :=
        Set.eq_of_subset_of_ncard_le (subset_univ B) (by simp [hBcard]) (toFinite _)
      exact ⟨0, by simp [G], by rw [hBeq, edgeCut_banana_singleton h01 Set.univ]⟩
  · obtain ⟨G, hV, hE, hS, hreg, hsup⟩ :=
      exists_simple_cubic_isSuperEdgeConnected (r := r) (by omega)
    exact ⟨G, hV, hE, hS.toLoopless, hreg, hsup⟩

/-- **Sharpness witness (`r = 3`):** `prismGraph 3` is simple, `3`-regular, and
`3`-edge-connected, yet not super `3`-edge-connected because `{(false, 0), (false, 1),
(false, 2)}` has edge cut of size `3` and cardinality `3`. -/
theorem prismGraph_three_witness :
    (prismGraph 3).Simple ∧ (prismGraph 3).IsRegularOfDegree 3 ∧
      (prismGraph 3).IsEdgeConnected 3 ∧ ¬ (prismGraph 3).IsSuperEdgeConnected 3 := by
  refine ⟨simple_prismGraph (by decide), isRegularOfDegree_prismGraph (by decide),
    isEdgeConnected_prismGraph (by decide), fun hsup ↦ ?_⟩
  rw [(connected_prismGraph (by decide)).isSuperEdgeConnected_iff_forall_ncard_edgeCut 3] at hsup
  let S : Set (Bool × Fin 3) := Prod.fst ⁻¹' {false}
  have hcut : (prismGraph 3).edgeCut S = Set.range (Prod.mk (2 : Fin 3)) := by
    ext ⟨c, i⟩; fin_cases c
    · simp [((prismGraph_isLink_zero 3 i _ _).mpr rfl).mem_edgeCut_iff, S]
    · simp [((prismGraph_isLink_one 3 i _ _).mpr rfl).mem_edgeCut_iff, S]
    · simp [((prismGraph_isLink_two 3 i _ _).mpr rfl).mem_edgeCut_iff, S, eq_comm]
  have hcard {α : Type} (c : α) : (Set.range (Prod.mk c : Fin 3 → α × Fin 3)).ncard = 3 := by
    rw [ncard_range_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hS_card : S.ncard = 3 := (show S =
    Set.range (Prod.mk false) from Set.ext fun ⟨b, _⟩ ↦ by cases b <;> simp [S]) ▸ hcard false
  have hC_card : (V(prismGraph 3) \ S).ncard = 3 := (show V(prismGraph 3) \ S =
    Set.range (Prod.mk true) from Set.ext fun ⟨b, _⟩ ↦ by cases b <;> simp [S]) ▸ hcard true
  rcases (hsup (subset_univ S) ⟨(false, 0), rfl⟩ ⟨(true, 0), mem_univ _, by simp [S]⟩).2
    (hcut ▸ hcard (2 : Fin 3)) with h1 | h1 <;> omega

/-- **Sharpness witness (`r = 4`, the `3`-cube `Q₃`):** `prismGraph 4` is simple, `3`-regular,
and super `3`-edge-connected. -/
theorem prismGraph_four_witness :
    (prismGraph 4).Simple ∧ (prismGraph 4).IsRegularOfDegree 3 ∧
      (prismGraph 4).IsSuperEdgeConnected 3 :=
  ⟨simple_prismGraph (by decide), isRegularOfDegree_prismGraph (by decide),
    isSuperEdgeConnected_prismGraph (by decide)⟩

end PrismAndCubic

end Graph
