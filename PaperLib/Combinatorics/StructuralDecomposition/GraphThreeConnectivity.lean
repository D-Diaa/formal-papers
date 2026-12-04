/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.StructuralDecomposition.ContractibleEdge
public import PaperLib.Combinatorics.StructuralDecomposition.WhitneyUniqueness
public import PaperLib.Combinatorics.StructuralDecomposition.WheelMatroid
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Detachable Pairs, Canonical 3-Connected Graphs, and Graph Operations

This module develops foundational constructions and structural API for `3`-vertex-connected
multigraphs:

1. **Detachable edge pairs and `3`-connected simple graph characterization**: defines
   `Graph.isDetachablePair` and `Graph.hasDetachablePair`, proves symmetry and isomorphism
   invariance, characterizes `Graph.IsThreeConnSimple` on finite-vertex graphs as
   `G.Simple ∧ G.IsVertexConnected 3`, and proves vertex-finiteness of edge-finite simple
   `3`-vertex-connected graphs.
2. **Canonical `3`-connected graphs**: defines the concrete wheel graph `Graph.wheelGraph n hn`
   on `Option (Fin n)` with `2 * n` edges and the complete bipartite multigraph
   `Graph.completeBipartite A B` on `A ⊕ B`, establishing simplicity, isomorphism with
   `Graph.ofSimpleGraph (completeBipartiteGraph A B)`, and `3`-vertex-connectivity.
3. **Edge subdivision, edge addition, and apex vertex addition**: defines
   `Graph.subdivideEdgePath`, `Graph.addEdge`, and `Graph.addApexVertex` with vertex-set,
   edge-set, link, and simplicity API.
4. **Compiled witnesses**: proves that `K_4 = Graph.wheelGraph 3 le_rfl` is simple,
   `3`-vertex-connected, and admits no detachable pair, and that `K_{3,5}` is simple and
   `3`-vertex-connected.
-/

@[expose] public section

open Set Function
open scoped Graph

namespace Graph

/-! ### 1. Detachable Pairs and 3-Connected Simple Graph API -/

section DetachablePairs

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- Two edges `e` and `f` of `G` form a *detachable pair* if `e, f ∈ E(G)`, `e ≠ f`, and either
deleting `{e, f}` or contracting `{e, f}` produces a simple `3`-vertex-connected graph. -/
def isDetachablePair (G : Graph α β) (e f : β) : Prop :=
  e ∈ E(G) ∧ f ∈ E(G) ∧ e ≠ f ∧
    (((G.deleteEdges {e, f}).Simple ∧ (G.deleteEdges {e, f}).IsVertexConnected 3) ∨
      ((G.contractEdges {e, f}).Simple ∧ (G.contractEdges {e, f}).IsVertexConnected 3))

/-- Unfolding characterization of `Graph.isDetachablePair`. -/
theorem isDetachablePair_def (G : Graph α β) (e f : β) :
    G.isDetachablePair e f ↔
      e ∈ E(G) ∧ f ∈ E(G) ∧ e ≠ f ∧
        (((G.deleteEdges {e, f}).Simple ∧ (G.deleteEdges {e, f}).IsVertexConnected 3) ∨
          ((G.contractEdges {e, f}).Simple ∧ (G.contractEdges {e, f}).IsVertexConnected 3)) :=
  Iff.rfl

/-- Simp characterization of `Graph.isDetachablePair`. -/
@[simp]
theorem isDetachablePair_iff {e f : β} :
    G.isDetachablePair e f ↔
      e ∈ E(G) ∧ f ∈ E(G) ∧ e ≠ f ∧
        (((G.deleteEdges {e, f}).Simple ∧ (G.deleteEdges {e, f}).IsVertexConnected 3) ∨
          ((G.contractEdges {e, f}).Simple ∧ (G.contractEdges {e, f}).IsVertexConnected 3)) :=
  Iff.rfl

/-- Being a detachable pair is symmetric in the two edges. -/
theorem isDetachablePair_comm {e f : β} : G.isDetachablePair e f ↔ G.isDetachablePair f e := by
  rw [isDetachablePair_iff, isDetachablePair_iff, Set.pair_comm e f]
  tauto

/-- A multigraph `G` has a detachable pair if there exist two edges forming a detachable pair. -/
def hasDetachablePair (G : Graph α β) : Prop :=
  ∃ e f, G.isDetachablePair e f

/-- Unfolding characterization of `Graph.hasDetachablePair`. -/
theorem hasDetachablePair_def (G : Graph α β) :
    G.hasDetachablePair ↔ ∃ e f, G.isDetachablePair e f := Iff.rfl

/-- Simp characterization of `Graph.hasDetachablePair`. -/
@[simp]
theorem hasDetachablePair_iff : G.hasDetachablePair ↔ ∃ e f, G.isDetachablePair e f := Iff.rfl

private theorem Iso.simple_of_iso {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (ψ : G₁.Iso G₂) (hS : G₂.Simple) : G₁.Simple where
  toLoopless := ⟨fun _ _ hex ↦ hS.not_isLoopAt _ _ (ψ.map_isLink hex)⟩
  eq_of_isLink _ _ _ _ he hf :=
    congrArg Subtype.val (ψ.edgeEquiv.injective
      (Subtype.ext (hS.eq_of_isLink (ψ.map_isLink he) (ψ.map_isLink hf))))

/-- Simplicity is invariant under multigraph isomorphism. -/
private theorem Iso.simple_iff (φ : G.Iso H) : G.Simple ↔ H.Simple :=
  ⟨Iso.simple_of_iso φ.symm, Iso.simple_of_iso φ⟩

/-- A multigraph isomorphism induces an isomorphism after deleting an edge set and its image. -/
def Iso.deleteEdges (φ : G.Iso H) (F : Set β) :
    (G.deleteEdges F).Iso (H.deleteEdges (φ.mapEdgeSet F)) where
  vertexEquiv := φ.vertexEquiv
  edgeEquiv :=
    { toFun := fun e ↦
        let eG : E(G) := ⟨e.1, ((edgeSet_deleteEdges G F).subset e.2).1⟩
        ⟨(φ.edgeEquiv eG : β'),
          (edgeSet_deleteEdges H (φ.mapEdgeSet F)).symm.subset
            ⟨(φ.edgeEquiv eG).2, fun hF ↦ by
              have hmem := (φ.mem_mapEdgeSet_iff F (φ.edgeEquiv eG)).mp hF
              rw [Equiv.symm_apply_apply] at hmem
              exact ((edgeSet_deleteEdges G F).subset e.2).2 hmem⟩⟩
      invFun := fun e ↦
        let eH : E(H) := ⟨e.1, ((edgeSet_deleteEdges H (φ.mapEdgeSet F)).subset e.2).1⟩
        ⟨(φ.edgeEquiv.symm eH : β),
          (edgeSet_deleteEdges G F).symm.subset
            ⟨(φ.edgeEquiv.symm eH).2, fun hF ↦
              ((edgeSet_deleteEdges H (φ.mapEdgeSet F)).subset e.2).2
                ((φ.mem_mapEdgeSet_iff F eH).mpr hF)⟩⟩
      left_inv := fun e ↦ Subtype.ext (by
        dsimp only
        have hsub : (⟨(φ.edgeEquiv ⟨e.1, ((edgeSet_deleteEdges G F).subset e.2).1⟩ : β'),
            (φ.edgeEquiv ⟨e.1, ((edgeSet_deleteEdges G F).subset e.2).1⟩).2⟩ : E(H)) =
            φ.edgeEquiv ⟨e.1, ((edgeSet_deleteEdges G F).subset e.2).1⟩ := Subtype.eta _ _
        rw [hsub, Equiv.symm_apply_apply])
      right_inv := fun e ↦ Subtype.ext (by
        dsimp only
        have hsub : (⟨(φ.edgeEquiv.symm ⟨e.1,
              ((edgeSet_deleteEdges H (φ.mapEdgeSet F)).subset e.2).1⟩ : β),
            (φ.edgeEquiv.symm ⟨e.1,
              ((edgeSet_deleteEdges H (φ.mapEdgeSet F)).subset e.2).1⟩).2⟩ : E(G)) =
            φ.edgeEquiv.symm ⟨e.1,
              ((edgeSet_deleteEdges H (φ.mapEdgeSet F)).subset e.2).1⟩ := Subtype.eta _ _
        rw [hsub, Equiv.apply_symm_apply]) }
  map_isLink_iff e x y := by
    have he := (edgeSet_deleteEdges G F).subset e.2
    rw [deleteEdges_isLink, deleteEdges_isLink]
    dsimp only
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨(φ.map_isLink_iff ⟨e.1, he.1⟩ x y).mp h1, he.2⟩,
      fun ⟨h1, _⟩ ↦ ⟨(φ.map_isLink_iff ⟨e.1, he.1⟩ x y).mpr h1, fun hF ↦ by
        have hmem := (φ.mem_mapEdgeSet_iff F (φ.edgeEquiv ⟨e.1, he.1⟩)).mp hF
        rw [Equiv.symm_apply_apply] at hmem
        exact he.2 hmem⟩⟩

/-- The vertex equivalence of `φ.deleteEdges F` is `φ.vertexEquiv`. -/
@[simp]
theorem Iso.deleteEdges_vertexEquiv (φ : G.Iso H) (F : Set β) :
    (φ.deleteEdges F).vertexEquiv = φ.vertexEquiv := rfl

/-- The edge equivalence of `φ.deleteEdges F` acts via `φ.edgeEquiv`. -/
@[simp]
theorem Iso.deleteEdges_edgeEquiv_apply (φ : G.Iso H) (F : Set β) (e : E(G.deleteEdges F)) :
    ((φ.deleteEdges F).edgeEquiv e : β') =
      φ.edgeEquiv ⟨e.1, ((edgeSet_deleteEdges G F).subset e.2).1⟩ := rfl

private lemma Iso.contractProj_map_walk {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (ψ : G₁.Iso G₂) (C₁ : Set β₁)
    {u v : α₁} (p : (G₁.restrict C₁).Walk u v) :
    ∀ hu : u ∈ V(G₁), ∀ hv : v ∈ V(G₁),
      (G₂.restrict (ψ.mapEdgeSet C₁)).Reachable
        (ψ.vertexEquiv ⟨u, hu⟩).1 (ψ.vertexEquiv ⟨v, hv⟩).1 := by
  induction p with
  | nil => intro hu _; exact Reachable.refl (ψ.vertexEquiv ⟨_, hu⟩).2
  | @cons u w v e he _ ih =>
    intro _ hv
    have heC : (ψ.edgeEquiv ⟨e, he.2.edge_mem⟩ : β₂) ∈ ψ.mapEdgeSet C₁ :=
      (ψ.mem_mapEdgeSet_iff C₁ (ψ.edgeEquiv ⟨e, he.2.edge_mem⟩)).mpr
        (congrArg Subtype.val (ψ.edgeEquiv.symm_apply_apply ⟨e, he.2.edge_mem⟩) ▸ he.1)
    have hlink : (G₂.restrict (ψ.mapEdgeSet C₁)).IsLink
        (ψ.edgeEquiv ⟨e, he.2.edge_mem⟩) (ψ.vertexEquiv ⟨u, he.2.left_mem⟩)
        (ψ.vertexEquiv ⟨w, he.2.right_mem⟩) :=
      ⟨heC, ψ.map_isLink he.2⟩
    exact hlink.reachable.trans (ih he.2.right_mem hv)

private lemma Iso.contractProj_back_walk (φ : G.Iso H) (C : Set β)
    {u v : α} (q : (G.restrict (φ.symm.mapEdgeSet (φ.mapEdgeSet C))).Walk u v) :
    u ∈ V(G) → (G.restrict C).Reachable u v := by
  induction q with
  | nil => intro hu; exact Reachable.refl hu
  | @cons a b _ e he _ ih =>
    intro _
    have hsymm : (φ.symm.edgeEquiv.symm ⟨e, he.2.edge_mem⟩ : β') =
        φ.edgeEquiv ⟨e, he.2.edge_mem⟩ :=
      congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr
        (φ.symm_edgeEquiv_apply_edgeEquiv ⟨e, he.2.edge_mem⟩).symm)
    have he1 : (φ.edgeEquiv ⟨e, he.2.edge_mem⟩ : β') ∈ φ.mapEdgeSet C :=
      hsymm ▸ (φ.symm.mem_mapEdgeSet_iff (φ.mapEdgeSet C) ⟨e, he.2.edge_mem⟩).mp he.1
    have heC : e ∈ C := by
      have hmem := (φ.mem_mapEdgeSet_iff C (φ.edgeEquiv ⟨e, he.2.edge_mem⟩)).mp he1
      rwa [Equiv.symm_apply_apply] at hmem
    exact (IsLink.reachable (G := G.restrict C) ⟨heC, he.2⟩).trans (ih he.2.right_mem)

private lemma Iso.contractProj_eq_iff (φ : G.Iso H) (C : Set β) (x y : V(G)) :
    G.contractProj C x.1 = G.contractProj C y.1 ↔
      H.contractProj (φ.mapEdgeSet C) (φ.vertexEquiv x).1 =
        H.contractProj (φ.mapEdgeSet C) (φ.vertexEquiv y).1 := by
  obtain ⟨u, hu⟩ := x
  obtain ⟨v, hv⟩ := y
  refine ⟨fun hab ↦ ?_, fun hH ↦ ?_⟩
  · rw [contractProj_eq_iff_reachable_restrict hu] at hab
    rw [contractProj_eq_iff_reachable_restrict (φ.vertexEquiv ⟨u, hu⟩).2]
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hab
    exact Iso.contractProj_map_walk φ C p hu hv
  · have h1 := (contractProj_eq_iff_reachable_restrict (φ.vertexEquiv ⟨u, hu⟩).2).mp hH
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp h1
    have h2 := Iso.contractProj_map_walk φ.symm (φ.mapEdgeSet C) p
      (φ.vertexEquiv ⟨u, hu⟩).2 (φ.vertexEquiv ⟨v, hv⟩).2
    simp only [Subtype.coe_eta, Iso.symm_vertexEquiv_apply_vertexEquiv] at h2
    rw [contractProj_eq_iff_reachable_restrict hu]
    obtain ⟨_, ⟨q⟩⟩ := reachable_def.mp h2
    exact Iso.contractProj_back_walk φ C q hu

/-- A multigraph isomorphism induces an isomorphism after contracting an edge set and its image. -/
noncomputable def Iso.contractEdges (φ : G.Iso H) (C : Set β) :
    (G.contractEdges C).Iso (H.contractEdges (φ.mapEdgeSet C)) where
  vertexEquiv :=
    { toFun := fun u ↦
        have hu : ∃ x : α, x ∈ V(G) ∧ G.contractProj C x = u.1 :=
          (vertexSet_contractEdges G C).subset u.2
        ⟨H.contractProj (φ.mapEdgeSet C)
          (φ.vertexEquiv ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩).1,
          (vertexSet_contractEdges H _).symm.subset ⟨_, (φ.vertexEquiv _).2, rfl⟩⟩
      invFun := fun v ↦
        have hv : ∃ y : α', y ∈ V(H) ∧ H.contractProj (φ.mapEdgeSet C) y = v.1 :=
          (vertexSet_contractEdges H (φ.mapEdgeSet C)).subset v.2
        ⟨G.contractProj C
          (φ.vertexEquiv.symm ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩).1,
          (vertexSet_contractEdges G C).symm.subset ⟨_, (φ.vertexEquiv.symm _).2, rfl⟩⟩
      left_inv := fun u ↦ by
        have hu : ∃ x : α, x ∈ V(G) ∧ G.contractProj C x = u.1 :=
          (vertexSet_contractEdges G C).subset u.2
        set x : V(G) := ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩
        have hxu : G.contractProj C x.1 = u.1 := (Classical.choose_spec hu).2
        have hv : ∃ z : α', z ∈ V(H) ∧ H.contractProj (φ.mapEdgeSet C) z =
            H.contractProj (φ.mapEdgeSet C) (φ.vertexEquiv x).1 :=
          ⟨(φ.vertexEquiv x).1, (φ.vertexEquiv x).2, rfl⟩
        let y : V(H) := ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩
        have hy : H.contractProj (φ.mapEdgeSet C) (φ.vertexEquiv (φ.vertexEquiv.symm y)).1 =
            H.contractProj (φ.mapEdgeSet C) (φ.vertexEquiv x).1 := by
          simpa using (Classical.choose_spec hv).2
        exact Subtype.ext (((φ.contractProj_eq_iff C _ x).mpr hy).trans hxu)
      right_inv := fun v ↦ by
        have hv : ∃ y : α', y ∈ V(H) ∧ H.contractProj (φ.mapEdgeSet C) y = v.1 :=
          (vertexSet_contractEdges H (φ.mapEdgeSet C)).subset v.2
        set y : V(H) := ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩
        have hyv : H.contractProj (φ.mapEdgeSet C) y.1 = v.1 := (Classical.choose_spec hv).2
        have hu : ∃ z : α, z ∈ V(G) ∧ G.contractProj C z =
            G.contractProj C (φ.vertexEquiv.symm y).1 :=
          ⟨(φ.vertexEquiv.symm y).1, (φ.vertexEquiv.symm y).2, rfl⟩
        let x : V(G) := ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩
        have hx := (φ.contractProj_eq_iff C x (φ.vertexEquiv.symm y)).mp
          (Classical.choose_spec hu).2
        simp only [Equiv.apply_symm_apply] at hx
        exact Subtype.ext (hx.trans hyv) }
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨((φ.deleteEdges C).edgeEquiv ⟨e.1, (edgeSet_contractEdges G C).subset e.2⟩).1,
          (edgeSet_contractEdges H (φ.mapEdgeSet C)).symm.subset
            ((φ.deleteEdges C).edgeEquiv ⟨e.1, (edgeSet_contractEdges G C).subset e.2⟩).2⟩
      invFun := fun e ↦
        ⟨((φ.deleteEdges C).edgeEquiv.symm
          ⟨e.1, (edgeSet_contractEdges H (φ.mapEdgeSet C)).subset e.2⟩).1,
          (edgeSet_contractEdges G C).symm.subset
            ((φ.deleteEdges C).edgeEquiv.symm
              ⟨e.1, (edgeSet_contractEdges H (φ.mapEdgeSet C)).subset e.2⟩).2⟩
      left_inv := fun e ↦ Subtype.ext (by
        dsimp only
        have hsub : (⟨((φ.deleteEdges C).edgeEquiv
              ⟨e.1, (edgeSet_contractEdges G C).subset e.2⟩).1,
            ((φ.deleteEdges C).edgeEquiv
              ⟨e.1, (edgeSet_contractEdges G C).subset e.2⟩).2⟩ :
            E(H.deleteEdges (φ.mapEdgeSet C))) =
            (φ.deleteEdges C).edgeEquiv ⟨e.1, (edgeSet_contractEdges G C).subset e.2⟩ :=
          Subtype.eta _ _
        rw [hsub, Equiv.symm_apply_apply])
      right_inv := fun e ↦ Subtype.ext (by
        dsimp only
        have hsub : (⟨((φ.deleteEdges C).edgeEquiv.symm
              ⟨e.1, (edgeSet_contractEdges H (φ.mapEdgeSet C)).subset e.2⟩).1,
            ((φ.deleteEdges C).edgeEquiv.symm
              ⟨e.1, (edgeSet_contractEdges H (φ.mapEdgeSet C)).subset e.2⟩).2⟩ :
            E(G.deleteEdges C)) =
            (φ.deleteEdges C).edgeEquiv.symm
              ⟨e.1, (edgeSet_contractEdges H (φ.mapEdgeSet C)).subset e.2⟩ :=
          Subtype.eta _ _
        rw [hsub, Equiv.apply_symm_apply]) }
  map_isLink_iff e u v := by
    have he := (edgeSet_deleteEdges G C).subset ((edgeSet_contractEdges G C).subset e.2)
    have hu : ∃ x : α, x ∈ V(G) ∧ G.contractProj C x = u.1 :=
      (vertexSet_contractEdges G C).subset u.2
    have hv : ∃ y : α, y ∈ V(G) ∧ G.contractProj C y = v.1 :=
      (vertexSet_contractEdges G C).subset v.2
    have hxu : G.contractProj C (Classical.choose hu) = u.1 := (Classical.choose_spec hu).2
    have hyv : G.contractProj C (Classical.choose hv) = v.1 := (Classical.choose_spec hv).2
    rw [contractEdges_isLink, contractEdges_isLink]
    dsimp only
    refine ⟨?_, fun ⟨x, y, hlink, _, hpx, hpy⟩ ↦ ⟨_, _, φ.map_isLink hlink, fun hF ↦ by
      have hmem := (φ.mem_mapEdgeSet_iff C (φ.edgeEquiv ⟨e.1, he.1⟩)).mp hF
      rw [Equiv.symm_apply_apply] at hmem
      exact he.2 hmem,
      (φ.contractProj_eq_iff C ⟨x, hlink.left_mem⟩
        ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩).mp (hpx.trans hxu.symm),
      (φ.contractProj_eq_iff C ⟨y, hlink.right_mem⟩
        ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩).mp (hpy.trans hyv.symm)⟩⟩
    rintro ⟨x', y', hlink, _, hpx, hpy⟩
    have hlinkG := (φ.map_isLink_iff ⟨e.1, he.1⟩
      (φ.vertexEquiv.symm ⟨x', hlink.left_mem⟩) (φ.vertexEquiv.symm ⟨y', hlink.right_mem⟩)).mp
      (by simpa using hlink)
    exact ⟨_, _, hlinkG, he.2,
      ((φ.contractProj_eq_iff C _
        ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩).mpr
        (by simpa using hpx)).trans hxu,
      ((φ.contractProj_eq_iff C _
        ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩).mpr
        (by simpa using hpy)).trans hyv⟩

/-- The vertex equivalence of `φ.contractEdges C` maps contracted projections via
`φ.vertexEquiv`. -/
@[simp]
theorem Iso.contractEdges_vertexEquiv_contractProj (φ : G.Iso H) (C : Set β) (x : V(G)) :
    ((φ.contractEdges C).vertexEquiv
        ⟨G.contractProj C x.1, (vertexSet_contractEdges G C).symm.subset ⟨x.1, x.2, rfl⟩⟩).1 =
      H.contractProj (φ.mapEdgeSet C) (φ.vertexEquiv x).1 := by
  let u : V(G.contractEdges C) :=
    ⟨G.contractProj C x.1, (vertexSet_contractEdges G C).symm.subset ⟨x.1, x.2, rfl⟩⟩
  have hu : ∃ z : α, z ∈ V(G) ∧ G.contractProj C z = u.1 :=
    (vertexSet_contractEdges G C).subset u.2
  exact (φ.contractProj_eq_iff C ⟨Classical.choose hu, (Classical.choose_spec hu).1⟩ x).mp
    (Classical.choose_spec hu).2

/-- The edge equivalence of `φ.contractEdges C` acts via `φ.edgeEquiv`. -/
@[simp]
theorem Iso.contractEdges_edgeEquiv_apply (φ : G.Iso H) (C : Set β) (e : E(G.contractEdges C)) :
    ((φ.contractEdges C).edgeEquiv e : β') =
      φ.edgeEquiv ⟨e.1, ((edgeSet_deleteEdges G C).subset
        ((edgeSet_contractEdges G C).subset e.2)).1⟩ := rfl

private lemma Iso.mapEdgeSet_pair (φ : G.Iso H) {e f : β} (he : e ∈ E(G)) (hf : f ∈ E(G)) :
    φ.mapEdgeSet ({e, f} : Set β) =
      {(φ.edgeEquiv ⟨e, he⟩ : β'), (φ.edgeEquiv ⟨f, hf⟩ : β')} := by
  ext g
  by_cases hg : g ∈ E(H)
  · let g' : H.edgeSet := ⟨g, hg⟩
    rw [show g = (g' : β') from rfl, φ.mem_mapEdgeSet_iff]
    simp only [mem_insert_iff, mem_singleton_iff, Subtype.coe_inj]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ((Equiv.symm_apply_eq _).mp (Subtype.ext h1)))
        (fun h2 ↦ Or.inr ((Equiv.symm_apply_eq _).mp (Subtype.ext h2))),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr h1)))
        (fun h2 ↦ Or.inr (congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr h2)))⟩
  · refine iff_of_false (fun h ↦ hg (φ.mapEdgeSet_subset_edgeSet _ h)) ?_
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    exacts [hg (φ.edgeEquiv ⟨e, he⟩).2, hg (φ.edgeEquiv ⟨f, hf⟩).2]

private theorem Iso.hasDetachablePair_of_iso {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (ψ : G₁.Iso G₂) (h : G₁.hasDetachablePair) :
    G₂.hasDetachablePair := by
  obtain ⟨e, f, he, hf, hef, hdc⟩ := h
  refine ⟨(ψ.edgeEquiv ⟨e, he⟩ : _), (ψ.edgeEquiv ⟨f, hf⟩ : _),
    (ψ.edgeEquiv ⟨e, he⟩).2, (ψ.edgeEquiv ⟨f, hf⟩).2,
    fun hEq ↦ hef (congrArg Subtype.val (ψ.edgeEquiv.injective (Subtype.ext hEq))), ?_⟩
  have hpair := ψ.mapEdgeSet_pair he hf
  rcases hdc with ⟨hS, h3⟩ | ⟨hS, h3⟩
  · left; have ψdel := ψ.deleteEdges {e, f}; rw [hpair] at ψdel
    exact ⟨ψdel.simple_iff.mp hS, (ψdel.isVertexConnected_iff 3).mpr h3⟩
  · right; have ψcon := ψ.contractEdges {e, f}; rw [hpair] at ψcon
    exact ⟨ψcon.simple_iff.mp hS, (ψcon.isVertexConnected_iff 3).mpr h3⟩

/-- Having a detachable pair is invariant under multigraph isomorphism. -/
theorem Iso.hasDetachablePair_iff (φ : G.Iso H) :
    G.hasDetachablePair ↔ H.hasDetachablePair :=
  ⟨Iso.hasDetachablePair_of_iso φ, Iso.hasDetachablePair_of_iso φ.symm⟩

/-- A finite-vertex `3`-vertex-connected graph has at least `4` actual vertices. -/
theorem four_le_ncard_vertexSet_of_isVertexConnected [Finite V(G)]
    (h3 : G.IsVertexConnected 3) : 4 ≤ V(G).ncard := by
  have hcard := h3.add_one_le_card
  rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq] at hcard
  exact_mod_cast hcard

/-- On a finite-vertex multigraph, `Graph.IsThreeConnSimple` is equivalent to
`G.Simple ∧ G.IsVertexConnected 3`. -/
theorem isThreeConnSimple_iff_simple_and_isVertexConnected [Finite V(G)] :
    G.IsThreeConnSimple ↔ G.Simple ∧ G.IsVertexConnected 3 :=
  ⟨fun h ↦ ⟨h.simple, h.isVertexConnected_three⟩,
    fun ⟨hS, h3⟩ ↦ ⟨hS, four_le_ncard_vertexSet_of_isVertexConnected h3, h3⟩⟩

/-- Every edge-finite simple `3`-vertex-connected multigraph has a finite vertex set. -/
theorem Simple.finite_vertexSet_of_isVertexConnected [Finite E(G)]
    (hS : G.Simple) (h3 : G.IsVertexConnected 3) : Finite V(G) := by
  classical
  let _ := hS
  obtain ⟨hconn, hnt⟩ := Graph.isVertexConnected_one.mp (h3.anti (by decide : 1 ≤ 3))
  choose u v huv using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.2
  have hsub : V(G) ⊆ ⋃ e : E(G), ({u e, v e} : Set α) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hconn.reachable hx hy)
    cases p with
    | nil => exact (hyx rfl).elim
    | @cons _ z _ e he _ =>
      refine Set.mem_iUnion.mpr ⟨⟨e, he.edge_mem⟩, ?_⟩
      rcases he.left_eq_or_eq (huv ⟨e, he.edge_mem⟩) with h1 | h1 <;> simp [h1]
  exact ((Set.finite_iUnion fun e : E(G) ↦
    (Set.finite_singleton (v e)).insert (u e)).subset hsub).to_subtype

end DetachablePairs

/-! ### 2. Canonical 3-Connected Graphs: Wheels and Complete Bipartite Graphs -/

section CanonicalGraphs

/-- The concrete wheel graph `W_n` (`n ≥ 3`) on `Option (Fin n)` with `2 * n` edges
`Fin (2 * n)`. -/
def wheelGraph (n : ℕ) (hn : 3 ≤ n) : Graph (Option (Fin n)) (Fin (2 * n)) :=
  Matroid.wheelGraph n hn (Function.Embedding.refl _)

/-- Unfolding characterization of `Graph.wheelGraph`. -/
theorem wheelGraph_def (n : ℕ) (hn : 3 ≤ n) :
    wheelGraph n hn = Matroid.wheelGraph n hn (Function.Embedding.refl _) := rfl

/-- The vertex set of `wheelGraph n hn` is `Set.univ`. -/
@[simp]
theorem vertexSet_wheelGraph (n : ℕ) (hn : 3 ≤ n) : V(wheelGraph n hn) = Set.univ := rfl

/-- The edge set of `wheelGraph n hn` is `Set.univ`. -/
@[simp]
theorem edgeSet_wheelGraph (n : ℕ) (hn : 3 ≤ n) : E(wheelGraph n hn) = Set.univ := by
  rw [wheelGraph_def, Matroid.wheelGraph_edgeSet]
  exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩

/-- Link characterization of `Graph.wheelGraph`. -/
@[simp]
theorem isLink_wheelGraph_iff (n : ℕ) (hn : 3 ≤ n) (k : Fin (2 * n)) (u v : Option (Fin n)) :
    (wheelGraph n hn).IsLink k u v ↔
      let p : Option (Fin n) := if k.val % 2 = 0 then none else some ⟨k.val / 2, by omega⟩
      let q : Option (Fin n) := if k.val % 2 = 0 then some ⟨k.val / 2, by omega⟩
        else some ⟨(k.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩
      (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  rw [wheelGraph_def]
  refine ⟨fun ⟨m, hm, h⟩ ↦ ?_, fun h ↦ ⟨k, rfl, h⟩⟩
  obtain rfl : m = k := hm
  exact h

private lemma mod_succ_ne_self {n a : ℕ} (hn : 3 ≤ n) (ha : a < n) : (a + 1) % n ≠ a := by
  by_cases hlt : a + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show a + 1 = n by omega, Nat.mod_self]; omega

private lemma mod_ne_of_lt_add {n r x : ℕ} (hr : r < n) (h1 : r < x) (h2 : x < r + n) :
    x % n ≠ r := by
  by_cases hx : x < n
  · rw [Nat.mod_eq_of_lt hx]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x), Nat.mod_eq_of_lt (by omega : x - n < n)]; omega

/-- Every wheel graph `wheelGraph n hn` (`n ≥ 3`) is simple. -/
theorem wheelGraph_simple (n : ℕ) (hn : 3 ≤ n) : (wheelGraph n hn).Simple where
  toLoopless := ⟨fun k _ h ↦ by
    have hk := k.isLt
    rw [← isLink_self_iff, isLink_wheelGraph_iff] at h; dsimp only at h
    split_ifs at h
    · rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp at h2
    · rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact mod_succ_ne_self hn (a := k.val / 2) (by omega)
          (congrArg Fin.val (Option.some.inj h2)).symm
      · exact mod_succ_ne_self hn (a := k.val / 2) (by omega)
          (congrArg Fin.val (Option.some.inj h2))⟩
  eq_of_isLink k₁ k₂ _ _ h₁ h₂ := by
    rw [isLink_wheelGraph_iff] at h₁ h₂; dsimp only at h₁ h₂
    split_ifs at h₁ <;> split_ifs at h₂
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp at h3 h4 <;> ext <;> omega
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp at h3 h4
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp at h3 h4
    · have hmod : ∀ a b : ℕ, a < n → b < n → (a + 1) % n = b → (b + 1) % n = a → False := by
        intro a b ha hb h1 h2
        by_cases ha1 : a + 1 < n
        · rw [Nat.mod_eq_of_lt ha1] at h1
          by_cases hb1 : b + 1 < n
          · rw [Nat.mod_eq_of_lt hb1] at h2; omega
          · rw [show b + 1 = n by omega, Nat.mod_self] at h2; omega
        · rw [show a + 1 = n by omega, Nat.mod_self] at h1
          rw [← h1, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at h2; omega
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        have hv3 := congrArg Fin.val (Option.some.inj h3) <;>
        have hv4 := congrArg Fin.val (Option.some.inj h4) <;> dsimp only at hv3 hv4
      · ext; omega
      · exact (hmod _ _ (by omega) (by omega) hv4 hv3.symm).elim
      · exact (hmod _ _ (by omega) (by omega) hv3 hv4.symm).elim
      · ext; omega

private lemma wheelGraph_isLink_spoke (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (wheelGraph n hn).IsLink ⟨2 * i.val, by omega⟩ none (some i) := by
  rw [isLink_wheelGraph_iff]; simp

private lemma wheelGraph_isLink_rim (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (wheelGraph n hn).IsLink ⟨2 * i.val + 1, by omega⟩ (some i)
      (some ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  rw [isLink_wheelGraph_iff]; simp [show (2 * i.val + 1) / 2 = i.val by omega]

private lemma wheelGraph_rim_reachable {n : ℕ} (hn : 3 ≤ n) (X : Set (Option (Fin n)))
    (r : Fin n) (hnotX : ∀ k : ℕ, 1 ≤ k → k < n →
      (some ⟨(r.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Option (Fin n)) ∉ X)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m < n) :
    ((wheelGraph n hn).deleteVerts X).Reachable
      (some ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
      (some ⟨(r.val + m) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact Reachable.refl (by simp [vertexSet_deleteVerts, hnotX 1 le_rfl hm])
    · let idx : Fin n := ⟨(r.val + m) % n, Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(idx.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(r.val + (m + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf)
      have hlink : ((wheelGraph n hn).deleteVerts X).IsLink ⟨2 * idx.val + 1, by omega⟩
          (some idx) (some ⟨(r.val + (m + 1)) % n, Nat.mod_lt _ (by omega)⟩) :=
        (deleteVerts_isLink _ _).mpr ⟨hidx ▸ wheelGraph_isLink_rim n hn idx,
          hnotX m (by omega) (by omega), hnotX (m + 1) hm1 hm⟩
      exact (ih (by omega) (by omega)).trans hlink.reachable

/-- Every wheel graph `wheelGraph n hn` (`n ≥ 3`) is `3`-vertex-connected. -/
theorem wheelGraph_isVertexConnected_three (n : ℕ) (hn : 3 ≤ n) :
    (wheelGraph n hn).IsVertexConnected 3 := by
  refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun s t ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, vertexSet_wheelGraph, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    exact_mod_cast (by omega : 4 ≤ n + 1)
  · change (wheelGraph n hn).IsVertexReachable 3 s t; rw [isVertexReachable_iff]
    intro X hX hs ht
    by_cases hnone : (none : Option (Fin n)) ∈ X
    · have hXfin : X.Finite := Set.toFinite X
      have hXle : X.ncard ≤ 2 := by
        have hle : X.encard ≤ 2 := Order.le_of_lt_add_one hX
        rw [← Nat.cast_le (α := ℕ∞), hXfin.cast_ncard_eq]; exact hle
      by_cases hother : ∃ r : Fin n, (some r : Option (Fin n)) ∈ X
      · obtain ⟨r, hr⟩ := hother
        have hXsub : ∀ i : Fin n, (some i : Option (Fin n)) ∈ X → i = r := by
          intro i hi; by_contra hir
          have h3sub : ({none, some r, some i} : Set (Option (Fin n))) ⊆ X := by
            rintro w (rfl | rfl | rfl); exacts [hnone, hr, hi]
          have h3card : ({none, some r, some i} : Set (Option (Fin n))).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp),
              Set.ncard_insert_of_notMem (by simp [Ne.symm hir]), Set.ncard_singleton]
          have := Set.ncard_le_ncard h3sub hXfin; omega
        have hnotX : ∀ k : ℕ, 1 ≤ k → k < n →
            (some ⟨(r.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Option (Fin n)) ∉ X :=
          fun k hk1 hk hmem ↦ mod_ne_of_lt_add r.2 (by omega) (by omega)
            (congrArg Fin.val (hXsub _ hmem))
        have hreach : ∀ z : Option (Fin n), z ∉ X →
            ((wheelGraph n hn).deleteVerts X).Reachable
              (some ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) z := by
          intro z hz
          cases z with
          | none => exact (hz hnone).elim
          | some i =>
            have hir : i.val ≠ r.val := fun hEq ↦ hz (Fin.ext hEq ▸ hr)
            let m : ℕ := if r.val < i.val then i.val - r.val else i.val + n - r.val
            have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
            have hm : m < n := by dsimp [m]; split_ifs <;> omega
            have hfin : (⟨(r.val + m) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext (by
              dsimp [m]; split_ifs with hlt
              · rw [show r.val + (i.val - r.val) = i.val by omega, Nat.mod_eq_of_lt i.2]
              · rw [show r.val + (i.val + n - r.val) = i.val + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
            exact hfin ▸ wheelGraph_rim_reachable hn X r hnotX m hm1 hm
        exact (hreach s.1 hs).symm.trans (hreach t.1 ht)
      · push Not at hother
        have hreach0 : ∀ z : Option (Fin n), z ∉ X →
            ((wheelGraph n hn).deleteVerts X).Reachable (some ⟨0, by omega⟩) z := by
          intro z hz
          cases z with
          | none => exact (hz hnone).elim
          | some i =>
            obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, ∃ hm : m < n, i = ⟨m, hm⟩ := ⟨i.val, i.2, rfl⟩
            clear hz
            induction m with
            | zero => exact Reachable.refl (by simp [vertexSet_deleteVerts, hother])
            | succ m ih =>
              have hfin : (⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨m + 1, hm⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hm)
              have hlink : ((wheelGraph n hn).deleteVerts X).IsLink ⟨2 * m + 1, by omega⟩
                  (some ⟨m, by omega⟩) (some ⟨m + 1, hm⟩) :=
                (deleteVerts_isLink _ _).mpr
                  ⟨hfin ▸ wheelGraph_isLink_rim n hn ⟨m, by omega⟩, hother _, hother _⟩
              exact (ih (by omega)).trans hlink.reachable
        exact (hreach0 s.1 hs).symm.trans (hreach0 t.1 ht)
    · have hreach_none : ∀ z : Option (Fin n), z ∉ X →
          ((wheelGraph n hn).deleteVerts X).Reachable none z := by
        intro z hz
        cases z with
        | none => exact Reachable.refl (by simp [vertexSet_deleteVerts, hnone])
        | some i =>
          exact ((deleteVerts_isLink _ _).mpr
            ⟨wheelGraph_isLink_spoke n hn i, hnone, hz⟩).reachable
      exact (hreach_none s.1 hs).symm.trans (hreach_none t.1 ht)

/-- The complete bipartite multigraph `K_{A,B}` on `A ⊕ B` with edge type `A × B`. -/
def completeBipartite (A B : Type*) : Graph (A ⊕ B) (A × B) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)
  isLink_symm _ _ := { symm := fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨Sum.inl e.1, Sum.inr e.2, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `completeBipartite A B` is `Set.univ`. -/
@[simp]
theorem vertexSet_completeBipartite (A B : Type*) : V(completeBipartite A B) = Set.univ := rfl

/-- The edge set of `completeBipartite A B` is `Set.univ`. -/
@[simp]
theorem edgeSet_completeBipartite (A B : Type*) : E(completeBipartite A B) = Set.univ := rfl

/-- Link characterization of `Graph.completeBipartite`. -/
@[simp]
theorem isLink_completeBipartite_iff (A B : Type*) (e : A × B) (u v : A ⊕ B) :
    (completeBipartite A B).IsLink e u v ↔
      (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1) := Iff.rfl

/-- Every complete bipartite multigraph `completeBipartite A B` is simple. -/
theorem completeBipartite_simple (A B : Type*) : (completeBipartite A B).Simple where
  toLoopless := ⟨fun _ _ h ↦ by
    rw [← isLink_self_iff, isLink_completeBipartite_iff] at h
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp at h2⟩
  eq_of_isLink _ _ _ _ h₁ h₂ := by
    rw [isLink_completeBipartite_iff] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext (Sum.inl.inj h3) (Sum.inr.inj h4)
    · exact (Sum.inl_ne_inr h3).elim
    · exact (Sum.inr_ne_inl h3).elim
    · exact Prod.ext (Sum.inl.inj h4) (Sum.inr.inj h3)

/-- `Graph.completeBipartite A B` is isomorphic to
`Graph.ofSimpleGraph (completeBipartiteGraph A B)`. -/
theorem completeBipartite_iso_ofSimpleGraph (A B : Type*) :
    Nonempty ((completeBipartite A B).Iso (Graph.ofSimpleGraph (completeBipartiteGraph A B))) := by
  let f : E(completeBipartite A B) → E(Graph.ofSimpleGraph (completeBipartiteGraph A B)) :=
    fun e ↦ ⟨s(Sum.inl e.1.1, Sum.inr e.1.2), by simp [completeBipartiteGraph]⟩
  have hfbij : Function.Bijective f := by
    refine ⟨fun e₁ e₂ hEq ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp hEq) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · simp at h1
    · induction p using Sym2.ind with
      | _ u v =>
        simp only [edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj] at hp
        cases u with
        | inl a => cases v with
          | inl _ => simp at hp
          | inr b => exact ⟨⟨(a, b), Set.mem_univ _⟩, rfl⟩
        | inr b => cases v with
          | inl a => exact ⟨⟨(a, b), Set.mem_univ _⟩, Subtype.ext Sym2.eq_swap⟩
          | inr _ => simp at hp
  refine ⟨⟨Equiv.refl _, Equiv.ofBijective f hfbij, fun e x y ↦ ?_⟩⟩
  simp only [ofSimpleGraph_isLink, Equiv.ofBijective_apply, f, SimpleGraph.mem_edgeSet,
    completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, and_true,
    Sym2.eq_iff, isLink_completeBipartite_iff]
  tauto

/-- Every complete bipartite multigraph `completeBipartite A B` with `3 ≤ ENat.card A` and
`3 ≤ ENat.card B` is `3`-vertex-connected. -/
theorem completeBipartite_isVertexConnected_three {A B : Type*}
    (hA : 3 ≤ ENat.card A) (hB : 3 ≤ ENat.card B) :
    (completeBipartite A B).IsVertexConnected 3 := by
  refine SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun s t ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, vertexSet_completeBipartite, Set.encard_univ, ENat.card_sum]
    exact (by norm_num : (4 : ℕ∞) ≤ 3 + 3).trans (add_le_add hA hB)
  · change (completeBipartite A B).IsVertexReachable 3 s t; rw [isVertexReachable_iff]
    intro X hX hs ht
    have hexA : ∃ a₀ : A, Sum.inl a₀ ∉ X := by
      by_contra hall; push Not at hall
      exact not_lt_of_ge (hA.trans (Set.encard_univ A ▸
        Set.encard_le_encard_of_injOn (fun a _ ↦ hall a) Sum.inl_injective.injOn)) hX
    have hexB : ∃ b₀ : B, Sum.inr b₀ ∉ X := by
      by_contra hall; push Not at hall
      exact not_lt_of_ge (hB.trans (Set.encard_univ B ▸
        Set.encard_le_encard_of_injOn (fun b _ ↦ hall b) Sum.inr_injective.injOn)) hX
    obtain ⟨a₀, ha₀⟩ := hexA; obtain ⟨b₀, hb₀⟩ := hexB
    have hlink0 : ((completeBipartite A B).deleteVerts X).IsLink (a₀, b₀)
        (Sum.inl a₀) (Sum.inr b₀) :=
      (deleteVerts_isLink _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, ha₀, hb₀⟩
    have hreach0 : ∀ z : A ⊕ B, z ∉ X →
        ((completeBipartite A B).deleteVerts X).Reachable (Sum.inl a₀) z := by
      intro z hz
      cases z with
      | inl a =>
        have h1 : ((completeBipartite A B).deleteVerts X).IsLink (a, b₀)
            (Sum.inl a) (Sum.inr b₀) :=
          (deleteVerts_isLink _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hz, hb₀⟩
        exact hlink0.reachable.trans h1.symm.reachable
      | inr b =>
        have h1 : ((completeBipartite A B).deleteVerts X).IsLink (a₀, b)
            (Sum.inl a₀) (Sum.inr b) :=
          (deleteVerts_isLink _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, ha₀, hz⟩
        exact h1.reachable
    exact (hreach0 s.1 hs).symm.trans (hreach0 t.1 ht)

end CanonicalGraphs

/-! ### 3. Edge Subdivision, Edge Addition, and Apex Vertex Addition -/

section GraphOperations

variable {α β : Type*} {G : Graph α β}

private def subdividePathVert (u v : α) (k : ℕ) (i : Fin (k + 2)) : α ⊕ Fin k :=
  if _ : i.val = 0 then Sum.inl u else if _ : i.val = k + 1 then Sum.inl v
  else Sum.inr ⟨i.val - 1, by omega⟩

private lemma subdividePathVert_injective {u v : α} (huv : u ≠ v) (k : ℕ) :
    Function.Injective (subdividePathVert u v k) := by
  intro i j hEq
  by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = k + 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = k + 1 <;>
    simp only [subdividePathVert, hi0, hi1, hj0, hj1, ↓reduceDIte, reduceCtorEq, Sum.inl.injEq,
      Sum.inr.injEq, Fin.mk.injEq] at hEq
  all_goals first | (ext; omega) | exact (huv hEq).elim | exact (huv hEq.symm).elim

private lemma subdividePathVert_ne_succ {u v : α} (huv : u ≠ v) (k : ℕ) (j : Fin (k + 1)) :
    subdividePathVert u v k j.castSucc ≠ subdividePathVert u v k j.succ := fun hEq ↦
  absurd (congrArg Fin.val (subdividePathVert_injective huv k hEq)) (by simp)

private lemma subdividePathVert_mem (G : Graph α β) (u v : α) (k : ℕ) (i : Fin (k + 2)) :
    subdividePathVert u v k i ∈ (Sum.inl '' insert u (insert v V(G))) ∪ Set.range Sum.inr := by
  dsimp [subdividePathVert]; split_ifs
  · exact Or.inl ⟨u, Or.inl rfl, rfl⟩
  · exact Or.inl ⟨v, Or.inr (Or.inl rfl), rfl⟩
  · exact Or.inr ⟨_, rfl⟩

private lemma subdividePathVert_eq_inl_iff {u v : α} (k : ℕ) (i : Fin (k + 2)) (w : α) :
    subdividePathVert u v k i = Sum.inl w → i.val = 0 ∨ i.val = k + 1 := by
  dsimp [subdividePathVert]; split_ifs with h0 h1
  · intro _; exact Or.inl h0
  · intro _; exact Or.inr h1
  · intro h; simp at h

/-- Subdivide an edge `e` (with endpoints `u` and `v`) into a path of `k + 1` new edges
`Sum.inr 0, ..., Sum.inr ⟨k, _⟩` through `k` new internal vertices
`Sum.inr 0, ..., Sum.inr ⟨k - 1, _⟩`, deleting `e` while keeping all other edges of `G`. -/
def subdivideEdgePath (G : Graph α β) (e : β) (u v : α) (k : ℕ) :
    Graph (α ⊕ Fin k) (β ⊕ Fin (k + 1)) where
  vertexSet := (Sum.inl '' insert u (insert v V(G))) ∪ Set.range Sum.inr
  edgeSet := (Sum.inl '' (E(G) \ {e})) ∪ Set.range Sum.inr
  IsLink f x y := match f with
    | Sum.inl g => g ≠ e ∧ ∃ a b, G.IsLink g a b ∧ x = Sum.inl a ∧ y = Sum.inl b
    | Sum.inr j =>
      let p : Fin (k + 2) → α ⊕ Fin k := fun i ↦
        if _ : i.val = 0 then Sum.inl u else if _ : i.val = k + 1 then Sum.inl v
        else Sum.inr ⟨i.val - 1, by omega⟩
      (x = p j.castSucc ∧ y = p j.succ) ∨ (x = p j.succ ∧ y = p j.castSucc)
  isLink_symm f _ := by
    cases f with
    | inl g =>
      exact { symm := fun _ _ ⟨hne, a, b, hl, hx, hy⟩ ↦ ⟨hne, b, a, hl.symm, hy, hx⟩ }
    | inr j => exact { symm := fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp }
  eq_or_eq_of_isLink_of_isLink {f _ _ _ _} h₁ h₂ := by
    cases f with
    | inl g =>
      rcases h₁ with ⟨_, a₁, b₁, h1, hx1, hy1⟩; rcases h₂ with ⟨_, a₂, b₂, h2, hx2, hy2⟩
      rcases G.eq_or_eq_of_isLink_of_isLink h1 h2 with rfl | rfl
      · exact Or.inl (hx1.trans hx2.symm)
      · exact Or.inr (hx1.trans hy2.symm)
    | inr j =>
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp_all
  edge_mem_iff_exists_isLink f := by
    cases f with
    | inl g =>
      simp only [mem_union, mem_image, mem_sdiff, mem_singleton_iff, Sum.inl.injEq,
        exists_eq_right, mem_range, reduceCtorEq, exists_false, or_false]
      refine ⟨fun ⟨hgE, hge⟩ ↦ ?_, fun ⟨_, _, hge, _, _, hl, _, _⟩ ↦ ⟨hl.edge_mem, hge⟩⟩
      obtain ⟨a, b, hl⟩ := G.exists_isLink_of_mem_edgeSet hgE
      exact ⟨Sum.inl a, Sum.inl b, hge, a, b, hl, rfl, rfl⟩
    | inr j =>
      simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, mem_range,
        Sum.inr.injEq, exists_eq, or_true, true_iff]
      exact ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink f _ _ h := by
    cases f with
    | inl g =>
      rcases h with ⟨_, a, _, hl, rfl, _⟩
      exact Or.inl ⟨a, Or.inr (Or.inr hl.left_mem), rfl⟩
    | inr j =>
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact subdividePathVert_mem G u v k j.castSucc
      · exact subdividePathVert_mem G u v k j.succ

/-- The vertex set of `G.subdivideEdgePath e u v k`. -/
@[simp]
theorem vertexSet_subdivideEdgePath (G : Graph α β) (e : β) (u v : α) (k : ℕ) :
    V(G.subdivideEdgePath e u v k) = (Sum.inl '' insert u (insert v V(G))) ∪ Set.range Sum.inr :=
  rfl

/-- When `u, v ∈ V(G)`, subdividing an edge adds precisely the `k` new internal vertices
`Sum.inr i` to `Sum.inl '' V(G)`. -/
theorem vertexSet_subdivideEdgePath_of_mem {G : Graph α β} (e : β) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) (k : ℕ) :
    V(G.subdivideEdgePath e u v k) = (Sum.inl '' V(G)) ∪ Set.range Sum.inr := by
  simp [insert_eq_of_mem hu, insert_eq_of_mem hv]

/-- The edge set of `G.subdivideEdgePath e u v k` replaces `e` with `k + 1` new path edges. -/
@[simp]
theorem edgeSet_subdivideEdgePath (G : Graph α β) (e : β) (u v : α) (k : ℕ) :
    E(G.subdivideEdgePath e u v k) = (Sum.inl '' (E(G) \ {e})) ∪ Set.range Sum.inr := rfl

/-- Link characterization of `Graph.subdivideEdgePath`. -/
@[simp]
theorem isLink_subdivideEdgePath_iff (G : Graph α β) (e : β) (u v : α) (k : ℕ)
    (f : β ⊕ Fin (k + 1)) (x y : α ⊕ Fin k) :
    (G.subdivideEdgePath e u v k).IsLink f x y ↔
      match f with
      | Sum.inl g => g ≠ e ∧ ∃ a b, G.IsLink g a b ∧ x = Sum.inl a ∧ y = Sum.inl b
      | Sum.inr j =>
        let p : Fin (k + 2) → α ⊕ Fin k := fun i ↦
          if _ : i.val = 0 then Sum.inl u else if _ : i.val = k + 1 then Sum.inl v
          else Sum.inr ⟨i.val - 1, by omega⟩
        (x = p j.castSucc ∧ y = p j.succ) ∨ (x = p j.succ ∧ y = p j.castSucc) := Iff.rfl

private lemma subdivideEdgePath_not_isLink_inl_and_inr (hS : G.Simple) {e g : β} {u v : α}
    (he : G.IsLink e u v) (k : ℕ) (j : Fin (k + 1)) (x y : α ⊕ Fin k)
    (h₁ : (G.subdivideEdgePath e u v k).IsLink (Sum.inl g) x y)
    (h₂ : (G.subdivideEdgePath e u v k).IsLink (Sum.inr j) x y) : False := by
  rw [isLink_subdivideEdgePath_iff] at h₁ h₂
  rcases h₁ with ⟨hge, a, b, hl₁, rfl, rfl⟩
  change (Sum.inl a = subdividePathVert u v k j.castSucc ∧
      Sum.inl b = subdividePathVert u v k j.succ) ∨
    (Sum.inl a = subdividePathVert u v k j.succ ∧
      Sum.inl b = subdividePathVert u v k j.castSucc) at h₂
  have hk0 : k = 0 := by
    rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have c1 := subdividePathVert_eq_inl_iff k j.castSucc a h3.symm
      have c2 := subdividePathVert_eq_inl_iff k j.succ b h4.symm
      simp only [Fin.val_castSucc, Fin.val_succ] at c1 c2; omega
    · have c1 := subdividePathVert_eq_inl_iff k j.succ a h3.symm
      have c2 := subdividePathVert_eq_inl_iff k j.castSucc b h4.symm
      simp only [Fin.val_castSucc, Fin.val_succ] at c1 c2; omega
  subst hk0
  have hj0 : j = 0 := Fin.ext (by omega); subst hj0
  simp only [subdividePathVert, Fin.val_castSucc, Fin.val_zero, ↓reduceDIte, Fin.val_succ,
    zero_add, one_ne_zero] at h₂
  have hlink_uv : G.IsLink g u v := by
    rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain rfl := Sum.inl.inj h3; obtain rfl := Sum.inl.inj h4; exact hl₁
    · obtain rfl := Sum.inl.inj h3; obtain rfl := Sum.inl.inj h4; exact hl₁.symm
  exact hge (hS.eq_of_isLink hlink_uv he)

/-- Subdividing an edge `e` linking distinct vertices `u ≠ v` in a simple multigraph `G` yields a
simple multigraph. -/
theorem subdivideEdgePath_simple (hS : G.Simple) {e : β} {u v : α}
    (he : G.IsLink e u v) (huv : u ≠ v) (k : ℕ) :
    (G.subdivideEdgePath e u v k).Simple where
  toLoopless := ⟨fun f _ h ↦ by
    rw [← isLink_self_iff, isLink_subdivideEdgePath_iff] at h
    cases f with
    | inl g =>
      rcases h with ⟨_, a, _, hl, rfl, hEq⟩
      exact hS.not_isLoopAt g a (Sum.inl.inj hEq ▸ hl)
    | inr j =>
      rcases h with ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩
      · exact subdividePathVert_ne_succ huv k j hEq
      · exact subdividePathVert_ne_succ huv k j hEq.symm⟩
  eq_of_isLink f₁ f₂ x y h₁ h₂ := by
    cases f₁ with
    | inl g₁ => cases f₂ with
      | inl g₂ =>
        rw [isLink_subdivideEdgePath_iff] at h₁ h₂
        rcases h₁ with ⟨_, a₁, b₁, hl₁, hx1, hy1⟩; rcases h₂ with ⟨_, a₂, b₂, hl₂, hx2, hy2⟩
        obtain rfl : a₁ = a₂ := Sum.inl.inj (hx1.symm.trans hx2)
        obtain rfl : b₁ = b₂ := Sum.inl.inj (hy1.symm.trans hy2)
        exact congrArg Sum.inl (hS.eq_of_isLink hl₁ hl₂)
      | inr j₂ => exact (subdivideEdgePath_not_isLink_inl_and_inr hS he k j₂ x y h₁ h₂).elim
    | inr j₁ => cases f₂ with
      | inl g₂ => exact (subdivideEdgePath_not_isLink_inl_and_inr hS he k j₁ x y h₂ h₁).elim
      | inr j₂ =>
        change (x = subdividePathVert u v k j₁.castSucc ∧ y = subdividePathVert u v k j₁.succ) ∨
          (x = subdividePathVert u v k j₁.succ ∧ y = subdividePathVert u v k j₁.castSucc) at h₁
        change (x = subdividePathVert u v k j₂.castSucc ∧ y = subdividePathVert u v k j₂.succ) ∨
          (x = subdividePathVert u v k j₂.succ ∧ y = subdividePathVert u v k j₂.castSucc) at h₂
        have hinj := subdividePathVert_injective huv k
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          have hc1 := congrArg Fin.val (hinj h3) <;> have hc2 := congrArg Fin.val (hinj h4) <;>
          simp only [Fin.val_castSucc, Fin.val_succ] at hc1 hc2
        · exact congrArg Sum.inr (Fin.ext (by omega))
        · exfalso; omega
        · exfalso; omega
        · exact congrArg Sum.inr (Fin.ext (by omega))

/-- Add an edge `eNew` between `u` and `v` to `G` (replacing any existing incidence of `eNew`). -/
def addEdge (G : Graph α β) (eNew : β) (u v : α) : Graph α β where
  vertexSet := insert u (insert v V(G))
  edgeSet := insert eNew E(G)
  IsLink e x y := (e ≠ eNew ∧ G.IsLink e x y) ∨ (e = eNew ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hl⟩ | ⟨rfl, hxy⟩
    · exact Or.inl ⟨hne, hl.symm⟩
    · exact Or.inr ⟨rfl, by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩⟩
  eq_or_eq_of_isLink_of_isLink {_ _ _ _ _} h₁ h₂ := by
    rcases h₁ with ⟨hne, hl₁⟩ | ⟨he1, hxy₁⟩ <;> rcases h₂ with ⟨hne₂, hl₂⟩ | ⟨he2, hxy₂⟩
    · exact G.eq_or_eq_of_isLink_of_isLink hl₁ hl₂
    · exact (hne he2).elim
    · exact (hne₂ he1).elim
    · rcases hxy₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp_all
  edge_mem_iff_exists_isLink e := by
    simp only [mem_insert_iff]
    by_cases he : e = eNew
    · subst he; simp only [true_or, ne_eq, not_true_eq_false, false_and, false_or, true_iff]
      exact ⟨u, v, trivial, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [he, false_or, ne_eq, not_false_eq_true, true_and, false_and, or_false]
      exact G.edge_mem_iff_exists_isLink e
  left_mem_of_isLink _ _ _ h := by
    rcases h with ⟨_, hl⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact Or.inr (Or.inr hl.left_mem)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- The vertex set of `G.addEdge eNew u v`. -/
@[simp]
theorem vertexSet_addEdge (G : Graph α β) (eNew : β) (u v : α) :
    V(G.addEdge eNew u v) = insert u (insert v V(G)) := rfl

/-- When `u, v ∈ V(G)`, adding an edge between `u` and `v` preserves the vertex set. -/
theorem vertexSet_addEdge_of_mem {G : Graph α β} (eNew : β) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    V(G.addEdge eNew u v) = V(G) := by
  simp [insert_eq_of_mem hu, insert_eq_of_mem hv]

/-- The edge set of `G.addEdge eNew u v` is `insert eNew E(G)`. -/
@[simp]
theorem edgeSet_addEdge (G : Graph α β) (eNew : β) (u v : α) :
    E(G.addEdge eNew u v) = insert eNew E(G) := rfl

/-- Link characterization of `Graph.addEdge`. -/
@[simp]
theorem isLink_addEdge_iff (G : Graph α β) (eNew : β) (u v : α) (e : β) (x y : α) :
    (G.addEdge eNew u v).IsLink e x y ↔
      (e ≠ eNew ∧ G.IsLink e x y) ∨ (e = eNew ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := Iff.rfl

/-- Adding a fresh edge `eNew ∉ E(G)` between distinct non-adjacent vertices `u, v` of a simple
multigraph `G` yields a simple multigraph. -/
theorem addEdge_simple (hS : G.Simple) {eNew : β} (_heNew : eNew ∉ E(G)) {u v : α}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G.addEdge eNew u v).Simple where
  toLoopless := ⟨fun e x h ↦ by
    rw [← isLink_self_iff, isLink_addEdge_iff] at h
    rcases h with ⟨_, hl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hS.not_isLoopAt e x hl
    · exact huv rfl
    · exact huv rfl⟩
  eq_of_isLink e₁ e₂ x y h₁ h₂ := by
    rw [isLink_addEdge_iff] at h₁ h₂
    rcases h₁ with ⟨_, hl₁⟩ | ⟨rfl, hxy₁⟩ <;> rcases h₂ with ⟨_, hl₂⟩ | ⟨rfl, hxy₂⟩
    · exact hS.eq_of_isLink hl₁ hl₂
    · exfalso; rcases hxy₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj ⟨e₁, hl₁⟩
      · exact hnadj ⟨e₁, hl₁.symm⟩
    · exfalso; rcases hxy₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj ⟨e₂, hl₂⟩
      · exact hnadj ⟨e₂, hl₂.symm⟩
    · rfl

/-- Add a fresh apex vertex `none` adjacent to every vertex in `S` via fresh edges
`Sum.inr ⟨w, hw⟩`. -/
def addApexVertex (G : Graph α β) (S : Set α) : Graph (Option α) (β ⊕ S) where
  vertexSet := insert none (some '' (V(G) ∪ S))
  edgeSet := (Sum.inl '' E(G)) ∪ Set.range Sum.inr
  IsLink e x y := match e with
    | Sum.inl f => ∃ u v, G.IsLink f u v ∧ x = some u ∧ y = some v
    | Sum.inr w => (x = none ∧ y = some w.1) ∨ (x = some w.1 ∧ y = none)
  isLink_symm e _ := by
    cases e with
    | inl f => exact { symm := fun _ _ ⟨u, v, hl, hx, hy⟩ ↦ ⟨v, u, hl.symm, hy, hx⟩ }
    | inr w => exact { symm := fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] }
  eq_or_eq_of_isLink_of_isLink {e _ _ _ _} h₁ h₂ := by
    cases e with
    | inl f =>
      rcases h₁ with ⟨u₁, v₁, hl₁, hx1, hy1⟩; rcases h₂ with ⟨u₂, v₂, hl₂, hx2, hy2⟩
      rcases G.eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with rfl | rfl
      · exact Or.inl (hx1.trans hx2.symm)
      · exact Or.inr (hx1.trans hy2.symm)
    | inr w =>
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp_all
  edge_mem_iff_exists_isLink e := by
    cases e with
    | inl f =>
      simp only [mem_union, mem_image, Sum.inl.injEq, exists_eq_right, mem_range,
        reduceCtorEq, exists_false, or_false]
      refine ⟨fun hf ↦ ?_, fun ⟨_, _, _, _, hl, _, _⟩ ↦ hl.edge_mem⟩
      obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet hf
      exact ⟨some u, some v, u, v, hl, rfl, rfl⟩
    | inr w =>
      simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, mem_range,
        Sum.inr.injEq, exists_eq, or_true, true_iff]
      exact ⟨none, some w.1, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink e _ _ h := by
    cases e with
    | inl f => rcases h with ⟨u, _, hl, rfl, _⟩; exact Or.inr ⟨u, Or.inl hl.left_mem, rfl⟩
    | inr w =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w.1, Or.inr w.2, rfl⟩

/-- The vertex set of `G.addApexVertex S`. -/
@[simp]
theorem vertexSet_addApexVertex (G : Graph α β) (S : Set α) :
    V(G.addApexVertex S) = insert none (some '' (V(G) ∪ S)) := rfl

/-- When `S ⊆ V(G)`, adding an apex vertex adds only `none` to `some '' V(G)`. -/
theorem vertexSet_addApexVertex_of_subset {G : Graph α β} {S : Set α} (hS : S ⊆ V(G)) :
    V(G.addApexVertex S) = insert none (some '' V(G)) := by
  simp [union_eq_left.mpr hS]

/-- The edge set of `G.addApexVertex S`. -/
@[simp]
theorem edgeSet_addApexVertex (G : Graph α β) (S : Set α) :
    E(G.addApexVertex S) = (Sum.inl '' E(G)) ∪ Set.range Sum.inr := rfl

/-- Link characterization of `Graph.addApexVertex`. -/
@[simp]
theorem isLink_addApexVertex_iff (G : Graph α β) (S : Set α) (e : β ⊕ S) (x y : Option α) :
    (G.addApexVertex S).IsLink e x y ↔
      match e with
      | Sum.inl f => ∃ u v, G.IsLink f u v ∧ x = some u ∧ y = some v
      | Sum.inr w => (x = none ∧ y = some w.1) ∨ (x = some w.1 ∧ y = none) := Iff.rfl

/-- Adding an apex vertex to a simple multigraph `G` always yields a simple multigraph. -/
theorem addApexVertex_simple (hS : G.Simple) (S : Set α) : (G.addApexVertex S).Simple where
  toLoopless := ⟨fun e _ h ↦ by
    rw [← isLink_self_iff, isLink_addApexVertex_iff] at h
    cases e with
    | inl f =>
      rcases h with ⟨u, _, hl, rfl, hEq⟩
      exact hS.not_isLoopAt f u (Option.some.inj hEq ▸ hl)
    | inr w =>
      rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp at h2⟩
  eq_of_isLink e₁ e₂ x y h₁ h₂ := by
    rw [isLink_addApexVertex_iff] at h₁ h₂
    cases e₁ with
    | inl f₁ => cases e₂ with
      | inl f₂ =>
        rcases h₁ with ⟨u₁, v₁, hl₁, hx1, hy1⟩; rcases h₂ with ⟨u₂, v₂, hl₂, hx2, hy2⟩
        obtain rfl : u₁ = u₂ := Option.some.inj (hx1.symm.trans hx2)
        obtain rfl : v₁ = v₂ := Option.some.inj (hy1.symm.trans hy2)
        exact congrArg Sum.inl (hS.eq_of_isLink hl₁ hl₂)
      | inr w₂ =>
        rcases h₁ with ⟨_, _, _, rfl, _⟩
        rcases h₂ with ⟨h3, _⟩ | ⟨_, h4⟩ <;> simp_all
    | inr w₁ => cases e₂ with
      | inl f₂ =>
        rcases h₂ with ⟨_, _, _, rfl, _⟩
        rcases h₁ with ⟨h3, _⟩ | ⟨_, h4⟩ <;> simp_all
      | inr w₂ =>
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact congrArg Sum.inr (Subtype.ext (Option.some.inj h4))
        · simp at h3
        · simp at h3
        · exact congrArg Sum.inr (Subtype.ext (Option.some.inj h3))

end GraphOperations

/-! ### 4. Compiled 0-Axiom Positive and Negative Witnesses -/

section Witnesses

private lemma ncard_contractProj_pair_le_two {α β : Type*} (G : Graph α β)
    [Finite V(G)] (hV : V(G).ncard = 4) (hS : G.Simple) {e f : β} (hef : e ≠ f)
    {u₁ v₁ u₂ v₂ : α} (he : G.IsLink e u₁ v₁) (hf : G.IsLink f u₂ v₂) :
    (G.contractProj {e, f} '' V(G)).ncard ≤ 2 := by
  let _ := hS.toLoopless
  let p := G.contractProj {e, f}
  have hp₁ : p u₁ = p v₁ :=
    (G.contractProj_eq_iff_reachable_restrict he.left_mem).mpr (IsLink.reachable ⟨Or.inl rfl, he⟩)
  have hp₂ : p u₂ = p v₂ :=
    (G.contractProj_eq_iff_reachable_restrict hf.left_mem).mpr (IsLink.reachable ⟨Or.inr rfl, hf⟩)
  have hmerge : ∀ b c : α, b ∈ V(G) → c ∈ V(G) → b ≠ c →
      p b ∈ p '' (V(G) \ {b, c}) → p c ∈ p '' (V(G) \ {b, c}) → (p '' V(G)).ncard ≤ 2 := by
    intro b c hbV hcV hbc hpb hpc
    have hsub : p '' V(G) ⊆ p '' (V(G) \ {b, c}) := by
      rintro _ ⟨x, hxV, rfl⟩
      by_cases hxb : x = b
      · exact hxb ▸ hpb
      · by_cases hxc : x = c
        · exact hxc ▸ hpc
        · exact ⟨x, ⟨hxV, by simp [hxb, hxc]⟩, rfl⟩
    have hfin : V(G).Finite := Set.toFinite V(G)
    have hnc : (V(G) \ {b, c}).ncard = 2 := by
      have h1 := Set.ncard_sdiff (pair_subset hbV hcV)
      rw [Set.ncard_pair hbc, hV] at h1; omega
    exact ((Set.ncard_le_ncard hsub (hfin.sdiff.image p)).trans
      (Set.ncard_image_le hfin.sdiff)).trans_eq hnc
  by_cases h1 : u₁ = u₂
  · subst h1; exact hmerge v₁ v₂ he.right_mem hf.right_mem
      (fun h ↦ hef (hS.eq_of_isLink he (h ▸ hf)))
      ⟨u₁, ⟨he.left_mem, by simp [he.ne, hf.ne]⟩, hp₁⟩
      ⟨u₁, ⟨he.left_mem, by simp [he.ne, hf.ne]⟩, hp₂⟩
  · by_cases h2 : u₁ = v₂
    · subst h2; exact hmerge v₁ u₂ he.right_mem hf.left_mem
        (fun h ↦ hef (hS.eq_of_isLink he (h ▸ hf.symm)))
        ⟨u₁, ⟨he.left_mem, by simp [he.ne, hf.ne.symm]⟩, hp₁⟩
        ⟨u₁, ⟨he.left_mem, by simp [he.ne, hf.ne.symm]⟩, hp₂.symm⟩
    · by_cases h3 : v₁ = u₂
      · subst h3; exact hmerge u₁ v₂ he.left_mem hf.right_mem
          (fun h ↦ hef (hS.eq_of_isLink he.symm (h ▸ hf)))
          ⟨v₁, ⟨he.right_mem, by simp [he.ne.symm, hf.ne]⟩, hp₁.symm⟩
          ⟨v₁, ⟨he.right_mem, by simp [he.ne.symm, hf.ne]⟩, hp₂⟩
      · by_cases h4 : v₁ = v₂
        · subst h4; exact hmerge u₁ u₂ he.left_mem hf.left_mem
            (fun h ↦ hef (hS.eq_of_isLink he.symm (h ▸ hf.symm)))
            ⟨v₁, ⟨he.right_mem, by simp [he.ne.symm, hf.ne.symm]⟩, hp₁.symm⟩
            ⟨v₁, ⟨he.right_mem, by simp [he.ne.symm, hf.ne.symm]⟩, hp₂.symm⟩
        · exact hmerge v₁ v₂ he.right_mem hf.right_mem h4
            ⟨u₁, ⟨he.left_mem, by simp [he.ne, h2]⟩, hp₁⟩
            ⟨u₂, ⟨hf.left_mem, by simp [Ne.symm h3, hf.ne]⟩, hp₂⟩

/-- `K_4 = Graph.wheelGraph 3 le_rfl` is simple. -/
theorem wheelGraph_three_simple : (wheelGraph 3 le_rfl).Simple :=
  wheelGraph_simple 3 le_rfl

/-- `K_4 = Graph.wheelGraph 3 le_rfl` is `3`-vertex-connected. -/
theorem wheelGraph_three_isVertexConnected_three : (wheelGraph 3 le_rfl).IsVertexConnected 3 :=
  wheelGraph_isVertexConnected_three 3 le_rfl

/-- `K_4 = Graph.wheelGraph 3 le_rfl` has no detachable pair. -/
theorem wheelGraph_three_not_hasDetachablePair : ¬ (wheelGraph 3 le_rfl).hasDetachablePair := by
  classical
  rintro ⟨e, f, he, hf, hef, hdc⟩
  have hK4V : V(wheelGraph 3 le_rfl).ncard = 4 := by
    rw [vertexSet_wheelGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_fin]
  rcases hdc with ⟨hS, h3⟩ | ⟨_, h3⟩
  · have h3c : ((wheelGraph 3 le_rfl).deleteEdges {e, f}).IsThreeConnSimple :=
      ⟨hS, by rw [vertexSet_deleteEdges]; exact le_of_eq hK4V.symm, h3⟩
    let _ := hS.toLoopless
    have hsum_deg : 12 ≤
        ∑ v : Option (Fin 3), ((wheelGraph 3 le_rfl).deleteEdges {e, f}).degree v :=
      calc 12 = ∑ _v : Option (Fin 3), 3 := by decide
        _ ≤ ∑ v : Option (Fin 3), ((wheelGraph 3 le_rfl).deleteEdges {e, f}).degree v :=
          Finset.sum_le_sum fun v _ ↦ h3c.three_le_degree (Set.mem_univ v)
    have hshake : ∑ v : Option (Fin 3), ((wheelGraph 3 le_rfl).deleteEdges {e, f}).degree v =
        ∑ g : Fin 6, if g ∈ E((wheelGraph 3 le_rfl).deleteEdges {e, f}) then 2 else 0 := by
      simp_rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def,
        Set.ncard_eq_toFinset_card']
      have h1 : ∀ v : Option (Fin 3),
          (((wheelGraph 3 le_rfl).deleteEdges {e, f}).incidenceSet v).toFinset.card =
            ∑ g : Fin 6, if ((wheelGraph 3 le_rfl).deleteEdges {e, f}).Inc g v then 1 else 0 :=
        fun v ↦ by rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext g; simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hg : g ∈ E((wheelGraph 3 le_rfl).deleteEdges {e, f})
      · simp only [hg, ↓reduceIte]
        obtain ⟨u, w, huw⟩ :=
          ((wheelGraph 3 le_rfl).deleteEdges {e, f}).exists_isLink_of_mem_edgeSet hg
        have hset : (Finset.univ.filter fun v ↦
            ((wheelGraph 3 le_rfl).deleteEdges {e, f}).Inc g v) = {u, w} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.eq_or_eq_of_isLink huw,
            fun h ↦ h.elim (fun h' ↦ h' ▸ huw.inc_left) (fun h' ↦ h' ▸ huw.inc_right)⟩
        rw [Finset.sum_boole, Nat.cast_id, hset, Finset.card_pair huw.ne]
      · simp only [hg, ↓reduceIte, Finset.sum_boole, Nat.cast_id, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        exact fun _ _ hinc ↦ hg hinc.edge_mem
    have hEcard : (Finset.univ.filter fun g : Fin 6 ↦
        g ∈ E((wheelGraph 3 le_rfl).deleteEdges {e, f})).card = 4 := by
      have hset : (Finset.univ.filter fun g : Fin 6 ↦
          g ∈ E((wheelGraph 3 le_rfl).deleteEdges {e, f})) = Finset.univ \ {e, f} := by
        ext g; simp [edgeSet_deleteEdges]
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({e, f} : Finset (Fin 6)))
      rw [hset]
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hef] at hsub
      omega
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
      hEcard] at hshake
    omega
  · have h4 := four_le_ncard_vertexSet_of_isVertexConnected h3
    rw [vertexSet_contractEdges] at h4
    obtain ⟨u₁, v₁, he₁⟩ := (wheelGraph 3 le_rfl).exists_isLink_of_mem_edgeSet he
    obtain ⟨u₂, v₂, hf₁⟩ := (wheelGraph 3 le_rfl).exists_isLink_of_mem_edgeSet hf
    have hle := ncard_contractProj_pair_le_two (wheelGraph 3 le_rfl) hK4V
      wheelGraph_three_simple hef he₁ hf₁
    omega

/-- `K_{3,5}` is simple. -/
theorem completeBipartite_three_five_simple : (completeBipartite (Fin 3) (Fin 5)).Simple :=
  completeBipartite_simple (Fin 3) (Fin 5)

/-- `K_{3,5}` is `3`-vertex-connected. -/
theorem completeBipartite_three_five_isVertexConnected_three :
    (completeBipartite (Fin 3) (Fin 5)).IsVertexConnected 3 :=
  completeBipartite_isVertexConnected_three
    (by rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
    (by rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)

end Witnesses

end Graph
