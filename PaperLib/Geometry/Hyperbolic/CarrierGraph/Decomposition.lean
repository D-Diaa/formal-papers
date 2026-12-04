module

public import PaperLib.Geometry.Hyperbolic.CarrierGraph.Covering

import Mathlib.Tactic.Group

/-!
# Stallings 2-Core Elevations and Single-Edge Bass–Serre Covering Decomposition

For a finite oriented multigraph `(G, orient)` and edge-holonomy assignment `hol : E → Γ`, we
prove (under standard Lean axioms) covering theorems for Stallings 2-core elevations and single-edge
additions:

1. **Stallings 2-core elevation stabilizer equality, uniqueness, and monotonicity**:
   - `compStabAux_twoCore_eq`: for any connected non-tree subgraph `H ≤ G`, every connected
     component `C'` of `liftGraphAux G orient hol H.twoCore` contained in a connected component
     `C` of `liftGraphAux G orient hol H` satisfies `compStabAux C' = compStabAux C`.
   - `twoCore_liftCompAux_unique_in` and `twoCore_liftCompAux_le_of_le`: uniqueness of the 2-core
     component inside `C` and monotonicity under `H₁ ≤ H₂ ≤ G`.
2. **Single-edge Bass–Serre covering decomposition (`singleEdge_liftCompAux_decomp`)**:
   when `Z ≤ G` is connected, `Y ≤s Z`, `E(Z) = insert e E(Y)`, `e ∉ E(Y)`, and `Z.IsLink e u v`
   with `u ∈ V(W₁)`, `v ∈ V(W₂)` for components `W₁, W₂` of `Y`:
   - Lifts `e` to `(δ, e) ∈ E(C_Z)` with orientation `rev` linking `C₁ ≤ C_Z` and `C₂ ≤ C_Z`;
   - Covers `C_Z` by `compStabAux C_Z`-translates of `C₁`, `C₂`, and `(δ, e)` (giving both the
     2-core covering when `e ∈ E(Z.twoCore)` and the `C₁`-stabilizer covering when
     `¬ W₁.IsTree ∧ W₂.IsTree`);
   - Computes `compStabAux C_Z = compStabAux C₁ ⊔ compStabAux C₂` when `W₁ ≠ W₂` (amalgamated
     product generation) and `compStabAux C_Z = compStabAux C₁ ⊔ Subgroup.zpowers g` with
     `smulLiftAux g C₁ = C₂` when `W₁ = W₂` (HNN generation).

## Main declarations

* `TauCeti.twoCore_connected_of_not_isTree`
* `TauCeti.compStabAux_twoCore_eq`, `TauCeti.twoCore_liftCompAux_unique_in`,
  `TauCeti.twoCore_liftCompAux_le_of_le`
* `TauCeti.singleEdge_liftCompAux_decomp`
-/

@[expose] public section

open Set
open scoped Graph

namespace TauCeti

section Decomposition

variable {Γ V E : Type*} [Group Γ]

/-! ### 1. Stallings 2-Core Elevations -/

/-- Every finite connected non-tree multigraph has a connected Stallings 2-core. -/
theorem twoCore_connected_of_not_isTree [Finite V] {H : Graph V E}
    (hconn : H.Connected) (hnt : ¬ H.IsTree) : H.twoCore.Connected := by
  have hnf : ¬ H.IsForest := fun hF ↦ hnt ((Graph.isTree_def H).mpr ⟨hconn, hF⟩)
  have : Finite V(H) := Set.Finite.to_subtype (Set.toFinite V(H))
  have hne : V(H.twoCore).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt Graph.vertexSet_twoCore_eq_empty_iff_isForest.mp hnf)
  exact hconn.twoCore_connected hne

private theorem exists_inc_of_two_le_eDegree_aux {K : Graph V E} {v : V}
    (h : 2 ≤ K.eDegree v) : ∃ e, K.Inc e v := by
  by_contra hno
  push Not at hno
  have hinc_empty : K.incidenceSet v = ∅ := Set.eq_empty_of_forall_notMem hno
  have hloop_empty : K.loopSet v = ∅ :=
    Set.eq_empty_of_subset (K.loopSet_subset_incidenceSet v) hinc_empty
  rw [Graph.eDegree_def, hinc_empty, hloop_empty, Set.encard_empty, add_zero] at h
  exact absurd h (by decide)

/-- Deleting all edges of `H.twoCore` from a finite multigraph `H` yields a forest. -/
private theorem isForest_deleteEdges_twoCore [Finite V] (H : Graph V E) :
    (H.deleteEdges E(H.twoCore)).IsForest := by
  by_contra hnf
  let D := H.deleteEdges E(H.twoCore)
  have : Finite V(D) := Set.Finite.to_subtype (Set.toFinite _)
  have hne : V(D.twoCore).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt Graph.vertexSet_twoCore_eq_empty_iff_isForest.mp hnf)
  obtain ⟨v, hv⟩ := hne
  have hdeg : 2 ≤ D.twoCore.eDegree v := D.two_le_eDegree_twoCore hv
  have hle_H : D.twoCore ≤ H := D.twoCore_le.trans Graph.deleteEdges_le
  have hle_core : D.twoCore ≤ H.twoCore :=
    Graph.le_twoCore_of_two_le_eDegree hle_H fun _ hw ↦ D.two_le_eDegree_twoCore hw
  obtain ⟨e, he_inc⟩ := exists_inc_of_two_le_eDegree_aux hdeg
  have he_del : e ∈ E(D) := D.twoCore_le.edgeSet_mono he_inc.edge_mem
  have he_core : e ∈ E(H.twoCore) := hle_core.edgeSet_mono he_inc.edge_mem
  rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff] at he_del
  exact he_del.2 he_core

/-- No two distinct vertices of `H.twoCore` are reachable in `H.deleteEdges E(H.twoCore)`. -/
private theorem eq_of_mem_twoCore_of_reachable_deleteEdges {H : Graph V E}
    {x y : V} (hx : x ∈ V(H.twoCore)) (hy : y ∈ V(H.twoCore))
    (hreach : (H.deleteEdges E(H.twoCore)).Reachable x y) : x = y := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  cases p with
  | nil => rfl
  | @cons _ z _ e hlink p' =>
    exfalso
    have hpH : ((Graph.Walk.cons e hlink p').mapLe Graph.deleteEdges_le).IsPath :=
      hp.mapLe Graph.deleteEdges_le
    have he_core : e ∈ E(H.twoCore) := (hpH.subset_twoCore hx hy).2 e (by simp)
    have he_del : e ∈ E(H.deleteEdges E(H.twoCore)) := hlink.edge_mem
    rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff] at he_del
    exact he_del.2 he_core

/-- Initial segment of a walk in `liftGraphAux G orient hol H` ending at `q`
(`q.2 ∈ V(H.twoCore)`) that stops at the first vertex lying above `V(H.twoCore)` and uses no
edges of `E(H.twoCore)`. -/
private theorem exists_prefix_to_twoCore {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {r q : Γ × V} (w : (liftGraphAux G orient hol H).Walk r q) (hq : q.2 ∈ V(H.twoCore)) :
    ∃ (b : Γ × V) (u : (liftGraphAux G orient hol H).Walk r b)
      (v : (liftGraphAux G orient hol H).Walk b q),
      w = u.append v ∧ b.2 ∈ V(H.twoCore) ∧ ∀ ge ∈ u.edges, ge.2 ∉ E(H.twoCore) := by
  induction w with
  | @nil r => exact ⟨r, .nil, .nil, by simp, hq, by simp⟩
  | @cons r s q ge hlink w' ih =>
    by_cases hr : r.2 ∈ V(H.twoCore)
    · exact ⟨r, .nil, .cons ge hlink w', by simp, hr, by simp⟩
    · have hge_not : ge.2 ∉ E(H.twoCore) := fun hcore ↦
        hr (((H.twoCore_le.isLink_iff hcore).mpr (projLinkAux hlink)).left_mem)
      obtain ⟨b, u', v', hw', hb, hu'⟩ := ih hq
      refine ⟨b, .cons ge hlink u', v', by simp [hw'], hb, fun f hf ↦ ?_⟩
      simp only [Graph.Walk.edges_cons, List.mem_cons] at hf
      exact hf.elim (fun h ↦ h ▸ hge_not) (hu' f)

/-- Every path in `liftGraphAux G orient hol H` whose endpoints both lie above `V(H.twoCore)`
traverses only edges above `E(H.twoCore)`. -/
private theorem isPath_liftGraph_edges_mem_twoCore [Finite V] {G H : Graph V E}
    {orient : G.Orientation} {hol : E → Γ} (hHG : H ≤ G)
    {p q : Γ × V} (w : (liftGraphAux G orient hol H).Walk p q) (hw : w.IsPath)
    (hp : p.2 ∈ V(H.twoCore)) (hq : q.2 ∈ V(H.twoCore)) :
    ∀ ge ∈ w.edges, ge.2 ∈ E(H.twoCore) := by
  let F := H.deleteEdges E(H.twoCore)
  have hF_forest : F.IsForest := isForest_deleteEdges_twoCore H
  induction w with
  | nil => simp
  | @cons p r q ge₀ hlink₀ w' ih =>
    obtain ⟨hw'path, _⟩ := (Graph.Walk.isPath_cons ge₀ hlink₀ w').mp hw
    by_cases hge₀ : ge₀.2 ∈ E(H.twoCore)
    · have hr : r.2 ∈ V(H.twoCore) :=
        ((H.twoCore_le.isLink_iff hge₀).mpr (projLinkAux hlink₀)).right_mem
      intro ge hge
      simp only [Graph.Walk.edges_cons, List.mem_cons] at hge
      exact hge.elim (fun h ↦ h ▸ hge₀) (ih hw'path hr hq ge)
    · exfalso
      obtain ⟨b, u', v', hw'_eq, hb_core, hu'_not⟩ := exists_prefix_to_twoCore w' hq
      let u : (liftGraphAux G orient hol H).Walk p b := .cons ge₀ hlink₀ u'
      have hu_path : u.IsPath := by
        have hnodup := hw.support_nodup
        have hw_eq : Graph.Walk.cons ge₀ hlink₀ w' = u.append v' := by simp [u, hw'_eq]
        rw [hw_eq, Graph.Walk.support_append] at hnodup
        exact (Graph.Walk.isPath_def u).mpr hnodup.of_append_left
      have hu_edges_F : ∀ ge ∈ u.edges, ge ∈ E(liftGraphAux G orient hol F) := fun ge hge ↦ by
        have hgeH : ge.2 ∈ E(H) :=
          (mem_edgeSet_liftGraphAux_of_le hHG).mp (u.edges_subset_edgeSet hge)
        have hnot : ge.2 ∉ E(H.twoCore) := by
          simp only [u, Graph.Walk.edges_cons, List.mem_cons] at hge
          exact hge.elim (fun h ↦ h ▸ hge₀) (hu'_not ge)
        exact (mem_edgeSet_liftGraphAux_of_le (Graph.deleteEdges_le.trans hHG)).mpr
          (by rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff]; exact ⟨hgeH, hnot⟩)
      let uF := u.transfer (liftGraphAux_mono (Graph.deleteEdges_le : F ≤ H)) hu_edges_F
      have hpF : p.2 ∈ V(F) := by
        rw [Graph.vertexSet_deleteEdges]; exact H.twoCore_le.vertexSet_mono hp
      let T := (F.connectedComponentOf p.2 hpF).1
      have hT_comp : T.IsConnectedComponentOf F := (F.connectedComponentOf p.2 hpF).2
      have hT_tree : T.IsTree :=
        (Graph.isTree_def T).mpr ⟨hT_comp.connected, hF_forest.anti hT_comp.le⟩
      have huF_T : ∀ ge ∈ uF.edges, ge ∈ E(liftGraphAux G orient hol T) := fun ge hge ↦ by
        have hge2 : ge.2 ∈ (projWalkAux uF).edges := by
          rw [edges_projWalkAux]; exact List.mem_map_of_mem hge
        obtain ⟨a, c, hac⟩ := Graph.exists_isLink_of_mem_edgeSet
          ((projWalkAux uF).edges_subset_edgeSet hge2)
        have ha_supp := (projWalkAux uF).mem_support_of_isLink_of_mem_edges hac hge2
        obtain ⟨w₁, _, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp ha_supp
        have haT : a ∈ V(T) := hT_comp.isClosedSubgraph.mem_vertexSet_of_reachable
          (Graph.mem_vertexSet_connectedComponentOf_self (G := F) hpF) (w₁.reachable hpF)
        exact (mem_edgeSet_liftGraphAux_of_le
          (hT_comp.le.trans (Graph.deleteEdges_le.trans hHG))).mpr
          (hT_comp.isClosedSubgraph.closed hac.inc_left haT)
      let uT := uF.transfer (liftGraphAux_mono hT_comp.le) huF_T
      have hpLT : p ∈ V(liftGraphAux G orient hol T) :=
        Graph.mem_vertexSet_connectedComponentOf_self (G := F) hpF
      let C_T := ((liftGraphAux G orient hol T).connectedComponentOf p hpLT).1
      have hCT : C_T.IsConnectedComponentOf (liftGraphAux G orient hol T) :=
        ((liftGraphAux G orient hol T).connectedComponentOf p hpLT).2
      have hp_CT : p ∈ V(C_T) :=
        Graph.mem_vertexSet_connectedComponentOf_self (G := liftGraphAux G orient hol T) hpLT
      have hb_CT : b ∈ V(C_T) :=
        hCT.isClosedSubgraph.mem_vertexSet_of_reachable hp_CT (uT.reachable hpLT)
      have hpb_eq2 : p.2 = b.2 := eq_of_mem_twoCore_of_reachable_deleteEdges hp hb_core
        ((projWalkAux uF).reachable hpF)
      have hpb_eq : p = b := (tree_liftCompAux_props hT_tree hCT).2.1 hp_CT hb_CT hpb_eq2
      subst hpb_eq
      exact ((Graph.Walk.isPath_cons ge₀ hlink₀ u').mp hu_path).2 u'.end_mem_support

/-- Stabilizer equality for Stallings 2-core elevations: for any subgraph `H ≤ G`, every connected
component `C'` of `liftGraphAux H.twoCore` inside a connected component `C` of `liftGraphAux H`
has `compStabAux C' = compStabAux C`. -/
theorem compStabAux_twoCore_eq [Finite V] {G H : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} (hHG : H ≤ G) {C C' : Graph (Γ × V) (Γ × E)}
    (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H))
    (hC' : C'.IsConnectedComponentOf (liftGraphAux G orient hol H.twoCore))
    (hle : C' ≤ C) :
    compStabAux C' = compStabAux C := by
  obtain ⟨q₀, hq₀⟩ := hC'.nonempty
  have hq₀_C : q₀ ∈ V(C) := hle.vertexSet_mono hq₀
  have hq₀_core : q₀.2 ∈ V(H.twoCore) := hC'.le.vertexSet_mono hq₀
  obtain ⟨hC₀, _, hstab_le⟩ := liftCompAux_subset_of_mem (G := G) (orient := orient) (hol := hol)
    H.twoCore_le hC hq₀_C hq₀_core
  have hC'_eq : C' = ((liftGraphAux G orient hol H.twoCore).connectedComponentOf q₀ hq₀_core).1 :=
    hC'.eq_of_mem_of_mem hC₀ hq₀
      (Graph.mem_vertexSet_connectedComponentOf_self
        (G := liftGraphAux G orient hol H.twoCore) hq₀_core)
  apply le_antisymm (hC'_eq ▸ hstab_le)
  intro g hg
  have hg_q₀_C : (g * q₀.1, q₀.2) ∈ V(C) := (mem_compStabAux.mp hg q₀).mp hq₀_C
  obtain ⟨w, hw⟩ := (hC.connected.reachable hq₀_C hg_q₀_C).exists_isPath
  let wL := w.mapLe hC.le
  have hwL_edges := isPath_liftGraph_edges_mem_twoCore hHG wL (hw.mapLe hC.le) hq₀_core hq₀_core
  have hwL_core : ∀ ge ∈ wL.edges, ge ∈ E(liftGraphAux G orient hol H.twoCore) := fun ge hge ↦
    (mem_edgeSet_liftGraphAux_of_le (H.twoCore_le.trans hHG)).mpr (hwL_edges ge hge)
  let w_core := wL.transfer (liftGraphAux_mono H.twoCore_le) hwL_core
  have hg_q₀_C' : (g * q₀.1, q₀.2) ∈ V(C') :=
    hC'.isClosedSubgraph.mem_vertexSet_of_reachable hq₀ (w_core.reachable hq₀_core)
  have hmul : (g * q₀.1) * q₀.1⁻¹ ∈ compStabAux C' :=
    (fiber_mem_compStabAux hC' hq₀).mp hg_q₀_C'
  simpa [mul_assoc] using hmul

/-- Uniqueness of the Stallings 2-core component elevation inside any connected-component elevation
`C` of a connected non-tree subgraph `H ≤ G`. -/
theorem twoCore_liftCompAux_unique_in [Finite V] {G H : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} (hHG : H ≤ G) (hconn : H.Connected) (hnt : ¬ H.IsTree)
    {C C₁ C₂ : Graph (Γ × V) (Γ × E)}
    (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H))
    (hC₁ : C₁.IsConnectedComponentOf (liftGraphAux G orient hol H.twoCore))
    (hC₂ : C₂.IsConnectedComponentOf (liftGraphAux G orient hol H.twoCore))
    (hle₁ : C₁ ≤ C) (hle₂ : C₂ ≤ C) : C₁ = C₂ := by
  have hcore_conn : H.twoCore.Connected := twoCore_connected_of_not_isTree hconn hnt
  obtain ⟨γ, hγ_eq⟩ := liftCompAux_transitive (H.twoCore_le.trans hHG) hcore_conn hC₁ hC₂
  obtain ⟨p, hp₁⟩ := hC₁.nonempty
  have hp_smul : (γ * p.1, p.2) ∈ V(smulLiftAux γ C) := by
    simpa [mul_assoc] using hle₁.vertexSet_mono hp₁
  have hp_C : (γ * p.1, p.2) ∈ V(C) :=
    hle₂.vertexSet_mono
      (hγ_eq ▸ (by simpa [mul_assoc] using hp₁ : (γ * p.1, p.2) ∈ V(smulLiftAux γ C₁)))
  have hγC : smulLiftAux γ C = C :=
    liftCompAux_disjoint_or_eq hC γ ⟨(γ * p.1, p.2), hp_smul, hp_C⟩
  have hγ_stab : γ ∈ compStabAux C₁ := by
    rw [compStabAux_twoCore_eq hHG hC hC₁ hle₁,
      mem_compStabAux_iff_smulLiftAux_eq hC.isInducedSubgraph]
    exact hγC
  exact ((mem_compStabAux_iff_smulLiftAux_eq hC₁.isInducedSubgraph).mp hγ_stab).symm.trans hγ_eq

/-- Monotonicity of Stallings 2-core component elevations under `H₁ ≤ H₂ ≤ G`. -/
theorem twoCore_liftCompAux_le_of_le [Finite V] {G H₁ H₂ : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} (h12 : H₁ ≤ H₂) (h2G : H₂ ≤ G) (h1conn : H₁.Connected) (h2conn : H₂.Connected)
    (h1nt : ¬ H₁.IsTree) {C₂ C₁' C₂' : Graph (Γ × V) (Γ × E)}
    (hC₂ : C₂.IsConnectedComponentOf (liftGraphAux G orient hol H₂))
    (hC₁' : C₁'.IsConnectedComponentOf (liftGraphAux G orient hol H₁.twoCore))
    (hle₁ : C₁' ≤ C₂)
    (hC₂' : C₂'.IsConnectedComponentOf (liftGraphAux G orient hol H₂.twoCore))
    (hle₂ : C₂' ≤ C₂) : C₁' ≤ C₂' := by
  have h2nt : ¬ H₂.IsTree := fun hT ↦
    h1nt ((Graph.isTree_def H₁).mpr ⟨h1conn, hT.isForest.anti h12⟩)
  have hcore₁_conn : H₁.twoCore.Connected := twoCore_connected_of_not_isTree h1conn h1nt
  have hcore₂_conn : H₂.twoCore.Connected := twoCore_connected_of_not_isTree h2conn h2nt
  obtain ⟨C₁'', hC₁'', hle'', _⟩ := liftCompAux_subset_exists
    (Graph.twoCore_mono h12) (H₂.twoCore_le.trans h2G) hcore₂_conn hcore₁_conn hC₂'
  obtain ⟨γ, hγ_eq⟩ := liftCompAux_transitive (H₁.twoCore_le.trans (h12.trans h2G)) hcore₁_conn
    hC₁'' hC₁'
  obtain ⟨p, hp''⟩ := hC₁''.nonempty
  have hp_smul : (γ * p.1, p.2) ∈ V(smulLiftAux γ C₂) := by
    simpa [mul_assoc] using hle₂.vertexSet_mono (hle''.vertexSet_mono hp'')
  have hp_C₂ : (γ * p.1, p.2) ∈ V(C₂) :=
    hle₁.vertexSet_mono
      (hγ_eq ▸ (by simpa [mul_assoc] using hp'' : (γ * p.1, p.2) ∈ V(smulLiftAux γ C₁'')))
  have hγC₂ : smulLiftAux γ C₂ = C₂ :=
    liftCompAux_disjoint_or_eq hC₂ γ ⟨(γ * p.1, p.2), hp_smul, hp_C₂⟩
  have hγ_stab₂' : γ ∈ compStabAux C₂' := by
    rw [compStabAux_twoCore_eq h2G hC₂ hC₂' hle₂,
      mem_compStabAux_iff_smulLiftAux_eq hC₂.isInducedSubgraph]
    exact hγC₂
  have hγC₂' : smulLiftAux γ C₂' = C₂' :=
    (mem_compStabAux_iff_smulLiftAux_eq hC₂'.isInducedSubgraph).mp hγ_stab₂'
  rw [← hγ_eq, ← hγC₂']
  exact smulLiftAux_mono γ hle''

/-! ### 2. Single-Edge Bass–Serre Covering Decomposition -/

/-- Walk-propagation helper for single-edge covering decomposition: for any subgroup `K ≤ Γ`
containing `compStabAux C₁` together with either `compStabAux C₂` (`W₁ ≠ W₂`) or a transition
element `g ∈ K` satisfying `smulLiftAux g C₁ = C₂` (`W₁ = W₂`), every vertex of `C_Z` lies in a
`K`-translate of `V(C₁) ∪ V(C₂)` and every edge of `C_Z` lies in a `K`-translate of
`E(C₁) ∪ E(C₂) ∪ {(δ, e)}`. -/
private theorem singleEdge_walk_membership {G Y Z W₁ W₂ : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} {e : E} {u v : V}
    (hZG : Z ≤ G) (hYZ : Y ≤s Z) (hEZ : E(Z) = insert e E(Y))
    (hW₁ : W₁.IsConnectedComponentOf Y) (hW₂ : W₂.IsConnectedComponentOf Y)
    {C_Z C₁ C₂ : Graph (Γ × V) (Γ × E)} {δ : Γ} {p₀ q₀ : Γ × V}
    (hC_Z : C_Z.IsConnectedComponentOf (liftGraphAux G orient hol Z))
    (hC₁ : C₁.IsConnectedComponentOf (liftGraphAux G orient hol W₁))
    (hC₂ : C₂.IsConnectedComponentOf (liftGraphAux G orient hol W₂))
    (hlink₀ : C_Z.IsLink (δ, e) p₀ q₀) (hp₀ : p₀ ∈ V(C₁)) (hq₀ : q₀ ∈ V(C₂))
    (hp₀2 : p₀.2 = u) (hq₀2 : q₀.2 = v)
    {K : Subgroup Γ}
    (hK₁ : compStabAux C₁ ≤ K)
    (hK_step : (W₁ ≠ W₂ → compStabAux C₂ ≤ K) ∧
      (W₁ = W₂ → ∃ g ∈ K, smulLiftAux g C₁ = C₂)) :
    (∀ p ∈ V(C_Z), ∃ k ∈ K, p ∈ V(smulLiftAux k C₁) ∨ p ∈ V(smulLiftAux k C₂)) ∧
    (∀ ge ∈ E(C_Z), ∃ k ∈ K,
      ge ∈ E(smulLiftAux k C₁) ∨ ge ∈ E(smulLiftAux k C₂) ∨ ge = (k * δ, e)) := by
  have hlink_shift : ∀ (γ : Γ) (a b : Γ × V),
      (liftGraphAux G orient hol Z).IsLink (γ, e) a b →
      (a = ((γ * δ⁻¹) * p₀.1, p₀.2) ∧ b = ((γ * δ⁻¹) * q₀.1, q₀.2)) ∨
      (a = ((γ * δ⁻¹) * q₀.1, q₀.2) ∧ b = ((γ * δ⁻¹) * p₀.1, p₀.2)) := by
    intro γ a b hlab
    have hlink₀L : (liftGraphAux G orient hol Z).IsLink (δ, e) p₀ q₀ := hlink₀.mono hC_Z.le
    have hshift : (liftGraphAux G orient hol Z).IsLink (γ, e)
        ((γ * δ⁻¹) * p₀.1, p₀.2) ((γ * δ⁻¹) * q₀.1, q₀.2) := by
      rw [← smulLiftAux_liftGraphAux (γ * δ⁻¹) G orient hol Z, smulLiftAux_isLink]
      simpa [mul_assoc] using hlink₀L
    rcases hlab.eq_and_eq_or_eq_and_eq hshift with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hstep : ∀ {r s : Γ × V} {ge : Γ × E} {k : Γ}, k ∈ K →
      (r ∈ V(smulLiftAux k C₁) ∨ r ∈ V(smulLiftAux k C₂)) →
      C_Z.IsLink ge r s →
      (∃ k' ∈ K, s ∈ V(smulLiftAux k' C₁) ∨ s ∈ V(smulLiftAux k' C₂)) ∧
      (∃ k'' ∈ K, ge ∈ E(smulLiftAux k'' C₁) ∨ ge ∈ E(smulLiftAux k'' C₂) ∨ ge = (k'' * δ, e)) := by
    intro r s ge k hk hr hlink_rs
    have hlinkL : (liftGraphAux G orient hol Z).IsLink ge r s := hlink_rs.mono hC_Z.le
    by_cases hgee : ge.2 = e
    · cases ge with | mk γ e' =>
      dsimp only at hgee; subst hgee
      set k₀ := γ * δ⁻¹ with hk₀_def
      rcases hlink_shift γ r s hlinkL with ⟨hr_eq, hs_eq⟩ | ⟨hr_eq, hs_eq⟩
      · rw [← hk₀_def] at hr_eq hs_eq
        have hk₀_mem : k₀ ∈ K := by
          rcases hr with hr₁ | hr₂
          · rw [hr_eq, mem_vertexSet_smulLiftAux] at hr₁
            have hst : (k⁻¹ * (k₀ * p₀.1)) * p₀.1⁻¹ ∈ compStabAux C₁ :=
              (fiber_mem_compStabAux hC₁ hp₀).mp hr₁
            have hk1k0 : k⁻¹ * k₀ ∈ K := hK₁ (by simpa [mul_assoc] using hst)
            simpa [mul_assoc] using K.mul_mem hk hk1k0
          · have huW₁ : u ∈ V(W₁) := hp₀2 ▸ hC₁.le.vertexSet_mono hp₀
            have huW₂ : u ∈ V(W₂) := by
              have h2 : (k⁻¹ * r.1, r.2) ∈ V(liftGraphAux G orient hol W₂) :=
                hC₂.le.vertexSet_mono (mem_vertexSet_smulLiftAux.mp hr₂)
              have h3 : r.2 ∈ V(W₂) := h2
              rwa [hr_eq, hp₀2] at h3
            obtain ⟨g, hgK, hg_eq⟩ := hK_step.2 (hW₁.eq_of_mem_of_mem hW₂ huW₁ huW₂)
            have hr_kg : r ∈ V(smulLiftAux (k * g) C₁) := by
              rw [smulLiftAux_mul, hg_eq]; exact hr₂
            rw [hr_eq, mem_vertexSet_smulLiftAux] at hr_kg
            have hst : ((k * g)⁻¹ * (k₀ * p₀.1)) * p₀.1⁻¹ ∈ compStabAux C₁ :=
              (fiber_mem_compStabAux hC₁ hp₀).mp hr_kg
            have hkg_k0 : (k * g)⁻¹ * k₀ ∈ K := hK₁ (by simpa [mul_assoc] using hst)
            simpa [mul_assoc] using K.mul_mem (K.mul_mem hk hgK) hkg_k0
        have hs_mem : s ∈ V(smulLiftAux k₀ C₂) := by
          rw [hs_eq, mem_vertexSet_smulLiftAux, inv_mul_cancel_left]
          exact hq₀
        exact ⟨⟨k₀, hk₀_mem, Or.inr hs_mem⟩,
          ⟨k₀, hk₀_mem, Or.inr (Or.inr (by simp [hk₀_def]))⟩⟩
      · rw [← hk₀_def] at hr_eq hs_eq
        have hk₀_mem : k₀ ∈ K := by
          rcases hr with hr₁ | hr₂
          · have hvW₂ : v ∈ V(W₂) := hq₀2 ▸ hC₂.le.vertexSet_mono hq₀
            have hvW₁ : v ∈ V(W₁) := by
              have h2 : (k⁻¹ * r.1, r.2) ∈ V(liftGraphAux G orient hol W₁) :=
                hC₁.le.vertexSet_mono (mem_vertexSet_smulLiftAux.mp hr₁)
              have h3 : r.2 ∈ V(W₁) := h2
              rwa [hr_eq, hq₀2] at h3
            obtain ⟨g, hgK, hg_eq⟩ := hK_step.2 (hW₁.eq_of_mem_of_mem hW₂ hvW₁ hvW₂)
            have hq₀_g : (g⁻¹ * q₀.1, q₀.2) ∈ V(C₁) := by rw [← hg_eq] at hq₀; exact hq₀
            rw [hr_eq, mem_vertexSet_smulLiftAux] at hr₁
            have hst : (k⁻¹ * (k₀ * q₀.1)) * (g⁻¹ * q₀.1)⁻¹ ∈ compStabAux C₁ :=
              (fiber_mem_compStabAux hC₁ hq₀_g).mp hr₁
            have hrel : k⁻¹ * k₀ * g ∈ K := hK₁ (by
              have hEq : (k⁻¹ * (k₀ * q₀.1)) * (g⁻¹ * q₀.1)⁻¹ = k⁻¹ * k₀ * g := by group
              rwa [hEq] at hst)
            have hk0g : k₀ * g ∈ K := by simpa [mul_assoc] using K.mul_mem hk hrel
            simpa [mul_assoc] using K.mul_mem hk0g (K.inv_mem hgK)
          · by_cases hW12 : W₁ = W₂
            · obtain ⟨g, hgK, hg_eq⟩ := hK_step.2 hW12
              have hr_kg : r ∈ V(smulLiftAux (k * g) C₁) := by
                rw [smulLiftAux_mul, hg_eq]; exact hr₂
              have hq₀_g : (g⁻¹ * q₀.1, q₀.2) ∈ V(C₁) := by rw [← hg_eq] at hq₀; exact hq₀
              rw [hr_eq, mem_vertexSet_smulLiftAux] at hr_kg
              have hst : ((k * g)⁻¹ * (k₀ * q₀.1)) * (g⁻¹ * q₀.1)⁻¹ ∈ compStabAux C₁ :=
                (fiber_mem_compStabAux hC₁ hq₀_g).mp hr_kg
              have hrel : (k * g)⁻¹ * k₀ * g ∈ K := hK₁ (by
                have hEq : ((k * g)⁻¹ * (k₀ * q₀.1)) * (g⁻¹ * q₀.1)⁻¹ = (k * g)⁻¹ * k₀ * g := by
                  group
                rwa [hEq] at hst)
              have hk0g : k₀ * g ∈ K := by
                simpa [mul_assoc] using K.mul_mem (K.mul_mem hk hgK) hrel
              simpa [mul_assoc] using K.mul_mem hk0g (K.inv_mem hgK)
            · rw [hr_eq, mem_vertexSet_smulLiftAux] at hr₂
              have hst : (k⁻¹ * (k₀ * q₀.1)) * q₀.1⁻¹ ∈ compStabAux C₂ :=
                (fiber_mem_compStabAux hC₂ hq₀).mp hr₂
              have hk1k0 : k⁻¹ * k₀ ∈ K := (hK_step.1 hW12) (by simpa [mul_assoc] using hst)
              simpa [mul_assoc] using K.mul_mem hk hk1k0
        have hs_mem : s ∈ V(smulLiftAux k₀ C₁) := by
          rw [hs_eq, mem_vertexSet_smulLiftAux, inv_mul_cancel_left]
          exact hp₀
        exact ⟨⟨k₀, hk₀_mem, Or.inl hs_mem⟩,
          ⟨k₀, hk₀_mem, Or.inr (Or.inr (by simp [hk₀_def]))⟩⟩
    · have hgeZ : ge.2 ∈ E(Z) :=
        (mem_edgeSet_liftGraphAux_of_le hZG).mp hlinkL.edge_mem
      have hgeY : ge.2 ∈ E(Y) := by
        rw [hEZ, Set.mem_insert_iff] at hgeZ
        exact hgeZ.resolve_left hgee
      have hlinkLY : (liftGraphAux G orient hol Y).IsLink ge r s :=
        ((liftGraphAux_mono hYZ.le).isLink_iff
          ((mem_edgeSet_liftGraphAux_of_le (hYZ.le.trans hZG)).mpr hgeY)).mpr hlinkL
      have hlift_closed : ∀ {W : Graph V E}, W ≤c Y →
          liftGraphAux G orient hol W ≤c liftGraphAux G orient hol Y := fun {W} hWY ↦
        Graph.IsClosedSubgraph.mk' (liftGraphAux_mono hWY.le) fun f x ⟨y, hfxy⟩ hxW ↦
          (mem_edgeSet_liftGraphAux_of_le (hWY.le.trans (hYZ.le.trans hZG))).mpr
            (hWY.closed (projLinkAux hfxy).inc_left hxW)
      rcases hr with hr₁ | hr₂
      · have hC₁_cl : smulLiftAux k C₁ ≤c liftGraphAux G orient hol Y := by
          simpa only [smulLiftAux_liftGraphAux] using
            smulLiftAux_isClosedSubgraph k
              (hC₁.isClosedSubgraph.trans (hlift_closed hW₁.isClosedSubgraph))
        exact ⟨⟨k, hk, Or.inl ((hC₁_cl.mem_iff_of_isLink hlinkLY).mp hr₁)⟩,
          ⟨k, hk, Or.inl (hC₁_cl.closed hlinkLY.inc_left hr₁)⟩⟩
      · have hC₂_cl : smulLiftAux k C₂ ≤c liftGraphAux G orient hol Y := by
          simpa only [smulLiftAux_liftGraphAux] using
            smulLiftAux_isClosedSubgraph k
              (hC₂.isClosedSubgraph.trans (hlift_closed hW₂.isClosedSubgraph))
        exact ⟨⟨k, hk, Or.inr ((hC₂_cl.mem_iff_of_isLink hlinkLY).mp hr₂)⟩,
          ⟨k, hk, Or.inr (Or.inl (hC₂_cl.closed hlinkLY.inc_left hr₂))⟩⟩
  have hwalk : ∀ {a b : Γ × V}, C_Z.Walk a b →
      (∃ k ∈ K, a ∈ V(smulLiftAux k C₁) ∨ a ∈ V(smulLiftAux k C₂)) →
      (∃ k ∈ K, b ∈ V(smulLiftAux k C₁) ∨ b ∈ V(smulLiftAux k C₂)) := by
    intro a b w
    induction w with
    | nil => exact id
    | cons _ hlab _ ih =>
      rintro ⟨k, hk, ha⟩
      exact ih (hstep hk ha hlab).1
  have hverts : ∀ p ∈ V(C_Z), ∃ k ∈ K, p ∈ V(smulLiftAux k C₁) ∨ p ∈ V(smulLiftAux k C₂) :=
    fun p hp ↦ (hC_Z.connected.reachable hlink₀.left_mem hp).elim fun w ↦
      hwalk w ⟨1, K.one_mem, Or.inl (by simpa using hp₀)⟩
  refine ⟨hverts, fun ge hge ↦ ?_⟩
  obtain ⟨r, s, hlink_rs⟩ := Graph.exists_isLink_of_mem_edgeSet hge
  obtain ⟨k, hk, hr⟩ := hverts r hlink_rs.left_mem
  exact (hstep hk hr hlink_rs).2

/-- **Single-edge Bass–Serre covering decomposition**:
Given a finite connected subgraph `Z ≤ G`, a spanning subgraph `Y ≤s Z` with
`E(Z) = insert e E(Y)` and `e ∉ E(Y)`, a link `Z.IsLink e u v` with `u ∈ V(W₁)` and `v ∈ V(W₂)` for
connected components `W₁, W₂` of `Y`, and any connected-component elevation `C_Z` of `Z` in
`liftGraphAux G orient hol Z`, there exist a lifted edge `(δ, e) ∈ E(C_Z)`, an orientation flag
`rev : Bool`, and connected-component elevations `C₁` of `W₁` and `C₂` of `W₂` inside `C_Z`
satisfying all universal-cover elevation, covering, amalgamated-product, and HNN properties. -/
theorem singleEdge_liftCompAux_decomp [Finite V] {G Y Z W₁ W₂ : Graph V E}
    {orient : G.Orientation} {hol : E → Γ} {e : E} {u v : V}
    (hZG : Z ≤ G) (hZconn : Z.Connected) (hYZ : Y ≤s Z)
    (hEZ : E(Z) = insert e E(Y)) (hlink : Z.IsLink e u v)
    (hW₁ : W₁.IsConnectedComponentOf Y) (hW₂ : W₂.IsConnectedComponentOf Y)
    (hu : u ∈ V(W₁)) (hv : v ∈ V(W₂))
    {C_Z : Graph (Γ × V) (Γ × E)}
    (hC_Z : C_Z.IsConnectedComponentOf (liftGraphAux G orient hol Z)) :
    ∃ (δ : Γ) (rev : Bool) (C₁ C₂ : Graph (Γ × V) (Γ × E)),
      let heG : e ∈ E(G) := hZG.edgeSet_mono hlink.edge_mem
      let p₀ := orientedStartAux orient hol (δ, e) heG rev
      let q₀ := orientedEndAux orient hol (δ, e) heG rev
      (δ, e) ∈ E(C_Z) ∧
      C_Z.IsLink (δ, e) p₀ q₀ ∧
      C₁.IsConnectedComponentOf (liftGraphAux G orient hol W₁) ∧
      C₂.IsConnectedComponentOf (liftGraphAux G orient hol W₂) ∧
      C₁ ≤ C_Z ∧ C₂ ≤ C_Z ∧
      compStabAux C₁ ≤ compStabAux C_Z ∧ compStabAux C₂ ≤ compStabAux C_Z ∧
      p₀ ∈ V(C₁) ∧ q₀ ∈ V(C₂) ∧
      (∀ {C_Z'},
        C_Z'.IsConnectedComponentOf (liftGraphAux G orient hol Z.twoCore) →
        C_Z' ≤ C_Z → e ∈ E(Z.twoCore) →
        (δ, e) ∈ E(C_Z') ∧
        (∀ p ∈ V(C_Z), ∃ γ ∈ compStabAux C_Z,
          p ∈ V(smulLiftAux γ C₁) ∨ p ∈ V(smulLiftAux γ C₂)) ∧
        (∀ ge ∈ E(C_Z), ge ∈ E(C_Z') ∨ ∃ γ ∈ compStabAux C_Z,
          ge ∈ E(smulLiftAux γ C₁) ∨ ge ∈ E(smulLiftAux γ C₂))) ∧
      (¬ W₁.IsTree ∧ W₂.IsTree →
        compStabAux C₁ = compStabAux C_Z ∧
        (∀ p ∈ V(C_Z), p ∈ V(C₁) ∨ ∃ γ ∈ compStabAux C₁, p ∈ V(smulLiftAux γ C₂)) ∧
        (∀ ge ∈ E(C_Z), ge ∈ E(C₁) ∨ ∃ γ ∈ compStabAux C₁,
          ge = (γ * δ, e) ∨ ge ∈ E(smulLiftAux γ C₂))) ∧
      (W₁ ≠ W₂ → compStabAux C_Z = compStabAux C₁ ⊔ compStabAux C₂) ∧
      (W₁ = W₂ → ∃ g ∈ compStabAux C_Z,
        smulLiftAux g C₁ = C₂ ∧ compStabAux C_Z = compStabAux C₁ ⊔ Subgroup.zpowers g) := by
  have heG : e ∈ E(G) := hZG.edgeSet_mono hlink.edge_mem
  obtain ⟨γ_u, hγ_u⟩ := surjective_snd_liftCompAux hZG hZconn hC_Z hlink.left_mem
  obtain ⟨δ, γ_v, rev, hstart, hend, hlinkL⟩ := exists_step_liftGraphAux hZG hlink γ_u
  set p₀ := orientedStartAux orient hol (δ, e) heG rev
  set q₀ := orientedEndAux orient hol (δ, e) heG rev
  have hp₀_eq : p₀ = (γ_u, u) := hstart
  have hq₀_eq : q₀ = (γ_v, v) := hend
  have hp₀_CZ : p₀ ∈ V(C_Z) := hp₀_eq ▸ hγ_u
  have hlink_CZ : C_Z.IsLink (δ, e) p₀ q₀ :=
    (hC_Z.isClosedSubgraph.isLink_congr hp₀_CZ).mpr (hp₀_eq.symm ▸ hq₀_eq.symm ▸ hlinkL)
  have hq₀_CZ : q₀ ∈ V(C_Z) := hlink_CZ.right_mem
  have hW₁Z : W₁ ≤ Z := hW₁.le.trans hYZ.le
  have hW₂Z : W₂ ≤ Z := hW₂.le.trans hYZ.le
  have hp₀_W₁ : p₀.2 ∈ V(W₁) := by rw [hp₀_eq]; exact hu
  have hq₀_W₂ : q₀.2 ∈ V(W₂) := by rw [hq₀_eq]; exact hv
  obtain ⟨hC₁, hC₁_le, hstab₁⟩ := liftCompAux_subset_of_mem hW₁Z hC_Z hp₀_CZ hp₀_W₁
  obtain ⟨hC₂, hC₂_le, hstab₂⟩ := liftCompAux_subset_of_mem hW₂Z hC_Z hq₀_CZ hq₀_W₂
  let C₁ := ((liftGraphAux G orient hol W₁).connectedComponentOf p₀ hp₀_W₁).1
  let C₂ := ((liftGraphAux G orient hol W₂).connectedComponentOf q₀ hq₀_W₂).1
  have hp₀_C₁ : p₀ ∈ V(C₁) :=
    Graph.mem_vertexSet_connectedComponentOf_self (G := liftGraphAux G orient hol W₁) hp₀_W₁
  have hq₀_C₂ : q₀ ∈ V(C₂) :=
    Graph.mem_vertexSet_connectedComponentOf_self (G := liftGraphAux G orient hol W₂) hq₀_W₂
  have hp₀2 : p₀.2 = u := congrArg Prod.snd hp₀_eq
  have hq₀2 : q₀.2 = v := congrArg Prod.snd hq₀_eq
  have hhnn_aux : W₁ = W₂ → ∃ g ∈ compStabAux C_Z, smulLiftAux g C₁ = C₂ := by
    intro hW12
    have hC₁_W₂ : C₁.IsConnectedComponentOf (liftGraphAux G orient hol W₂) := hW12 ▸ hC₁
    obtain ⟨g, hg_eq⟩ := liftCompAux_transitive (hW₂Z.trans hZG) hW₂.connected hC₁_W₂ hC₂
    have hgp₀_smul : (g * p₀.1, p₀.2) ∈ V(smulLiftAux g C_Z) := by
      simpa [mul_assoc] using hp₀_CZ
    have hgp₀_CZ : (g * p₀.1, p₀.2) ∈ V(C_Z) :=
      hC₂_le.vertexSet_mono
        (hg_eq ▸ (by simpa [mul_assoc] using hp₀_C₁ : (g * p₀.1, p₀.2) ∈ V(smulLiftAux g C₁)))
    have hg_stab : g ∈ compStabAux C_Z :=
      (mem_compStabAux_iff_smulLiftAux_eq hC_Z.isInducedSubgraph).mpr
        (liftCompAux_disjoint_or_eq hC_Z g ⟨(g * p₀.1, p₀.2), hgp₀_smul, hgp₀_CZ⟩)
    exact ⟨g, hg_stab, hg_eq⟩
  obtain ⟨hverts_CZ, hedges_CZ⟩ := singleEdge_walk_membership hZG hYZ hEZ hW₁ hW₂
    hC_Z hC₁ hC₂ hlink_CZ hp₀_C₁ hq₀_C₂ hp₀2 hq₀2 hstab₁ ⟨fun _ ↦ hstab₂, hhnn_aux⟩
  refine ⟨δ, rev, C₁, C₂, hlink_CZ.edge_mem, hlink_CZ, hC₁, hC₂, hC₁_le, hC₂_le,
    hstab₁, hstab₂, hp₀_C₁, hq₀_C₂, ?_, ?_, ?_, ?_⟩
  · intro C_Z' hC_Z' hC_Z'_le he_core
    have hlink_core : Z.twoCore.IsLink e u v := (Z.twoCore_le.isLink_iff he_core).mpr hlink
    have hp₀_core : p₀.2 ∈ V(Z.twoCore) := hp₀2 ▸ hlink_core.left_mem
    obtain ⟨r₀, hr₀⟩ := hC_Z'.nonempty
    have hr₀_core : r₀.2 ∈ V(Z.twoCore) := hC_Z'.le.vertexSet_mono hr₀
    obtain ⟨w, hw⟩ := (hC_Z.connected.reachable (hC_Z'_le.vertexSet_mono hr₀) hp₀_CZ).exists_isPath
    let wL := w.mapLe hC_Z.le
    have hwL_edges := isPath_liftGraph_edges_mem_twoCore hZG wL (hw.mapLe hC_Z.le) hr₀_core hp₀_core
    have hwL_core : ∀ ge ∈ wL.edges, ge ∈ E(liftGraphAux G orient hol Z.twoCore) := fun ge hge ↦
      (mem_edgeSet_liftGraphAux_of_le (Z.twoCore_le.trans hZG)).mpr (hwL_edges ge hge)
    let w_core := wL.transfer (liftGraphAux_mono Z.twoCore_le) hwL_core
    have hp₀_CZ' : p₀ ∈ V(C_Z') :=
      hC_Z'.isClosedSubgraph.mem_vertexSet_of_reachable hr₀ (w_core.reachable hr₀_core)
    have hlinkL_core : (liftGraphAux G orient hol Z.twoCore).IsLink (δ, e) p₀ q₀ :=
      ((liftGraphAux_mono Z.twoCore_le).isLink_iff
        ((mem_edgeSet_liftGraphAux_of_le (Z.twoCore_le.trans hZG)).mpr he_core)).mpr
        (hlink_CZ.mono hC_Z.le)
    have hδe_CZ' : (δ, e) ∈ E(C_Z') :=
      hC_Z'.isClosedSubgraph.closed hlinkL_core.inc_left hp₀_CZ'
    refine ⟨hδe_CZ', hverts_CZ, fun ge hge ↦ ?_⟩
    obtain ⟨γ, hγ, hge_cases⟩ := hedges_CZ ge hge
    rcases hge_cases with h1 | h2 | rfl
    · exact Or.inr ⟨γ, hγ, Or.inl h1⟩
    · exact Or.inr ⟨γ, hγ, Or.inr h2⟩
    · left
      have hγ_core : γ ∈ compStabAux C_Z' := by
        rwa [compStabAux_twoCore_eq hZG hC_Z hC_Z' hC_Z'_le]
      have hγ_eq : smulLiftAux γ C_Z' = C_Z' :=
        (mem_compStabAux_iff_smulLiftAux_eq hC_Z'.isInducedSubgraph).mp hγ_core
      rw [← hγ_eq, mem_edgeSet_smulLiftAux]
      simpa [mul_assoc] using hδe_CZ'
  · rintro ⟨hW₁nt, hW₂t⟩
    have hW12_ne : W₁ ≠ W₂ := fun hEq ↦ hW₁nt (hEq ▸ hW₂t)
    let K := compStabAux C₁ ⊔ compStabAux C₂
    obtain ⟨hverts_K, hedges_K⟩ := singleEdge_walk_membership hZG hYZ hEZ hW₁ hW₂
      hC_Z hC₁ hC₂ hlink_CZ hp₀_C₁ hq₀_C₂ hp₀2 hq₀2 le_sup_left
      ⟨fun _ ↦ le_sup_right, fun hEq ↦ (hW12_ne hEq).elim⟩
    have hstab₂_bot : compStabAux C₂ = ⊥ := (tree_liftCompAux_props hW₂t hC₂).1
    have hK_eq_C₁ : K = compStabAux C₁ := by simp [K, hstab₂_bot]
    have hstab_eq : compStabAux C₁ = compStabAux C_Z := by
      apply le_antisymm hstab₁
      intro g hg
      have hgp₀_CZ : (g * p₀.1, p₀.2) ∈ V(C_Z) := (mem_compStabAux.mp hg p₀).mp hp₀_CZ
      obtain ⟨k, hk, hm₁ | hm₂⟩ := hverts_K (g * p₀.1, p₀.2) hgp₀_CZ
      · have hk₁ : k ∈ compStabAux C₁ := hK_eq_C₁ ▸ hk
        have hst : (k⁻¹ * (g * p₀.1)) * p₀.1⁻¹ ∈ compStabAux C₁ :=
          (fiber_mem_compStabAux hC₁ hp₀_C₁).mp hm₁
        have hkg : k⁻¹ * g ∈ compStabAux C₁ := by simpa [mul_assoc] using hst
        simpa [mul_assoc] using (compStabAux C₁).mul_mem hk₁ hkg
      · exfalso
        have h2 : (k⁻¹ * (g * p₀.1), p₀.2) ∈ V(liftGraphAux G orient hol W₂) :=
          hC₂.le.vertexSet_mono (mem_vertexSet_smulLiftAux.mp hm₂)
        have huW₂ : u ∈ V(W₂) := hp₀2 ▸ h2
        exact hW12_ne (hW₁.eq_of_mem_of_mem hW₂ hu huW₂)
    refine ⟨hstab_eq, fun p hp ↦ ?_, fun ge hge ↦ ?_⟩
    · obtain ⟨k, hk, hm₁ | hm₂⟩ := hverts_K p hp
      · have hk₁ : k ∈ compStabAux C₁ := hK_eq_C₁ ▸ hk
        have hk_eq : smulLiftAux k C₁ = C₁ :=
          (mem_compStabAux_iff_smulLiftAux_eq hC₁.isInducedSubgraph).mp hk₁
        exact Or.inl (hk_eq ▸ hm₁)
      · exact Or.inr ⟨k, hK_eq_C₁ ▸ hk, hm₂⟩
    · obtain ⟨k, hk, he₁ | he₂ | rfl⟩ := hedges_K ge hge
      · have hk₁ : k ∈ compStabAux C₁ := hK_eq_C₁ ▸ hk
        have hk_eq : smulLiftAux k C₁ = C₁ :=
          (mem_compStabAux_iff_smulLiftAux_eq hC₁.isInducedSubgraph).mp hk₁
        exact Or.inl (hk_eq ▸ he₁)
      · exact Or.inr ⟨k, hK_eq_C₁ ▸ hk, Or.inr he₂⟩
      · exact Or.inr ⟨k, hK_eq_C₁ ▸ hk, Or.inl rfl⟩
  · intro hW12
    let K := compStabAux C₁ ⊔ compStabAux C₂
    have hK_le : K ≤ compStabAux C_Z := sup_le hstab₁ hstab₂
    apply le_antisymm _ hK_le
    obtain ⟨hverts_K, _⟩ := singleEdge_walk_membership hZG hYZ hEZ hW₁ hW₂
      hC_Z hC₁ hC₂ hlink_CZ hp₀_C₁ hq₀_C₂ hp₀2 hq₀2 le_sup_left
      ⟨fun _ ↦ le_sup_right, fun hEq ↦ (hW12 hEq).elim⟩
    intro g hg
    have hgp₀_CZ : (g * p₀.1, p₀.2) ∈ V(C_Z) := (mem_compStabAux.mp hg p₀).mp hp₀_CZ
    obtain ⟨k, hk, hm₁ | hm₂⟩ := hverts_K (g * p₀.1, p₀.2) hgp₀_CZ
    · have hst : (k⁻¹ * (g * p₀.1)) * p₀.1⁻¹ ∈ compStabAux C₁ :=
        (fiber_mem_compStabAux hC₁ hp₀_C₁).mp hm₁
      have hkg : k⁻¹ * g ∈ K := Subgroup.mem_sup_left (by simpa [mul_assoc] using hst)
      simpa [mul_assoc] using K.mul_mem hk hkg
    · exfalso
      have h2 : (k⁻¹ * (g * p₀.1), p₀.2) ∈ V(liftGraphAux G orient hol W₂) :=
        hC₂.le.vertexSet_mono (mem_vertexSet_smulLiftAux.mp hm₂)
      have huW₂ : u ∈ V(W₂) := hp₀2 ▸ h2
      exact hW12 (hW₁.eq_of_mem_of_mem hW₂ hu huW₂)
  · intro hW12
    obtain ⟨g, hg_CZ, hg_eq⟩ := hhnn_aux hW12
    let K := compStabAux C₁ ⊔ Subgroup.zpowers g
    have hK_le : K ≤ compStabAux C_Z := sup_le hstab₁ (Subgroup.zpowers_le.mpr hg_CZ)
    refine ⟨g, hg_CZ, hg_eq, le_antisymm ?_ hK_le⟩
    obtain ⟨hverts_K, _⟩ := singleEdge_walk_membership hZG hYZ hEZ hW₁ hW₂
      hC_Z hC₁ hC₂ hlink_CZ hp₀_C₁ hq₀_C₂ hp₀2 hq₀2 le_sup_left
      ⟨fun hne ↦ (hne hW12).elim,
       fun _ ↦ ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g), hg_eq⟩⟩
    intro γ hγ
    have hγp₀_CZ : (γ * p₀.1, p₀.2) ∈ V(C_Z) := (mem_compStabAux.mp hγ p₀).mp hp₀_CZ
    obtain ⟨k, hk, hm₁ | hm₂⟩ := hverts_K (γ * p₀.1, p₀.2) hγp₀_CZ
    · have hst : (k⁻¹ * (γ * p₀.1)) * p₀.1⁻¹ ∈ compStabAux C₁ :=
        (fiber_mem_compStabAux hC₁ hp₀_C₁).mp hm₁
      have hkγ : k⁻¹ * γ ∈ K := Subgroup.mem_sup_left (by simpa [mul_assoc] using hst)
      simpa [mul_assoc] using K.mul_mem hk hkγ
    · have hm_kg : (γ * p₀.1, p₀.2) ∈ V(smulLiftAux (k * g) C₁) := by
        rw [smulLiftAux_mul, hg_eq]; exact hm₂
      have hst : ((k * g)⁻¹ * (γ * p₀.1)) * p₀.1⁻¹ ∈ compStabAux C₁ :=
        (fiber_mem_compStabAux hC₁ hp₀_C₁).mp hm_kg
      have hkg_γ : (k * g)⁻¹ * γ ∈ K := Subgroup.mem_sup_left (by simpa [mul_assoc] using hst)
      have hkg : k * g ∈ K :=
        K.mul_mem hk (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
      simpa [mul_assoc] using K.mul_mem hkg hkg_γ

end Decomposition

end TauCeti
