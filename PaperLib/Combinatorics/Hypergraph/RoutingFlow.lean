module

public import PaperLib.Combinatorics.Hypergraph.Cut
import Mathlib.Tactic.FinCases

/-!
# Hyperedge-Routing Flows, Residual Digraphs, and Layered BFS Distance Bounds

This module formalizes representation size (`MultiHypergraph.reprSize`), Lawler-style split-gadget
unit hyperedge-routing flows (`MultiHypergraph.IsHyperFlow`) and unweighted boolean residual
digraphs (`MultiHypergraph.ResAdj`) over `MultiHypergraph.RoutingNode`, flow--cut weak and strong
duality with residual source-minimality (`MultiHypergraph.hyperFlowVal_le_cutCard`,
`MultiHypergraph.hyperFlowVal_eq_cutCard_iff`,
`MultiHypergraph.sourceMinimalMinTerminalCut_eq_of_unreachable`), and the residual adjacency list
and breadth-first search layer distance API (`MultiHypergraph.resOut`, `MultiHypergraph.bfs`,
`MultiHypergraph.bfs_spec`, `MultiHypergraph.dist_lt_three_mul_card_verts`) underlying Dinic's
`O(n p)` blocking-flow terminal cut algorithm.

## Main declarations

- `MultiHypergraph.reprSize`, `MultiHypergraph.reprSize_eq_card_flags`,
  `MultiHypergraph.sum_degree_eq_reprSize`, `MultiHypergraph.reprSize_induce_le`,
  `MultiHypergraph.one_le_reprSize_of_isConnected`
- `MultiHypergraph.RoutingNode`, `MultiHypergraph.activeVerts`, `MultiHypergraph.activeEdges`,
  `MultiHypergraph.routingNodes`, `MultiHypergraph.card_activeVerts_le_reprSize`,
  `MultiHypergraph.card_activeEdges_le_reprSize`, `MultiHypergraph.card_routingNodes_le`
- `MultiHypergraph.hyperFlowIn`, `MultiHypergraph.hyperFlowOut`, `MultiHypergraph.hyperFlowNet`,
  `MultiHypergraph.hyperFlowVal`, `MultiHypergraph.IsHyperFlow`, `MultiHypergraph.ResAdj`
- `MultiHypergraph.hyperFlowNet_eq_hyperFlowVal`, `MultiHypergraph.hyperFlowVal_le_cutCard`,
  `MultiHypergraph.hyperFlowVal_eq_cutCard_iff`, `MultiHypergraph.hyperFlowVal_le_reprSize`,
  `MultiHypergraph.vertPairTerm`, `MultiHypergraph.netVert_update_eq`,
  `MultiHypergraph.residualCut`, `MultiHypergraph.sourceMinimalMinTerminalCut_eq_of_unreachable`
- `MultiHypergraph.resOut`, `MultiHypergraph.mem_resOut_iff`,
  `MultiHypergraph.sum_length_resOut_le`, `MultiHypergraph.resAdjCheck`,
  `MultiHypergraph.resAdjCheck_eq_true_iff`, `MultiHypergraph.ReachIn`,
  `MultiHypergraph.exists_reachIn_iff`, `MultiHypergraph.bfs`, `MultiHypergraph.bfs_work_bounds`,
  `MultiHypergraph.bfs_spec`, `MultiHypergraph.reachIn_mem_vis_and_dist_le`,
  `MultiHypergraph.dist_lt_three_mul_card_verts`
- `MultiHypergraph.pathThreeRoutingWitness`, `MultiHypergraph.pathThreeWitness_routingFlow`
-/

public section

open scoped Finset

namespace MultiHypergraph

/-! ### Representation size API -/

section ReprSize

variable {V E : Type*}

/-- The *representation size* `p(H) = ∑ e ∈ H.edges, #(H.inc e)` of a finite multi-hypergraph
`H`. -/
@[expose] def reprSize (H : MultiHypergraph V E) : ℕ := ∑ e ∈ H.edges, #(H.inc e)

lemma reprSize_def (H : MultiHypergraph V E) : H.reprSize = ∑ e ∈ H.edges, #(H.inc e) := rfl

/-- The representation size of `H` equals the cardinality `#H.flags` of its flag set. -/
theorem reprSize_eq_card_flags (H : MultiHypergraph V E) : H.reprSize = #H.flags :=
  H.sum_card_inc_eq_card_flags

/-- Summing vertex degrees over `H.verts` recovers the representation size `H.reprSize`. -/
theorem sum_degree_eq_reprSize (H : MultiHypergraph V E) :
    ∑ v ∈ H.verts, H.degree v = H.reprSize :=
  H.sum_degree_eq_sum_card_inc

/-- Passing to a vertex-induced subhypergraph `H.induce S` does not increase `reprSize`. -/
theorem reprSize_induce_le (H : MultiHypergraph V E) (S : Finset V) :
    (H.induce S).reprSize ≤ H.reprSize := by
  rw [reprSize_def, reprSize_def]
  calc
    ∑ e ∈ (H.induce S).edges, #((H.induce S).inc e)
      = ∑ e ∈ (H.induce S).edges, #(H.inc e) :=
        Finset.sum_congr rfl fun e he ↦ by rw [induce_inc_of_mem he]
    _ ≤ ∑ e ∈ H.edges, #(H.inc e) :=
        Finset.sum_le_sum_of_subset (H.isSubhypergraph_induce S).2.1

/-- Every connected multi-hypergraph on at least `2` vertices has representation size `≥ 1`. -/
theorem one_le_reprSize_of_isConnected {H : MultiHypergraph V E} (hconn : H.IsConnected)
    (hV2 : 2 ≤ #H.verts) : 1 ≤ H.reprSize := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #H.verts)
  have hreach := ((isConnected_def H).mp hconn).2 hu hv
  have hrel := ((vertReachable_def H u v).mp hreach).2.2
  rcases Relation.ReflTransGen.cases_head hrel with rfl | ⟨w, hadj, _⟩
  · exact False.elim (huv rfl)
  · obtain ⟨e, he, hu_inc, _⟩ := (adj_def H u w).mp hadj
    rw [reprSize_def]
    exact le_trans (Finset.card_pos.mpr ⟨u, hu_inc⟩)
      (Finset.single_le_sum (f := fun e' ↦ #(H.inc e')) (fun _ _ ↦ Nat.zero_le _) he)

end ReprSize

/-! ### Active elements, routing nodes, unit hyperedge-routing flows, and residual digraph -/

section RoutingFlow

variable {V E : Type*}

/-- Split-gadget residual node type `V ⊕ (E × Bool)` (`Sum.inl v`, `e⁻ = Sum.inr (e, false)`,
`e⁺ = Sum.inr (e, true)`). -/
abbrev RoutingNode (V E : Type*) := V ⊕ (E × Bool)

/-- Active (non-isolated) vertices `V⁺(H) = {v ∈ H.verts | (H.incEdges v).Nonempty}`. -/
@[expose] noncomputable def activeVerts (H : MultiHypergraph V E) : Finset V :=
  H.verts.filter fun v ↦ (H.incEdges v).Nonempty

lemma activeVerts_def (H : MultiHypergraph V E) :
    H.activeVerts = H.verts.filter fun v ↦ (H.incEdges v).Nonempty := rfl

@[simp, grind =] lemma mem_activeVerts_iff {H : MultiHypergraph V E} {v : V} :
    v ∈ H.activeVerts ↔ v ∈ H.verts ∧ (H.incEdges v).Nonempty := Finset.mem_filter

theorem activeVerts_subset_verts (H : MultiHypergraph V E) : H.activeVerts ⊆ H.verts :=
  Finset.filter_subset _ _

lemma mem_activeVerts_of_mem_inc {H : MultiHypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e) :
    v ∈ H.activeVerts :=
  mem_activeVerts_iff.mpr ⟨H.mem_verts_of_mem_inc hv,
    ⟨e, mem_incEdges_iff.mpr ⟨H.mem_edges_of_mem_inc hv, hv⟩⟩⟩

/-- The number of active vertices `#H.activeVerts` is at most `H.reprSize`. -/
theorem card_activeVerts_le_reprSize (H : MultiHypergraph V E) : #H.activeVerts ≤ H.reprSize := by
  calc #H.activeVerts = ∑ _v ∈ H.activeVerts, 1 := by simp
    _ ≤ ∑ v ∈ H.activeVerts, H.degree v := Finset.sum_le_sum fun v hv ↦ by
        rw [degree_def]; exact Finset.card_pos.mpr (mem_activeVerts_iff.mp hv).2
    _ ≤ ∑ v ∈ H.verts, H.degree v := Finset.sum_le_sum_of_subset H.activeVerts_subset_verts
    _ = H.reprSize := H.sum_degree_eq_reprSize

/-- Nonempty hyperedges `E⁺(H) = {e ∈ H.edges | (H.inc e).Nonempty}`. -/
@[expose] def activeEdges (H : MultiHypergraph V E) : Finset E :=
  H.edges.filter fun e ↦ (H.inc e).Nonempty

lemma activeEdges_def (H : MultiHypergraph V E) :
    H.activeEdges = H.edges.filter fun e ↦ (H.inc e).Nonempty := rfl

@[simp, grind =] lemma mem_activeEdges_iff {H : MultiHypergraph V E} {e : E} :
    e ∈ H.activeEdges ↔ e ∈ H.edges ∧ (H.inc e).Nonempty := Finset.mem_filter

theorem activeEdges_subset_edges (H : MultiHypergraph V E) : H.activeEdges ⊆ H.edges :=
  Finset.filter_subset _ _

/-- The number of nonempty hyperedges `#H.activeEdges` is at most `H.reprSize`. -/
theorem card_activeEdges_le_reprSize (H : MultiHypergraph V E) : #H.activeEdges ≤ H.reprSize := by
  rw [reprSize_def]
  calc #H.activeEdges = ∑ _e ∈ H.activeEdges, 1 := by simp
    _ ≤ ∑ e ∈ H.activeEdges, #(H.inc e) :=
        Finset.sum_le_sum fun e he ↦ Finset.card_pos.mpr (mem_activeEdges_iff.mp he).2
    _ ≤ ∑ e ∈ H.edges, #(H.inc e) := Finset.sum_le_sum_of_subset H.activeEdges_subset_edges

/-- Finite residual node set `N(H) = V⁺(H) ⊔ (E⁺(H) × {false, true})`. -/
@[expose] noncomputable def routingNodes (H : MultiHypergraph V E) : Finset (RoutingNode V E) :=
  H.activeVerts.disjSum (H.activeEdges ×ˢ (Finset.univ : Finset Bool))

lemma routingNodes_def (H : MultiHypergraph V E) :
    H.routingNodes = H.activeVerts.disjSum (H.activeEdges ×ˢ (Finset.univ : Finset Bool)) := rfl

@[simp, grind =] lemma inl_mem_routingNodes_iff {H : MultiHypergraph V E} {v : V} :
    Sum.inl v ∈ H.routingNodes ↔ v ∈ H.activeVerts := by simp [routingNodes_def]

@[simp, grind =] lemma inr_mem_routingNodes_iff {H : MultiHypergraph V E} {e : E} {b : Bool} :
    Sum.inr (e, b) ∈ H.routingNodes ↔ e ∈ H.activeEdges := by simp [routingNodes_def]

/-- The residual node set `H.routingNodes` has cardinality `#V⁺(H) + 2 #E⁺(H) ≤ 3 H.reprSize`. -/
theorem card_routingNodes_le (H : MultiHypergraph V E) : #H.routingNodes ≤ 3 * H.reprSize := by
  have hcard : #H.routingNodes = #H.activeVerts + 2 * #H.activeEdges := by
    rw [routingNodes_def, Finset.card_disjSum, Finset.card_product]; simp [Nat.mul_comm]
  have hv := H.card_activeVerts_le_reprSize; have he := H.card_activeEdges_le_reprSize; omega

/-- Incoming routed-hyperedge count `in_φ(v) = |{e ∈ H.edges | ∃ u, φ e = some (u, v)}| : ℤ`. -/
@[expose] noncomputable def hyperFlowIn (H : MultiHypergraph V E)
    (φ : E → Option (V × V)) (v : V) : ℤ :=
  (#(@Finset.filter E (fun e ↦ ∃ u, φ e = some (u, v)) (Classical.decPred _) H.edges) : ℤ)

lemma hyperFlowIn_def (H : MultiHypergraph V E) (φ : E → Option (V × V)) (v : V) :
    H.hyperFlowIn φ v =
      (#(@Finset.filter E (fun e ↦ ∃ u, φ e = some (u, v)) (Classical.decPred _) H.edges) : ℤ) :=
  rfl

/-- Outgoing routed-hyperedge count `out_φ(v) = |{e ∈ H.edges | ∃ w, φ e = some (v, w)}| : ℤ`. -/
@[expose] noncomputable def hyperFlowOut (H : MultiHypergraph V E)
    (φ : E → Option (V × V)) (v : V) : ℤ :=
  (#(@Finset.filter E (fun e ↦ ∃ w, φ e = some (v, w)) (Classical.decPred _) H.edges) : ℤ)

lemma hyperFlowOut_def (H : MultiHypergraph V E) (φ : E → Option (V × V)) (v : V) :
    H.hyperFlowOut φ v =
      (#(@Finset.filter E (fun e ↦ ∃ w, φ e = some (v, w)) (Classical.decPred _) H.edges) : ℤ) :=
  rfl

/-- Net boundary flow `net_φ(B) = ∑ v ∈ B, out_φ(v) - ∑ v ∈ B, in_φ(v) : ℤ` out of `B`. -/
@[expose] noncomputable def hyperFlowNet (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (B : Finset V) : ℤ :=
  ∑ v ∈ B, H.hyperFlowOut φ v - ∑ v ∈ B, H.hyperFlowIn φ v

lemma hyperFlowNet_def (H : MultiHypergraph V E) (φ : E → Option (V × V)) (B : Finset V) :
    H.hyperFlowNet φ B = ∑ v ∈ B, H.hyperFlowOut φ v - ∑ v ∈ B, H.hyperFlowIn φ v := rfl

/-- The flow value `val_S(φ) = net_φ(S ∩ H.verts)` leaving the source set `S`. -/
@[expose] noncomputable def hyperFlowVal (H : MultiHypergraph V E) (S : Finset V)
    (φ : E → Option (V × V)) : ℤ :=
  H.hyperFlowNet φ (@Finset.filter V (· ∈ S) (Classical.decPred _) H.verts)

lemma hyperFlowVal_def (H : MultiHypergraph V E) (S : Finset V) (φ : E → Option (V × V)) :
    H.hyperFlowVal S φ =
      H.hyperFlowNet φ (@Finset.filter V (· ∈ S) (Classical.decPred _) H.verts) := rfl

lemma hyperFlowVal_eq_hyperFlowNet_of_subset {H : MultiHypergraph V E} {S : Finset V}
    (hS : S ⊆ H.verts) (φ : E → Option (V × V)) :
    H.hyperFlowVal S φ = H.hyperFlowNet φ S := by
  have hfilt : @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts = S := by
    ext v; rw [@Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts v]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
  rw [hyperFlowVal_def, hfilt]

/-- `φ : E → Option (V × V)` is a *unit hyperedge-routing flow* from `S` to `T` in `H` if every
assigned pair `φ e = some (u, w)` satisfies `e ∈ H.edges`, `u ∈ H.inc e`, and `w ∈ H.inc e`, and
flow conservation `in_φ(v) = out_φ(v)` holds at every `v ∈ H.verts \ (S ∪ T)`. -/
@[expose] def IsHyperFlow (H : MultiHypergraph V E) (S T : Finset V) (φ : E → Option (V × V)) :
    Prop :=
  (∀ e p, φ e = some p → e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e) ∧
    ∀ v ∈ H.verts, v ∉ S → v ∉ T → H.hyperFlowIn φ v = H.hyperFlowOut φ v

lemma isHyperFlow_iff (H : MultiHypergraph V E) (S T : Finset V) (φ : E → Option (V × V)) :
    H.IsHyperFlow S T φ ↔
      (∀ e p, φ e = some p → e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e) ∧
        ∀ v ∈ H.verts, v ∉ S → v ∉ T → H.hyperFlowIn φ v = H.hyperFlowOut φ v := Iff.rfl

/-- The identically zero routing assignment `fun _ ↦ none` is a valid unit hyperedge-routing flow
of value `0`. -/
theorem isHyperFlow_none (H : MultiHypergraph V E) (S T : Finset V) :
    H.IsHyperFlow S T (fun _ ↦ none) :=
  ⟨fun _ _ h ↦ (nomatch h), fun _ _ _ _ ↦ by
    simp [hyperFlowIn_def, hyperFlowOut_def, @Finset.filter_false_of_mem]⟩

@[simp] theorem hyperFlowVal_none (H : MultiHypergraph V E) (S : Finset V) :
    H.hyperFlowVal S (fun _ ↦ none) = 0 := by
  simp [hyperFlowVal_def, hyperFlowNet_def, hyperFlowIn_def, hyperFlowOut_def,
    @Finset.filter_false_of_mem]

/-- Directed residual adjacency relation `A_φ` on `RoutingNode V E` for Lawler's split-gadget
digraph `G_φ(H)`. -/
@[expose] def ResAdj (H : MultiHypergraph V E) (φ : E → Option (V × V)) :
    RoutingNode V E → RoutingNode V E → Prop
  | Sum.inl v, Sum.inr (e, false) => e ∈ H.edges ∧ v ∈ H.inc e
  | Sum.inr (e, true), Sum.inl v => e ∈ H.edges ∧ v ∈ H.inc e
  | Sum.inr (e₁, false), Sum.inr (e₂, true) =>
      e₁ = e₂ ∧ e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ φ e₁ = none
  | Sum.inr (e₁, true), Sum.inr (e₂, false) =>
      e₁ = e₂ ∧ e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ φ e₁ ≠ none
  | Sum.inr (e, false), Sum.inl u => ∃ w, φ e = some (u, w)
  | Sum.inl w, Sum.inr (e, true) => ∃ u, φ e = some (u, w)
  | _, _ => False

@[simp, grind =] lemma resAdj_inl_inr_false (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (v : V) (e : E) : H.ResAdj φ (Sum.inl v) (Sum.inr (e, false)) ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
  Iff.rfl

@[simp, grind =] lemma resAdj_inr_true_inl (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (e : E) (v : V) : H.ResAdj φ (Sum.inr (e, true)) (Sum.inl v) ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
  Iff.rfl

@[simp, grind =] lemma resAdj_inr_false_inr_true (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (e₁ e₂ : E) : H.ResAdj φ (Sum.inr (e₁, false)) (Sum.inr (e₂, true)) ↔
      e₁ = e₂ ∧ e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ φ e₁ = none := Iff.rfl

@[simp, grind =] lemma resAdj_inr_true_inr_false (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (e₁ e₂ : E) : H.ResAdj φ (Sum.inr (e₁, true)) (Sum.inr (e₂, false)) ↔
      e₁ = e₂ ∧ e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ φ e₁ ≠ none := Iff.rfl

@[simp, grind =] lemma resAdj_inr_false_inl (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (e : E) (u : V) : H.ResAdj φ (Sum.inr (e, false)) (Sum.inl u) ↔ ∃ w, φ e = some (u, w) :=
  Iff.rfl

@[simp, grind =] lemma resAdj_inl_inr_true (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (w : V) (e : E) : H.ResAdj φ (Sum.inl w) (Sum.inr (e, true)) ↔ ∃ u, φ e = some (u, w) :=
  Iff.rfl

@[simp] lemma not_resAdj_inl_inl (H : MultiHypergraph V E) (φ : E → Option (V × V)) (u v : V) :
    ¬ H.ResAdj φ (Sum.inl u) (Sum.inl v) := id

@[simp] lemma not_resAdj_inr_false_inr_false (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (e₁ e₂ : E) : ¬ H.ResAdj φ (Sum.inr (e₁, false)) (Sum.inr (e₂, false)) := id

@[simp] lemma not_resAdj_inr_true_inr_true (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (e₁ e₂ : E) : ¬ H.ResAdj φ (Sum.inr (e₁, true)) (Sum.inr (e₂, true)) := id

lemma ResAdj.mem_routingNodes {H : MultiHypergraph V E} {S T : Finset V}
    {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) {x y : RoutingNode V E}
    (hadj : H.ResAdj φ x y) : x ∈ H.routingNodes ∧ y ∈ H.routingNodes := by
  rcases x with v | ⟨e₁, b₁⟩ <;> rcases y with u | ⟨e₂, b₂⟩
  · exact False.elim hadj
  · cases b₂
    · exact ⟨inl_mem_routingNodes_iff.mpr (mem_activeVerts_of_mem_inc hadj.2),
        inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨hadj.1, ⟨v, hadj.2⟩⟩)⟩
    · rcases hadj with ⟨w, hw⟩; obtain ⟨he, hu, hvw⟩ := hφ.1 e₂ (w, v) hw
      exact ⟨inl_mem_routingNodes_iff.mpr (mem_activeVerts_of_mem_inc hvw),
        inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨he, ⟨w, hu⟩⟩)⟩
  · cases b₁
    · rcases hadj with ⟨w, hw⟩; obtain ⟨he, hu, _⟩ := hφ.1 e₁ (u, w) hw
      exact ⟨inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨he, ⟨u, hu⟩⟩),
        inl_mem_routingNodes_iff.mpr (mem_activeVerts_of_mem_inc hu)⟩
    · exact ⟨inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨hadj.1, ⟨u, hadj.2⟩⟩),
        inl_mem_routingNodes_iff.mpr (mem_activeVerts_of_mem_inc hadj.2)⟩
  · cases b₁ <;> cases b₂
    · exact False.elim hadj
    · rcases hadj with ⟨rfl, he, hne, _⟩
      exact ⟨inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨he, hne⟩),
        inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨he, hne⟩)⟩
    · rcases hadj with ⟨rfl, he, hne, _⟩
      exact ⟨inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨he, hne⟩),
        inr_mem_routingNodes_iff.mpr (mem_activeEdges_iff.mpr ⟨he, hne⟩)⟩
    · exact False.elim hadj

end RoutingFlow

/-! ### Flow-cut duality and residual source-minimality -/

section FlowCutDuality

variable {V E : Type*}

private noncomputable def edgeFlowTerm (B : Finset V) (φ : E → Option (V × V)) (e : E) : ℤ :=
  match φ e with
  | some (u, w) => @ite ℤ (u ∈ B) (Classical.dec _) 1 0 - @ite ℤ (w ∈ B) (Classical.dec _) 1 0
  | none => 0

private lemma sum_edges_filter_eq (H : MultiHypergraph V E) (B : Finset V) (f : E → Option V) :
    (∑ v ∈ B, (#(@Finset.filter E (fun e ↦ f e = some v) (Classical.decPred _) H.edges) : ℤ)) =
      ∑ e ∈ H.edges, match f e with
        | some u => @ite ℤ (u ∈ B) (Classical.dec _) 1 0
        | none => 0 := by
  classical
  have hcard : ∀ v : V,
      (#(@Finset.filter E (fun e ↦ f e = some v) (Classical.decPred _) H.edges) : ℤ) =
        ∑ e ∈ H.edges, if f e = some v then (1 : ℤ) else 0 := fun v ↦ by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Subsingleton.elim (Classical.decPred _) inferInstance]; split_ifs <;> rfl
  simp_rw [hcard]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases hfe : f e with
  | none => simp
  | some u =>
    dsimp only; rw [Subsingleton.elim (Classical.dec (u ∈ B)) inferInstance]
    have hiff : ∀ v : V, (some u = some v) ↔ v = u := fun v ↦ by simp [eq_comm]
    simp_rw [hiff]; simp [Finset.sum_ite_eq']

private lemma hyperFlowNet_eq_sum_edges (H : MultiHypergraph V E) (φ : E → Option (V × V))
    (B : Finset V) : H.hyperFlowNet φ B = ∑ e ∈ H.edges, edgeFlowTerm B φ e := by
  have hout : (fun v ↦ H.hyperFlowOut φ v) = fun v ↦
      (#(@Finset.filter E (fun e ↦ Option.map Prod.fst (φ e) = some v)
        (Classical.decPred _) H.edges) : ℤ) := by
    funext v; rw [hyperFlowOut_def]; congr 2; ext e
    simp only [@Finset.mem_filter E _ (Classical.decPred _), Option.map_eq_some_iff, Prod.exists]
    exact ⟨fun ⟨he, w, h⟩ ↦ ⟨he, v, w, h, rfl⟩, fun ⟨he, _, b, h, rfl⟩ ↦ ⟨he, b, h⟩⟩
  have hin : (fun v ↦ H.hyperFlowIn φ v) = fun v ↦
      (#(@Finset.filter E (fun e ↦ Option.map Prod.snd (φ e) = some v)
        (Classical.decPred _) H.edges) : ℤ) := by
    funext v; rw [hyperFlowIn_def]; congr 2; ext e
    simp only [@Finset.mem_filter E _ (Classical.decPred _), Option.map_eq_some_iff, Prod.exists]
    exact ⟨fun ⟨he, u, h⟩ ↦ ⟨he, u, v, h, rfl⟩, fun ⟨he, a, _, h, rfl⟩ ↦ ⟨he, a, h⟩⟩
  rw [hyperFlowNet_def, hout, hin, sum_edges_filter_eq, sum_edges_filter_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; unfold edgeFlowTerm; cases φ e <;> simp

private lemma cutCard_cast_eq_sum_edges (H : MultiHypergraph V E) (B : Finset V) :
    (H.cutCard B : ℤ) = ∑ e ∈ H.edges, @ite ℤ (e ∈ H.cutEdges B) (Classical.dec _) 1 0 := by
  classical
  have hsub : H.edges.filter (· ∈ H.cutEdges B) = H.cutEdges B := by
    ext e; simp only [Finset.mem_filter, and_iff_right_of_imp fun h ↦ H.cutEdges_subset_edges B h]
  conv_lhs => rw [cutCard_def, ← hsub, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Subsingleton.elim (Classical.dec (e ∈ H.cutEdges B)) inferInstance]
  by_cases hc : e ∈ H.cutEdges B <;> simp only [hc, ↓reduceIte] <;> rfl

private lemma edgeFlowTerm_le_cut {H : MultiHypergraph V E} {S T B : Finset V}
    {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) {e : E} (he : e ∈ H.edges) :
    edgeFlowTerm B φ e ≤ @ite ℤ (e ∈ H.cutEdges B) (Classical.dec _) 1 0 := by
  classical
  unfold edgeFlowTerm; rw [Subsingleton.elim (Classical.dec (e ∈ H.cutEdges B)) inferInstance]
  cases hφe : φ e with
  | none => dsimp only; split_ifs <;> omega
  | some p =>
    rcases p with ⟨u, w⟩; dsimp only
    rw [Subsingleton.elim (Classical.dec (u ∈ B)) inferInstance,
      Subsingleton.elim (Classical.dec (w ∈ B)) inferInstance]
    obtain ⟨_, hu_inc, hw_inc⟩ := hφ.1 e (u, w) hφe
    by_cases hu : u ∈ B <;> by_cases hw : w ∈ B
    · simp only [hu, hw, ↓reduceIte]; split_ifs <;> omega
    · simp [hu, hw, mem_cutEdges_iff.mpr ⟨he, ⟨u, hu_inc, hu⟩, ⟨w, hw_inc, hw⟩⟩]
    · simp only [hu, hw, ↓reduceIte]; split_ifs <;> omega
    · simp only [hu, hw, ↓reduceIte]; split_ifs <;> omega

/-- **Flow conservation across terminal cuts.** For every unit hyperedge-routing flow `φ` from `S`
to `T` with `S ⊆ H.verts` and every `(S, T)`-terminal cut `B`, `H.hyperFlowNet φ B` equals
`H.hyperFlowVal S φ`. -/
theorem hyperFlowNet_eq_hyperFlowVal {H : MultiHypergraph V E} {S T B : Finset V}
    {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) (hS : S ⊆ H.verts)
    (hB : H.IsTerminalCut S T B) : H.hyperFlowNet φ B = H.hyperFlowVal S φ := by
  classical
  obtain ⟨hBV, hSB, hBT⟩ := (isTerminalCut_iff H S T B).mp hB
  rw [hyperFlowVal_eq_hyperFlowNet_of_subset hS, hyperFlowNet_def, hyperFlowNet_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sdiff hSB]
  have hzero : ∑ v ∈ B \ S, (H.hyperFlowOut φ v - H.hyperFlowIn φ v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [Finset.mem_sdiff] at hv
      rw [hφ.2 v (hBV hv.1) hv.2 (Finset.disjoint_left.mp hBT hv.1), sub_self]
  rw [hzero, zero_add]

/-- **Weak flow-cut duality.** The value of any unit hyperedge-routing flow `φ` from `S ⊆ H.verts`
to `T` is bounded above by the cardinality `H.cutCard B` of any `(S, T)`-terminal cut `B`. -/
theorem hyperFlowVal_le_cutCard {H : MultiHypergraph V E} {S T B : Finset V}
    {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) (hS : S ⊆ H.verts)
    (hB : H.IsTerminalCut S T B) : H.hyperFlowVal S φ ≤ (H.cutCard B : ℤ) := by
  rw [← hyperFlowNet_eq_hyperFlowVal hφ hS hB, hyperFlowNet_eq_sum_edges, cutCard_cast_eq_sum_edges]
  exact Finset.sum_le_sum fun e he ↦ edgeFlowTerm_le_cut hφ he

/-- **Complementary slackness (equality characterization in weak duality).** For a unit
hyperedge-routing flow `φ` from `S ⊆ H.verts` to `T` and an `(S, T)`-terminal cut `B`, equality
`H.hyperFlowVal S φ = (H.cutCard B : ℤ)` holds if and only if every cut hyperedge
`e ∈ H.cutEdges B` is routed forward `(u ∈ B, w ∉ B)` and no hyperedge is routed backward
`(u ∉ B, w ∈ B)`. -/
theorem hyperFlowVal_eq_cutCard_iff {H : MultiHypergraph V E} {S T B : Finset V}
    {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) (hS : S ⊆ H.verts)
    (hB : H.IsTerminalCut S T B) :
    H.hyperFlowVal S φ = (H.cutCard B : ℤ) ↔
      (∀ e ∈ H.cutEdges B, ∃ u ∈ B, ∃ w ∉ B, φ e = some (u, w)) ∧
        ∀ e u w, φ e = some (u, w) → w ∈ B → u ∈ B := by
  classical
  let cutTerm : E → ℤ := fun e ↦ @ite ℤ (e ∈ H.cutEdges B) (Classical.dec _) 1 0
  have hle : ∀ e ∈ H.edges, 0 ≤ cutTerm e - edgeFlowTerm B φ e :=
    fun e he ↦ sub_nonneg.mpr (edgeFlowTerm_le_cut hφ he)
  have hsum_iff : H.hyperFlowVal S φ = (H.cutCard B : ℤ) ↔
      ∀ e ∈ H.edges, cutTerm e - edgeFlowTerm B φ e = 0 := by
    rw [← hyperFlowNet_eq_hyperFlowVal hφ hS hB, hyperFlowNet_eq_sum_edges,
      cutCard_cast_eq_sum_edges]
    change ∑ e ∈ H.edges, edgeFlowTerm B φ e = ∑ e ∈ H.edges, cutTerm e ↔ _
    rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_zero_iff_of_nonneg hle]
  rw [hsum_iff]
  constructor
  · intro hall
    refine ⟨fun e he_cut ↦ ?_, fun e u w hφe hwB ↦ ?_⟩
    · have h0 := hall e (H.cutEdges_subset_edges B he_cut)
      dsimp only [cutTerm, edgeFlowTerm] at h0
      rw [Subsingleton.elim (Classical.dec (e ∈ H.cutEdges B)) inferInstance] at h0
      cases hφe : φ e with
      | none => simp [he_cut, hφe] at h0
      | some p =>
        rcases p with ⟨u, w⟩; rw [hφe] at h0; dsimp only at h0
        rw [Subsingleton.elim (Classical.dec (u ∈ B)) inferInstance,
          Subsingleton.elim (Classical.dec (w ∈ B)) inferInstance] at h0
        by_cases hu : u ∈ B <;> by_cases hw : w ∈ B
        · simp [he_cut, hu, hw] at h0
        · exact ⟨u, hu, w, hw, rfl⟩
        · simp [he_cut, hu, hw] at h0
        · simp [he_cut, hu, hw] at h0
    · have h0 := hall e (hφ.1 e (u, w) hφe).1
      dsimp only [cutTerm, edgeFlowTerm] at h0
      rw [hφe, Subsingleton.elim (Classical.dec (e ∈ H.cutEdges B)) inferInstance] at h0
      dsimp only at h0
      rw [Subsingleton.elim (Classical.dec (u ∈ B)) inferInstance,
        Subsingleton.elim (Classical.dec (w ∈ B)) inferInstance] at h0
      by_contra huB; by_cases he_cut : e ∈ H.cutEdges B <;> simp [he_cut, huB, hwB] at h0
  · rintro ⟨hsat, hnoback⟩ e he
    dsimp only [cutTerm, edgeFlowTerm]
    rw [Subsingleton.elim (Classical.dec (e ∈ H.cutEdges B)) inferInstance]
    cases hφe : φ e with
    | none =>
      have hnot_cut : e ∉ H.cutEdges B := fun hc ↦ by
        rcases hsat e hc with ⟨_, _, _, _, h⟩; rw [hφe] at h; cases h
      simp [hnot_cut]
    | some p =>
      rcases p with ⟨u, w⟩; dsimp only
      rw [Subsingleton.elim (Classical.dec (u ∈ B)) inferInstance,
        Subsingleton.elim (Classical.dec (w ∈ B)) inferInstance]
      obtain ⟨_, hu_inc, hw_inc⟩ := hφ.1 e (u, w) hφe
      by_cases hu : u ∈ B <;> by_cases hw : w ∈ B
      · have hnot_cut : e ∉ H.cutEdges B := fun hc ↦ by
          rcases hsat e hc with ⟨_, _, _, hw', h⟩; rw [hφe] at h; cases h; exact hw' hw
        simp [hu, hw, hnot_cut]
      · simp [hu, hw, mem_cutEdges_iff.mpr ⟨he, ⟨u, hu_inc, hu⟩, ⟨w, hw_inc, hw⟩⟩]
      · exact False.elim (hu (hnoback e u w hφe hw))
      · have hnot_cut : e ∉ H.cutEdges B := fun hc ↦ by
          rcases hsat e hc with ⟨_, hu', _, _, h⟩; rw [hφe] at h; cases h; exact hu hu'
        simp [hu, hw, hnot_cut]

/-- Every unit hyperedge-routing flow `φ` has value at most `H.reprSize`. -/
theorem hyperFlowVal_le_reprSize {H : MultiHypergraph V E} {S T : Finset V}
    {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) :
    H.hyperFlowVal S φ ≤ (H.reprSize : ℤ) := by
  classical
  let SV := @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts
  have h1 : H.hyperFlowVal S φ ≤ (#H.activeEdges : ℤ) := by
    rw [hyperFlowVal_def, hyperFlowNet_eq_sum_edges, activeEdges_def, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    unfold edgeFlowTerm
    cases hφe : φ e with
    | none => dsimp only; split_ifs <;> omega
    | some p =>
      rcases p with ⟨u, w⟩; dsimp only
      obtain ⟨_, hu_inc, _⟩ := hφ.1 e (u, w) hφe
      have hne : (H.inc e).Nonempty := ⟨u, hu_inc⟩
      simp only [hne, ↓reduceIte, Nat.cast_one]
      rw [Subsingleton.elim (Classical.dec (u ∈ SV)) inferInstance,
        Subsingleton.elim (Classical.dec (w ∈ SV)) inferInstance]
      split_ifs <;> omega
  exact h1.trans (Nat.cast_le.mpr H.card_activeEdges_le_reprSize)

/-- Signed single-hyperedge net-outflow contribution `(z = u) - (z = w)` of an optional routed
endpoint pair at vertex `z`. -/
@[expose] def vertPairTerm [DecidableEq V] (z : V) : Option (V × V) → ℤ
  | some (u, w) => (if z = u then 1 else 0) - (if z = w then 1 else 0)
  | none => 0

@[simp, grind =] lemma vertPairTerm_none [DecidableEq V] (z : V) : vertPairTerm z none = 0 := rfl

@[simp, grind =] lemma vertPairTerm_some [DecidableEq V] (z u w : V) :
    vertPairTerm z (some (u, w)) = (if z = u then 1 else 0) - (if z = w then 1 else 0) := rfl

/-- Updating a single hyperedge `e ∈ H.edges` in `φ` shifts `out(z) - in(z)` by
`-vertPairTerm z (φ e) + vertPairTerm z val`. -/
theorem netVert_update_eq [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {φ : E → Option (V × V)} {e : E} (he : e ∈ H.edges) (val : Option (V × V)) (z : V) :
    H.hyperFlowOut (Function.update φ e val) z - H.hyperFlowIn (Function.update φ e val) z =
      (H.hyperFlowOut φ z - H.hyperFlowIn φ z) - vertPairTerm z (φ e) + vertPairTerm z val := by
  have hsingle : ∀ ψ, H.hyperFlowOut ψ z - H.hyperFlowIn ψ z = H.hyperFlowNet ψ {z} :=
    fun ψ ↦ by simp [hyperFlowNet_def]
  rw [hsingle, hsingle, hyperFlowNet_eq_sum_edges, hyperFlowNet_eq_sum_edges,
    ← Finset.add_sum_erase _ _ he]
  conv_rhs => rw [← Finset.add_sum_erase _ _ he]
  have herase : ∑ x ∈ H.edges.erase e, edgeFlowTerm {z} (Function.update φ e val) x =
      ∑ x ∈ H.edges.erase e, edgeFlowTerm {z} φ x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [edgeFlowTerm, Finset.ne_of_mem_erase hx]
  rw [herase]
  have hterm : ∀ o, edgeFlowTerm {z} (fun _ : E ↦ o) e = vertPairTerm z o := fun o ↦ by
    cases o with
    | none => rfl
    | some p =>
      rcases p with ⟨u, w⟩; dsimp only [edgeFlowTerm, vertPairTerm]
      rw [Subsingleton.elim (Classical.dec (u ∈ ({z} : Finset V))) inferInstance,
        Subsingleton.elim (Classical.dec (w ∈ ({z} : Finset V))) inferInstance]
      simp [eq_comm]
  have hupd : edgeFlowTerm {z} (Function.update φ e val) e =
      edgeFlowTerm {z} (fun _ ↦ val) e := by simp [edgeFlowTerm]
  have hcur : edgeFlowTerm {z} φ e = edgeFlowTerm {z} (fun _ ↦ φ e) e := rfl
  rw [hupd, hterm val, hcur, hterm (φ e)]
  omega

/-- The residual source-reachable vertex cut
`A_φ = S ∪ {v ∈ V⁺(H) | ∃ s ∈ S ∩ V⁺(H), (Sum.inl s) →* (Sum.inl v) in G_φ(H)}`. -/
@[expose] noncomputable def residualCut [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V)
    (φ : E → Option (V × V)) : Finset V :=
  S ∪ @Finset.filter V (fun v ↦ ∃ s ∈ S ∩ H.activeVerts,
    Relation.ReflTransGen (H.ResAdj φ) (Sum.inl s) (Sum.inl v)) (Classical.decPred _) H.activeVerts

lemma residualCut_def [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V)
    (φ : E → Option (V × V)) :
    H.residualCut S φ =
      S ∪ @Finset.filter V (fun v ↦ ∃ s ∈ S ∩ H.activeVerts,
        Relation.ReflTransGen (H.ResAdj φ) (Sum.inl s) (Sum.inl v))
        (Classical.decPred _) H.activeVerts := rfl

@[simp, grind =] lemma mem_residualCut_iff [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {φ : E → Option (V × V)} {v : V} :
    v ∈ H.residualCut S φ ↔ v ∈ S ∨ (v ∈ H.activeVerts ∧ ∃ s ∈ S ∩ H.activeVerts,
      Relation.ReflTransGen (H.ResAdj φ) (Sum.inl s) (Sum.inl v)) := by
  rw [residualCut_def, Finset.mem_union, @Finset.mem_filter V _ (Classical.decPred _)]

private lemma mem_residualCut_iff_reach_of_active [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {φ : E → Option (V × V)} {v : V} (hv : v ∈ H.activeVerts) :
    v ∈ H.residualCut S φ ↔ ∃ s ∈ S ∩ H.activeVerts,
      Relation.ReflTransGen (H.ResAdj φ) (Sum.inl s) (Sum.inl v) := by
  rw [mem_residualCut_iff]
  exact ⟨fun h ↦ h.elim (fun hvS ↦ ⟨v, Finset.mem_inter.mpr ⟨hvS, hv⟩, .refl⟩) fun h' ↦ h'.2,
    fun h ↦ Or.inr ⟨hv, h⟩⟩

/-- **Strong flow-cut duality and residual source-minimality.** If `φ` is a unit hyperedge-routing
flow from `S ⊆ H.verts` to `T` (`Disjoint S T`) such that no active sink vertex in
`T ∩ H.activeVerts` is reachable from `S ∩ H.activeVerts` in `H.ResAdj φ`, then `H.residualCut S φ`
achieves `(H.cutCard (H.residualCut S φ) : ℤ) = H.hyperFlowVal S φ` and equals the unique
source-minimal minimum `(S, T)`-terminal cut under unit weights. -/
theorem sourceMinimalMinTerminalCut_eq_of_unreachable [DecidableEq V]
    {H : MultiHypergraph V E} {S T : Finset V} {φ : E → Option (V × V)}
    (hφ : H.IsHyperFlow S T φ) (hS : S ⊆ H.verts) (hST : Disjoint S T)
    (hunreach : ∀ s ∈ S ∩ H.activeVerts, ∀ t ∈ T ∩ H.activeVerts,
      ¬ Relation.ReflTransGen (H.ResAdj φ) (Sum.inl s) (Sum.inl t)) :
    (H.cutCard (H.residualCut S φ) : ℤ) = H.hyperFlowVal S φ ∧
      H.residualCut S φ =
        H.sourceMinimalMinTerminalCut (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _) hST := by
  set A := H.residualCut S φ
  let R : RoutingNode V E → Prop := fun x ↦
    ∃ s ∈ S ∩ H.activeVerts, Relation.ReflTransGen (H.ResAdj φ) (Sum.inl s) x
  have hR_step : ∀ {x y}, R x → H.ResAdj φ x y → R y := fun ⟨s, hs, hsx⟩ hxy ↦
    ⟨s, hs, hsx.tail hxy⟩
  have hA_term : H.IsTerminalCut S T A := by
    rw [isTerminalCut_iff]
    refine ⟨Finset.union_subset hS ((@Finset.filter_subset V _ (Classical.decPred _) _).trans
        H.activeVerts_subset_verts), Finset.subset_union_left,
      Finset.disjoint_left.mpr fun v hvA hvT ↦ ?_⟩
    rcases mem_residualCut_iff.mp hvA with hvS | ⟨hv_act, s, hs, hreach⟩
    · exact Finset.disjoint_left.mp hST hvS hvT
    · exact hunreach s hs v (Finset.mem_inter.mpr ⟨hvT, hv_act⟩) hreach
  have hA_sat : ∀ e ∈ H.cutEdges A, ∃ u ∈ A, ∃ w ∉ A, φ e = some (u, w) := fun e he_cut ↦ by
    obtain ⟨he, ⟨x, hx_inc, hxA⟩, ⟨y, hy_inc, hyA⟩⟩ := mem_cutEdges_iff.mp he_cut
    have hxR := (mem_residualCut_iff_reach_of_active (mem_activeVerts_of_mem_inc hx_inc)).mp hxA
    have hyR : ¬ R (Sum.inl y) := fun h ↦
      hyA ((mem_residualCut_iff_reach_of_active (mem_activeVerts_of_mem_inc hy_inc)).mpr h)
    have he_neg := hR_step hxR (resAdj_inl_inr_false H φ x e |>.mpr ⟨he, hx_inc⟩)
    have he_pos : ¬ R (Sum.inr (e, true)) := fun h ↦
      hyR (hR_step h (resAdj_inr_true_inl H φ e y |>.mpr ⟨he, hy_inc⟩))
    cases hφe : φ e with
    | none => exact False.elim (he_pos (hR_step he_neg
        (resAdj_inr_false_inr_true H φ e e |>.mpr ⟨rfl, he, ⟨x, hx_inc⟩, hφe⟩)))
    | some p =>
      rcases p with ⟨u, w⟩; obtain ⟨_, hu_inc, hw_inc⟩ := hφ.1 e (u, w) hφe
      have huR := hR_step he_neg (resAdj_inr_false_inl H φ e u |>.mpr ⟨w, hφe⟩)
      have hwR : ¬ R (Sum.inl w) := fun h ↦
        he_pos (hR_step h (resAdj_inl_inr_true H φ w e |>.mpr ⟨u, hφe⟩))
      exact ⟨u, (mem_residualCut_iff_reach_of_active (mem_activeVerts_of_mem_inc hu_inc)).mpr huR,
        w, fun hwA ↦ hwR ((mem_residualCut_iff_reach_of_active
          (mem_activeVerts_of_mem_inc hw_inc)).mp hwA), rfl⟩
  have hA_noback : ∀ e u w, φ e = some (u, w) → w ∈ A → u ∈ A := fun e u w hφe hwA ↦ by
    obtain ⟨he, hu_inc, hw_inc⟩ := hφ.1 e (u, w) hφe
    have hwR := (mem_residualCut_iff_reach_of_active (mem_activeVerts_of_mem_inc hw_inc)).mp hwA
    have he_pos := hR_step hwR (resAdj_inl_inr_true H φ w e |>.mpr ⟨u, hφe⟩)
    have he_neg := hR_step he_pos (resAdj_inr_true_inr_false H φ e e |>.mpr
      ⟨rfl, he, ⟨u, hu_inc⟩, by simp [hφe]⟩)
    exact (mem_residualCut_iff_reach_of_active (mem_activeVerts_of_mem_inc hu_inc)).mpr
      (hR_step he_neg (resAdj_inr_false_inl H φ e u |>.mpr ⟨w, hφe⟩))
  have hval_eq : (H.cutCard A : ℤ) = H.hyperFlowVal S φ :=
    ((hyperFlowVal_eq_cutCard_iff hφ hS hA_term).mpr ⟨hA_sat, hA_noback⟩).symm
  have hA_min : H.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) S T A := by
    rw [isMinTerminalCut_iff]; refine ⟨hA_term, fun B hB ↦ ?_⟩
    rw [cutVal_one_eq_cutCard, cutVal_one_eq_cutCard]
    exact Int.ofNat_le.mp (hval_eq.trans_le (hyperFlowVal_le_cutCard hφ hS hB))
  refine ⟨hval_eq, ?_⟩; symm
  rw [sourceMinimalMinTerminalCut_eq_iff (fun _ _ ↦ Nat.zero_le _) hS hST]
  refine ⟨hA_min, fun B hB ↦ ?_⟩
  have hB_card : H.cutCard B = H.cutCard A := by
    simpa only [cutVal_one_eq_cutCard] using hB.val_eq hA_min
  obtain ⟨hB_sat, _⟩ := (hyperFlowVal_eq_cutCard_iff hφ hS hB.1).mp
    (hval_eq.symm.trans (by exact_mod_cast hB_card.symm))
  let Lift : RoutingNode V E → Prop
    | Sum.inl v => v ∈ B ∧ v ∈ H.activeVerts
    | Sum.inr (e, false) => e ∈ H.activeEdges ∧ ∃ x ∈ H.inc e, x ∈ B
    | Sum.inr (e, true) => e ∈ H.activeEdges ∧ H.inc e ⊆ B
  have hLift_step : ∀ {p q}, H.ResAdj φ p q → Lift p → Lift q := by
    intro p q hpq hp
    rcases p with v | ⟨e₁, b₁⟩ <;> rcases q with u | ⟨e₂, b₂⟩
    · exact False.elim hpq
    · cases b₂
      · exact ⟨mem_activeEdges_iff.mpr ⟨hpq.1, ⟨v, hpq.2⟩⟩, ⟨v, hpq.2, hp.1⟩⟩
      · rcases hpq with ⟨u₀, hφe⟩
        obtain ⟨he, hu₀, hv_inc⟩ := hφ.1 e₂ (u₀, v) hφe
        refine ⟨mem_activeEdges_iff.mpr ⟨he, ⟨u₀, hu₀⟩⟩, fun y hy ↦ ?_⟩
        by_contra hyB
        have hc : e₂ ∈ H.cutEdges B := mem_cutEdges_iff.mpr ⟨he, ⟨v, hv_inc, hp.1⟩, ⟨y, hy, hyB⟩⟩
        rcases hB_sat e₂ hc with ⟨u', _, w', hw', h⟩
        rw [hφe] at h; cases h; exact hw' hp.1
    · cases b₁
      · rcases hpq with ⟨w₀, hφe⟩
        obtain ⟨he, hu_inc, _⟩ := hφ.1 e₁ (u, w₀) hφe
        refine ⟨?_, mem_activeVerts_of_mem_inc hu_inc⟩
        by_contra huB
        rcases hp.2 with ⟨x, hx_inc, hxB⟩
        have hc : e₁ ∈ H.cutEdges B := mem_cutEdges_iff.mpr ⟨he, ⟨x, hx_inc, hxB⟩, ⟨u, hu_inc, huB⟩⟩
        rcases hB_sat e₁ hc with ⟨u', hu', _, _, h⟩
        rw [hφe] at h; cases h; exact huB hu'
      · exact ⟨hp.2 hpq.2, mem_activeVerts_of_mem_inc hpq.2⟩
    · cases b₁ <;> cases b₂
      · exact False.elim hpq
      · rcases hpq with ⟨rfl, he, _, hφe⟩
        refine ⟨hp.1, fun y hy ↦ ?_⟩
        by_contra hyB
        rcases hp.2 with ⟨x, hx_inc, hxB⟩
        have hc : e₁ ∈ H.cutEdges B := mem_cutEdges_iff.mpr ⟨he, ⟨x, hx_inc, hxB⟩, ⟨y, hy, hyB⟩⟩
        rcases hB_sat e₁ hc with ⟨_, _, _, _, h⟩
        rw [hφe] at h; cases h
      · rcases hpq with ⟨rfl, _, hne, _⟩
        rcases hne with ⟨x, hx⟩
        exact ⟨hp.1, ⟨x, hx, hp.2 hx⟩⟩
      · exact False.elim hpq
  have hR_lift : ∀ {q}, R q → Lift q := by
    rintro q ⟨s, hs, hrel⟩
    rcases Finset.mem_inter.mp hs with ⟨hsS, hs_act⟩
    have hsB : Lift (Sum.inl s) := ⟨((isTerminalCut_iff H S T B).mp hB.1).2.1 hsS, hs_act⟩
    induction hrel with
    | refl => exact hsB
    | tail _ hadj ih => exact hLift_step hadj ih
  intro v hvA
  rcases mem_residualCut_iff.mp hvA with hvS | ⟨_, hRv⟩
  · exact ((isTerminalCut_iff H S T B).mp hB.1).2.1 hvS
  · exact (hR_lift hRv).1

end FlowCutDuality

/-! ### Residual adjacency lists and layered BFS distance bounds -/

section ResidualBFS

variable {V E : Type*}

/-- Outgoing residual neighbor list at node `x` in `G_φ(H)`, of total length `≤ 5 p(H)` across
`H.routingNodes`. -/
noncomputable def resOut [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (φ : E → Option (V × V)) : RoutingNode V E → List (RoutingNode V E)
  | Sum.inl v =>
      ((H.incEdges v).toList.map fun e ↦ Sum.inr (e, false)) ++
        (((H.incEdges v).toList.filter fun e ↦
            match φ e with | some (_, w) => decide (w = v) | none => false).map
          fun e ↦ Sum.inr (e, true))
  | Sum.inr (e, false) =>
      match φ e with
      | some (u, _) => [Sum.inl u]
      | none => if e ∈ H.edges ∧ (H.inc e).Nonempty then [Sum.inr (e, true)] else []
  | Sum.inr (e, true) =>
      ((H.inc e).toList.map Sum.inl) ++
        if e ∈ H.edges ∧ (H.inc e).Nonempty ∧ (φ e).isSome then [Sum.inr (e, false)] else []

/-- For any incidence-supported routing assignment `φ`, `H.resOut φ x` enumerates the exact
residual out-neighborhood `{y | H.ResAdj φ x y}`. -/
theorem mem_resOut_iff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {φ : E → Option (V × V)}
    (hsupp : ∀ e p, φ e = some p → e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e)
    (x y : RoutingNode V E) : y ∈ H.resOut φ x ↔ H.ResAdj φ x y := by
  rcases x with v | ⟨e₁, b₁⟩ <;> rcases y with u | ⟨e₂, b₂⟩
  · simp [resOut]
  · cases b₂
    · simp [resOut]
    · simp only [resOut, List.mem_append, List.mem_map, Finset.mem_toList, mem_incEdges_iff,
        Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, List.mem_filter,
        and_true, exists_eq_right, false_or, resAdj_inl_inr_true]
      refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨u₀, hφe⟩ ↦ ?_⟩
      · cases hφe : φ e₂ with
        | none => simp [hφe] at h
        | some p => simp only [hφe, decide_eq_true_eq] at h; exact ⟨p.1, h ▸ rfl⟩
      · obtain ⟨he, _, hv_inc⟩ := hsupp e₂ (u₀, v) hφe; exact ⟨⟨he, hv_inc⟩, by simp [hφe]⟩
  · cases b₁
    · dsimp only [resOut]; cases hφe : φ e₁ with
      | none => by_cases h : e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty <;> simp [h, hφe]
      | some p => rcases p with ⟨u₀, w₀⟩; simp [hφe, eq_comm]
    · dsimp only [resOut]
      by_cases h : e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ (φ e₁).isSome <;>
        simp [h, and_iff_right_of_imp H.mem_edges_of_mem_inc]
  · cases b₁ <;> cases b₂
    · dsimp only [resOut]; cases φ e₁ with
      | none => by_cases h : e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty <;> simp [h]
      | some _ => simp
    · dsimp only [resOut]; cases hφe : φ e₁ with
      | none =>
        by_cases h : e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty
        · simp [h, hφe, eq_comm]
        · simp only [h, ↓reduceIte, List.not_mem_nil, resAdj_inr_false_inr_true, false_iff]
          rintro ⟨_, he, hne, _⟩; exact h ⟨he, hne⟩
      | some _ => simp [hφe]
    · dsimp only [resOut]
      by_cases h : e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ (φ e₁).isSome
      · rcases h with ⟨he, hne, his⟩
        simp [he, hne, his, Option.isSome_iff_ne_none.mp his, eq_comm]
      · simp only [h, ↓reduceIte, List.mem_append, List.mem_map, Finset.mem_toList, reduceCtorEq,
          and_false, exists_false, List.not_mem_nil, or_self, resAdj_inr_true_inr_false, false_iff]
        rintro ⟨_, he, hne, hφe⟩; exact h ⟨he, hne, Option.isSome_iff_ne_none.mpr hφe⟩
    · dsimp only [resOut]
      by_cases h : e₁ ∈ H.edges ∧ (H.inc e₁).Nonempty ∧ (φ e₁).isSome <;> simp [h]

/-- The total length of residual adjacency lists over `H.routingNodes` is at most `5 H.reprSize`. -/
theorem sum_length_resOut_le [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (φ : E → Option (V × V)) :
    ∑ x ∈ H.routingNodes, (H.resOut φ x).length ≤ 5 * H.reprSize := by
  rw [routingNodes_def, Finset.sum_disjSum, Finset.sum_product]
  have hV : ∑ v ∈ H.activeVerts, (H.resOut φ (Sum.inl v)).length ≤ 2 * H.reprSize := by
    calc ∑ v ∈ H.activeVerts, (H.resOut φ (Sum.inl v)).length
      _ ≤ ∑ v ∈ H.activeVerts, 2 * H.degree v := Finset.sum_le_sum fun v _ ↦ by
          simp only [resOut, List.length_append, List.length_map, Finset.length_toList, degree_def]
          have hfilt := List.length_filter_le
            (fun e ↦ match φ e with | some (_, w) => decide (w = v) | none => false)
            (H.incEdges v).toList
          rw [Finset.length_toList] at hfilt; omega
      _ ≤ ∑ v ∈ H.verts, 2 * H.degree v := Finset.sum_le_sum_of_subset H.activeVerts_subset_verts
      _ = 2 * H.reprSize := by rw [← Finset.mul_sum, H.sum_degree_eq_reprSize]
  have hE : ∑ e ∈ H.activeEdges, ∑ b ∈ (Finset.univ : Finset Bool),
      (H.resOut φ (Sum.inr (e, b))).length ≤ 3 * H.reprSize := by
    calc ∑ e ∈ H.activeEdges, ∑ b ∈ (Finset.univ : Finset Bool),
          (H.resOut φ (Sum.inr (e, b))).length
      _ ≤ ∑ e ∈ H.activeEdges, 3 * #(H.inc e) := Finset.sum_le_sum fun e he ↦ by
          have hpos : 1 ≤ #(H.inc e) := Finset.card_pos.mpr (mem_activeEdges_iff.mp he).2
          have hf : (H.resOut φ (Sum.inr (e, false))).length ≤ 1 := by
            dsimp only [resOut]; cases φ e with
            | none => by_cases h : e ∈ H.edges ∧ (H.inc e).Nonempty <;> simp [h]
            | some _ => simp
          have ht : (H.resOut φ (Sum.inr (e, true))).length ≤ #(H.inc e) + 1 := by
            dsimp only [resOut]
            by_cases h : e ∈ H.edges ∧ (H.inc e).Nonempty ∧ (φ e).isSome <;> simp [h]
          have huniv : ∑ b ∈ (Finset.univ : Finset Bool), (H.resOut φ (Sum.inr (e, b))).length =
              (H.resOut φ (Sum.inr (e, false))).length +
                (H.resOut φ (Sum.inr (e, true))).length := by simp [Nat.add_comm]
          omega
      _ ≤ ∑ e ∈ H.edges, 3 * #(H.inc e) := Finset.sum_le_sum_of_subset H.activeEdges_subset_edges
      _ = 3 * H.reprSize := by rw [← Finset.mul_sum, reprSize_def]
  omega

/-- Constant-time boolean test checking whether an initially residual arc `(x, y)` in `G_{φ₀}(H)`
remains residual under a modified assignment `φ`. -/
def resAdjCheck [DecidableEq V] (φ : E → Option (V × V)) :
    RoutingNode V E → RoutingNode V E → Bool
  | Sum.inl _, Sum.inr (_, false) => true
  | Sum.inr (_, true), Sum.inl _ => true
  | Sum.inr (e, false), Sum.inr (_, true) => (φ e).isNone
  | Sum.inr (e, true), Sum.inr (_, false) => (φ e).isSome
  | Sum.inr (e, false), Sum.inl u =>
      match φ e with | some (u', _) => decide (u' = u) | none => false
  | Sum.inl w, Sum.inr (e, true) =>
      match φ e with | some (_, w') => decide (w' = w) | none => false
  | _, _ => false

/-- For any pair `(x, y)` that was residual under `φ₀`, `resAdjCheck φ x y = true` holds if and
only if `H.ResAdj φ x y`. -/
theorem resAdjCheck_eq_true_iff [DecidableEq V] {H : MultiHypergraph V E}
    {φ₀ φ : E → Option (V × V)} {x y : RoutingNode V E} (h₀ : H.ResAdj φ₀ x y) :
    resAdjCheck φ x y = true ↔ H.ResAdj φ x y := by
  rcases x with v | ⟨e₁, b₁⟩ <;> rcases y with u | ⟨e₂, b₂⟩
  · exact False.elim h₀
  · cases b₂
    · simp [resAdjCheck, h₀.1, h₀.2]
    · simp only [resAdjCheck, resAdj_inl_inr_true]; cases φ e₂ with
      | none => simp
      | some p => rcases p with ⟨u', w'⟩; simp [eq_comm]
  · cases b₁
    · simp only [resAdjCheck, resAdj_inr_false_inl]; cases φ e₁ with
      | none => simp
      | some p => rcases p with ⟨u', w'⟩; simp [eq_comm]
    · simp [resAdjCheck, h₀.1, h₀.2]
  · cases b₁ <;> cases b₂
    · exact False.elim h₀
    · rcases h₀ with ⟨rfl, he, hne, _⟩; simp [resAdjCheck, he, hne, Option.isNone_iff_eq_none]
    · rcases h₀ with ⟨rfl, he, hne, _⟩; simp [resAdjCheck, he, hne, Option.isSome_iff_ne_none]
    · exact False.elim h₀

/-- Exact `n`-step directed reachability from a starting finset `S₀` along `R`. -/
@[expose] def ReachIn {α : Type*} (R : α → α → Prop) (S₀ : Finset α) : α → ℕ → Prop
  | x, 0 => x ∈ S₀
  | y, n + 1 => ∃ x, ReachIn R S₀ x n ∧ R x y

@[simp, grind =] lemma reachIn_zero {α : Type*} (R : α → α → Prop) (S₀ : Finset α) (x : α) :
    ReachIn R S₀ x 0 ↔ x ∈ S₀ := Iff.rfl

@[simp, grind =] lemma reachIn_succ {α : Type*} (R : α → α → Prop) (S₀ : Finset α) (y : α)
    (n : ℕ) : ReachIn R S₀ y (n + 1) ↔ ∃ x, ReachIn R S₀ x n ∧ R x y := Iff.rfl

/-- `y` is reachable in some finite number of steps from `S₀` if and only if `ReflTransGen R s y`
holds for some `s ∈ S₀`. -/
theorem exists_reachIn_iff {α : Type*} (R : α → α → Prop) (S₀ : Finset α) (y : α) :
    (∃ n, ReachIn R S₀ y n) ↔ ∃ s ∈ S₀, Relation.ReflTransGen R s y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero => exact ⟨y, hn, .refl⟩
    | succ n ih =>
      rcases hn with ⟨x, hx, hxy⟩; obtain ⟨s, hs, hsx⟩ := ih x hx; exact ⟨s, hs, hsx.tail hxy⟩
  · rintro ⟨s, hs, hrel⟩
    induction hrel with
    | refl => exact ⟨0, hs⟩
    | tail _ hxy ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, ⟨_, hn, hxy⟩⟩

private noncomputable def bfsLoop [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (φ : E → Option (V × V)) (vis frontier : Finset (RoutingNode V E))
    (dist : RoutingNode V E → ℕ) (k : ℕ) :
    Finset (RoutingNode V E) × (RoutingNode V E → ℕ) × ℕ :=
  if frontier = ∅ then
    (vis, dist, 1)
  else
    let stepWork := 1 + ∑ x ∈ frontier, (1 + (H.resOut φ x).length)
    let cand := (frontier.biUnion fun x ↦ (H.resOut φ x).toFinset) ∩ H.routingNodes
    let next := cand \ vis
    if next = ∅ then
      (vis, dist, stepWork)
    else
      let dist' : RoutingNode V E → ℕ := fun y ↦ if y ∈ next then k + 1 else dist y
      let res := H.bfsLoop φ (vis ∪ next) next dist' (k + 1)
      (res.1, res.2.1, stepWork + res.2.2)
termination_by #(H.routingNodes \ vis)
decreasing_by
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr ‹¬ next = ∅›
  have hz_mem : z ∈ H.routingNodes \ vis := by
    rcases Finset.mem_sdiff.mp hz with ⟨hz_cand, hz_vis⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz_cand).2, hz_vis⟩
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
  · have hz' := hsub hz_mem
    rw [Finset.mem_sdiff, Finset.mem_union] at hz'
    exact hz'.2 (Or.inr hz)

/-- Layered breadth-first search from `(S ∩ H.activeVerts).image Sum.inl` in `G_φ(H)`, returning
`(vis, dist, work)`. -/
noncomputable def bfs [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (S : Finset V) (φ : E → Option (V × V)) :
    Finset (RoutingNode V E) × (RoutingNode V E → ℕ) × ℕ :=
  let L₀ : Finset (RoutingNode V E) := (S ∩ H.activeVerts).image Sum.inl
  let res := H.bfsLoop φ L₀ L₀ (fun _ ↦ 0) 0
  (res.1, res.2.1, 1 + res.2.2)

private lemma bfsLoop_work_le [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (φ : E → Option (V × V)) (vis frontier : Finset (RoutingNode V E))
    (dist : RoutingNode V E → ℕ) (k : ℕ) (hFV : frontier ⊆ vis) :
    1 ≤ (H.bfsLoop φ vis frontier dist k).2.2 ∧
      (H.bfsLoop φ vis frontier dist k).2.2 ≤
        1 + ∑ x ∈ (H.routingNodes \ vis) ∪ frontier, (2 + (H.resOut φ x).length) := by
  have hstep_le : ∀ F : Finset (RoutingNode V E), F ≠ ∅ →
      1 + ∑ x ∈ F, (1 + (H.resOut φ x).length) ≤ ∑ x ∈ F, (2 + (H.resOut φ x).length) := by
    intro F hF; obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have h1 : 1 ≤ ∑ _x ∈ F, 1 := by simpa using Finset.card_pos.mpr ⟨x₀, hx₀⟩
    calc 1 + ∑ x ∈ F, (1 + (H.resOut φ x).length)
      _ ≤ (∑ _x ∈ F, 1) + ∑ x ∈ F, (1 + (H.resOut φ x).length) := Nat.add_le_add_right h1 _
      _ = ∑ x ∈ F, (2 + (H.resOut φ x).length) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by omega
  fun_induction H.bfsLoop φ vis frontier dist k with
  | case1 vis dist k => exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | case2 vis frontier dist k hF stepWork cand next hN =>
    exact ⟨Nat.le_add_right 1 _, le_trans (hstep_le frontier hF) (le_trans
      (Finset.sum_le_sum_of_subset Finset.subset_union_right) (Nat.le_add_left _ _))⟩
  | case3 vis frontier dist k hF stepWork cand next hN dist' res ih =>
    have hnext_sub : next ⊆ H.routingNodes \ vis := fun z hz ↦ by
      rcases Finset.mem_sdiff.mp hz with ⟨hc, hzv⟩
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hc).2, hzv⟩
    have hunion_eq : (H.routingNodes \ (vis ∪ next)) ∪ next = H.routingNodes \ vis := by
      ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
      have hz := @hnext_sub z; simp only [Finset.mem_sdiff] at hz; tauto
    have hdisj : Disjoint (H.routingNodes \ vis) frontier :=
      Finset.disjoint_left.mpr fun z hz hzf ↦ (Finset.mem_sdiff.mp hz).2 (hFV hzf)
    obtain ⟨_, hrec⟩ := ih Finset.subset_union_right
    rw [hunion_eq] at hrec
    have hstep := hstep_le frontier hF
    rw [Finset.sum_union hdisj]; dsimp only [res]; exact ⟨by omega, by omega⟩

/-- Combinatorial work bound `1 ≤ work ≤ 2 + 11 H.reprSize` for `H.bfs S φ`. -/
theorem bfs_work_bounds [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (S : Finset V) (φ : E → Option (V × V)) :
    1 ≤ (H.bfs S φ).2.2 ∧ (H.bfs S φ).2.2 ≤ 2 + 11 * H.reprSize := by
  set L₀ : Finset (RoutingNode V E) := (S ∩ H.activeVerts).image Sum.inl
  have hL₀ : L₀ ⊆ H.routingNodes := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    exact inl_mem_routingNodes_iff.mpr (Finset.mem_inter.mp hv).2
  obtain ⟨h1, h2⟩ := H.bfsLoop_work_le φ L₀ L₀ (fun _ ↦ 0) 0 Finset.Subset.rfl
  rw [Finset.sdiff_union_of_subset hL₀] at h2
  have hsum : ∑ x ∈ H.routingNodes, (2 + (H.resOut φ x).length) ≤ 11 * H.reprSize := by
    rw [Finset.sum_add_distrib]
    have hc := H.card_routingNodes_le
    have hr := H.sum_length_resOut_le φ
    have hconst : ∑ _x ∈ H.routingNodes, 2 = 2 * #H.routingNodes := by simp [Nat.mul_comm]
    omega
  have hb_eq : (H.bfs S φ).2.2 = 1 + (H.bfsLoop φ L₀ L₀ (fun _ ↦ 0) 0).2.2 := rfl
  rw [hb_eq]; omega

/-- Exact reachability and 1-Lipschitz shortest-path distance specification of `H.bfs S φ`. -/
theorem bfs_spec [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {S T : Finset V} {φ : E → Option (V × V)} (hφ : H.IsHyperFlow S T φ) :
    let L₀ : Finset (RoutingNode V E) := (S ∩ H.activeVerts).image Sum.inl
    let res := H.bfs S φ
    res.1 ⊆ H.routingNodes ∧
      (∀ s ∈ L₀, s ∈ res.1 ∧ res.2.1 s = 0) ∧
      (∀ x, x ∈ res.1 ↔ ∃ s ∈ L₀, Relation.ReflTransGen (H.ResAdj φ) s x) ∧
      (∀ x ∈ res.1, ReachIn (H.ResAdj φ) L₀ x (res.2.1 x)) ∧
      (∀ x ∈ res.1, ∀ y, H.ResAdj φ x y → y ∈ res.1 ∧ res.2.1 y ≤ res.2.1 x + 1) := by
  set L₀ : Finset (RoutingNode V E) := (S ∩ H.activeVerts).image Sum.inl
  have hloop : ∀ vis frontier dist k,
      frontier ⊆ vis → vis ⊆ H.routingNodes → L₀ ⊆ vis →
      (∀ s ∈ L₀, dist s = 0) →
      (∀ x ∈ vis, dist x ≤ k ∧ ReachIn (H.ResAdj φ) L₀ x (dist x)) →
      (∀ x ∈ vis, dist x = k ↔ x ∈ frontier) →
      (∀ x ∈ vis, dist x < k → ∀ y, H.ResAdj φ x y → y ∈ vis ∧ dist y ≤ dist x + 1) →
      let r := H.bfsLoop φ vis frontier dist k
      r.1 ⊆ H.routingNodes ∧ L₀ ⊆ r.1 ∧ (∀ s ∈ L₀, r.2.1 s = 0) ∧
        (∀ x ∈ r.1, ReachIn (H.ResAdj φ) L₀ x (r.2.1 x)) ∧
        (∀ x ∈ r.1, ∀ y, H.ResAdj φ x y → y ∈ r.1 ∧ r.2.1 y ≤ r.2.1 x + 1) := by
    intro vis frontier dist k
    fun_induction H.bfsLoop φ vis frontier dist k with
    | case1 vis dist k =>
      intro _ hVR hLV hL0 hreach hfk hclosed
      refine ⟨hVR, hLV, hL0, fun x hx ↦ (hreach x hx).2, fun x hx y hxy ↦ ?_⟩
      have hxk : dist x ≠ k := fun heq ↦ Finset.notMem_empty x ((hfk x hx).mp heq)
      exact hclosed x hx (Nat.lt_of_le_of_ne (hreach x hx).1 hxk) y hxy
    | case2 vis frontier dist k hF stepWork cand next hN =>
      intro _ hVR hLV hL0 hreach hfk hclosed
      refine ⟨hVR, hLV, hL0, fun x hx ↦ (hreach x hx).2, fun x hx y hxy ↦ ?_⟩
      by_cases hxk : dist x < k
      · exact hclosed x hx hxk y hxy
      · have heq : dist x = k := le_antisymm (hreach x hx).1 (Nat.not_lt.mp hxk)
        have hxf : x ∈ frontier := (hfk x hx).mp heq
        have hy_cand : y ∈ cand := Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr
            ⟨x, hxf, List.mem_toFinset.mpr ((mem_resOut_iff hφ.1 x y).mpr hxy)⟩,
            (hxy.mem_routingNodes hφ).2⟩
        have hy_vis : y ∈ vis := by
          by_contra hyn
          have hmem : y ∈ next := Finset.mem_sdiff.mpr ⟨hy_cand, hyn⟩
          rw [hN] at hmem; exact Finset.notMem_empty y hmem
        exact ⟨hy_vis, by dsimp only; rw [heq]; exact le_trans (hreach y hy_vis).1 (Nat.le_succ k)⟩
    | case3 vis frontier dist k hF stepWork cand next hN dist' res ih =>
      intro hFV hVR hLV hL0 hreach hfk hclosed
      have hnext_sub : next ⊆ H.routingNodes := fun z hz ↦
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2
      have hdisj : ∀ z ∈ vis, z ∉ next := fun z hzv hzn ↦ (Finset.mem_sdiff.mp hzn).2 hzv
      have hd_vis : ∀ z ∈ vis, dist' z = dist z := fun z hzv ↦ by simp [dist', hdisj z hzv]
      exact ih Finset.subset_union_right (Finset.union_subset hVR hnext_sub)
        (hLV.trans Finset.subset_union_left)
        (fun s hs ↦ (hd_vis s (hLV hs)).trans (hL0 s hs))
        (fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hzv | hzn
          · rw [hd_vis z hzv]; exact ⟨Nat.le_succ_of_le (hreach z hzv).1, (hreach z hzv).2⟩
          · have hdn : dist' z = k + 1 := by simp [dist', hzn]
            rw [hdn]; refine ⟨le_rfl, ?_⟩
            rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hzn).1).1 with
              ⟨x, hxf, hy_out⟩
            have hx_vis := hFV hxf
            exact ⟨x, ((hfk x hx_vis).mpr hxf) ▸ (hreach x hx_vis).2,
              (mem_resOut_iff hφ.1 x z).mp (List.mem_toFinset.mp hy_out)⟩)
        (fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hzv | hzn
          · rw [hd_vis z hzv]; simp only [hdisj z hzv, iff_false]
            have := (hreach z hzv).1; omega
          · have hdn : dist' z = k + 1 := by simp [dist', hzn]
            rw [hdn]; simp [hzn])
        (fun z hz hzk y hzy ↦ by
          have hzn : z ∉ next := fun h ↦ by
            have hdn : dist' z = k + 1 := by simp [dist', h]
            omega
          have hzv : z ∈ vis := (Finset.mem_union.mp hz).resolve_right hzn
          rw [hd_vis z hzv] at hzk ⊢
          by_cases hlt : dist z < k
          · obtain ⟨hyv, hdy⟩ := hclosed z hzv hlt y hzy
            exact ⟨Finset.mem_union_left _ hyv, (hd_vis y hyv).le.trans hdy⟩
          · have heq : dist z = k := le_antisymm (hreach z hzv).1 (Nat.not_lt.mp hlt)
            have hzf : z ∈ frontier := (hfk z hzv).mp heq
            have hy_cand : y ∈ cand := Finset.mem_inter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨z, hzf, List.mem_toFinset.mpr
                ((mem_resOut_iff hφ.1 z y).mpr hzy)⟩, (hzy.mem_routingNodes hφ).2⟩
            by_cases hyv : y ∈ vis
            · refine ⟨Finset.mem_union_left _ hyv, ?_⟩
              rw [hd_vis y hyv]; have := (hreach y hyv).1; omega
            · have hyn : y ∈ next := Finset.mem_sdiff.mpr ⟨hy_cand, hyv⟩
              have hdyn : dist' y = k + 1 := by simp [dist', hyn]
              exact ⟨Finset.mem_union_right _ hyn, by rw [hdyn, heq]⟩)
  have hL₀_sub : L₀ ⊆ H.routingNodes := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    exact inl_mem_routingNodes_iff.mpr (Finset.mem_inter.mp hv).2
  obtain ⟨hVR, hLV, hL0, hreach, hclosed⟩ := hloop L₀ L₀ (fun _ ↦ 0) 0
    Finset.Subset.rfl hL₀_sub Finset.Subset.rfl (fun _ _ ↦ rfl)
    (fun x hx ↦ ⟨le_rfl, hx⟩) (fun x hx ↦ ⟨fun _ ↦ hx, fun _ ↦ rfl⟩)
    (fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h))
  have hcl : ∀ {a b}, a ∈ (H.bfsLoop φ L₀ L₀ (fun _ ↦ 0) 0).1 →
      Relation.ReflTransGen (H.ResAdj φ) a b → b ∈ (H.bfsLoop φ L₀ L₀ (fun _ ↦ 0) 0).1 :=
    fun ha hr ↦ by induction hr with
      | refl => exact ha
      | tail _ hxy ih => exact (hclosed _ ih _ hxy).1
  have hbfs_eq : (H.bfs S φ).1 = (H.bfsLoop φ L₀ L₀ (fun _ ↦ 0) 0).1 ∧
      (H.bfs S φ).2.1 = (H.bfsLoop φ L₀ L₀ (fun _ ↦ 0) 0).2.1 := ⟨rfl, rfl⟩
  dsimp only
  rw [hbfs_eq.1, hbfs_eq.2]
  exact ⟨hVR, fun s hs ↦ ⟨hLV hs, hL0 s hs⟩,
    fun x ↦ ⟨fun hx ↦ (exists_reachIn_iff _ _ _).mp ⟨_, hreach x hx⟩,
      fun ⟨_, hs, hr⟩ ↦ hcl (hLV hs) hr⟩, hreach, hclosed⟩

/-- Any `n`-step path from `L₀` under a `1`-Lipschitz closed distance labeling stays inside `vis`
with `dist x ≤ n`. -/
theorem reachIn_mem_vis_and_dist_le {H : MultiHypergraph V E}
    {φ : E → Option (V × V)} {L₀ vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ}
    (hL0 : ∀ s ∈ L₀, s ∈ vis ∧ dist s = 0)
    (hclosed : ∀ x ∈ vis, ∀ y, H.ResAdj φ x y → y ∈ vis ∧ dist y ≤ dist x + 1) :
    ∀ {x n}, ReachIn (H.ResAdj φ) L₀ x n → x ∈ vis ∧ dist x ≤ n := by
  intro x n h
  induction n generalizing x with
  | zero => exact ⟨(hL0 x h).1, (hL0 x h).2.le⟩
  | succ n ih =>
    rcases h with ⟨z, hz, hzx⟩
    obtain ⟨hzv, hdz⟩ := ih hz
    obtain ⟨hxv, hdx⟩ := hclosed z hzv x hzx
    exact ⟨hxv, by omega⟩

/-- **Three-node-per-vertex shortest-path bound.** Because no shortest residual walk can traverse
`3` consecutive gadget nodes `(e⁻, e⁺, e⁻)` without repeating its first node, every reachable sink
vertex `vt ∈ T ∩ H.activeVerts` (`Disjoint S T`) has shortest-path distance
`1 ≤ dist (Sum.inl vt) < 3 #H.verts`. -/
theorem dist_lt_three_mul_card_verts [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V} {φ : E → Option (V × V)} (hST : Disjoint S T)
    {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ}
    (hVR : vis ⊆ H.routingNodes)
    (hL0 : ∀ s ∈ ((S ∩ H.activeVerts).image (Sum.inl : V → RoutingNode V E)),
      s ∈ vis ∧ dist s = 0)
    (hreach : ∀ x ∈ vis,
      ReachIn (H.ResAdj φ) ((S ∩ H.activeVerts).image (Sum.inl : V → RoutingNode V E)) x (dist x))
    (hclosed : ∀ x ∈ vis, ∀ y, H.ResAdj φ x y → y ∈ vis ∧ dist y ≤ dist x + 1)
    {vt : V} (hvt : vt ∈ T ∩ H.activeVerts) (ht_vis : Sum.inl vt ∈ vis) :
    1 ≤ dist (Sum.inl vt) ∧ dist (Sum.inl vt) < 3 * #H.verts := by
  set L₀ : Finset (RoutingNode V E) := (S ∩ H.activeVerts).image Sum.inl
  set D := dist (Sum.inl vt)
  have h1 : 1 ≤ D := by
    by_contra h0
    have hD0 : dist (Sum.inl vt) = 0 := by omega
    have hr := hreach (Sum.inl vt) ht_vis
    rw [hD0] at hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, hseq⟩
    cases hseq
    exact Finset.disjoint_left.mp hST (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hvt).1
  have hex_seq : ∀ {n} {y}, ReachIn (H.ResAdj φ) L₀ y n →
      ∃ f : ℕ → RoutingNode V E, f n = y ∧ (∀ r ≤ n, ReachIn (H.ResAdj φ) L₀ (f r) r) ∧
        ∀ r < n, H.ResAdj φ (f r) (f (r + 1)) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      refine ⟨fun _ ↦ y, rfl, fun r hr ↦ ?_, fun _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt)⟩
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; exact hy
    | succ n ih =>
      intro y ⟨x, hx, hxy⟩
      obtain ⟨f₀, hfn, hfr, hfa⟩ := ih hx
      refine ⟨fun r ↦ if r = n + 1 then y else f₀ r, by simp, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_cases heq : r = n + 1
        · subst heq; simp only [↓reduceIte]; exact ⟨x, hx, hxy⟩
        · simp only [heq, ↓reduceIte]; exact hfr r (by omega)
      · by_cases heq : r = n
        · subst heq; simp [hfn, hxy]
        · have hne1 : r ≠ n + 1 := by omega
          have hne2 : r + 1 ≠ n + 1 := by omega
          simp only [hne1, hne2, ↓reduceIte]; exact hfa r (by omega)
  obtain ⟨f, hfD, hfr, hfa⟩ := hex_seq (hreach (Sum.inl vt) ht_vis)
  have hf_vis_le : ∀ r ≤ D, f r ∈ vis ∧ dist (f r) ≤ r :=
    fun r hr ↦ reachIn_mem_vis_and_dist_le hL0 hclosed (hfr r hr)
  have hf_ge : ∀ k ≤ D, D ≤ dist (f (D - k)) + k := by
    intro k hk
    induction k with
    | zero => simp [hfD, D]
    | succ k ih =>
      have hstep := (hclosed _ (hf_vis_le (D - (k + 1)) (by omega)).1 _
        (by simpa [show D - (k + 1) + 1 = D - k by omega] using hfa (D - (k + 1)) (by omega))).2
      have hprev := ih (by omega); omega
  have hf_dist : ∀ r ≤ D, dist (f r) = r := fun r hr ↦ by
    have hle := (hf_vis_le r hr).2
    have hge := hf_ge (D - r) (by omega)
    rw [show D - (D - r) = r by omega] at hge; omega
  have hno3 : ∀ r, r + 2 ≤ D → ∀ p₀ p₁ p₂,
      f r = Sum.inr p₀ → f (r + 1) = Sum.inr p₁ → f (r + 2) = Sum.inr p₂ → False := by
    intro r hr ⟨e₀, b₀⟩ ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h0 h1' h2
    have ha0 := h0 ▸ h1' ▸ hfa r (by omega); have ha1 := h1' ▸ h2 ▸ hfa (r + 1) (by omega)
    have hp1 : e₀ = e₁ ∧ b₁ = !b₀ := by
      cases b₀ <;> cases b₁ <;> first | exact False.elim ha0 | exact ⟨ha0.1, rfl⟩
    have hp2 : e₁ = e₂ ∧ b₂ = !b₁ := by
      cases b₁ <;> cases b₂ <;> first | exact False.elim ha1 | exact ⟨ha1.1, rfl⟩
    have heq : f (r + 2) = f r := by rw [h2, h0, ← hp2.1, ← hp1.1, hp2.2, hp1.2, Bool.not_not]
    have hd1 := hf_dist r (by omega); have hd2 := hf_dist (r + 2) hr
    rw [heq, hd1] at hd2; omega
  let g : Fin (D + 1) → V × Fin 3 := fun r ↦
    match f r.1 with
    | Sum.inl v => (v, 0)
    | Sum.inr _ => match f (r.1 + 1) with
      | Sum.inl v => (v, 1)
      | Sum.inr _ => match f (r.1 + 2) with
        | Sum.inl v => (v, 2)
        | Sum.inr _ => (vt, 0)
  have hg_spec : ∀ r : Fin (D + 1),
      r.1 + (g r).2.1 ≤ D ∧ f (r.1 + (g r).2.1) = Sum.inl (g r).1 := by
    intro r; dsimp only [g]; cases h0 : f r.1 with
    | inl v => exact ⟨by simpa using Nat.lt_succ_iff.mp r.2, by simpa using h0⟩
    | inr p₀ =>
      have hrD : r.1 < D := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) fun heq ↦ by
        rw [heq, hfD] at h0; cases h0
      cases h1' : f (r.1 + 1) with
      | inl v => exact ⟨hrD, h1'⟩
      | inr p₁ =>
        have hr1D : r.1 + 1 < D := Nat.lt_of_le_of_ne hrD fun heq ↦ by
          rw [heq, hfD] at h1'; cases h1'
        cases h2 : f (r.1 + 2) with
        | inl v => exact ⟨hr1D, h2⟩
        | inr p₂ => exact False.elim (hno3 r.1 hr1D p₀ p₁ p₂ h0 h1' h2)
  have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦ by
    obtain ⟨hle₁, hf₁⟩ := hg_spec r₁; obtain ⟨hle₂, hf₂⟩ := hg_spec r₂
    have hj : (g r₁).2 = (g r₂).2 := congrArg Prod.snd heq
    have hv : (g r₁).1 = (g r₂).1 := congrArg Prod.fst heq
    have hfeq : f (r₁.1 + (g r₁).2.1) = f (r₂.1 + (g r₂).2.1) := hf₁.trans (hv ▸ hf₂.symm)
    have hd := (hf_dist _ hle₁).symm.trans ((congrArg dist hfeq).trans (hf_dist _ hle₂))
    rw [hj] at hd; exact Fin.ext (by omega)
  have hg_sub : (Finset.univ : Finset (Fin (D + 1))).image g ⊆
      H.verts ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    obtain ⟨hle, hfr_eq⟩ := hg_spec r
    exact Finset.mem_product.mpr
      ⟨H.activeVerts_subset_verts (inl_mem_routingNodes_iff.mp (hfr_eq ▸ hVR (hf_vis_le _ hle).1)),
        Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hg_sub
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_product] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact ⟨h1, by omega⟩

end ResidualBFS

/-! ### Concrete non-vacuity witness for hyperedge-routing flow--cut duality -/

section Witnesses

/-- Maximum unit hyperedge-routing flow `0 → 1 → 2` on `pathThreeWitness` (`e₀ ↦ (0, 1)`,
`e₁ ↦ (1, 2)`). -/
@[expose] def pathThreeRoutingWitness : Fin 2 → Option (Fin 3 × Fin 3)
  | 0 => some (0, 1)
  | 1 => some (1, 2)

/-- Joint non-vacuity witness for `IsHyperFlow`, `hyperFlowVal`, `residualCut`, and
`sourceMinimalMinTerminalCut_eq_of_unreachable` on `pathThreeWitness`. -/
theorem pathThreeWitness_routingFlow :
    pathThreeWitness.IsHyperFlow {0} {2} pathThreeRoutingWitness ∧
      pathThreeWitness.hyperFlowVal {0} pathThreeRoutingWitness = 1 ∧
      pathThreeWitness.residualCut {0} pathThreeRoutingWitness = {0} ∧
      pathThreeWitness.sourceMinimalMinTerminalCut (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (by decide : Disjoint ({0} : Finset (Fin 3)) {2}) = {0} := by
  have hsupp : ∀ e p, pathThreeRoutingWitness e = some p →
      e ∈ pathThreeWitness.edges ∧ p.1 ∈ pathThreeWitness.inc e ∧
        p.2 ∈ pathThreeWitness.inc e := by
    intro e p hp; fin_cases e <;> simp only [pathThreeRoutingWitness, Option.some.injEq] at hp <;>
      subst hp <;> decide
  have hed : ∀ e, e ∈ pathThreeWitness.edges := fun e ↦ by fin_cases e <;> decide
  have hin1 : @Finset.filter (Fin 2) (fun e ↦ ∃ u, pathThreeRoutingWitness e = some (u, 1))
      (Classical.decPred _) pathThreeWitness.edges = {0} := by
    ext e; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp only [hed e, true_and]
    fin_cases e <;> simp [pathThreeRoutingWitness]
  have hout1 : @Finset.filter (Fin 2) (fun e ↦ ∃ w, pathThreeRoutingWitness e = some (1, w))
      (Classical.decPred _) pathThreeWitness.edges = {1} := by
    ext e; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp only [hed e, true_and]
    fin_cases e <;> simp [pathThreeRoutingWitness]
  have hφ : pathThreeWitness.IsHyperFlow {0} {2} pathThreeRoutingWitness := by
    refine ⟨hsupp, fun v _ hv0 hv2 ↦ ?_⟩
    fin_cases v
    · exact False.elim (hv0 (by decide))
    · simp [hyperFlowIn_def, hyperFlowOut_def, hin1, hout1]
    · exact False.elim (hv2 (by decide))
  let Inv : RoutingNode (Fin 3) (Fin 2) → Prop :=
    fun x ↦ x = Sum.inl 0 ∨ x = Sum.inr (0, false)
  have hInv_step : ∀ {x y}, Inv x →
      pathThreeWitness.ResAdj pathThreeRoutingWitness x y → Inv y := by
    rintro x y (rfl | rfl) hxy
    · rcases y with u | ⟨e, b⟩
      · exact False.elim hxy
      · cases b
        · fin_cases e
          · exact Or.inr rfl
          · exact False.elim ((by decide : (0 : Fin 3) ∉ pathThreeWitness.inc 1) hxy.2)
        · rcases hxy with ⟨u, hu⟩
          fin_cases e <;> simp [pathThreeRoutingWitness] at hu
    · rcases y with u | ⟨e, b⟩
      · rcases hxy with ⟨w, hw⟩
        simp only [pathThreeRoutingWitness, Option.some.injEq, Prod.mk.injEq] at hw
        exact Or.inl (congrArg Sum.inl hw.1.symm)
      · cases b
        · exact False.elim hxy
        · simp [pathThreeRoutingWitness] at hxy
  have hInv_reach : ∀ {y},
      Relation.ReflTransGen (pathThreeWitness.ResAdj pathThreeRoutingWitness) (Sum.inl 0) y →
      Inv y := fun hr ↦ by
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hstep ih => exact hInv_step ih hstep
  have hunreach : ∀ s ∈ ({0} : Finset (Fin 3)) ∩ pathThreeWitness.activeVerts,
      ∀ t ∈ ({2} : Finset (Fin 3)) ∩ pathThreeWitness.activeVerts,
      ¬ Relation.ReflTransGen (pathThreeWitness.ResAdj pathThreeRoutingWitness)
          (Sum.inl s) (Sum.inl t) := by
    intro s hs t ht hr
    obtain rfl : s = 0 := Finset.mem_singleton.mp (Finset.mem_inter.mp hs).1
    obtain rfl : t = 2 := Finset.mem_singleton.mp (Finset.mem_inter.mp ht).1
    rcases hInv_reach hr with h | h <;> cases h
  have hres : pathThreeWitness.residualCut {0} pathThreeRoutingWitness = {0} := by
    ext v; rw [mem_residualCut_iff]
    refine ⟨fun h ↦ h.elim id fun ⟨_, s, hs, hr⟩ ↦ ?_, fun h ↦ Or.inl h⟩
    obtain rfl : s = 0 := Finset.mem_singleton.mp (Finset.mem_inter.mp hs).1
    rcases hInv_reach hr with h0 | h0
    · injection h0 with hv; exact Finset.mem_singleton.mpr hv
    · cases h0
  obtain ⟨hval, hsrc⟩ := sourceMinimalMinTerminalCut_eq_of_unreachable hφ
    (by decide : ({0} : Finset (Fin 3)) ⊆ pathThreeWitness.verts)
    (by decide : Disjoint ({0} : Finset (Fin 3)) {2}) hunreach
  have hcut0 : pathThreeWitness.cutEdges {0} = {0} := by
    ext e; rw [mem_cutEdges_iff]; fin_cases e <;> decide
  rw [hres] at hval hsrc; rw [cutCard_def, hcut0] at hval
  exact ⟨hφ, by simpa using hval.symm, hres, hsrc.symm⟩

end Witnesses

end MultiHypergraph
