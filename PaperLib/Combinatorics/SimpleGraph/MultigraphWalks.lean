module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Eulerian
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Subgraph

import Mathlib.Data.Nat.Find
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.Graph.EdgeEnds
import TauCeti.Combinatorics.Graph.Simple

/-!
# Multigraph Walks, Cycles, Connected Components, and Eulerian Trails

This module provides reusable infrastructure for walks, paths, backtrack-free walks, cycles,
connected-component decompositions, simple-graph conversions, and Euler--Hierholzer trail
extremality on general multigraphs (`Graph α β`).

## Main Results

- **Walk shortening and path extraction**: `Graph.Walk.exists_lt_length_of_not_isPath`,
  `Graph.Walk.exists_isPath_le_length`, and `Graph.reachable_iff_exists_isPath`.
- **Backtrack-free walks and cycle extraction**:
  `Graph.Walk.exists_isCycle_of_not_isPath_isChain_ne`,
  `Graph.Walk.exists_isCycle_of_closed_isChain_ne`, and `Graph.exists_isCycle_of_ne_isPath`.
- **Component induction and disjoint union decomposition**:
  `Graph.ConnectedComponent.supp`, `Graph.ConnectedComponent.induce_connected`,
  `Graph.sigmaDisjointUnion`, and `Graph.iso_sigmaDisjointUnion_connectedComponents`.
- **Simple-graph conversion bridges**: `Graph.iso_ofSimpleGraph_toSimpleGraph`,
  `Graph.ncard_edgeSet_ofSimpleGraph_toSimpleGraph_lt`,
  `Graph.Walk.IsCycle.toSimpleGraphCycle`, and `SimpleGraph.Walk.IsCycle.toOfSimpleGraphCycle`.
- **Longest trails and Euler--Hierholzer characterization**: `Graph.exists_longest_isTrail`,
  `Graph.exists_edge_notMem_inc_of_connected`, `Graph.isClosed_of_longest_isTrail_isEven`, and
  `Graph.exists_isEulerianTrail_iff_ncard_odd_le_two`.

All proofs use standard Lean axioms.
-/

public section

namespace Graph

section

variable {α : Type*} {β : Type*}

/-- Any non-path walk in a multigraph strictly shortens to a walk with the same endpoints whose
vertex support and edge list are subsets of the original walk. -/
theorem Walk.exists_lt_length_of_not_isPath {G : Graph α β} {x y : α} {p : G.Walk x y}
    (hp : ¬ p.IsPath) :
    ∃ q : G.Walk x y, q.length < p.length ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  classical
  refine ⟨p.bypass, ?_, p.support_bypass_subset_support, p.edges_bypass_subset_edges⟩
  refine lt_of_le_of_ne p.length_bypass_le_length fun hlen ↦ hp ?_
  have heq_edges : p.bypass.edges = p.edges :=
    p.edges_bypass_sublist_edges.eq_of_length (by simpa [Walk.length_edges] using hlen)
  exact Walk.bypass_eq_self_iff_isPath.mp (Walk.ext_edges heq_edges)

/-- Every walk in a multigraph admits a subwalk path with the same endpoints, at most the same
length, and vertex support and edge list contained in those of the original walk. -/
theorem Walk.exists_isPath_le_length {G : Graph α β} {x y : α} (p : G.Walk x y) :
    ∃ q : G.Walk x y,
      q.IsPath ∧ q.length ≤ p.length ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  classical
  exact ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length,
    p.support_bypass_subset_support, p.edges_bypass_subset_edges⟩

/-- For a vertex `x ∈ V(G)`, another vertex `y` is reachable from `x` if and only if there exists
a path in `G` from `x` to `y`. -/
theorem reachable_iff_exists_isPath {G : Graph α β} {x y : α} (hx : x ∈ V(G)) :
    G.Reachable x y ↔ ∃ p : G.Walk x y, p.IsPath :=
  ⟨Graph.Reachable.exists_isPath, fun ⟨p, _⟩ ↦ p.reachable hx⟩

end

section

variable {α : Type*} {β : Type*}

/-- Every backtrack-free walk (`p.edges.IsChain (· ≠ ·)`) that is not a path contains a cycle on
some vertex of `p.support` whose edges all belong to `p.edges`. -/
theorem Walk.exists_isCycle_of_not_isPath_isChain_ne {G : Graph α β} {x y : α} {p : G.Walk x y}
    (hbtf : p.edges.IsChain (· ≠ ·)) (hp : ¬ p.IsPath) :
    ∃ z ∈ p.support, ∃ c : G.Walk z z, c.IsCycle ∧ c.edges ⊆ p.edges := by
  classical
  induction p with
  | nil =>
    exact absurd (Walk.isPath_iff_nil.mpr Walk.nil_nil) hp
  | @cons u w v e h p' ih =>
    rw [Walk.edges_cons, List.isChain_cons] at hbtf
    by_cases hp' : p'.IsPath
    · have hu : u ∈ p'.support := by
        rw [Walk.isPath_cons] at hp
        exact not_not.mp fun hnu ↦ hp ⟨hp', hnu⟩
      let q := p'.takeUntil u hu
      have hq_path : q.IsPath := hp'.takeUntil hu
      have he_not_q : e ∉ q.edges := by
        intro heq
        have hpref : q.edges <+: p'.edges := p'.edges_takeUntil_prefix_edges hu
        cases hq_eq : q with
        | nil =>
          simp [hq_eq, Walk.edges_nil] at heq
        | @cons _ z _ e₁ h₁ q₁ =>
          rw [hq_eq, Walk.edges_cons] at hpref heq
          have he₁_ne : e ≠ e₁ := by
            rcases hpref with ⟨t, ht⟩
            exact hbtf.1 e₁ (by simp [← ht])
          have he_q₁ : e ∈ q₁.edges := by
            simpa [he₁_ne] using heq
          have hw_not_q₁ : w ∉ q₁.support := ((Walk.isPath_cons e₁ h₁ q₁).mp (hq_eq ▸ hq_path)).2
          exact hw_not_q₁ (q₁.mem_support_of_isLink_of_mem_edges h.symm he_q₁)
      refine ⟨u, by simp [Walk.support_cons], Walk.cons e h q,
        (Walk.cons_isCycle_iff e h q).mpr ⟨hq_path, he_not_q⟩, ?_⟩
      simpa [Walk.edges_cons] using List.cons_subset_cons e (p'.edges_takeUntil_subset_edges hu)
    · obtain ⟨z, hz, c, hc, hce⟩ := ih hbtf.2 hp'
      refine ⟨z, by simpa [Walk.support_cons] using List.mem_cons_of_mem u hz, c, hc, ?_⟩
      exact List.Subset.trans hce
        (by simp [Walk.edges_cons])

/-- Every nontrivial closed backtrack-free walk contains a cycle on some vertex of its support
whose edges all belong to the walk. -/
theorem Walk.exists_isCycle_of_closed_isChain_ne {G : Graph α β} {x : α} {p : G.Walk x x}
    (hlen : 0 < p.length) (hbtf : p.edges.IsChain (· ≠ ·)) :
    ∃ z ∈ p.support, ∃ c : G.Walk z z, c.IsCycle ∧ c.edges ⊆ p.edges :=
  Walk.exists_isCycle_of_not_isPath_isChain_ne hbtf fun hp ↦
    Nat.ne_of_gt hlen (Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp))

/-- If two distinct paths in a multigraph share the same endpoints, then the multigraph contains
a cycle. -/
theorem exists_isCycle_of_ne_isPath {G : Graph α β} {x y : α} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hpq : p ≠ q) :
    ∃ z : α, ∃ c : G.Walk z z, c.IsCycle := by
  induction p with
  | nil =>
    exact absurd (Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hq)).symm hpq
  | @cons u w v e₁ h₁ p' ih =>
    obtain ⟨hp', hu_p'⟩ := (Walk.isPath_cons e₁ h₁ p').mp hp
    have he₁_p' : e₁ ∉ p'.edges :=
      fun hmem ↦ hu_p' (p'.mem_support_of_isLink_of_mem_edges h₁ hmem)
    by_cases he₁_q : e₁ ∈ q.edges
    · cases q with
      | nil =>
        simp [Walk.edges_nil] at he₁_q
      | @cons _ w₂ _ e₂ h₂ q' =>
        obtain ⟨hq', hu_q'⟩ := (Walk.isPath_cons e₂ h₂ q').mp hq
        have heeq : e₁ = e₂ := by
          by_contra hne
          have he₁_q' : e₁ ∈ q'.edges := by
            simpa [Walk.edges_cons, hne] using he₁_q
          exact hu_q' (q'.mem_support_of_isLink_of_mem_edges h₁ he₁_q')
        subst heeq
        have hweq : w = w₂ := h₁.right_unique h₂
        subst hweq
        exact ih hp' hq' fun hp'q' ↦ hpq (hp'q' ▸ rfl)
    · have hnb : ¬ G.IsBridge e₁ := by
        rw [h₁.isBridge_iff_forall_walk_mem_edges]
        push Not
        refine ⟨q.append p'.reverse, ?_⟩
        simp [Walk.edges_append, Walk.edges_reverse, he₁_q, he₁_p']
      have hcyc := (isBridge_iff_forall_cycle_notMem h₁.edge_mem).not.mp hnb
      push Not at hcyc
      obtain ⟨z, c, hc, _⟩ := hcyc
      exact ⟨z, c, hc⟩

end

section

variable {α : Type*} {β : Type*}

/-- The vertex support set of a connected component of a multigraph `G`. -/
@[expose] def ConnectedComponent.supp {G : Graph α β} (C : G.ConnectedComponent) : Set α :=
  V(C.1)

/-- Defining formula for `ConnectedComponent.supp`. -/
theorem ConnectedComponent.supp_def {G : Graph α β} (C : G.ConnectedComponent) :
    C.supp = V(C.1) := rfl

private theorem induce_connectedComponent_eq {G : Graph α β} (C : G.ConnectedComponent) :
    G.induce C.supp = C.1 := by
  refine Graph.ext rfl fun e x y ↦ ?_
  simp only [induce_isLink, ConnectedComponent.supp_def]
  refine ⟨fun ⟨he, hx, hy⟩ ↦ ?_, fun he ↦ ⟨he.mono C.2.le, he.left_mem, he.right_mem⟩⟩
  exact (C.2.isInducedSubgraph.isLink_congr hx hy).mpr he

/-- The induced subgraph on the vertex set of any connected component of `G` is connected. -/
theorem ConnectedComponent.induce_connected {G : Graph α β} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected :=
  induce_connectedComponent_eq C ▸ C.2.connected

/-- The indexed disjoint union of a family of multigraphs. -/
@[expose] def sigmaDisjointUnion {ι : Type*} {V : ι → Type*} {E : ι → Type*}
    (G : ∀ i, Graph (V i) (E i)) : Graph (Σ i, V i) (Σ i, E i) where
  vertexSet := {x | x.2 ∈ V(G x.1)}
  IsLink e x y := ∃ (hi : e.1 = x.1) (hj : e.1 = y.1), (G e.1).IsLink e.2 (hi ▸ x.2) (hj ▸ y.2)
  edgeSet := {e | e.2 ∈ E(G e.1)}
  isLink_symm := by
    rintro ⟨i, e⟩ _
    refine ⟨fun ⟨j, x⟩ ⟨k, y⟩ ⟨hi, hj, h⟩ ↦ ?_⟩
    dsimp at hi hj
    subst hi hj
    exact ⟨rfl, rfl, h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro ⟨i, e⟩ ⟨j₁, x₁⟩ ⟨k₁, y₁⟩ ⟨j₂, x₂⟩ ⟨k₂, y₂⟩ ⟨h₁j, h₁k, h₁⟩ ⟨h₂j, h₂k, h₂⟩
    dsimp at h₁j h₁k h₂j h₂k
    subst h₁j h₁k h₂j h₂k
    rcases h₁.eq_and_eq_or_eq_and_eq h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  edge_mem_iff_exists_isLink := by
    rintro ⟨i, e⟩
    refine ⟨fun he ↦ ?_, fun ⟨⟨j, x⟩, ⟨k, y⟩, ⟨hi, hj, h⟩⟩ ↦ ?_⟩
    · obtain ⟨x, y, h⟩ := (G i).exists_isLink_of_mem_edgeSet he
      exact ⟨⟨i, x⟩, ⟨i, y⟩, ⟨rfl, rfl, h⟩⟩
    · dsimp at hi hj
      subst hi hj
      exact h.edge_mem
  left_mem_of_isLink := by
    rintro ⟨i, e⟩ ⟨j, x⟩ ⟨k, y⟩ ⟨hi, hj, h⟩
    dsimp at hi hj
    subst hi hj
    exact h.left_mem

/-- Vertex set of `sigmaDisjointUnion`. -/
@[simp]
theorem sigmaDisjointUnion_vertexSet {ι : Type*} {V : ι → Type*} {E : ι → Type*}
    (G : ∀ i, Graph (V i) (E i)) :
    V(sigmaDisjointUnion G) = {x : Σ i, V i | x.2 ∈ V(G x.1)} := rfl

/-- Edge set of `sigmaDisjointUnion`. -/
@[simp]
theorem sigmaDisjointUnion_edgeSet {ι : Type*} {V : ι → Type*} {E : ι → Type*}
    (G : ∀ i, Graph (V i) (E i)) :
    E(sigmaDisjointUnion G) = {e : Σ i, E i | e.2 ∈ E(G e.1)} := rfl

/-- Incidence-link predicate of `sigmaDisjointUnion`. -/
@[simp]
theorem sigmaDisjointUnion_isLink {ι : Type*} {V : ι → Type*} {E : ι → Type*}
    (G : ∀ i, Graph (V i) (E i)) (e : Σ i, E i) (x y : Σ i, V i) :
    (sigmaDisjointUnion G).IsLink e x y ↔
      ∃ (hi : e.1 = x.1) (hj : e.1 = y.1), (G e.1).IsLink e.2 (hi ▸ x.2) (hj ▸ y.2) := Iff.rfl

/-- Incidence-link predicate of `sigmaDisjointUnion` on vertices and an edge in the same fiber. -/
theorem sigmaDisjointUnion_isLink_mk {ι : Type*} {V : ι → Type*} {E : ι → Type*}
    (G : ∀ i, Graph (V i) (E i)) (i : ι) (e : E i) (x y : V i) :
    (sigmaDisjointUnion G).IsLink ⟨i, e⟩ ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).IsLink e x y := by
  simp

/-- Incidence-link predicate of `sigmaDisjointUnion` on a constant vertex type family. -/
theorem sigmaDisjointUnion_isLink_const {ι : Type*} {W : Type*} {E : ι → Type*}
    (G : ∀ i, Graph W (E i)) (e : Σ i, E i) (x y : Σ _ : ι, W) :
    (sigmaDisjointUnion G).IsLink e x y ↔
      e.1 = x.1 ∧ e.1 = y.1 ∧ (G e.1).IsLink e.2 x.2 y.2 := by
  rcases e with ⟨i, e⟩
  rcases x with ⟨j, x⟩
  rcases y with ⟨k, y⟩
  simp only [sigmaDisjointUnion_isLink]
  refine ⟨fun ⟨hi, hj, h⟩ ↦ ⟨hi, hj, ?_⟩, fun ⟨hi, hj, h⟩ ↦ ⟨hi, hj, ?_⟩⟩
  · subst hi hj; exact h
  · subst hi hj; exact h

private def componentVertexEquiv (G : Graph α β) :
    V(G) ≃ V(sigmaDisjointUnion fun C : G.ConnectedComponent ↦ G.induce C.supp) where
  toFun x := ⟨⟨G.connectedComponentOf x.1 x.2, x.1⟩,
    G.mem_vertexSet_connectedComponentOf_self x.2⟩
  invFun y := ⟨y.1.2, y.1.1.2.le.vertexSet_mono y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv y := by
    have hC : y.1.1 = G.connectedComponentOf y.1.2 (y.1.1.2.le.vertexSet_mono y.2) :=
      y.1.1.eq_connectedComponentOf y.2
    exact Subtype.ext (Sigma.ext hC.symm (heq_of_eq rfl))

private noncomputable def edgeComponent (G : Graph α β) (e : E(G)) : G.ConnectedComponent :=
  let h := Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
  G.connectedComponentOf _ h.left_mem

private theorem edgeComponent_eq_of_isLink {G : Graph α β} {e : E(G)} {x y : α}
    (hxy : G.IsLink e.1 x y) :
    edgeComponent G e = G.connectedComponentOf x hxy.left_mem := by
  unfold edgeComponent
  set u := Classical.choose (G.exists_isLink_of_mem_edgeSet e.2)
  set v := Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
  have huv : G.IsLink e.1 u v :=
    Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
  have hreach : G.Reachable u x := by
    rcases huv.left_eq_or_eq hxy with hxu | hxv
    · exact hxu ▸ Graph.Reachable.refl huv.left_mem
    · exact hxv ▸ hxy.symm.reachable
  exact (G.connectedComponentOf_eq_connectedComponentOf_iff huv.left_mem hxy.left_mem).mpr hreach

private noncomputable def componentEdgeEquiv (G : Graph α β) :
    E(G) ≃ E(sigmaDisjointUnion fun C : G.ConnectedComponent ↦ G.induce C.supp) where
  toFun e := by
    refine ⟨⟨edgeComponent G e, e.1⟩, ?_⟩
    rw [sigmaDisjointUnion_edgeSet, Set.mem_ofPred_eq, induce_connectedComponent_eq]
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hC := edgeComponent_eq_of_isLink (e := e) hxy
    have hxC : x ∈ V((edgeComponent G e).1) :=
      hC ▸ G.mem_vertexSet_connectedComponentOf_self hxy.left_mem
    have hyC : y ∈ V((edgeComponent G e).1) :=
      hC ▸ (G.mem_vertexSet_connectedComponentOf_iff hxy.left_mem).mpr hxy.reachable
    exact ((edgeComponent G e).2.isInducedSubgraph.isLink_congr hxC hyC).mpr hxy |>.edge_mem
  invFun f := ⟨f.1.2, f.1.1.2.le.edgeSet_mono (induce_connectedComponent_eq f.1.1 ▸ f.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv f := by
    have hf : f.1.2 ∈ E(f.1.1.1) := induce_connectedComponent_eq f.1.1 ▸ f.2
    obtain ⟨x, y, hxy⟩ := f.1.1.1.exists_isLink_of_mem_edgeSet hf
    have hxyG : G.IsLink f.1.2 x y := hxy.mono f.1.1.2.le
    have hC : edgeComponent G ⟨f.1.2, hxyG.edge_mem⟩ = f.1.1 :=
      (edgeComponent_eq_of_isLink (e := ⟨f.1.2, hxyG.edge_mem⟩) hxyG).trans
        (f.1.1.eq_connectedComponentOf hxy.left_mem).symm
    exact Subtype.ext (Sigma.ext hC (heq_of_eq rfl))

/-- Every multigraph is isomorphic to the indexed disjoint union of its connected components. -/
theorem iso_sigmaDisjointUnion_connectedComponents (G : Graph α β) :
    Nonempty (G.Iso (sigmaDisjointUnion fun C : G.ConnectedComponent ↦ G.induce C.supp)) := by
  classical
  refine ⟨⟨componentVertexEquiv G, componentEdgeEquiv G, fun e x y ↦ ?_⟩⟩
  simp only [componentVertexEquiv, componentEdgeEquiv, sigmaDisjointUnion_isLink_const,
    induce_isLink, ConnectedComponent.supp_def]
  refine ⟨fun ⟨_, _, h, _, _⟩ ↦ h, fun h ↦ ?_⟩
  have hCe := edgeComponent_eq_of_isLink (e := e) h
  have hCy : G.connectedComponentOf y.1 y.2 = G.connectedComponentOf x.1 x.2 :=
    (G.connectedComponentOf_eq_connectedComponentOf_iff y.2 x.2).mpr h.symm.reachable
  have hxC : x.1 ∈ V((edgeComponent G e).1) :=
    hCe ▸ G.mem_vertexSet_connectedComponentOf_self x.2
  have hyC : y.1 ∈ V((edgeComponent G e).1) :=
    hCe ▸ (G.mem_vertexSet_connectedComponentOf_iff x.2).mpr h.reachable
  exact ⟨hCe, hCe.trans hCy.symm, h, hxC, hyC⟩

end

section

variable {α : Type*} {β : Type*}

/-- A loopless multigraph on `Set.univ` with no parallel edges is isomorphic to the graph
associated with its underlying simple graph. -/
theorem iso_ofSimpleGraph_toSimpleGraph (G : Graph α β) [G.Loopless]
    (hV : V(G) = Set.univ)
    (hpar : ∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G), (∀ x y, G.IsLink e₁ x y ↔ G.IsLink e₂ x y) → e₁ = e₂) :
    Nonempty ((Graph.ofSimpleGraph G.toSimpleGraph).Iso G) := by
  have : G.Simple := {
    eq_of_isLink := fun e₁ e₂ x y h₁ h₂ ↦ by
      refine hpar e₁ h₁.edge_mem e₂ h₂.edge_mem fun a b ↦ ?_
      have ha : a ∈ V(G) := hV ▸ Set.mem_univ a
      have hb : b ∈ V(G) := hV ▸ Set.mem_univ b
      rw [← G.edgeEnds_eq_iff_isLink ⟨e₁, h₁.edge_mem⟩ ⟨a, ha⟩ ⟨b, hb⟩,
        ← G.edgeEnds_eq_iff_isLink ⟨e₂, h₂.edge_mem⟩ ⟨a, ha⟩ ⟨b, hb⟩]
      have hends : G.edgeEnds ⟨e₁, h₁.edge_mem⟩ = G.edgeEnds ⟨e₂, h₂.edge_mem⟩ := by
        rw [(G.edgeEnds_eq_iff_isLink ⟨e₁, h₁.edge_mem⟩ ⟨x, h₁.left_mem⟩ ⟨y, h₁.right_mem⟩).mpr h₁,
          (G.edgeEnds_eq_iff_isLink ⟨e₂, h₂.edge_mem⟩ ⟨x, h₂.left_mem⟩ ⟨y, h₂.right_mem⟩).mpr h₂]
      rw [hends]
  }
  exact ⟨G.ofSimpleGraphToSimpleGraphIso⟩

/-- Collapsing a finite multigraph with at least one loop or parallel edge pair to its underlying
simple graph strictly decreases the number of edges. -/
theorem ncard_edgeSet_ofSimpleGraph_toSimpleGraph_lt {G : Graph α β} [Finite E(G)]
    (hV : V(G) = Set.univ)
    (hnon : (∃ e ∈ E(G), ∃ x, G.IsLoopAt e x) ∨
      ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(G), e₁ ≠ e₂ ∧ ∀ x y, G.IsLink e₁ x y ↔ G.IsLink e₂ x y) :
    E(Graph.ofSimpleGraph G.toSimpleGraph).ncard < E(G).ncard := by
  classical
  have hadj_of_mem : ∀ s : E(Graph.ofSimpleGraph G.toSimpleGraph),
      ∃ u v : V(G), s.1 = s(u, v) ∧ u ≠ v ∧ G.Adj u.1 v.1 := by
    rintro ⟨s, hs⟩
    obtain ⟨u, v, huv⟩ := (Graph.ofSimpleGraph G.toSimpleGraph).exists_isLink_of_mem_edgeSet hs
    have hadj : G.toSimpleGraph.Adj u v := (Graph.ofSimpleGraph_adj_iff u v).mp ⟨s, huv⟩
    exact ⟨u, v, huv.1, hadj.1, hadj.2⟩
  let pick : E(Graph.ofSimpleGraph G.toSimpleGraph) → β := fun s ↦
    Classical.choose (hadj_of_mem s).choose_spec.choose_spec.2.2
  have hpick_link : ∀ s : E(Graph.ofSimpleGraph G.toSimpleGraph),
      let u := (hadj_of_mem s).choose
      let v := (hadj_of_mem s).choose_spec.choose
      G.IsLink (pick s) u.1 v.1 := fun s ↦
    Classical.choose_spec (hadj_of_mem s).choose_spec.choose_spec.2.2
  have hpick_mem : ∀ s, pick s ∈ E(G) := fun s ↦ (hpick_link s).edge_mem
  have hpick_ends : ∀ s, G.edgeEnds ⟨pick s, hpick_mem s⟩ = s.1 := fun s ↦ by
    have hsp := (hadj_of_mem s).choose_spec.choose_spec.1
    rw [hsp]
    exact (G.edgeEnds_eq_iff_isLink ⟨pick s, hpick_mem s⟩ _ _).mpr (hpick_link s)
  have hpick_inj : Function.Injective pick := fun s₁ s₂ heq ↦ by
    apply Subtype.ext
    rw [← hpick_ends s₁, ← hpick_ends s₂]
    congr 2
  have hss : Set.range pick ⊂ E(G) := by
    refine ssubset_iff_subset_ne.mpr ⟨?_, fun hrange ↦ ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact hpick_mem s
    · rcases hnon with ⟨e, heE, x, hloop⟩ | ⟨e₁, he₁, e₂, he₂, hne, hpar⟩
      · obtain ⟨s, hs⟩ := hrange ▸ heE
        have hne_uv : (hadj_of_mem s).choose ≠ (hadj_of_mem s).choose_spec.choose :=
          (hadj_of_mem s).choose_spec.choose_spec.2.1
        have hlink := hs ▸ hpick_link s
        rcases hlink.eq_and_eq_or_eq_and_eq hloop with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
          exact hne_uv (Subtype.ext (hx₁.trans hx₂.symm))
      · obtain ⟨s₁, hs₁⟩ := hrange ▸ he₁
        obtain ⟨s₂, hs₂⟩ := hrange ▸ he₂
        obtain ⟨x, y, hxy₁⟩ := G.exists_isLink_of_mem_edgeSet he₁
        have hxy₂ : G.IsLink e₂ x y := (hpar x y).mp hxy₁
        have hx : x ∈ V(G) := hV ▸ Set.mem_univ x
        have hy : y ∈ V(G) := hV ▸ Set.mem_univ y
        have hends_eq : G.edgeEnds ⟨e₁, he₁⟩ = G.edgeEnds ⟨e₂, he₂⟩ := by
          rw [(G.edgeEnds_eq_iff_isLink ⟨e₁, he₁⟩ ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy₁,
            (G.edgeEnds_eq_iff_isLink ⟨e₂, he₂⟩ ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy₂]
        have hs_eq : s₁ = s₂ := by
          apply Subtype.ext
          rw [← hpick_ends s₁, ← hpick_ends s₂]
          have hsub₁ : (⟨pick s₁, hpick_mem s₁⟩ : E(G)) = ⟨e₁, he₁⟩ := Subtype.ext hs₁
          have hsub₂ : (⟨pick s₂, hpick_mem s₂⟩ : E(G)) = ⟨e₂, he₂⟩ := Subtype.ext hs₂
          rw [hsub₁, hsub₂, hends_eq]
        exact hne (hs₁.symm.trans (congrArg pick hs_eq |>.trans hs₂))
  have hcard_range : (Set.range pick).ncard = E(Graph.ofSimpleGraph G.toSimpleGraph).ncard := by
    rw [Set.ncard_range_of_injective hpick_inj, Nat.card_coe_set_eq]
  rw [← hcard_range]
  exact Set.ncard_lt_ncard hss (Set.toFinite E(G))

/-- Every cycle in `Graph.ofSimpleGraph H` projects to a cycle in `H`. -/
theorem Walk.IsCycle.toSimpleGraphCycle {H : SimpleGraph α} {x : α}
    {p : (Graph.ofSimpleGraph H).Walk x x} (hp : p.IsCycle) :
    ∃ q : H.Walk x x, q.IsCycle :=
  ⟨p.toSimpleGraph, (Walk.isCycle_toSimpleGraph_iff p).mpr hp⟩

end

end Graph

namespace SimpleGraph

section

variable {α : Type*}

/-- Every cycle in a simple graph `H` lifts to a cycle in `Graph.ofSimpleGraph H`. -/
theorem Walk.IsCycle.toOfSimpleGraphCycle {H : SimpleGraph α} {x : α}
    {q : H.Walk x x} (hq : q.IsCycle) :
    ∃ p : (Graph.ofSimpleGraph H).Walk x x, p.IsCycle :=
  ⟨q.toGraph, (SimpleGraph.Walk.isCycle_toGraph_iff q).mpr hq⟩

end

end SimpleGraph

namespace Graph

section

variable {α : Type*} {β : Type*}

private theorem length_le_ncard_edgeSet_of_isTrail {G : Graph α β} [Finite E(G)]
    {u v : α} {w : G.Walk u v} (hw : w.IsTrail) :
    w.length ≤ E(G).ncard := by
  classical
  have hnodup : w.edges.Nodup := (Walk.isTrail_def w).mp hw
  have hsub : (w.edges.toFinset : Set β) ⊆ E(G) := by
    intro e he
    exact w.edges_subset_edgeSet (List.mem_toFinset.mp he)
  rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hnodup, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (Set.toFinite E(G))

/-- Every finite multigraph with at least one vertex admits a trail of maximum length. -/
theorem exists_longest_isTrail {G : Graph α β} [Finite E(G)] (hV : V(G).Nonempty) :
    ∃ (u v : α) (w : G.Walk u v), w.IsTrail ∧
      ∀ (u' v' : α) (w' : G.Walk u' v'), w'.IsTrail → w'.length ≤ w.length := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (u v : α) (w : G.Walk u v), w.IsTrail ∧ w.length = k
  obtain ⟨u₀, _⟩ := hV
  have hP0 : P 0 := ⟨u₀, u₀, .nil, Walk.isTrail_nil, Walk.length_nil⟩
  obtain ⟨u, v, w, hw, hlen⟩ :=
    Nat.findGreatest_spec (P := P) (m := 0) (n := E(G).ncard) (Nat.zero_le _) hP0
  refine ⟨u, v, w, hw, fun u' v' w' hw' ↦ ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (length_le_ncard_edgeSet_of_isTrail hw') ⟨u', v', w', hw', rfl⟩

private theorem exists_isLink_crossing {G : Graph α β} {a b : α} (p : G.Walk a b)
    {S : Set α} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ e x y, G.IsLink e x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil =>
    exact absurd ha hb
  | @cons u w v e h p' ih =>
    by_cases hw : w ∈ S
    · exact ih hw hb
    · exact ⟨e, u, w, h, ha, hw⟩

/-- In a connected multigraph, if an edge lies outside a walk `w` starting in `V(G)`, then some
edge outside `w` is incident to at least one vertex of `w.support`. -/
theorem exists_edge_notMem_inc_of_connected {G : Graph α β} (hG : G.Connected)
    {u v : α} (w : G.Walk u v) (hu : u ∈ V(G)) (hex : ∃ f ∈ E(G), f ∉ w.edges) :
    ∃ e ∈ E(G), e ∉ w.edges ∧ ∃ x ∈ w.support, G.Inc e x := by
  obtain ⟨f, hfE, hfw⟩ := hex
  obtain ⟨z₁, z₂, hfz⟩ := G.exists_isLink_of_mem_edgeSet hfE
  by_cases hz₁ : z₁ ∈ w.support
  · exact ⟨f, hfE, hfw, z₁, hz₁, hfz.inc_left⟩
  · obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hu hfz.left_mem)
    obtain ⟨e, x, y, hlink, hx, hy⟩ :=
      exists_isLink_crossing p (S := {z | z ∈ w.support}) w.start_mem_support hz₁
    refine ⟨e, hlink.edge_mem, fun hew ↦ hy ?_, x, hx, hlink.inc_left⟩
    exact w.mem_support_of_isLink_of_mem_edges hlink.symm hew

private theorem odd_trail_incidence_count_iff_ne {G : Graph α β} [Finite E(G)] {u v : α}
    (w : G.Walk u v) (hw : w.IsTrail) :
    Odd ((G.incidenceSet v ∩ {e | e ∈ w.edges}).ncard +
      (G.loopSet v ∩ {e | e ∈ w.edges}).ncard) ↔ u ≠ v := by
  induction w with
  | nil =>
    simp [Walk.edges_nil]
  | @cons a z b e h w' ih =>
    rw [Walk.isTrail_cons] at hw
    obtain ⟨hw', he_not⟩ := hw
    have hfinI : (G.incidenceSet b).Finite :=
      (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet b)
    have hfinL : (G.loopSet b).Finite :=
      hfinI.subset (G.loopSet_subset_incidenceSet b)
    have hset : {f | f ∈ (Walk.cons e h w').edges} = insert e {f | f ∈ w'.edges} := by
      ext f
      simp [Walk.edges_cons]
    have hnotI : e ∉ G.incidenceSet b ∩ {f | f ∈ w'.edges} := fun hm ↦ he_not hm.2
    have hnotL : e ∉ G.loopSet b ∩ {f | f ∈ w'.edges} := fun hm ↦ he_not hm.2
    rw [hset]
    by_cases hloop : G.IsLoopAt e b
    · have hab : a = b := (hloop.eq_of_inc h.inc_left).symm
      have hzb : z = b := (hloop.eq_of_inc h.inc_right).symm
      have hinc : G.Inc e b := hloop.inc
      rw [Set.inter_insert_of_mem hinc, Set.inter_insert_of_mem hloop,
        Set.ncard_insert_of_notMem hnotI (hfinI.inter_of_left _),
        Set.ncard_insert_of_notMem hnotL (hfinL.inter_of_left _)]
      have heven_prev : Even ((G.incidenceSet b ∩ {e | e ∈ w'.edges}).ncard +
          (G.loopSet b ∩ {e | e ∈ w'.edges}).ncard) := by
        rw [← Nat.not_odd_iff_even, ih hw', hzb]
        simp
      obtain ⟨k, hk⟩ := heven_prev
      rw [hab]
      simp only [ne_eq, not_true_eq_false, iff_false]
      intro hodd
      obtain ⟨m, hm⟩ := hodd
      omega
    · by_cases hinc : G.Inc e b
      · rw [Set.inter_insert_of_mem hinc, Set.inter_insert_of_notMem hloop,
          Set.ncard_insert_of_notMem hnotI (hfinI.inter_of_left _)]
        have hab_zb : (a ≠ b) ↔ ¬ (z ≠ b) := by
          rcases hinc.eq_or_eq_of_isLink h with hba | hbz
          · have hzb : z ≠ b := fun hzb ↦ by
              rw [← hba, hzb] at h
              exact hloop h
            simp [hba.symm, hzb]
          · have hab : a ≠ b := fun hab ↦ by
              rw [hab, ← hbz] at h
              exact hloop h
            simp [hab, hbz.symm]
        rw [Nat.add_right_comm, Nat.odd_add_one, ih hw', hab_zb]
      · rw [Set.inter_insert_of_notMem hinc, Set.inter_insert_of_notMem hloop, ih hw']
        have hab : a ≠ b := fun hab ↦ hinc (hab ▸ h.inc_left)
        have hzb : z ≠ b := fun hzb ↦ hinc (hzb ▸ h.inc_right)
        simp [hab, hzb]

/-- Any trail of maximum length in a finite even multigraph is closed. -/
theorem isClosed_of_longest_isTrail_isEven {G : Graph α β} [Finite E(G)] (hG : G.IsEven)
    {u v : α} {w : G.Walk u v} (hw : w.IsTrail)
    (hmax : ∀ (u' v' : α) (w' : G.Walk u' v'), w'.IsTrail → w'.length ≤ w.length) :
    u = v := by
  by_contra huv
  have hw_pos : 0 < w.length :=
    Nat.pos_of_ne_zero fun h0 ↦ huv (Walk.eq_of_length_eq_zero h0)
  have hu : u ∈ V(G) := w.support_subset_vertexSet_of_pos hw_pos u w.start_mem_support
  have hv : v ∈ V(G) := w.end_mem_vertexSet hu
  have hfin_inc : (G.incidenceSet v).Finite :=
    (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet v)
  have hdeg_eq := G.degree_deleteEdges_add_ncard_inter {e | e ∈ w.edges} hfin_inc
  have hodd_cnt : Odd ((G.incidenceSet v ∩ {e | e ∈ w.edges}).ncard +
      (G.loopSet v ∩ {e | e ∈ w.edges}).ncard) :=
    (odd_trail_incidence_count_iff_ne w hw).mpr huv
  have heven_deg : Even (G.degree v) := (G.isEven_def.mp hG v hv).2
  have hodd_rem : Odd ((G.deleteEdges {e | e ∈ w.edges}).degree v) := by
    obtain ⟨k, hk⟩ := heven_deg
    obtain ⟨m, hm⟩ := hodd_cnt
    refine ⟨k - m - 1, ?_⟩
    omega
  have hdeg_ne : (G.deleteEdges {e | e ∈ w.edges}).degree v ≠ 0 :=
    fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd_rem)
  have hfin_inc' : ((G.deleteEdges {e | e ∈ w.edges}).incidenceSet v).Finite :=
    hfin_inc.subset fun e he ↦ ((deleteEdges_inc ..).mp he).1
  have hinc_ne : ((G.deleteEdges {e | e ∈ w.edges}).incidenceSet v).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      hdeg_ne (((G.deleteEdges {e | e ∈ w.edges}).degree_eq_zero_iff hfin_inc').mpr hemp)
  obtain ⟨e', he'_inc⟩ := hinc_ne
  obtain ⟨he'_G, he'_not⟩ := (deleteEdges_inc ..).mp he'_inc
  obtain ⟨z', hlink'⟩ := he'_G
  let w' : G.Walk u z' := w.append hlink'.toWalk
  have hw'_trail : w'.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, IsLink.edges_toWalk, List.nodup_append]
    exact ⟨(Walk.isTrail_def w).mp hw, List.nodup_singleton e',
      fun a ha b hb hab ↦ he'_not ((List.mem_singleton.mp hb) ▸ hab ▸ ha)⟩
  have hle := hmax u z' w' hw'_trail
  simp only [w', Walk.length_append, IsLink.length_toWalk] at hle
  omega

/-- **Euler--Hierholzer Trail Characterization**: a finite connected multigraph admits an
Eulerian trail (open or closed) if and only if at most two vertices have odd degree. -/
theorem exists_isEulerianTrail_iff_ncard_odd_le_two {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) :
    (∃ (u v : α) (p : G.Walk u v), p.IsEulerianTrail) ↔
      {x ∈ V(G) | Odd (G.degree x)}.ncard ≤ 2 := by
  set O := {x ∈ V(G) | Odd (G.degree x)}
  have hOfin : O.Finite := (Set.toFinite V(G)).subset fun _ hx ↦ hx.1
  refine ⟨fun ⟨u, v, p, hp⟩ ↦ ?_, fun hle ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv
      have hOempty : O = ∅ := by
        ext x
        simp only [O, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxV hodd
        by_cases hu : u ∈ V(G)
        · have heven := (hG.exists_isEulerianTrail_self_iff hu).mp ⟨p, hp⟩
          exact (Nat.not_odd_iff_even.mpr ((G.isEven_iff_forall_even_degree.mp heven) x hxV)) hodd
        · have hp0 : p.length = 0 := by
            by_contra hne0
            exact hu (p.support_subset_vertexSet_of_pos (Nat.pos_of_ne_zero hne0) u
              p.start_mem_support)
          have hEempty : E(G) = ∅ := by
            ext e
            simp only [Set.mem_empty_iff_false, iff_false]
            intro heE
            have he_mem := ((Walk.isEulerianTrail_def p).mp hp).2 heE
            have hed_nil : p.edges = [] :=
              (Walk.edges_eq_nil).mpr (Walk.length_eq_zero_iff.mp hp0)
            simp [hed_nil] at he_mem
          have hfin_inc : (G.incidenceSet x).Finite :=
            (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet x)
          have hdeg0 : G.degree x = 0 := by
            rw [G.degree_eq_zero_iff hfin_inc]
            ext e
            simp [G.mem_incidenceSet, hEempty]
          exact Nat.not_odd_zero (hdeg0 ▸ hodd)
      simp [hOempty]
    · have hOeq : O = {u, v} := ((G.exists_isEulerianTrail_iff_of_ne huv).mp ⟨p, hp⟩).2
      rw [hOeq]
      exact (Set.ncard_insert_le u {v}).trans (by simp)
  · have hevenO : Even O.ncard := G.even_ncard_odd_degree
    have hcases : O.ncard = 0 ∨ O.ncard = 2 := by
      obtain ⟨k, hk⟩ := hevenO
      omega
    rcases hcases with h0 | h2
    · have hOempty : O = ∅ := (Set.ncard_eq_zero hOfin).mp h0
      have hEven : G.IsEven := G.isEven_iff_forall_even_degree.mpr fun x hxV ↦ by
        by_contra hnot
        have hxO : x ∈ O := ⟨hxV, Nat.not_even_iff_odd.mp hnot⟩
        rw [hOempty] at hxO
        exact hxO
      obtain ⟨u, hu⟩ := hG.nonempty
      obtain ⟨p, hp⟩ := (hG.exists_isEulerianTrail_self_iff hu).mpr hEven
      exact ⟨u, u, p, hp⟩
    · obtain ⟨u, v, huv, hOeq⟩ := Set.ncard_eq_two.mp h2
      obtain ⟨p, hp⟩ := (G.exists_isEulerianTrail_iff_of_ne huv).mpr ⟨hG.isActiveConnected, hOeq⟩
      exact ⟨u, v, p, hp⟩

end

end Graph
