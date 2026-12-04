module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Bipartite Minors, Non-Separating Induced Cycles, and Admissible Contractions

This module develops bipartite minors on simple graphs following Chudnovsky, Kalai, Nevo, Novik,
and Seymour (2016) and Biedl and Vitorino (2026):

1. **Non-separating sets & cycles**: `SimpleGraph.IsNonseparating`, `ConnectedComponent.map`
   injectivity, finite component-count equivalence, and `Walk.IsInducedCycle` /
   `Walk.IsInducedNonseparatingCycle`.
2. **Admissible contractions**: `SimpleGraph.IsAdmissibleContraction`, edge-membership equivalence,
   symmetry, isomorphism invariance, and impossibility in acyclic graphs.
3. **Bipartite minor relation**: `SimpleGraph.IsBipartiteMinor`, finite one-step decomposition,
   vertex/edge cardinality bounds, preservation of bipartiteness, acyclic reduction to `H ⊑ G`,
   preorder on `Σ n : ℕ, SimpleGraph (Fin n)`, and `NoKConnectedBipartiteMinorWQOConjecture`.
4. **Separation witnesses**: witnesses separating `IsAdmissibleContraction`, `IsBipartite`, and
   `IsBipartiteMinor` from `IsMinor` and `IsStepMinor` on `Fin 3`, `Fin 4`, and `Fin 6`.

## Main declarations

* `SimpleGraph.IsNonseparating`, `SimpleGraph.isNonseparating_iff_injective_connectedComponentMap`,
  `SimpleGraph.Iso.isNonseparating_iff`,
  `SimpleGraph.Connected.isNonseparating_iff_natCard_connectedComponent_le`,
  `SimpleGraph.isNonseparating_univ`, `SimpleGraph.isNonseparating_of_connected_compl`,
  `SimpleGraph.Walk.IsInducedCycle`, `SimpleGraph.Walk.isInducedCycle_iff`,
  `SimpleGraph.Walk.IsInducedNonseparatingCycle`,
  `SimpleGraph.isInducedNonseparatingCycle_cycleGraph`.
* `SimpleGraph.IsAdmissibleContraction`, `SimpleGraph.isAdmissibleContraction_iff_exists_cycle`,
  `SimpleGraph.IsAdmissibleContraction.ne`, `SimpleGraph.IsAdmissibleContraction.symm`,
  `SimpleGraph.IsAdmissibleContraction.exists_common_neighbor`,
  `SimpleGraph.Iso.isAdmissibleContraction_iff`,
  `SimpleGraph.not_isAdmissibleContraction_of_isAcyclic`.
* `SimpleGraph.IsBipartiteMinor`, `SimpleGraph.IsOneStepBipartiteMinor`,
  `SimpleGraph.isBipartiteMinor_iff_isOneStepSeq`, `SimpleGraph.IsBipartiteMinor.card_le`,
  `SimpleGraph.IsBipartiteMinor.ncard_edgeSet_le`, `SimpleGraph.IsBipartiteMinor.isBipartite`,
  `SimpleGraph.IsAcyclic.isBipartiteMinor_iff_isContained`, `SimpleGraph.finBipartiteMinorRel`,
  `SimpleGraph.instIsPreorderFinBipartiteMinorRel`,
  `SimpleGraph.NoKConnectedBipartiteMinorWQOConjecture`.
* `SimpleGraph.isAdmissibleContraction_cycleGraph_six`,
  `SimpleGraph.not_isAdmissibleContraction_pathGraph_four`,
  `SimpleGraph.isBipartiteMinor_cycleGraph_four_six`,
  `SimpleGraph.not_isMinor_contractEdge_cycleGraph_six_zero_two`,
  `SimpleGraph.exists_isBipartiteMinor_and_not_isMinor`,
  `SimpleGraph.exists_isAdmissibleContraction_and_not_fin4`, and
  `SimpleGraph.isBipartite_cycleGraph_four_and_not_three`.
-/

public section

namespace SimpleGraph

universe u

section NonseparatingAndCycles

variable {W V : Type*} {G : SimpleGraph V}

/-- A vertex subset `S : Set V` is *non-separating* in `G` if any two vertices outside `S` that
are reachable in `G` remain reachable in `G.induce Sᶜ`. -/
def IsNonseparating (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄ (hx : x ∉ S) (hy : y ∉ S),
    G.Reachable x y → (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

/-- Definitional expansion of `SimpleGraph.IsNonseparating`. -/
lemma isNonseparating_def (G : SimpleGraph V) (S : Set V) :
    G.IsNonseparating S = ∀ ⦃x y : V⦄ (hx : x ∉ S) (hy : y ∉ S),
      G.Reachable x y → (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by rfl

/-- Characterization of `SimpleGraph.IsNonseparating`. -/
@[grind =]
lemma isNonseparating_iff {G : SimpleGraph V} {S : Set V} :
    G.IsNonseparating S ↔ ∀ ⦃x y : V⦄ (hx : x ∉ S) (hy : y ∉ S),
      G.Reachable x y → (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by rfl

/-- A set `S` is non-separating in `G` if and only if `ConnectedComponent.map` along the
inclusion `G.induce Sᶜ ↪g G` is injective. -/
theorem isNonseparating_iff_injective_connectedComponentMap {G : SimpleGraph V} {S : Set V} :
    G.IsNonseparating S ↔
      Function.Injective (ConnectedComponent.map (@Embedding.induce _ G Sᶜ).toHom) := by
  refine ⟨fun h C₁ C₂ hC ↦ ?_, fun hinj x y hx hy hxy ↦ ?_⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep C₁; obtain ⟨⟨y, hy⟩, rfl⟩ := Quot.exists_rep C₂
    exact ConnectedComponent.sound (h hx hy (ConnectedComponent.eq.mp hC))
  · exact ConnectedComponent.eq.mp (hinj (ConnectedComponent.sound hxy :
      ConnectedComponent.map (@Embedding.induce _ G Sᶜ).toHom
        ((G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩) =
      ConnectedComponent.map (@Embedding.induce _ G Sᶜ).toHom
        ((G.induce Sᶜ).connectedComponentMk ⟨y, hy⟩)))

/-- Non-separation is invariant under graph isomorphism. -/
theorem Iso.isNonseparating_iff {G' : SimpleGraph W} (e : G ≃g G') {S : Set V} :
    G'.IsNonseparating (e '' S) ↔ G.IsNonseparating S := by
  have himg : ∀ {z : V}, z ∉ S ↔ e z ∉ e '' S := fun {z} ↦
    ⟨fun hz ⟨w, hw, hwe⟩ ↦ hz (e.injective hwe ▸ hw), fun hz h ↦ hz ⟨_, h, rfl⟩⟩
  let φ : G.induce Sᶜ ≃g G'.induce (e '' S)ᶜ :=
    { toFun := fun x ↦ ⟨e x.1, himg.mp x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 ⟨e.symm y.1, h, e.apply_symm_apply _⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  refine ⟨fun h x y hx hy hxy ↦
      φ.reachable_iff.mp (h (himg.mp hx) (himg.mp hy) (e.reachable_iff.mpr hxy)),
    fun h x' y' hx' hy' hxy' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x'; obtain ⟨y, rfl⟩ := e.surjective y'
  exact φ.reachable_iff.mpr (h (himg.mpr hx') (himg.mpr hy') (e.reachable_iff.mp hxy'))

private lemma induce_walk_of_forall_mem {G : SimpleGraph V} (S : Set V) :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ S) →
      ∃ (hx : x ∈ S) (hy : y ∈ S), Nonempty ((G.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩)
  | x, _, .nil, hp => let hx := hp x (Walk.start_mem_support _); ⟨hx, hx, ⟨.nil⟩⟩
  | x, _, .cons hadj q, hp =>
    let hx : x ∈ S := hp x (Walk.start_mem_support _)
    let ⟨hy, hz, ⟨q'⟩⟩ := induce_walk_of_forall_mem S q fun z hz' ↦
      hp z (List.mem_cons_of_mem _ hz')
    ⟨hx, hz, ⟨Walk.cons (G := G.induce S) (by exact hadj : (G.induce S).Adj ⟨x, hx⟩ ⟨_, hy⟩) q'⟩⟩

/-- When `S` induces a connected subgraph of a finite graph `G`, `S` is non-separating if and only
if removing `S` does not increase the number of connected components. -/
theorem Connected.isNonseparating_iff_natCard_connectedComponent_le
    [Finite V] {G : SimpleGraph V} {S : Set V} (hS : (G.induce S).Connected) :
    G.IsNonseparating S ↔
      Nat.card (G.induce Sᶜ).ConnectedComponent ≤ Nat.card G.ConnectedComponent := by
  let f := ConnectedComponent.map (@Embedding.induce _ G Sᶜ).toHom
  refine ⟨fun h ↦ Nat.card_le_card_of_injective f
      (isNonseparating_iff_injective_connectedComponentMap.mp h), fun hle ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hS.nonempty; let C₀ : G.ConnectedComponent := G.connectedComponentMk s₀
  have hS_C₀ : ∀ s ∈ S, G.connectedComponentMk s = C₀ := fun s hs ↦
    ConnectedComponent.sound ((hS.preconnected ⟨s, hs⟩ ⟨s₀, hs₀⟩).map (Embedding.induce S).toHom)
  by_cases hC₀ : C₀ ∈ Set.range f
  · obtain ⟨c₀, hc₀⟩ := hC₀
    have hsurj : Function.Surjective f := fun C ↦ by
      obtain ⟨v, rfl⟩ := Quot.exists_rep C
      by_cases hv : v ∈ S
      · exact ⟨c₀, hc₀.trans (hS_C₀ v hv).symm⟩
      · exact ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩, rfl⟩
    let _ : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hcard_le : Fintype.card (G.induce Sᶜ).ConnectedComponent ≤
        Fintype.card G.ConnectedComponent := by simpa using hle
    exact isNonseparating_iff_injective_connectedComponentMap.mpr
      ((Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨hsurj, le_antisymm hcard_le (Fintype.card_le_of_surjective f hsurj)⟩).1
  · intro x y hx hy ⟨p⟩
    have hp_compl : ∀ z ∈ p.support, z ∈ Sᶜ := fun z hz hzs ↦ hC₀
      ⟨(G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩, (ConnectedComponent.sound
        ⟨by classical exact p.takeUntil z hz⟩).trans (hS_C₀ z hzs)⟩
    obtain ⟨_, _, ⟨q⟩⟩ := induce_walk_of_forall_mem Sᶜ p hp_compl
    exact ⟨q⟩

/-- The universal set `Set.univ` is vacuously non-separating in `G`. -/
theorem isNonseparating_univ (G : SimpleGraph V) : G.IsNonseparating Set.univ :=
  fun _ _ hx ↦ False.elim (hx trivial)

/-- The empty set is non-separating in `G`. -/
theorem isNonseparating_empty (G : SimpleGraph V) : G.IsNonseparating ∅ :=
  fun _ _ _ _ hxy ↦
    hxy.map (⟨fun x ↦ ⟨x, Set.notMem_empty x⟩, fun h ↦ h⟩ : G →g G.induce ∅ᶜ)

/-- Any vertex subset whose complement induces a connected subgraph is non-separating. -/
theorem isNonseparating_of_connected_compl {G : SimpleGraph V} {S : Set V}
    (h : (G.induce Sᶜ).Connected) : G.IsNonseparating S :=
  fun x y hx hy _ ↦ h.preconnected ⟨x, hx⟩ ⟨y, hy⟩

namespace Walk

/-- A closed walk `c : G.Walk u u` is an *induced cycle* if it is a cycle and `c.toSubgraph` is
an induced subgraph of `G` (equivalently, `c` is chordless). -/
def IsInducedCycle {u : V} (c : G.Walk u u) : Prop := c.IsCycle ∧ c.toSubgraph.IsInduced

/-- Definitional expansion of `SimpleGraph.Walk.IsInducedCycle`. -/
lemma isInducedCycle_def {u : V} (c : G.Walk u u) :
    c.IsInducedCycle = (c.IsCycle ∧ c.toSubgraph.IsInduced) := by rfl

/-- Chordless characterization of `SimpleGraph.Walk.IsInducedCycle`. -/
@[grind =] theorem isInducedCycle_iff {u : V} {c : G.Walk u u} :
    c.IsInducedCycle ↔ c.IsCycle ∧
      ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges := by
  simp only [IsInducedCycle, Walk.isInduced_toSubgraph, Walk.isChordless_iff_forall_mem_edges]

/-- Every induced cycle is a cycle. -/
theorem IsInducedCycle.isCycle {u : V} {c : G.Walk u u} (hc : c.IsInducedCycle) : c.IsCycle := hc.1

/-- The subgraph of an induced cycle is induced. -/
theorem IsInducedCycle.isInduced {u : V} {c : G.Walk u u} (hc : c.IsInducedCycle) :
    c.toSubgraph.IsInduced := hc.2

/-- Reversing an induced cycle yields an induced cycle. -/
theorem IsInducedCycle.reverse {u : V} {c : G.Walk u u} (hc : c.IsInducedCycle) :
    c.reverse.IsInducedCycle := ⟨hc.1.reverse, by simpa only [Walk.toSubgraph_reverse] using hc.2⟩

/-- Rotating an induced cycle yields an induced cycle. -/
theorem IsInducedCycle.rotate [DecidableEq V] {u v : V} {c : G.Walk u u}
    (hc : c.IsInducedCycle) (hv : v ∈ c.support) : (c.rotate v hv).IsInducedCycle :=
  ⟨hc.1.rotate hv, by simpa only [Walk.toSubgraph_rotate] using hc.2⟩

/-- Induced cycles are preserved under graph isomorphism. -/
theorem IsInducedCycle.map_iso {G' : SimpleGraph W} {u : V} {c : G.Walk u u}
    (hc : c.IsInducedCycle) (e : G ≃g G') : (c.map e.toHom).IsInducedCycle :=
  ⟨hc.1.map e.injective, by rw [Walk.toSubgraph_map, Subgraph.isInduced_map_iso]; exact hc.2⟩

/-- A closed walk `c : G.Walk u u` is an *induced non-separating cycle* if it is an induced cycle
whose vertex set `c.toSubgraph.verts` is non-separating in `G`. -/
def IsInducedNonseparatingCycle {u : V} (c : G.Walk u u) : Prop :=
  c.IsInducedCycle ∧ G.IsNonseparating c.toSubgraph.verts

/-- Definitional expansion of `SimpleGraph.Walk.IsInducedNonseparatingCycle`. -/
lemma isInducedNonseparatingCycle_def {u : V} (c : G.Walk u u) :
    c.IsInducedNonseparatingCycle =
      (c.IsInducedCycle ∧ G.IsNonseparating c.toSubgraph.verts) := by rfl

/-- Characterization of `SimpleGraph.Walk.IsInducedNonseparatingCycle`. -/
@[grind =] lemma isInducedNonseparatingCycle_iff {u : V} {c : G.Walk u u} :
    c.IsInducedNonseparatingCycle ↔
      c.IsInducedCycle ∧ G.IsNonseparating c.toSubgraph.verts := by rfl

/-- An induced non-separating cycle is an induced cycle. -/
theorem IsInducedNonseparatingCycle.isInducedCycle {u : V} {c : G.Walk u u}
    (hc : c.IsInducedNonseparatingCycle) : c.IsInducedCycle := hc.1

/-- The vertex set of an induced non-separating cycle is non-separating. -/
theorem IsInducedNonseparatingCycle.isNonseparating {u : V} {c : G.Walk u u}
    (hc : c.IsInducedNonseparatingCycle) : G.IsNonseparating c.toSubgraph.verts := hc.2

/-- An induced non-separating cycle is a cycle. -/
theorem IsInducedNonseparatingCycle.isCycle {u : V} {c : G.Walk u u}
    (hc : c.IsInducedNonseparatingCycle) : c.IsCycle := hc.1.isCycle

/-- Reversing an induced non-separating cycle yields an induced non-separating cycle. -/
theorem IsInducedNonseparatingCycle.reverse {u : V} {c : G.Walk u u}
    (hc : c.IsInducedNonseparatingCycle) : c.reverse.IsInducedNonseparatingCycle :=
  ⟨hc.1.reverse, by simpa only [Walk.toSubgraph_reverse] using hc.2⟩

/-- Rotating an induced non-separating cycle yields an induced non-separating cycle. -/
theorem IsInducedNonseparatingCycle.rotate [DecidableEq V] {u v : V} {c : G.Walk u u}
    (hc : c.IsInducedNonseparatingCycle) (hv : v ∈ c.support) :
    (c.rotate v hv).IsInducedNonseparatingCycle :=
  ⟨hc.1.rotate hv, by simpa only [Walk.toSubgraph_rotate] using hc.2⟩

/-- Induced non-separating cycles are preserved under graph isomorphism. -/
theorem IsInducedNonseparatingCycle.map_iso {G' : SimpleGraph W} {u : V} {c : G.Walk u u}
    (hc : c.IsInducedNonseparatingCycle) (e : G ≃g G') :
    (c.map e.toHom).IsInducedNonseparatingCycle := by
  refine ⟨hc.1.map_iso e, ?_⟩
  have hverts : (c.map e.toHom).toSubgraph.verts = e '' c.toSubgraph.verts := by
    ext w; simp only [Walk.verts_toSubgraph, Walk.support_map, List.mem_map, Set.mem_ofPred_eq,
      Set.mem_image]; rfl
  rw [hverts]; exact e.isNonseparating_iff.mpr hc.2

end Walk

/-- The canonical spanning cycle `cycleGraph.cycle n` of `cycleGraph (n + 3)` is an induced
non-separating cycle. -/
theorem isInducedNonseparatingCycle_cycleGraph (n : ℕ) :
    (cycleGraph.cycle n).IsInducedNonseparatingCycle := by
  refine ⟨Walk.isInducedCycle_iff.mpr ⟨cycleGraph.isCycle_cycle, fun x y hx _ hadj ↦ ?_⟩, ?_⟩
  · have hsub : (cycleGraph.cycle n).toSubgraph.neighborSet x ⊆
        (cycleGraph (n + 3)).neighborSet x := fun _ hz ↦ (cycleGraph.cycle n).toSubgraph.adj_sub hz
    have hcard : ((cycleGraph (n + 3)).neighborSet x).ncard = 2 := by
      rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
        cycleGraph_degree_three_le]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [cycleGraph.isCycle_cycle.ncard_neighborSet_toSubgraph_eq_two hx, hcard])
    exact Walk.adj_toSubgraph_iff_mem_edges.mp
      (show y ∈ (cycleGraph.cycle n).toSubgraph.neighborSet x by rw [heq]; exact hadj)
  · have huniv : (cycleGraph.cycle n).toSubgraph.verts = Set.univ := by
      ext x; simp [cycleGraph.mem_support_cycle]
    rw [huniv]; exact isNonseparating_univ _

end NonseparatingAndCycles

section AdmissibleContractions

variable {W V : Type*} {G : SimpleGraph V}

/-- Identifying vertices `u` and `v` in `G` is an *admissible contraction* if there exists a
common neighbor `w` of `u` and `v` such that the $2$-path `u - w - v` begins an induced
non-separating cycle `c` of `G`. -/
def IsAdmissibleContraction (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ (w : V) (c : G.Walk u u), c.IsInducedNonseparatingCycle ∧
    ∃ (huw : G.Adj u w) (hwv : G.Adj w v) (q : G.Walk v u), c = Walk.cons huw (Walk.cons hwv q)

/-- Definitional expansion of `SimpleGraph.IsAdmissibleContraction`. -/
lemma isAdmissibleContraction_def (G : SimpleGraph V) (u v : V) :
    G.IsAdmissibleContraction u v =
      ∃ (w : V) (c : G.Walk u u), c.IsInducedNonseparatingCycle ∧
        ∃ (huw : G.Adj u w) (hwv : G.Adj w v) (q : G.Walk v u),
          c = Walk.cons huw (Walk.cons hwv q) := by rfl

/-- Characterization of `SimpleGraph.IsAdmissibleContraction`. -/
@[grind =] lemma isAdmissibleContraction_iff {G : SimpleGraph V} {u v : V} :
    G.IsAdmissibleContraction u v ↔
      ∃ (w : V) (c : G.Walk u u), c.IsInducedNonseparatingCycle ∧
        ∃ (huw : G.Adj u w) (hwv : G.Adj w v) (q : G.Walk v u),
          c = Walk.cons huw (Walk.cons hwv q) := by rfl

/-- Unoriented edge characterization of admissible contraction: `(u, v)` is admissible in `G` if
and only if `u ≠ v` and there exist a vertex `w` and an induced non-separating cycle `c` in `G`
containing both edges `s(u, w)` and `s(w, v)`. -/
theorem isAdmissibleContraction_iff_exists_cycle {G : SimpleGraph V} {u v : V} :
    G.IsAdmissibleContraction u v ↔
      u ≠ v ∧ ∃ (w a : V) (c : G.Walk a a),
        c.IsInducedNonseparatingCycle ∧ s(u, w) ∈ c.edges ∧ s(w, v) ∈ c.edges := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨w, c, hc, huw, hwv, q, rfl⟩
    refine ⟨fun heq ↦ ?_, w, u, Walk.cons huw (Walk.cons hwv q), hc, by simp, by simp⟩
    subst heq; have hlen := hc.isCycle.three_le_length
    cases q with
    | nil => simp at hlen
    | @cons _ _ _ _ q' =>
      have hnodup := hc.isCycle.support_nodup
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
      exact hnodup.2.1 (Walk.end_mem_support q')
  · rintro ⟨hne, w, a, c, hc, huw_mem, hwv_mem⟩
    have hu_supp : u ∈ c.support :=
      Walk.mem_support_of_adj_toSubgraph (Walk.adj_toSubgraph_iff_mem_edges.mpr huw_mem)
    let c₁ := c.rotate u hu_supp; have hc₁ : c₁.IsInducedNonseparatingCycle := hc.rotate hu_supp
    have hadj_uw : c₁.toSubgraph.Adj u w := by
      rw [Walk.toSubgraph_rotate]; exact Walk.adj_toSubgraph_iff_mem_edges.mpr huw_mem
    have hadj_wv : c₁.toSubgraph.Adj w v := by
      rw [Walk.toSubgraph_rotate]; exact Walk.adj_toSubgraph_iff_mem_edges.mpr hwv_mem
    have hw_nb : w ∈ c₁.toSubgraph.neighborSet u := hadj_uw
    rw [hc₁.isCycle.neighborSet_toSubgraph_endpoint] at hw_nb
    have ⟨c₂, hc₂, hc₂_snd, hc₂_sub⟩ : ∃ c₂ : G.Walk u u,
        c₂.IsInducedNonseparatingCycle ∧ c₂.snd = w ∧ c₂.toSubgraph = c₁.toSubgraph := by
      rcases hw_nb with h | h
      · exact ⟨c₁, hc₁, h.symm, rfl⟩
      · refine ⟨c₁.reverse, hc₁.reverse, ?_, Walk.toSubgraph_reverse c₁⟩
        rw [Walk.penultimate, ← Walk.getVert_reverse] at h; exact h.symm
    have hadj_wv₂ : c₂.toSubgraph.Adj w v := hc₂_sub ▸ hadj_wv
    cases hmatch : c₂ with
    | nil => exact False.elim (hc₂.isCycle.not_nil (by simp [hmatch]))
    | @cons _ w' _ huw' p =>
      have hw'_eq : w' = w := by
        simpa [Walk.snd] using (hmatch ▸ hc₂_snd : (Walk.cons huw' p).snd = w)
      subst hw'_eq
      cases p with
      | nil => exact False.elim (huw'.ne rfl)
      | @cons _ v' _ hwv' q =>
        have hc₂_cyc : (Walk.cons huw' (Walk.cons hwv' q)).IsCycle := hmatch ▸ hc₂.isCycle
        have hlen := hc₂_cyc.three_le_length
        have hnb_w :
            (Walk.cons huw' (Walk.cons hwv' q)).toSubgraph.neighborSet w' = {u, v'} := by
          simpa using hc₂_cyc.neighborSet_toSubgraph_internal (i := 1) one_ne_zero (by omega)
        have hv_mem : v ∈ (Walk.cons huw' (Walk.cons hwv' q)).toSubgraph.neighborSet w' :=
          hmatch ▸ hadj_wv₂
        rw [hnb_w, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact False.elim (hne rfl)
        · exact ⟨w', Walk.cons huw' (Walk.cons hwv' q), hmatch ▸ hc₂, huw', hwv', q, rfl⟩

/-- Distinctness of vertices in an admissible contraction. -/
theorem IsAdmissibleContraction.ne {G : SimpleGraph V} {u v : V}
    (h : G.IsAdmissibleContraction u v) : u ≠ v := (isAdmissibleContraction_iff_exists_cycle.mp h).1

/-- Admissible contraction is symmetric in the two vertices. -/
theorem IsAdmissibleContraction.symm {G : SimpleGraph V} {u v : V}
    (h : G.IsAdmissibleContraction u v) : G.IsAdmissibleContraction v u := by
  obtain ⟨hne, w, a, c, hc, huw, hwv⟩ := isAdmissibleContraction_iff_exists_cycle.mp h
  refine isAdmissibleContraction_iff_exists_cycle.mpr ⟨hne.symm, w, a, c, hc, ?_, ?_⟩ <;>
    rwa [Sym2.eq_swap]

/-- Every admissible contraction pair has a common neighbor. -/
theorem IsAdmissibleContraction.exists_common_neighbor {G : SimpleGraph V} {u v : V}
    (h : G.IsAdmissibleContraction u v) : ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  obtain ⟨w, _, _, huw, hwv, _, _⟩ := h; exact ⟨w, huw, hwv⟩

private lemma isAdmissibleContraction_map_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : GA ≃g GB) {x y : A} (hxy : GA.IsAdmissibleContraction x y) :
    GB.IsAdmissibleContraction (φ x) (φ y) := by
  obtain ⟨hne, w, a, c, hc, hx, hw⟩ := isAdmissibleContraction_iff_exists_cycle.mp hxy
  exact isAdmissibleContraction_iff_exists_cycle.mpr
    ⟨φ.injective.ne hne, φ w, φ a, c.map φ.toHom, hc.map_iso φ,
      by rw [Walk.edges_map]; exact List.mem_map_of_mem (f := Sym2.map φ.toHom) hx,
      by rw [Walk.edges_map]; exact List.mem_map_of_mem (f := Sym2.map φ.toHom) hw⟩

/-- Admissible contractions are invariant under graph isomorphism. -/
theorem Iso.isAdmissibleContraction_iff {G' : SimpleGraph W} (e : G ≃g G') {u v : V} :
    G'.IsAdmissibleContraction (e u) (e v) ↔ G.IsAdmissibleContraction u v :=
  ⟨fun h ↦ by simpa using isAdmissibleContraction_map_iso e.symm h,
    isAdmissibleContraction_map_iso e⟩

/-- An acyclic graph admits no admissible contractions. -/
theorem not_isAdmissibleContraction_of_isAcyclic {G : SimpleGraph V} (h : G.IsAcyclic)
    {u v : V} : ¬ G.IsAdmissibleContraction u v := by rintro ⟨_, c, hc, _⟩; exact h c hc.isCycle

end AdmissibleContractions

section BipartiteMinorRelation

/-- Stepwise *bipartite minor* relation (`SimpleGraph.IsBipartiteMinor`): the smallest reflexive
and transitive relation across simple graphs in `Type u` containing all subgraph copies (`of_copy`)
and all admissible contractions `G.contractEdge s(u, v)` (`contract`). -/
inductive IsBipartiteMinor : ∀ {W : Type u} {V : Type u}, SimpleGraph W → SimpleGraph V → Prop
  | of_copy {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
      IsBipartiteMinor H G
  | contract {V : Type u} {G : SimpleGraph V} {u v : V} (hadm : G.IsAdmissibleContraction u v) :
      IsBipartiteMinor (G.contractEdge s(u, v)) G
  | refl {V : Type u} (G : SimpleGraph V) : IsBipartiteMinor G G
  | trans {U W V : Type u} {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V} :
      IsBipartiteMinor F H → IsBipartiteMinor H G → IsBipartiteMinor F G

/-- Every spanning subgraph `G₁ ≤ G₂` is a bipartite minor of `G₂`. -/
theorem IsBipartiteMinor.of_le {V : Type u} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    IsBipartiteMinor G₁ G₂ := IsBipartiteMinor.of_copy (Copy.ofLE G₁ G₂ h)

/-- Every induced subgraph `G.induce S` is a bipartite minor of `G`. -/
theorem IsBipartiteMinor.induce {V : Type u} (G : SimpleGraph V) (S : Set V) :
    IsBipartiteMinor (G.induce S) G := IsBipartiteMinor.of_copy (Embedding.induce S).toCopy

/-- Every subgraph containment `H ⊑ G` yields a bipartite minor `IsBipartiteMinor H G`. -/
theorem IsBipartiteMinor.of_isContained {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : IsBipartiteMinor H G := let ⟨f⟩ := h; IsBipartiteMinor.of_copy f

/-- Every graph isomorphism yields a bipartite minor. -/
theorem IsBipartiteMinor.of_iso {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : IsBipartiteMinor H G := IsBipartiteMinor.of_copy e.toCopy

/-- Left invariance of `SimpleGraph.IsBipartiteMinor` under graph isomorphism. -/
theorem Iso.isBipartiteMinor_congr_left {W₁ W₂ V : Type u}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    IsBipartiteMinor H₁ G ↔ IsBipartiteMinor H₂ G :=
  ⟨fun h ↦ (IsBipartiteMinor.of_iso e.symm).trans h, fun h ↦ (IsBipartiteMinor.of_iso e).trans h⟩

/-- Right invariance of `SimpleGraph.IsBipartiteMinor` under graph isomorphism. -/
theorem Iso.isBipartiteMinor_congr_right {W V₁ V₂ : Type u}
    {H : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsBipartiteMinor H G₁ ↔ IsBipartiteMinor H G₂ :=
  ⟨fun h ↦ h.trans (IsBipartiteMinor.of_iso e), fun h ↦ h.trans (IsBipartiteMinor.of_iso e.symm)⟩

/-- Induction principle for `SimpleGraph.IsBipartiteMinor` (closure under `Copy`,
`IsAdmissibleContraction`, reflexivity, and transitivity). -/
@[elab_as_elim]
theorem IsBipartiteMinor.induction
    {P : ∀ {W V : Type u}, SimpleGraph W → SimpleGraph V → Prop}
    (of_copy : ∀ {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}, Copy H G → P H G)
    (contract : ∀ {V : Type u} {G : SimpleGraph V} {u v : V},
      G.IsAdmissibleContraction u v → P (G.contractEdge s(u, v)) G)
    (refl : ∀ {V : Type u} (G : SimpleGraph V), P G G)
    (trans : ∀ {U W V : Type u} {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V},
      IsBipartiteMinor F H → IsBipartiteMinor H G → P F H → P H G → P F G)
    {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} (h : IsBipartiteMinor H G) : P H G := by
  induction h with
  | of_copy f => exact of_copy f
  | contract hadm => exact contract hadm
  | refl G => exact refl G
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂

private lemma finite_of_isBipartiteMinor {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsBipartiteMinor H G) : Finite V → Finite W := by
  induction h with
  | of_copy f => intro _; exact Finite.of_injective f f.injective
  | contract _ => intro _; exact Quotient.finite _
  | refl _ => exact id
  | trans _ _ ih₁ ih₂ => intro hV; exact ih₁ (ih₂ hV)

/-- Finiteness is preserved downward under `SimpleGraph.IsBipartiteMinor`. -/
theorem IsBipartiteMinor.finite {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsBipartiteMinor H G) [Finite V] : Finite W := finite_of_isBipartiteMinor h ‹_›

/-- Single elementary bipartite minor operation: vertex deletion (`G.induce {v}ᶜ`), single-edge
deletion (`G.deleteEdges {e}`), admissible contraction (`G.contractEdge s(u, v)`), or graph
isomorphism. -/
inductive IsOneStepBipartiteMinor :
    ∀ {W : Type u} {V : Type u}, SimpleGraph W → SimpleGraph V → Prop
  | deleteVertex {V : Type u} (G : SimpleGraph V) (v : V) :
      IsOneStepBipartiteMinor (G.induce {v}ᶜ) G
  | deleteEdge {V : Type u} (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
      IsOneStepBipartiteMinor (G.deleteEdges {e}) G
  | contract {V : Type u} (G : SimpleGraph V) {u v : V} (hadm : G.IsAdmissibleContraction u v) :
      IsOneStepBipartiteMinor (G.contractEdge s(u, v)) G
  | of_iso {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
      IsOneStepBipartiteMinor H G

private abbrev oneStepRel (A B : Σ X : Type u, SimpleGraph X) : Prop :=
  IsOneStepBipartiteMinor A.2 B.2

private lemma isBipartiteMinor_of_isOneStep {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsOneStepBipartiteMinor H G) : IsBipartiteMinor H G := by
  cases h with
  | deleteVertex G v => exact IsBipartiteMinor.induce G {v}ᶜ
  | deleteEdge G _ => exact IsBipartiteMinor.of_le (G.deleteEdges_le _)
  | contract G hadm => exact IsBipartiteMinor.contract hadm
  | of_iso e => exact IsBipartiteMinor.of_iso e

private lemma isBipartiteMinor_of_oneStepSeq :
    ∀ {A B : Σ X : Type u, SimpleGraph X},
      Relation.ReflTransGen oneStepRel A B → IsBipartiteMinor A.2 B.2
  | _, _, h => by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact IsBipartiteMinor.refl _
    | head hstep _ ih => exact (isBipartiteMinor_of_isOneStep hstep).trans ih

private lemma oneStepSeq_of_le_aux {V : Type u} [Finite V] :
    ∀ (k : ℕ) {G₁ G₂ : SimpleGraph V}, G₁ ≤ G₂ → (G₂.edgeSet \ G₁.edgeSet).ncard = k →
      Relation.ReflTransGen oneStepRel ⟨V, G₁⟩ ⟨V, G₂⟩
  | 0, G₁, G₂, hle, hk => by
    have hempty : G₂.edgeSet \ G₁.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hk
    have hge : G₂ ≤ G₁ := fun x y hxy ↦ by
      by_contra hnot; have hmem : s(x, y) ∈ G₂.edgeSet \ G₁.edgeSet := ⟨hxy, hnot⟩
      rw [hempty] at hmem; exact hmem
    have heq := le_antisymm hle hge; subst heq; exact Relation.ReflTransGen.refl
  | k + 1, G₁, G₂, hle, hk => by
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G₂.edgeSet \ G₁.edgeSet).ncard ≠ 0)
    have hle' : G₁ ≤ G₂.deleteEdges {e} := fun x y hxy ↦
      deleteEdges_adj.mpr ⟨hle hxy, fun hmem ↦ (Set.mem_singleton_iff.mp hmem ▸ he.2) hxy⟩
    have hedge : (G₂.deleteEdges {e}).edgeSet \ G₁.edgeSet = (G₂.edgeSet \ G₁.edgeSet) \ {e} := by
      ext e'; simp only [Set.mem_sdiff, edgeSet_deleteEdges, Set.mem_singleton_iff]; tauto
    have hk' : ((G₂.deleteEdges {e}).edgeSet \ G₁.edgeSet).ncard = k := by
      rw [hedge]; have hs := Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr he) (Set.toFinite _)
      rw [Set.ncard_singleton] at hs; omega
    exact (oneStepSeq_of_le_aux k hle' hk').tail (IsOneStepBipartiteMinor.deleteEdge G₂ he.1)

private lemma oneStepSeq_induce_aux :
    ∀ (k : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V) (S : Set V),
      (Sᶜ).ncard = k → Relation.ReflTransGen oneStepRel ⟨↥S, G.induce S⟩ ⟨V, G⟩
  | 0, V, _, G, S, hk => by
    have huniv : S = Set.univ := Set.compl_empty_iff.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hk)
    subst huniv; exact Relation.ReflTransGen.single
      (IsOneStepBipartiteMinor.of_iso { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl })
  | k + 1, V, _, G, S, hk => by
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Sᶜ).ncard ≠ 0)
    let S' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' S
    have himg : Subtype.val '' (S'ᶜ) = Sᶜ \ {v} := by
      ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff,
        Set.mem_singleton_iff, S']
      exact ⟨by rintro ⟨⟨y, hy⟩, hys, rfl⟩; exact ⟨hys, hy⟩, fun ⟨a, b⟩ ↦ ⟨⟨x, b⟩, a, rfl⟩⟩
    have hk' : (S'ᶜ).ncard = k := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      have hs := Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr hv) (Set.toFinite _)
      rw [Set.ncard_singleton] at hs; omega
    let φ : G.induce S ≃g (G.induce ({v}ᶜ : Set V)).induce S' :=
      { toFun := fun x ↦ ⟨⟨x.1, fun h ↦ hv (h ▸ x.2)⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact (Relation.ReflTransGen.head (r := oneStepRel) (IsOneStepBipartiteMinor.of_iso φ)
      (oneStepSeq_induce_aux k (G.induce ({v}ᶜ : Set V)) S' hk')).tail
      (IsOneStepBipartiteMinor.deleteVertex G v)

/-- On finite graphs in `Type u`, `IsBipartiteMinor H G` holds if and only if `H` is obtained
from `G` by a finite sequence of single-vertex deletions, single-edge deletions, admissible
contractions, and graph isomorphisms. -/
theorem isBipartiteMinor_iff_isOneStepSeq {W V : Type u} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    IsBipartiteMinor H G ↔
      Relation.ReflTransGen
        (fun A B : Σ X : Type u, SimpleGraph X ↦ IsOneStepBipartiteMinor A.2 B.2)
        ⟨W, H⟩ ⟨V, G⟩ := by
  refine ⟨fun h ↦ ?_, isBipartiteMinor_of_oneStepSeq⟩
  suffices aux : ∀ {W' V' : Type u} {H' : SimpleGraph W'} {G' : SimpleGraph V'},
      IsBipartiteMinor H' G' → Finite V' → Relation.ReflTransGen oneStepRel ⟨W', H'⟩ ⟨V', G'⟩ from
    aux h ‹_›
  intro W' V' H' G' h'; induction h' with
  | @of_copy W₁ V₁ H₁ G₁ f =>
    intro hfin; have : Finite V₁ := hfin; let S : Set V₁ := Set.range f
    let e₀ : W₁ ≃ ↥S := Equiv.ofInjective f f.injective
    let H'' : SimpleGraph ↥S := H₁.comap e₀.symm
    let φ : H₁ ≃g H'' := { toEquiv := e₀, map_rel_iff' := fun {a b} ↦ by simp [H''] }
    have hle : H'' ≤ G₁.induce S := by
      rintro x y hadj; change H₁.Adj (e₀.symm x) (e₀.symm y) at hadj
      have hx : f (e₀.symm x) = x.1 := congrArg Subtype.val (e₀.apply_symm_apply x)
      have hy : f (e₀.symm y) = y.1 := congrArg Subtype.val (e₀.apply_symm_apply y)
      simpa [hx, hy] using f.toHom.map_adj hadj
    exact (Relation.ReflTransGen.head (r := oneStepRel) (IsOneStepBipartiteMinor.of_iso φ)
      (oneStepSeq_of_le_aux ((G₁.induce S).edgeSet \ H''.edgeSet).ncard hle rfl)).trans
      (oneStepSeq_induce_aux (Sᶜ).ncard G₁ S rfl)
  | contract hadm =>
    intro _; exact Relation.ReflTransGen.single (IsOneStepBipartiteMinor.contract _ hadm)
  | refl _ => intro _; exact Relation.ReflTransGen.refl
  | trans _ h₂ ih₁ ih₂ =>
    intro hfin; exact (ih₁ (finite_of_isBipartiteMinor h₂ hfin)).trans (ih₂ hfin)

/-- Vertex cardinality monotonicity under `SimpleGraph.IsBipartiteMinor` (`Nat.card`). -/
theorem IsBipartiteMinor.natCard_le {W V : Type u} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsBipartiteMinor H G) :
    Nat.card W ≤ Nat.card V := by
  suffices aux : ∀ {W' V' : Type u} {H' : SimpleGraph W'} {G' : SimpleGraph V'},
      IsBipartiteMinor H' G' → Finite V' → Nat.card W' ≤ Nat.card V' from aux h ‹_›
  intro W' V' H' G' h'; induction h' with
  | of_copy f => intro hfin; have := hfin; exact Nat.card_le_card_of_injective f f.injective
  | contract _ =>
    intro hfin; have := hfin; exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  | refl _ => intro _; exact le_rfl
  | trans _ h₂ ih₁ ih₂ =>
    intro hfin; exact (ih₁ (finite_of_isBipartiteMinor h₂ hfin)).trans (ih₂ hfin)

/-- Vertex cardinality monotonicity under `SimpleGraph.IsBipartiteMinor` (`Fintype.card`). -/
theorem IsBipartiteMinor.card_le {W V : Type u} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsBipartiteMinor H G) :
    Fintype.card W ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using h.natCard_le

private lemma ncard_edgeSet_contractEdge_add_one_le_of_isAdmissibleContraction {V : Type*}
    [Finite V] {G : SimpleGraph V} {u v : V} (hadm : G.IsAdmissibleContraction u v) :
    (G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard := by
  obtain ⟨w, huw, hwv⟩ := hadm.exists_common_neighbor
  have hne : u ≠ v := hadm.ne; let π := contractProj s(u, v)
  have hπ_uv : π u = π v := contractProj_eq_iff.mpr (Or.inr rfl)
  have hsub : (G.contractEdge s(u, v)).edgeSet ⊆ Sym2.map π '' (G.edgeSet \ {s(w, v)}) := by
    intro e he; obtain ⟨c₁, c₂⟩ := e; rw [mem_edgeSet, contractEdge_adj_iff] at he
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := he
    by_cases heq : s(x, y) = s(w, v)
    · refine ⟨s(w, u), ⟨G.mem_edgeSet.mpr huw.symm, fun h ↦ ?_⟩, ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, huv⟩ | ⟨hwv', huw'⟩ <;>
          [exact hne huv; exact hne (huw'.trans hwv')]
      · have hmap : Sym2.map π s(w, u) = Sym2.map π s(w, v) := by
          rw [Sym2.map_mk, Sym2.map_mk, hπ_uv]
        rw [hmap, ← heq, Sym2.map_mk]
    · exact ⟨s(x, y), ⟨G.mem_edgeSet.mpr hxy, heq⟩, Sym2.map_mk π x y⟩
  have hle1 := Set.ncard_le_ncard hsub
  have hle2 : (Sym2.map π '' (G.edgeSet \ {s(w, v)})).ncard ≤ (G.edgeSet \ {s(w, v)}).ncard :=
    Set.ncard_image_le (f := Sym2.map π) (s := G.edgeSet \ {s(w, v)}) (Set.toFinite _)
  have hs := Set.ncard_sdiff_add_ncard_of_subset
    (Set.singleton_subset_iff.mpr (G.mem_edgeSet.mpr hwv)) (Set.toFinite _)
  rw [Set.ncard_singleton] at hs; omega

/-- Edge cardinality monotonicity under `SimpleGraph.IsBipartiteMinor`. -/
theorem IsBipartiteMinor.ncard_edgeSet_le {W V : Type u} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsBipartiteMinor H G) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  suffices aux : ∀ {W' V' : Type u} {H' : SimpleGraph W'} {G' : SimpleGraph V'},
      IsBipartiteMinor H' G' → Finite V' → H'.edgeSet.ncard ≤ G'.edgeSet.ncard from aux h ‹_›
  intro W' V' H' G' h'; induction h' with
  | @of_copy W₁ V₁ H₁ G₁ f =>
    intro _; have hinj : (Sym2.map f '' H₁.edgeSet).ncard = H₁.edgeSet.ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)
    exact hinj ▸ Set.ncard_le_ncard f.toHom.image_edgeSet_subset
  | contract hadm =>
    intro hfin; have := hfin
    have := ncard_edgeSet_contractEdge_add_one_le_of_isAdmissibleContraction hadm; omega
  | refl _ => intro _; exact le_rfl
  | trans _ h₂ ih₁ ih₂ =>
    intro hfin; exact (ih₁ (finite_of_isBipartiteMinor h₂ hfin)).trans (ih₂ hfin)

private lemma isBipartite_contractEdge_of_isAdmissibleContraction {V : Type u}
    {G : SimpleGraph V} {u v : V} (hadm : G.IsAdmissibleContraction u v)
    (hG : G.IsBipartite) : (G.contractEdge s(u, v)).IsBipartite := by
  obtain ⟨c⟩ := hG; obtain ⟨w, huw, hwv⟩ := hadm.exists_common_neighbor
  have hcw : c u ≠ c w := c.valid huw; have hcw' : c v ≠ c w := c.valid hwv.symm
  have hc_eq : c u = c v := by
    have h1 := (c u).isLt; have h2 := (c v).isLt; have h3 := (c w).isLt
    exact Fin.ext (by
      have hn1 : (c u).val ≠ (c w).val := fun h ↦ hcw (Fin.ext h)
      have hn2 : (c v).val ≠ (c w).val := fun h ↦ hcw' (Fin.ext h)
      omega)
  refine ⟨Coloring.mk (Quotient.lift c fun x y hxy ↦ ?_) fun {q₁ q₂} hadj ↦ ?_⟩
  · rcases edgeSetoid_rel_iff.mp hxy with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc_eq; exact hc_eq.symm]
  · obtain ⟨_, x, y, hxy, rfl, rfl⟩ := contractEdge_adj_iff.mp hadj; exact c.valid hxy

/-- Bipartiteness is preserved downward under `SimpleGraph.IsBipartiteMinor`. -/
theorem IsBipartiteMinor.isBipartite {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsBipartiteMinor H G) (hG : G.IsBipartite) : H.IsBipartite := by
  induction hHG with
  | of_copy f => exact hG.of_hom f.toHom
  | contract hadm => exact isBipartite_contractEdge_of_isAdmissibleContraction hadm hG
  | refl _ => exact hG
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hG)

private lemma isContained_of_isBipartiteMinor_of_isAcyclic {W V : Type u}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsBipartiteMinor H G) (hG : G.IsAcyclic) :
    H ⊑ G := by
  induction h with
  | of_copy f => exact ⟨f⟩
  | contract hadm => exact False.elim (not_isAdmissibleContraction_of_isAcyclic hG hadm)
  | refl G' => exact IsContained.refl G'
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨f₂⟩ := ih₂ hG; obtain ⟨f₁⟩ := ih₁ (hG.comap f₂.toHom f₂.injective)
    exact ⟨f₂.comp f₁⟩

/-- On an acyclic graph `G`, `IsBipartiteMinor H G` reduces to subgraph containment `H ⊑ G`. -/
theorem IsAcyclic.isBipartiteMinor_iff_isContained {W V : Type u}
    {H : SimpleGraph W} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    IsBipartiteMinor H G ↔ H ⊑ G :=
  ⟨fun h ↦ isContained_of_isBipartiteMinor_of_isAcyclic h hG, IsBipartiteMinor.of_isContained⟩

/-- The bipartite minor relation on finite simple graphs indexed by
`Σ n : ℕ, SimpleGraph (Fin n)`. -/
def finBipartiteMinorRel (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop := IsBipartiteMinor G.2 H.2

/-- Definitional expansion of `SimpleGraph.finBipartiteMinorRel`. -/
lemma finBipartiteMinorRel_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    finBipartiteMinorRel G H = IsBipartiteMinor G.2 H.2 := by rfl

/-- Characterization of `SimpleGraph.finBipartiteMinorRel` as `IsBipartiteMinor G.2 H.2`. -/
@[simp, grind =]
lemma finBipartiteMinorRel_iff {G H : Σ n : ℕ, SimpleGraph (Fin n)} :
    finBipartiteMinorRel G H ↔ IsBipartiteMinor G.2 H.2 := by rfl

/-- `SimpleGraph.finBipartiteMinorRel` is a preorder on `Σ n : ℕ, SimpleGraph (Fin n)`. -/
instance instIsPreorderFinBipartiteMinorRel :
    IsPreorder (Σ n : ℕ, SimpleGraph (Fin n)) finBipartiteMinorRel where
  refl G := IsBipartiteMinor.refl G.2
  trans _ _ _ h₁ h₂ := h₁.trans h₂

/-- Open conjecture of Biedl and Vitorino (2026): for every `k : ℕ`, the class of `k`-connected
bipartite finite simple graphs is not well-quasi-ordered by the bipartite minor relation. -/
def NoKConnectedBipartiteMinorWQOConjecture : Prop :=
  ∀ k : ℕ, ¬ WellQuasiOrdered (fun G H : {X : Σ n : ℕ, SimpleGraph (Fin n) //
      X.2.IsBipartite ∧ X.2.IsVertexConnected k} ↦ IsBipartiteMinor G.1.2 H.1.2)

/-- Definitional expansion of `SimpleGraph.NoKConnectedBipartiteMinorWQOConjecture`. -/
lemma noKConnectedBipartiteMinorWQOConjecture_def : NoKConnectedBipartiteMinorWQOConjecture =
    ∀ k : ℕ, ¬ WellQuasiOrdered (fun G H : {X : Σ n : ℕ, SimpleGraph (Fin n) //
      X.2.IsBipartite ∧ X.2.IsVertexConnected k} ↦ IsBipartiteMinor G.1.2 H.1.2) := by rfl

/-- Characterization of `SimpleGraph.NoKConnectedBipartiteMinorWQOConjecture`. -/
@[grind =] lemma noKConnectedBipartiteMinorWQOConjecture_iff :
    NoKConnectedBipartiteMinorWQOConjecture ↔
      ∀ k : ℕ, ¬ WellQuasiOrdered (fun G H : {X : Σ n : ℕ, SimpleGraph (Fin n) //
        X.2.IsBipartite ∧ X.2.IsVertexConnected k} ↦ IsBipartiteMinor G.1.2 H.1.2) := by rfl

end BipartiteMinorRelation

section Witnesses

private lemma mem_edges_cycleGraph_cycle {n : ℕ} {x y : Fin (n + 3)}
    (hadj : (cycleGraph (n + 3)).Adj x y) : s(x, y) ∈ (cycleGraph.cycle n).edges :=
  (Walk.isInducedCycle_iff.mp (isInducedNonseparatingCycle_cycleGraph n).isInducedCycle).2
    (cycleGraph.mem_support_cycle x) (cycleGraph.mem_support_cycle y) hadj

/-- Positive witness on `Fin 6`: `(0, 2)` is an admissible contraction in `cycleGraph 6`. -/
theorem isAdmissibleContraction_cycleGraph_six : (cycleGraph 6).IsAdmissibleContraction 0 2 :=
  isAdmissibleContraction_iff_exists_cycle.mpr ⟨by decide, 1, 0, cycleGraph.cycle 3,
    isInducedNonseparatingCycle_cycleGraph 3,
    mem_edges_cycleGraph_cycle (by decide), mem_edges_cycleGraph_cycle (by decide)⟩

/-- Positive witness on `Fin 4`: `(0, 2)` is an admissible contraction in `cycleGraph 4`. -/
theorem isAdmissibleContraction_cycleGraph_four : (cycleGraph 4).IsAdmissibleContraction 0 2 :=
  isAdmissibleContraction_iff_exists_cycle.mpr ⟨by decide, 1, 0, cycleGraph.cycle 1,
    isInducedNonseparatingCycle_cycleGraph 1,
    mem_edges_cycleGraph_cycle (by decide), mem_edges_cycleGraph_cycle (by decide)⟩

/-- Negative witness on `Fin 4`: the acyclic graph `pathGraph 4` has no admissible contractions. -/
theorem not_isAdmissibleContraction_pathGraph_four :
    ∀ u v : Fin 4, ¬ (pathGraph 4).IsAdmissibleContraction u v :=
  fun _ _ ↦ not_isAdmissibleContraction_of_isAcyclic (isAcyclic_pathGraph 4)

/-- `cycleGraph 4` is a bipartite minor of `cycleGraph 6`. -/
theorem isBipartiteMinor_cycleGraph_four_six : IsBipartiteMinor (cycleGraph 4) (cycleGraph 6) := by
  let p := contractProj s((0 : Fin 6), 2)
  let f : Fin 4 → Quotient (edgeSetoid s((0 : Fin 6), 2))
    | 0 => p 0 | 1 => p 3 | 2 => p 4 | 3 => p 5
  let g : Fin 4 → Fin 4 → Fin 6
    | 0, 3 => 0 | 0, _ => 2 | 1, _ => 3 | 2, _ => 4 | 3, _ => 5
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by
      dsimp [f, p] at hab; rw [contractProj_eq_iff] at hab; revert hab; decide)
  have hpg : ∀ a b : Fin 4, p (g a b) = f a := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hcopy : Copy (cycleGraph 4) ((cycleGraph 6).contractEdge s((0 : Fin 6), 2)) :=
    ⟨⟨f, fun {a b} hadj ↦ contractEdge_adj_iff.mpr ⟨fun heq ↦ hadj.ne (hinj heq), g a b, g b a,
      by fin_cases a <;> fin_cases b <;> revert hadj <;> decide, hpg a b, hpg b a⟩⟩, hinj⟩
  exact (IsBipartiteMinor.of_copy hcopy).trans
    (IsBipartiteMinor.contract isAdmissibleContraction_cycleGraph_six)

/-- Separation between bipartite minors and ordinary graph minors: contracting `{0, 2}` in
`cycleGraph 6` creates a vertex of degree `3`, so the resulting graph is not a minor (`IsMinor`)
of `cycleGraph 6`. -/
theorem not_isMinor_contractEdge_cycleGraph_six_zero_two :
    ¬ IsMinor ((cycleGraph 6).contractEdge s((0 : Fin 6), 2)) (cycleGraph 6) := by
  intro hminor; obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hminor
  let p := contractProj s((0 : Fin 6), 2)
  have hne : ∀ {x y : Fin 6}, x ≠ y → s(x, y) ≠ s(0, 2) → p x ≠ p y := fun h1 h2 heq ↦ by
    dsimp [p] at heq; rw [contractProj_eq_iff] at heq; exact heq.elim h1 h2
  have h01 : ((cycleGraph 6).contractEdge s(0, 2)).Adj (p 0) (p 1) :=
    contractEdge_adj_iff.mpr ⟨hne (by decide) (by decide), 0, 1, by decide, rfl, rfl⟩
  have h03 : ((cycleGraph 6).contractEdge s(0, 2)).Adj (p 0) (p 3) :=
    contractEdge_adj_iff.mpr ⟨hne (by decide) (by decide), 2, 3, by decide,
      contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap), rfl⟩
  have h05 : ((cycleGraph 6).contractEdge s(0, 2)).Adj (p 0) (p 5) :=
    contractEdge_adj_iff.mpr ⟨hne (by decide) (by decide), 0, 5, by decide, rfl, rfl⟩
  have hp13 : p 1 ≠ p 3 := hne (by decide) (by decide)
  have hp15 : p 1 ≠ p 5 := hne (by decide) (by decide)
  have hp35 : p 3 ≠ p 5 := hne (by decide) (by decide)
  obtain ⟨a₁, ha₁, b₁, hb₁, hadj₁⟩ := hB.exists_adj h01
  obtain ⟨a₃, ha₃, b₃, hb₃, hadj₃⟩ := hB.exists_adj h03
  obtain ⟨a₅, ha₅, b₅, hb₅, hadj₅⟩ := hB.exists_adj h05
  have hdisj13 : b₁ ≠ b₃ := fun h ↦ Set.disjoint_left.mp (hB.disjoint hp13) hb₁ (h ▸ hb₃)
  have hdisj15 : b₁ ≠ b₅ := fun h ↦ Set.disjoint_left.mp (hB.disjoint hp15) hb₁ (h ▸ hb₅)
  have hdisj35 : b₃ ≠ b₅ := fun h ↦ Set.disjoint_left.mp (hB.disjoint hp35) hb₃ (h ▸ hb₅)
  have hb1_not : b₁ ∉ B (p 0) := Set.disjoint_right.mp (hB.disjoint h01.ne) hb₁
  have hb3_not : b₃ ∉ B (p 0) := Set.disjoint_right.mp (hB.disjoint h03.ne) hb₃
  have hb5_not : b₅ ∉ B (p 0) := Set.disjoint_right.mp (hB.disjoint h05.ne) hb₅
  have hpos : ∀ q, 0 < (B q).ncard := fun q ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty q)
  have hle2 : (B (p 0)).ncard ≤ 2 := by
    have hp04 := hne (by decide : (0 : Fin 6) ≠ 4) (by decide)
    have hp14 := hne (by decide : (1 : Fin 6) ≠ 4) (by decide)
    have hp34 := hne (by decide : (3 : Fin 6) ≠ 4) (by decide)
    have hp45 := hne (by decide : (4 : Fin 6) ≠ 5) (by decide)
    have hdu : ∀ A C : Set (Fin 6), Disjoint A C → (A ∪ C).ncard = A.ncard + C.ncard :=
      fun A C hAC ↦ Set.ncard_union_eq hAC (Set.toFinite A) (Set.toFinite C)
    have htot := Set.ncard_le_ncard
      (Set.subset_univ (B (p 0) ∪ B (p 1) ∪ B (p 3) ∪ B (p 4) ∪ B (p 5)))
    rw [hdu _ _ (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨hB.disjoint h05.ne, hB.disjoint hp15⟩, hB.disjoint hp35⟩,
        hB.disjoint hp45⟩),
      hdu _ _ (Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨hB.disjoint hp04, hB.disjoint hp14⟩, hB.disjoint hp34⟩),
      hdu _ _ (Set.disjoint_union_left.mpr ⟨hB.disjoint h03.ne, hB.disjoint hp13⟩),
      hdu _ _ (hB.disjoint h01.ne), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      at htot
    have := hpos (p 1); have := hpos (p 3); have := hpos (p 4); have := hpos (p 5); omega
  rcases Nat.lt_or_eq_of_le hle2 with hlt | htwo
  · have := hpos (p 0); obtain ⟨a₀, ha₀⟩ := Set.ncard_eq_one.mp (by omega : (B (p 0)).ncard = 1)
    rw [ha₀, Set.mem_singleton_iff] at ha₁ ha₃ ha₅; subst ha₁ ha₃ ha₅
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hadj₁ hadj₃ hadj₅ with h | h | h
    exacts [hdisj13 h, hdisj35 h, hdisj15 h.symm]
  · obtain ⟨x, y, hxy, hpair⟩ := Set.ncard_eq_two.mp htwo
    have hx_mem : x ∈ B (p 0) := by rw [hpair]; exact Set.mem_insert _ _
    have hy_mem : y ∈ B (p 0) := by rw [hpair]; exact Set.mem_insert_of_mem _ rfl
    obtain ⟨⟨z, hz⟩, hadj_xz⟩ := ((hB.connected (p 0)).preconnected
      ⟨x, hx_mem⟩ ⟨y, hy_mem⟩).nonempty_neighborSet_left (fun h ↦ hxy (congrArg Subtype.val h))
    have hadj_xz' : (cycleGraph 6).Adj x z := (mem_neighborSet _ _ _).mp hadj_xz
    have hz_eq : z = y := by
      rcases (by simpa [hpair] using hz : z = x ∨ z = y) with rfl | rfl
      exacts [False.elim (hadj_xz'.ne rfl), rfl]
    have hadj_xy : (cycleGraph 6).Adj x y := hz_eq ▸ hadj_xz'
    have contra : ∀ {u v b b' : Fin 6}, (cycleGraph 6).Adj u v → v ∈ B (p 0) → b ≠ b' →
        b ∉ B (p 0) → b' ∉ B (p 0) → (cycleGraph 6).Adj u b → (cycleGraph 6).Adj u b' → False :=
      fun huv hv hbb' hb hb' hub hub' ↦ by
        rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj huv hub hub' with h | h | h
        exacts [hb (h ▸ hv), hbb' h, hb' (h ▸ hv)]
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₃ ha₅
    rcases ha₁ with h₁ | h₁ <;> rcases ha₃ with h₃ | h₃ <;> rcases ha₅ with h₅ | h₅ <;> first
      | exact contra hadj_xy hy_mem hdisj13 hb1_not hb3_not (h₁ ▸ hadj₁) (h₃ ▸ hadj₃)
      | exact contra hadj_xy hy_mem hdisj15 hb1_not hb5_not (h₁ ▸ hadj₁) (h₅ ▸ hadj₅)
      | exact contra hadj_xy hy_mem hdisj35 hb3_not hb5_not (h₃ ▸ hadj₃) (h₅ ▸ hadj₅)
      | exact contra hadj_xy.symm hx_mem hdisj13 hb1_not hb3_not (h₁ ▸ hadj₁) (h₃ ▸ hadj₃)
      | exact contra hadj_xy.symm hx_mem hdisj15 hb1_not hb5_not (h₁ ▸ hadj₁) (h₅ ▸ hadj₅)
      | exact contra hadj_xy.symm hx_mem hdisj35 hb3_not hb5_not (h₃ ▸ hadj₃) (h₅ ▸ hadj₅)

/-- The bipartite minor obtained by contracting `{0, 2}` in `cycleGraph 6` is not a stepwise
minor (`IsStepMinor`) of `cycleGraph 6`. -/
theorem not_isStepMinor_contractEdge_cycleGraph_six_zero_two :
    ¬ IsStepMinor ((cycleGraph 6).contractEdge s((0 : Fin 6), 2)) (cycleGraph 6) :=
  fun h ↦ not_isMinor_contractEdge_cycleGraph_six_zero_two h.isMinor

/-- Separation witness showing that `IsBipartiteMinor` does not imply `IsMinor`. -/
theorem exists_isBipartiteMinor_and_not_isMinor :
    ∃ (W : Type) (H : SimpleGraph W) (G : SimpleGraph (Fin 6)),
      IsBipartiteMinor H G ∧ ¬ IsMinor H G :=
  ⟨_, (cycleGraph 6).contractEdge s((0 : Fin 6), 2), cycleGraph 6,
    IsBipartiteMinor.contract isAdmissibleContraction_cycleGraph_six,
    not_isMinor_contractEdge_cycleGraph_six_zero_two⟩

/-- Combined `[Nontrivial]` separation witness on `Fin 4` for `SimpleGraph.IsAdmissibleContraction`.
-/
theorem exists_isAdmissibleContraction_and_not_fin4 :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4)) (u v : Fin 4),
      G₁ ≠ ⊥ ∧ G₁ ≠ ⊤ ∧ G₂ ≠ ⊥ ∧ G₂ ≠ ⊤ ∧
      G₁.IsAdmissibleContraction u v ∧ ∀ x y : Fin 4, ¬ G₂.IsAdmissibleContraction x y :=
  ⟨cycleGraph 4, pathGraph 4, 0, 2,
    fun h ↦ absurd (by decide : (cycleGraph 4).Adj 0 1) (by simp [h]),
    fun h ↦ absurd (by simp [h] : (cycleGraph 4).Adj 0 2) (by decide),
    fun h ↦ absurd (by decide : (pathGraph 4).Adj 0 1) (by simp [h]),
    fun h ↦ absurd (by simp [h] : (pathGraph 4).Adj 0 2) (by decide),
    isAdmissibleContraction_cycleGraph_four, not_isAdmissibleContraction_pathGraph_four⟩

/-- Bipartiteness separation witness on cycle graphs: `cycleGraph 4` is bipartite while
`cycleGraph 3` is not. -/
theorem isBipartite_cycleGraph_four_and_not_three :
    (cycleGraph 4).IsBipartite ∧ ¬ (cycleGraph 3).IsBipartite := by
  refine ⟨⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩, fun ⟨c⟩ ↦ ?_⟩
  · intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
  · have h01 : (c 0).val ≠ (c 1).val := fun h ↦ c.valid (by decide) (Fin.ext h)
    have h12 : (c 1).val ≠ (c 2).val := fun h ↦ c.valid (by decide) (Fin.ext h)
    have h20 : (c 2).val ≠ (c 0).val := fun h ↦ c.valid (by decide) (Fin.ext h)
    have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; omega

end Witnesses

end SimpleGraph
