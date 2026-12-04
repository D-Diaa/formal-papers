module

public import PaperLib.Combinatorics.SimpleGraph.EulerianExtension
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutually Avoiding Eulerian Circuits and the Avoidance Index

This module formalizes mutually avoiding walks and Eulerian circuits, the vertex and graph
avoidance indices, mean avoidance index, doubly Eulerian and saturated Eulerian finite simple
graphs, and graph edge excess on `Mathlib`'s `SimpleGraph V` carrier together with
`SimpleGraph.IsEulerianGraph`:

1. **Avoiding walks and mutually avoiding Eulerian circuits**: `SimpleGraph.AreAvoidingWalks`
   requires two equal-length walks `p` and `q` to stay distinct and non-adjacent at every interior
   step `1 ≤ i < p.length`, `SimpleGraph.MutuallyAvoidingEulerian` asserts that a family
   `C : ι → G.Walk u u` consists of closed Eulerian trails that are pairwise avoiding, and
   `SimpleGraph.IsAvoidingPair` specializes this to pairs `(C₁, C₂)`.
2. **Avoidance indices, doubly Eulerian, and saturated graphs**:
   - `SimpleGraph.vertexAvoidanceIndex G v` is the maximum cardinality `k` of a mutually avoiding
     family `Fin k → G.Walk v v` of Eulerian circuits based at `v` (using `sSup` on `ℕ`, bounded
     above by `G.degree v` whenever `G` has at least one edge).
   - `SimpleGraph.avoidanceIndex G` is `⨅ v, G.vertexAvoidanceIndex v` (equivalently the largest
     `k` admitting `k` mutually avoiding Eulerian circuits at every vertex when `G` is Eulerian
     and has at least one edge).
   - `SimpleGraph.meanAvoidanceIndex G` is the rational average
     `(∑ v, G.vertexAvoidanceIndex v : ℚ) / Fintype.card V`.
   - `SimpleGraph.IsDoublyEulerian G` asserts that `G` is an Eulerian graph admitting a pair of
     avoiding Eulerian circuits from every vertex (equivalent to
     `G.IsEulerianGraph ∧ 2 ≤ G.avoidanceIndex` when `G.edgeFinset.Nonempty`), and
     `SimpleGraph.IsSaturatedEulerian G d` asserts
     `G.IsRegularOfDegree d ∧ G.IsEulerianGraph ∧ G.edgeFinset.Nonempty ∧ G.avoidanceIndex = d`.
3. **Edge excess and structural transfer**: `SimpleGraph.edgeExcess`, walk/Eulerian/avoidance
   transfer under `SimpleGraph.Iso` and bipartite parity simplification (on bipartite graphs,
   distinct endpoints at step `i` cannot be adjacent).
4. **Concrete separation witnesses**: $C_4$ and $K_5$ are Eulerian yet not doubly Eulerian.

## Main declarations

- `SimpleGraph.AreAvoidingWalks`, `SimpleGraph.areAvoidingWalks_def`,
  `SimpleGraph.areAvoidingWalks_iff`, `SimpleGraph.AreAvoidingWalks.symm`,
  `SimpleGraph.AreAvoidingWalks.map_iso`, `SimpleGraph.IsAvoidingPair`,
  `SimpleGraph.MutuallyAvoidingEulerian`
- `SimpleGraph.Walk.IsEulerian.length_eq_card_edgeFinset`,
  `SimpleGraph.vertexAvoidanceIndex`, `SimpleGraph.vertexAvoidanceIndex_le_degree`,
  `SimpleGraph.avoidanceIndex`, `SimpleGraph.meanAvoidanceIndex`,
  `SimpleGraph.IsDoublyEulerian`, `SimpleGraph.isDoublyEulerian_iff`,
  `SimpleGraph.IsSaturatedEulerian`, `SimpleGraph.edgeExcess`
- `SimpleGraph.AreAvoidingWalks.of_isBipartiteWith`,
  `SimpleGraph.Iso.vertexAvoidanceIndex_eq`, `SimpleGraph.Iso.avoidanceIndex_eq`,
  `SimpleGraph.Iso.isDoublyEulerian_iff`,
  `SimpleGraph.avoidanceIndex_eq_vertexAvoidanceIndex_of_iso`
- `SimpleGraph.not_isDoublyEulerian_cycleGraph_four`,
  `SimpleGraph.not_isDoublyEulerian_top_fin_five`
-/

@[expose] public section

namespace SimpleGraph

section AvoidingDefinitions

variable {V : Type*} {G : SimpleGraph V}

/-- Two walks `p` and `q` in `G` with the same length are *avoiding* if at every interior step
`1 ≤ i < p.length`, the vertices `p.getVert i` and `q.getVert i` are distinct and non-adjacent in
`G`. -/
def AreAvoidingWalks {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂) : Prop :=
  p.length = q.length ∧
    ∀ i : ℕ, 1 ≤ i → i < p.length →
      p.getVert i ≠ q.getVert i ∧ ¬ G.Adj (p.getVert i) (q.getVert i)

/-- Definitional expansion of `SimpleGraph.AreAvoidingWalks`. -/
theorem areAvoidingWalks_def {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂) :
    G.AreAvoidingWalks p q =
      (p.length = q.length ∧
        ∀ i : ℕ, 1 ≤ i → i < p.length →
          p.getVert i ≠ q.getVert i ∧ ¬ G.Adj (p.getVert i) (q.getVert i)) :=
  rfl

/-- Logical characterization of `SimpleGraph.AreAvoidingWalks`. -/
@[simp, grind =]
theorem areAvoidingWalks_iff {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} :
    G.AreAvoidingWalks p q ↔
      p.length = q.length ∧
        ∀ i : ℕ, 1 ≤ i → i < p.length →
          p.getVert i ≠ q.getVert i ∧ ¬ G.Adj (p.getVert i) (q.getVert i) :=
  Iff.rfl

/-- `AreAvoidingWalks` is symmetric. -/
theorem AreAvoidingWalks.symm {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂}
    (h : G.AreAvoidingWalks p q) : G.AreAvoidingWalks q p := by
  refine ⟨h.1.symm, fun i hi1 hi2 ↦ ?_⟩
  have h1 := h.2 i hi1 (h.1 ▸ hi2)
  exact ⟨h1.1.symm, fun hadj ↦ h1.2 hadj.symm⟩

/-- `AreAvoidingWalks` is irreflexive on walks of length at least `2`. -/
theorem not_areAvoidingWalks_self {u v : V} {p : G.Walk u v} (hlen : 2 ≤ p.length) :
    ¬ G.AreAvoidingWalks p p := by
  intro h
  exact (h.2 1 le_rfl hlen).1 rfl

/-- A pair of closed walks `(C₁, C₂)` based at `u` is an *avoiding Eulerian pair* if both walks
are Eulerian and they avoid one another. -/
def IsAvoidingPair [DecidableEq V] {u : V} (C₁ C₂ : G.Walk u u) : Prop :=
  C₁.IsEulerian ∧ C₂.IsEulerian ∧ G.AreAvoidingWalks C₁ C₂

/-- Definitional expansion of `SimpleGraph.IsAvoidingPair`. -/
theorem isAvoidingPair_def [DecidableEq V] {u : V} (C₁ C₂ : G.Walk u u) :
    G.IsAvoidingPair C₁ C₂ = (C₁.IsEulerian ∧ C₂.IsEulerian ∧ G.AreAvoidingWalks C₁ C₂) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsAvoidingPair`. -/
@[simp, grind =]
theorem isAvoidingPair_iff [DecidableEq V] {u : V} {C₁ C₂ : G.Walk u u} :
    G.IsAvoidingPair C₁ C₂ ↔ C₁.IsEulerian ∧ C₂.IsEulerian ∧ G.AreAvoidingWalks C₁ C₂ :=
  Iff.rfl

/-- An indexed family `C : ι → G.Walk u u` of closed walks based at `u` is *mutually avoiding
Eulerian* if every walk `C i` is Eulerian and distinct indices give avoiding walks. -/
def MutuallyAvoidingEulerian [DecidableEq V] {ι : Type*} {u : V} (C : ι → G.Walk u u) : Prop :=
  (∀ i, (C i).IsEulerian) ∧ ∀ ⦃i j : ι⦄, i ≠ j → G.AreAvoidingWalks (C i) (C j)

/-- Definitional expansion of `SimpleGraph.MutuallyAvoidingEulerian`. -/
theorem mutuallyAvoidingEulerian_def [DecidableEq V] {ι : Type*} {u : V} (C : ι → G.Walk u u) :
    G.MutuallyAvoidingEulerian C =
      ((∀ i, (C i).IsEulerian) ∧ ∀ ⦃i j : ι⦄, i ≠ j → G.AreAvoidingWalks (C i) (C j)) :=
  rfl

/-- Logical characterization of `SimpleGraph.MutuallyAvoidingEulerian`. -/
@[simp, grind =]
theorem mutuallyAvoidingEulerian_iff [DecidableEq V] {ι : Type*} {u : V} {C : ι → G.Walk u u} :
    G.MutuallyAvoidingEulerian C ↔
      (∀ i, (C i).IsEulerian) ∧ ∀ ⦃i j : ι⦄, i ≠ j → G.AreAvoidingWalks (C i) (C j) :=
  Iff.rfl

/-- A pair `(C₁, C₂)` is avoiding Eulerian iff `![C₁, C₂]` is mutually avoiding Eulerian. -/
theorem isAvoidingPair_iff_mutuallyAvoidingEulerian [DecidableEq V] {u : V}
    {C₁ C₂ : G.Walk u u} :
    G.IsAvoidingPair C₁ C₂ ↔ G.MutuallyAvoidingEulerian ![C₁, C₂] := by
  constructor
  · rintro ⟨h1, h2, hav⟩
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hav
    · exact hav.symm
    · exact absurd rfl hij
  · rintro ⟨heul, hav⟩
    exact ⟨heul 0, heul 1, hav (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Reindexing a mutually avoiding Eulerian family along an injection preserves the property. -/
theorem MutuallyAvoidingEulerian.comp_injective [DecidableEq V] {ι κ : Type*} {u : V}
    {C : ι → G.Walk u u} (hC : G.MutuallyAvoidingEulerian C) {f : κ → ι}
    (hf : Function.Injective f) :
    G.MutuallyAvoidingEulerian (C ∘ f) :=
  ⟨fun k ↦ hC.1 (f k), fun _ _ hij ↦ hC.2 (hf.ne hij)⟩

end AvoidingDefinitions

section IndicesAndProperties

variable {V : Type*}

/-- Every Eulerian trail on a finite graph has length equal to the number of edges of the graph. -/
theorem Walk.IsEulerian.length_eq_card_edgeFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsEulerian) :
    p.length = G.edgeFinset.card := by
  rw [← p.length_edges]
  have h1 : p.edges.length = hp.isTrail.edgesFinset.card := by
    rw [Finset.card_mk, Multiset.coe_card]
  rw [h1, hp.edgesFinset_eq]

/-- Any two Eulerian walks in `G` have the same length. -/
theorem Walk.IsEulerian.length_eq [DecidableEq V] {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} (hp : p.IsEulerian) (hq : q.IsEulerian) :
    p.length = q.length := by
  classical
  let _ := hp.fintypeEdgeSet
  have hpe := hp.edgesFinset_eq
  have hqe := hq.edgesFinset_eq
  rw [← p.length_edges, ← q.length_edges]
  have h1 : p.edges.length = hp.isTrail.edgesFinset.card := by
    rw [Finset.card_mk, Multiset.coe_card]
  have h2 : q.edges.length = hq.isTrail.edgesFinset.card := by
    rw [Finset.card_mk, Multiset.coe_card]
  rw [h1, h2, hpe, hqe]

/-- The set of cardinalities `k : ℕ` for which `G` admits `k` mutually avoiding Eulerian circuits
starting and ending at `v`. -/
def avoidingCircuitCounts [DecidableEq V] (G : SimpleGraph V) (v : V) : Set ℕ :=
  {k : ℕ | ∃ C : Fin k → G.Walk v v, G.MutuallyAvoidingEulerian C}

/-- Definitional expansion of `SimpleGraph.avoidingCircuitCounts`. -/
theorem avoidingCircuitCounts_def [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.avoidingCircuitCounts v =
      {k : ℕ | ∃ C : Fin k → G.Walk v v, G.MutuallyAvoidingEulerian C} :=
  rfl

/-- Logical characterization of membership in `SimpleGraph.avoidingCircuitCounts`. -/
@[simp, grind =]
theorem mem_avoidingCircuitCounts [DecidableEq V] {G : SimpleGraph V} {v : V} {k : ℕ} :
    k ∈ G.avoidingCircuitCounts v ↔ ∃ C : Fin k → G.Walk v v, G.MutuallyAvoidingEulerian C :=
  Iff.rfl

/-- The *vertex avoidance index* of `v` in `G` is the largest `k : ℕ` such that `G` admits `k`
mutually avoiding Eulerian circuits based at `v`. (On an edgeless graph `G = ⊥` where circuits have
length `0`, the defining set is unbounded and `Nat.sSup` returns `0`.) -/
noncomputable def vertexAvoidanceIndex [DecidableEq V] (G : SimpleGraph V) (v : V) : ℕ :=
  sSup (G.avoidingCircuitCounts v)

/-- Definitional expansion of `SimpleGraph.vertexAvoidanceIndex`. -/
theorem vertexAvoidanceIndex_def [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.vertexAvoidanceIndex v = sSup (G.avoidingCircuitCounts v) :=
  rfl

/-- The *avoidance index* of `G` is the minimum vertex avoidance index
`⨅ v : V, G.vertexAvoidanceIndex v`. -/
noncomputable def avoidanceIndex [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  ⨅ v : V, G.vertexAvoidanceIndex v

/-- Definitional expansion of `SimpleGraph.avoidanceIndex`. -/
theorem avoidanceIndex_def [DecidableEq V] (G : SimpleGraph V) :
    G.avoidanceIndex = ⨅ v : V, G.vertexAvoidanceIndex v :=
  rfl

/-- The *mean avoidance index* of a finite simple graph `G` is the average of
`G.vertexAvoidanceIndex v` over all vertices `v : V`. -/
noncomputable def meanAvoidanceIndex [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℚ :=
  (∑ v : V, (G.vertexAvoidanceIndex v : ℚ)) / (Fintype.card V : ℚ)

/-- Definitional expansion of `SimpleGraph.meanAvoidanceIndex`. -/
theorem meanAvoidanceIndex_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.meanAvoidanceIndex = (∑ v : V, (G.vertexAvoidanceIndex v : ℚ)) / (Fintype.card V : ℚ) :=
  rfl

/-- A finite simple graph `G` is *doubly Eulerian* if it is an Eulerian graph (`G.IsEulerianGraph`)
and every vertex admits a pair of avoiding Eulerian circuits based at it. -/
def IsDoublyEulerian [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsEulerianGraph ∧ ∀ v : V, ∃ C₁ C₂ : G.Walk v v, G.IsAvoidingPair C₁ C₂

/-- Definitional expansion of `SimpleGraph.IsDoublyEulerian`. -/
theorem isDoublyEulerian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsDoublyEulerian =
      (G.IsEulerianGraph ∧ ∀ v : V, ∃ C₁ C₂ : G.Walk v v, G.IsAvoidingPair C₁ C₂) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsDoublyEulerian`. -/
@[simp, grind =]
theorem isDoublyEulerian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsDoublyEulerian ↔
      G.IsEulerianGraph ∧ ∀ v : V, ∃ C₁ C₂ : G.Walk v v, G.IsAvoidingPair C₁ C₂ :=
  Iff.rfl

/-- An Eulerian graph `G` is `d`-*saturated* if `G` is `d`-regular, Eulerian, has at least one edge,
and its avoidance index equals `d`. -/
def IsSaturatedEulerian [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧ G.IsEulerianGraph ∧ G.edgeFinset.Nonempty ∧ G.avoidanceIndex = d

/-- Definitional expansion of `SimpleGraph.IsSaturatedEulerian`. -/
theorem isSaturatedEulerian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    G.IsSaturatedEulerian d =
      (G.IsRegularOfDegree d ∧ G.IsEulerianGraph ∧ G.edgeFinset.Nonempty ∧
        G.avoidanceIndex = d) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsSaturatedEulerian`. -/
@[simp, grind =]
theorem isSaturatedEulerian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsSaturatedEulerian d ↔
      G.IsRegularOfDegree d ∧ G.IsEulerianGraph ∧ G.edgeFinset.Nonempty ∧ G.avoidanceIndex = d :=
  Iff.rfl

/-- The *edge excess* of a finite simple graph `G` is `|E(G)| - |V(G)|` as an integer. -/
def edgeExcess [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)

/-- Definitional expansion of `SimpleGraph.edgeExcess`. -/
theorem edgeExcess_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeExcess = (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) :=
  rfl

/-- If `G` has an edge and `G.MutuallyAvoidingEulerian C` holds for `C : Fin k → G.Walk v v`,
then the first-step vertices `fun i ↦ (C i).getVert 1` are pairwise distinct neighbors of `v`, so
`k ≤ G.degree v`. -/
theorem MutuallyAvoidingEulerian.card_le_degree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) {v : V} {k : ℕ} {C : Fin k → G.Walk v v}
    (hC : G.MutuallyAvoidingEulerian C) : k ≤ G.degree v := by
  by_cases hk : k = 0
  · subst hk; exact Nat.zero_le _
  have h1 : ∀ i : Fin k, 1 ≤ (C i).length := fun i ↦ by
    rw [(hC.1 i).length_eq_card_edgeFinset]
    exact Finset.card_pos.mpr hne
  have hadj : ∀ i : Fin k, (C i).getVert 1 ∈ G.neighborFinset v := fun i ↦ by
    rw [mem_neighborFinset]
    simpa only [Walk.getVert_zero] using (C i).adj_getVert_succ (h1 i)
  have hinj :
      Function.Injective (fun i : Fin k ↦ (⟨(C i).getVert 1, hadj i⟩ : G.neighborFinset v)) := by
    intro i j hij
    by_contra hne_ij
    have hlen : 1 < (C i).length := by
      have hlen_ge := h1 i
      by_contra hle
      have hlen1 : (C i).length = 1 := by omega
      have hadj_loop := (C i).adj_getVert_succ (i := 0) (h1 i)
      simp only [Nat.zero_add, Walk.getVert_zero] at hadj_loop
      have hget1 : (C i).getVert 1 = v := by rw [← hlen1, Walk.getVert_length]
      rw [hget1] at hadj_loop
      exact G.loopless.irrefl v hadj_loop
    have hv := (hC.2 hne_ij).2 1 le_rfl hlen
    exact hv.1 (congrArg Subtype.val hij)
  simpa only [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree] using
    Fintype.card_le_of_injective _ hinj

/-- If `G` has at least one edge, the set `G.avoidingCircuitCounts v` is bounded above by
`G.degree v`. -/
theorem bddAbove_avoidingCircuitCounts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) (v : V) :
    BddAbove (G.avoidingCircuitCounts v) := by
  refine ⟨G.degree v, ?_⟩
  intro k hk
  obtain ⟨C, hC⟩ := mem_avoidingCircuitCounts.mp hk
  exact hC.card_le_degree hne

/-- When `G` has at least one edge, `G.vertexAvoidanceIndex v ≤ G.degree v`. -/
theorem vertexAvoidanceIndex_le_degree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) (v : V) :
    G.vertexAvoidanceIndex v ≤ G.degree v := by
  by_cases hne_cnt : (G.avoidingCircuitCounts v).Nonempty
  · refine csSup_le hne_cnt fun k hk ↦ ?_
    obtain ⟨C, hC⟩ := mem_avoidingCircuitCounts.mp hk
    exact hC.card_le_degree hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne_cnt
    simp [vertexAvoidanceIndex_def, hne_cnt]

/-- Every finite mutually avoiding Eulerian family at `v` has cardinality at most
`G.vertexAvoidanceIndex v`, provided `G` has at least one edge. -/
theorem MutuallyAvoidingEulerian.card_le_vertexAvoidanceIndex [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) {v : V} {k : ℕ}
    {C : Fin k → G.Walk v v} (hC : G.MutuallyAvoidingEulerian C) :
    k ≤ G.vertexAvoidanceIndex v :=
  le_csSup (bddAbove_avoidingCircuitCounts hne v) (mem_avoidingCircuitCounts.mpr ⟨C, hC⟩)

private lemma not_isIsolated_of_connected_nonempty_edges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) (v : V) :
    ¬ G.IsIsolated v := by
  intro hiso
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
    have ha : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    obtain ⟨q⟩ := hconn.preconnected v a
    cases q with
    | nil => exact hiso b ha
    | cons hadj _ => exact hiso _ hadj

/-- If `G` is Eulerian with at least one edge, then `G.avoidingCircuitCounts v` is nonempty
(containing `1`) and attained by `G.vertexAvoidanceIndex v`. -/
theorem exists_mutuallyAvoidingEulerian_vertexAvoidanceIndex [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty)
    (v : V) :
    ∃ C : Fin (G.vertexAvoidanceIndex v) → G.Walk v v, G.MutuallyAvoidingEulerian C := by
  have hv_act : ¬ G.IsIsolated v := not_isIsolated_of_connected_nonempty_edges hG.connected hne v
  obtain ⟨p, hp⟩ := (exists_closed_isEulerian_iff (u := v)).mpr
    ⟨hG.connected.isActiveConnected, hG.even_degree, .inr hv_act⟩
  have h1 : 1 ∈ G.avoidingCircuitCounts v :=
    mem_avoidingCircuitCounts.mpr
      ⟨fun _ ↦ p, fun _ ↦ hp, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  exact mem_avoidingCircuitCounts.mp (Nat.sSup_mem ⟨1, h1⟩ (bddAbove_avoidingCircuitCounts hne v))

/-- If `G` is Eulerian and has at least one edge, then `1 ≤ G.vertexAvoidanceIndex v`. -/
theorem one_le_vertexAvoidanceIndex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) (v : V) :
    1 ≤ G.vertexAvoidanceIndex v := by
  have hv_act : ¬ G.IsIsolated v := not_isIsolated_of_connected_nonempty_edges hG.connected hne v
  obtain ⟨p, hp⟩ := (exists_closed_isEulerian_iff (u := v)).mpr
    ⟨hG.connected.isActiveConnected, hG.even_degree, .inr hv_act⟩
  have h1 : 1 ∈ G.avoidingCircuitCounts v :=
    mem_avoidingCircuitCounts.mpr
      ⟨fun _ ↦ p, fun _ ↦ hp, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  exact le_csSup (bddAbove_avoidingCircuitCounts hne v) h1

/-- If `k ≤ G.vertexAvoidanceIndex v` and `G` has at least one edge, then `G` admits `k` mutually
avoiding Eulerian circuits based at `v`. -/
theorem exists_mutuallyAvoidingEulerian_of_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) {v : V} {k : ℕ}
    (hk : k ≤ G.vertexAvoidanceIndex v) :
    ∃ C : Fin k → G.Walk v v, G.MutuallyAvoidingEulerian C := by
  obtain ⟨C, hC⟩ := exists_mutuallyAvoidingEulerian_vertexAvoidanceIndex hG hne v
  exact ⟨C ∘ Fin.castLE hk, hC.comp_injective (Fin.castLE_injective hk)⟩

/-- For any vertex `v`, `G.avoidanceIndex ≤ G.vertexAvoidanceIndex v`. -/
theorem avoidanceIndex_le_vertexAvoidanceIndex [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.avoidanceIndex ≤ G.vertexAvoidanceIndex v :=
  Nat.sInf_le ⟨v, rfl⟩

/-- `k ≤ G.avoidanceIndex` holds on a nonempty graph iff `k ≤ G.vertexAvoidanceIndex v` for all
`v : V`. -/
theorem le_avoidanceIndex_iff [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.avoidanceIndex ↔ ∀ v : V, k ≤ G.vertexAvoidanceIndex v := by
  refine ⟨fun hk v ↦ hk.trans (G.avoidanceIndex_le_vertexAvoidanceIndex v), fun h ↦ ?_⟩
  rw [avoidanceIndex_def, iInf]
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact h v)

/-- If `G` is Eulerian with at least one edge, then `k ≤ G.avoidanceIndex` iff every vertex `v`
admits `k` mutually avoiding Eulerian circuits based at `v`. -/
theorem le_avoidanceIndex_iff_forall_exists [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty)
    {k : ℕ} :
    k ≤ G.avoidanceIndex ↔ ∀ v : V, ∃ C : Fin k → G.Walk v v, G.MutuallyAvoidingEulerian C := by
  rw [le_avoidanceIndex_iff]
  constructor
  · intro hk v
    exact exists_mutuallyAvoidingEulerian_of_le hG hne (hk v)
  · intro h v
    obtain ⟨C, hC⟩ := h v
    exact hC.card_le_vertexAvoidanceIndex hne

/-- Any Eulerian graph with `G.IsDoublyEulerian` has `2 ≤ G.avoidanceIndex` (when it has at least
one edge). -/
theorem IsDoublyEulerian.two_le_avoidanceIndex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) (hG : G.IsDoublyEulerian) :
    2 ≤ G.avoidanceIndex := by
  have : Nonempty V := hG.1.connected.nonempty
  rw [le_avoidanceIndex_iff_forall_exists hG.1 hne]
  intro v
  obtain ⟨C₁, C₂, hpair⟩ := (isDoublyEulerian_iff.mp hG).2 v
  exact ⟨![C₁, C₂], isAvoidingPair_iff_mutuallyAvoidingEulerian.mp hpair⟩

/-- An Eulerian graph with at least one edge is doubly Eulerian iff `2 ≤ G.avoidanceIndex`. -/
theorem isDoublyEulerian_iff_two_le_avoidanceIndex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    G.IsDoublyEulerian ↔ G.IsEulerianGraph ∧ 2 ≤ G.avoidanceIndex := by
  constructor
  · intro hG
    exact ⟨(isDoublyEulerian_iff.mp hG).1, hG.two_le_avoidanceIndex hne⟩
  · rintro ⟨hG, h2⟩
    have : Nonempty V := hG.connected.nonempty
    rw [isDoublyEulerian_iff]
    refine ⟨hG, fun v ↦ ?_⟩
    obtain ⟨C, hC⟩ := (le_avoidanceIndex_iff_forall_exists hG hne).mp h2 v
    refine ⟨C 0, C 1, ?_⟩
    exact ⟨hC.1 0, hC.1 1, hC.2 (by decide : (0 : Fin 2) ≠ 1)⟩

/-- If `G` is Eulerian and has at least one edge, then `1 ≤ G.avoidanceIndex`. -/
theorem one_le_avoidanceIndex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) :
    1 ≤ G.avoidanceIndex := by
  have : Nonempty V := hG.connected.nonempty
  exact le_avoidanceIndex_iff.mpr fun v ↦ one_le_vertexAvoidanceIndex hG hne v

end IndicesAndProperties

section BipartiteAndIso

variable {V W : Type*}

private lemma isBipartiteWith_getVert_same_part {G : SimpleGraph V} {s t : Set V}
    (hbip : G.IsBipartiteWith s t) {u : V} (p q : G.Walk u u) (hpq : p.length = q.length) :
    ∀ i : ℕ, i ≤ p.length →
      (p.getVert i ∈ s ∧ q.getVert i ∈ s) ∨ (p.getVert i ∈ t ∧ q.getVert i ∈ t) ∨
        G.IsIsolated u := by
  intro i hi
  by_cases hiso : G.IsIsolated u
  · exact Or.inr (Or.inr hiso)
  have hu_mem : u ∈ s ∪ t :=
    isBipartiteWith_support_subset hbip (by
      obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr hiso
      exact ⟨w, hadj⟩)
  have step_mem : ∀ {a b : V} (r : G.Walk a b) (k : ℕ), k ≤ r.length →
      (a ∈ s → (Even k → r.getVert k ∈ s) ∧ (Odd k → r.getVert k ∈ t)) ∧
      (a ∈ t → (Even k → r.getVert k ∈ t) ∧ (Odd k → r.getVert k ∈ s)) := by
    intro a b r
    induction r with
    | nil =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp [Nat.not_odd_zero]
    | @cons a c b hadj r ih =>
      intro k hk
      cases k with
      | zero => simp [Nat.not_odd_zero]
      | succ k =>
        have hk' : k ≤ r.length := Nat.le_of_succ_le_succ hk
        have ih' := ih k hk'
        simp only [Walk.getVert_cons_succ, Nat.even_add_one, Nat.not_even_iff_odd,
          Nat.odd_add_one, Nat.not_odd_iff_even]
        constructor
        · intro ha
          have hc : c ∈ t := hbip.mem_of_mem_adj ha hadj
          exact ⟨fun hodd ↦ (ih'.2 hc).2 hodd, fun hev ↦ (ih'.2 hc).1 hev⟩
        · intro ha
          have hc : c ∈ s := hbip.mem_of_mem_adj' ha hadj.symm
          exact ⟨fun hodd ↦ (ih'.1 hc).2 hodd, fun hev ↦ (ih'.1 hc).1 hev⟩
  have hp_mem := step_mem p i hi
  have hq_mem := step_mem q i (hpq ▸ hi)
  rcases Nat.even_or_odd i with hev | hodd
  · rcases hu_mem with hus | hut
    · exact Or.inl ⟨(hp_mem.1 hus).1 hev, (hq_mem.1 hus).1 hev⟩
    · exact Or.inr (Or.inl ⟨(hp_mem.2 hut).1 hev, (hq_mem.2 hut).1 hev⟩)
  · rcases hu_mem with hus | hut
    · exact Or.inr (Or.inl ⟨(hp_mem.1 hus).2 hodd, (hq_mem.1 hus).2 hodd⟩)
    · exact Or.inl ⟨(hp_mem.2 hut).2 hodd, (hq_mem.2 hut).2 hodd⟩

/-- In a bipartite graph, two equal-length closed walks based at the same vertex `u` are avoiding
whenever their interior vertices `p.getVert i` and `q.getVert i` are distinct for all
`1 ≤ i < p.length`. -/
theorem AreAvoidingWalks.of_isBipartiteWith {G : SimpleGraph V} {s t : Set V}
    (hbip : G.IsBipartiteWith s t) {u : V} {p q : G.Walk u u} (hlen : p.length = q.length)
    (hdiff : ∀ i : ℕ, 1 ≤ i → i < p.length → p.getVert i ≠ q.getVert i) :
    G.AreAvoidingWalks p q := by
  refine ⟨hlen, fun i hi1 hi2 ↦ ⟨hdiff i hi1 hi2, fun hadj ↦ ?_⟩⟩
  rcases isBipartiteWith_getVert_same_part hbip p q hlen i hi2.le with
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | hiso
  · have hqt : q.getVert i ∈ t := hbip.mem_of_mem_adj hp hadj
    exact Set.disjoint_left.mp hbip.disjoint hq hqt
  · have hqs : q.getVert i ∈ s := hbip.mem_of_mem_adj' hp hadj.symm
    exact Set.disjoint_right.mp hbip.disjoint hq hqs
  · have hpnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons hadj_u _ => exact (hiso _ hadj_u).elim
    simp [hpnil] at hi2

/-- Graph isomorphisms preserve `AreAvoidingWalks`. -/
theorem AreAvoidingWalks.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} (h : G.AreAvoidingWalks p q) :
    H.AreAvoidingWalks (p.map φ.toHom) (q.map φ.toHom) := by
  refine ⟨by simpa using h.1, fun i hi1 hi2 ↦ ?_⟩
  rw [Walk.length_map] at hi2
  have hget := h.2 i hi1 hi2
  simp only [Walk.getVert_map, ne_eq]
  exact ⟨fun heq ↦ hget.1 (φ.injective heq), fun hadj ↦ hget.2 (φ.map_adj_iff.mp hadj)⟩

/-- Graph isomorphisms preserve `Walk.IsEulerian`. -/
theorem Walk.IsEulerian.map_iso [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {u v : V} {p : G.Walk u v} (hp : p.IsEulerian) :
    (p.map φ.toHom).IsEulerian := by
  rw [Walk.isEulerian_iff] at hp ⊢
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_map]
    exact hp.1.edges_nodup.map (Sym2.map.injective φ.injective)
  · induction e using Sym2.ind with | _ x y =>
      obtain ⟨a, rfl⟩ := φ.surjective x
      obtain ⟨b, rfl⟩ := φ.surjective y
      have hab : s(a, b) ∈ G.edgeSet := G.mem_edgeSet.mpr (φ.map_adj_iff.mp (H.mem_edgeSet.mp he))
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(a, b), hp.2 _ hab, by simp⟩

private lemma isEulerian_copy {G : SimpleGraph V} [DecidableEq V] {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsEulerian) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsEulerian := by
  subst hu; subst hv; exact hp

private lemma areAvoidingWalks_copy {G : SimpleGraph V} {u v u' v' : V}
    {p q : G.Walk u v} (hpq : G.AreAvoidingWalks p q) (hu : u = u') (hv : v = v') :
    G.AreAvoidingWalks (p.copy hu hv) (q.copy hu hv) := by
  subst hu; subst hv; exact hpq

/-- Graph isomorphisms preserve `avoidingCircuitCounts`. -/
theorem Iso.avoidingCircuitCounts_eq [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    H.avoidingCircuitCounts (φ v) = G.avoidingCircuitCounts v := by
  ext k
  simp only [mem_avoidingCircuitCounts, mutuallyAvoidingEulerian_iff]
  constructor
  · rintro ⟨C, hCeul, hCav⟩
    refine ⟨fun i ↦ (C i).map φ.symm.toHom |>.copy (φ.left_inv v) (φ.left_inv v), ?_, ?_⟩
    · exact fun i ↦ isEulerian_copy ((hCeul i).map_iso φ.symm) (φ.left_inv v) (φ.left_inv v)
    · exact fun i j hij ↦
        areAvoidingWalks_copy ((hCav hij).map_iso φ.symm) (φ.left_inv v) (φ.left_inv v)
  · rintro ⟨C, hCeul, hCav⟩
    exact ⟨fun i ↦ (C i).map φ.toHom, fun i ↦ (hCeul i).map_iso φ,
      fun i j hij ↦ (hCav hij).map_iso φ⟩

/-- Graph isomorphisms preserve `vertexAvoidanceIndex`. -/
theorem Iso.vertexAvoidanceIndex_eq [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    H.vertexAvoidanceIndex (φ v) = G.vertexAvoidanceIndex v := by
  simp [vertexAvoidanceIndex, φ.avoidingCircuitCounts_eq v]

/-- Graph isomorphisms preserve `avoidanceIndex`. -/
theorem Iso.avoidanceIndex_eq [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) :
    G.avoidanceIndex = H.avoidanceIndex := by
  simp only [avoidanceIndex, iInf]
  congr 1
  ext k
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨φ v, φ.vertexAvoidanceIndex_eq v⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := φ.surjective w
    exact ⟨v, (φ.vertexAvoidanceIndex_eq v).symm⟩

/-- Graph isomorphisms preserve `IsEulerianGraph`. -/
theorem Iso.isEulerianGraph_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    G.IsEulerianGraph ↔ H.IsEulerianGraph := by
  have hdeg : ∀ v : V, H.degree (φ v) = G.degree v := fun v ↦ by
    rw [← G.ncard_neighborSet, ← H.ncard_neighborSet, ← φ.image_neighborSet]
    exact Set.ncard_image_of_injective _ φ.injective
  constructor
  · intro hG
    refine SimpleGraph.isEulerianGraph_iff.mpr ⟨φ.connected_iff.mp hG.connected, fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [hdeg v]
    exact hG.even_degree v
  · intro hH
    refine SimpleGraph.isEulerianGraph_iff.mpr ⟨φ.connected_iff.mpr hH.connected, fun v ↦ ?_⟩
    rw [← hdeg v]
    exact hH.even_degree (φ v)

/-- Graph isomorphisms preserve `IsDoublyEulerian`. -/
theorem Iso.isDoublyEulerian_iff [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) :
    G.IsDoublyEulerian ↔ H.IsDoublyEulerian := by
  constructor
  · intro hG
    obtain ⟨heul, hwalk⟩ := SimpleGraph.isDoublyEulerian_iff.mp hG
    refine SimpleGraph.isDoublyEulerian_iff.mpr ⟨φ.isEulerianGraph_iff.mp heul, fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.surjective w
    obtain ⟨C₁, C₂, h1, h2, hav⟩ := hwalk v
    exact ⟨C₁.map φ.toHom, C₂.map φ.toHom, h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩
  · intro hH
    obtain ⟨heul, hwalk⟩ := SimpleGraph.isDoublyEulerian_iff.mp hH
    refine SimpleGraph.isDoublyEulerian_iff.mpr ⟨φ.isEulerianGraph_iff.mpr heul, fun v ↦ ?_⟩
    obtain ⟨C₁, C₂, h1, h2, hav⟩ := hwalk (φ v)
    refine ⟨(C₁.map φ.symm.toHom).copy (φ.left_inv v) (φ.left_inv v),
      (C₂.map φ.symm.toHom).copy (φ.left_inv v) (φ.left_inv v), ?_, ?_, ?_⟩
    · exact isEulerian_copy (h1.map_iso φ.symm) (φ.left_inv v) (φ.left_inv v)
    · exact isEulerian_copy (h2.map_iso φ.symm) (φ.left_inv v) (φ.left_inv v)
    · exact areAvoidingWalks_copy (hav.map_iso φ.symm) (φ.left_inv v) (φ.left_inv v)

/-- On a vertex-transitive graph (in particular any circulant graph), all vertices have the same
`vertexAvoidanceIndex`, equal to `G.avoidanceIndex`. -/
theorem avoidanceIndex_eq_vertexAvoidanceIndex_of_iso [DecidableEq V] {G : SimpleGraph V}
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (u : V) :
    G.avoidanceIndex = G.vertexAvoidanceIndex u := by
  have : Nonempty V := ⟨u⟩
  apply le_antisymm (G.avoidanceIndex_le_vertexAvoidanceIndex u)
  rw [le_avoidanceIndex_iff]
  intro v
  obtain ⟨φ, rfl⟩ := hvt u v
  rw [φ.vertexAvoidanceIndex_eq u]

/-- In a circulant graph `circulantGraph s` over an `AddCommGroup`, all vertices have the same
avoidance index as `0`. -/
theorem avoidanceIndex_circulantGraph_eq_zero {G : Type*} [DecidableEq G] [AddCommGroup G]
    (s : Set G) :
    (circulantGraph s).avoidanceIndex = (circulantGraph s).vertexAvoidanceIndex 0 := by
  apply avoidanceIndex_eq_vertexAvoidanceIndex_of_iso
  intro u v
  refine ⟨⟨Equiv.addRight (v - u), ?_⟩, ?_⟩
  · intro x y
    simp [circulantGraph_adj]
  · simp [Equiv.addRight, add_sub_cancel]

end BipartiteAndIso

section Witnesses

/-- $C_4$ (`cycleGraph 4`) is Eulerian with minimum degree `2`, yet its avoidance index is at most
`1` (and not doubly Eulerian): any two circuits from `0` have length `4`, and at step `2` both
reach `2`. -/
theorem not_isDoublyEulerian_cycleGraph_four :
    (cycleGraph 4).IsEulerianGraph ∧ ¬ (cycleGraph 4).IsDoublyEulerian := by
  have heul : (cycleGraph 4).IsEulerianGraph := by
    rw [isEulerianGraph_iff]
    refine ⟨connected_cycleGraph_add_one, fun v ↦ ?_⟩
    rw [cycleGraph_degree_three_le]
    exact even_two
  refine ⟨heul, fun hdoub ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 0
  have hlen1 : C₁.length = 4 := by
    rw [h1.length_eq_card_edgeFinset]
    decide
  have step2 : ∀ C : (cycleGraph 4).Walk 0 0, C.IsEulerian → C.getVert 2 = 2 := by
    intro C hC
    have hlen : C.length = 4 := by rw [hC.length_eq_card_edgeFinset]; decide
    have hadj1 : (cycleGraph 4).Adj 0 (C.getVert 1) := by
      simpa using C.adj_getVert_succ (i := 0) (by omega)
    have hadj2 : (cycleGraph 4).Adj (C.getVert 1) (C.getVert 2) :=
      C.adj_getVert_succ (i := 1) (by omega)
    have hne : C.getVert 2 ≠ 0 := by
      intro h0
      have htrail := hC.isTrail.edges_nodup
      have h0_lt : 0 < C.edges.length := by simp [hlen]
      have h1_lt : 1 < C.edges.length := by simp [hlen]
      have he0 : C.edges[0]'h0_lt = s(0, C.getVert 1) := by
        simp [Walk.getElem_edges]
      have he1 : C.edges[1]'h1_lt = s(C.getVert 1, 0) := by
        rw [Walk.getElem_edges, h0]
      have hdup : C.edges[(⟨0, h0_lt⟩ : Fin C.edges.length)] =
          C.edges[(⟨1, h1_lt⟩ : Fin C.edges.length)] := by
        change C.edges[0]'h0_lt = C.edges[1]'h1_lt
        rw [he0, he1, Sym2.eq_swap]
      have h01 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp htrail hdup)
      simp at h01
    have hfin : ∀ a b : Fin 4,
        (cycleGraph 4).Adj 0 a → (cycleGraph 4).Adj a b → b ≠ 0 → b = 2 := by
      decide
    exact hfin (C.getVert 1) (C.getVert 2) hadj1 hadj2 hne
  have heq : C₁.getVert 2 = C₂.getVert 2 := (step2 C₁ h1).trans (step2 C₂ h2).symm
  exact (hav.2 2 (by decide) (by omega)).1 heq

/-- $K_5$ (`⊤ : SimpleGraph (Fin 5)`) is Eulerian yet not doubly Eulerian: every other vertex is
adjacent to `1`. -/
theorem not_isDoublyEulerian_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsEulerianGraph ∧ ¬ (⊤ : SimpleGraph (Fin 5)).IsDoublyEulerian := by
  have heul : (⊤ : SimpleGraph (Fin 5)).IsEulerianGraph := by
    rw [isEulerianGraph_iff]
    refine ⟨connected_top, fun v ↦ ?_⟩
    rw [complete_graph_degree, Fintype.card_fin]
    decide
  refine ⟨heul, fun hdoub ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, -, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 0
  have h1_supp : (1 : Fin 5) ∈ C₁.support :=
    h1.mem_support_of_not_isIsolated (fun h ↦ h 0 (by decide))
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp h1_supp
  have hi1 : 1 ≤ i := by
    by_contra hi0
    have : i = 0 := by omega
    subst this
    simp at hi_eq
  have hi_lt : i < C₁.length := by
    by_contra hge
    have hi_eq_len : i = C₁.length := by omega
    subst hi_eq_len
    simp at hi_eq
  have hnot := hav.2 i hi1 hi_lt
  rw [hi_eq] at hnot
  rcases eq_or_ne (1 : Fin 5) (C₂.getVert i) with h | h
  · exact hnot.1 h
  · exact hnot.2 h

end Witnesses

end SimpleGraph
