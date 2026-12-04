module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.PairExclusionFiber
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Fiberwise Neighborhood and Subgraph Edge Laws in `G(V, p)`

This module specializes disjoint-block conditioning to common, exclusive, shared-`k`, shared-4,
and distance-2 common neighborhoods, as well as induced subgraph edge counts and bipartite edge
cuts in `G(V, p)`.

## Main declarations

- Common, exclusive, shared-`k`, and shared-4 neighborhoods:
  `SimpleGraph.hasLaw_card_commonNeighbor_binomialRandom`,
  `SimpleGraph.hasLaw_card_commonNeighbor_cond_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_commonNeighbors_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_commonNeighbors_cond_adj_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_commonNeighbors_cond_neighborFinset_binomialRandom`,
  `SimpleGraph.hasLaw_card_exclusiveCommonNeighbor_binomialRandom`,
  `SimpleGraph.hasLaw_card_exclusiveCommonNeighbor_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_exclusiveNeighbor_binomialRandom`,
  `SimpleGraph.hasLaw_card_exclusiveNeighbor_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_sharedNeighbors_binomialRandom`,
  `SimpleGraph.hasLaw_card_sharedNeighbors_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_sharedFourNeighbors_binomialRandom`,
  `SimpleGraph.hasLaw_card_sharedFourNeighbors_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_sharedFourNeighbors_univ_binomialRandom`.
- Distance-2 common neighborhoods and induced / bipartite BFS fibers:
  `SimpleGraph.commonDistTwoProb`, `SimpleGraph.commonDistTwoProb_def`,
  `SimpleGraph.coe_commonDistTwoProb`, `SimpleGraph.coe_commonDistTwoProb_zero_right`,
  `SimpleGraph.hasLaw_card_commonDistTwo_binomialRandom`,
  `SimpleGraph.hasLaw_card_commonDistTwo_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_edist_two_common_cond_neighborFinset_binomialRandom`,
  `SimpleGraph.inducedEdgeFinset`, `SimpleGraph.inducedEdgeFinset_def`,
  `SimpleGraph.mem_inducedEdgeFinset_iff`,
  `SimpleGraph.card_inducedEdgeFinset_eq_card_induce_edgeFinset`,
  `SimpleGraph.card_inducedEdgeFinset_le_choose_two`,
  `SimpleGraph.hasLaw_card_inducedEdgeFinset_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_bipartiteEdges_cond_binomialRandom`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-- Classical decidability of adjacency on `SimpleGraph V`. -/
noncomputable local instance instDecidableRelNeighborhoodFiber {V : Type*} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel G.Adj

section FiberwiseBinomialSpecializations

private lemma card_filter_eq_ncard {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] : #(S.filter P) = ({a ∈ (S : Set α) | P a}).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

/-- **Common-neighbor binomial law (unconditional)**: for `u ≠ v` and `u, v ∉ S`,
`#{w ∈ S | G.Adj u w ∧ G.Adj v w}` under `G(V, p)` has exact law `Bin(#S, p ^ 2)`. -/
theorem hasLaw_card_commonNeighbor_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ G.Adj u w ∧ G.Adj v w))
      Bin(#S, p ^ 2) G(V, p) := by
  classical
  have hQS : Disjoint ({u, v} : Finset V) S := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hlaw := hasLaw_card_starCylinder_binomialRandom p (Finset.disjoint_empty_right {u, v})
    hQS (Finset.disjoint_empty_left S)
  simpa [Finset.card_pair huv] using hlaw

/-- **Common-neighbor binomial law (conditioned)** under `E₁`-conditioning disjoint from
`edgesBetween {u, v} S`. -/
theorem hasLaw_card_commonNeighbor_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : Disjoint (edgesBetween ({u, v} : Set V) S) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ G.Adj u w ∧ G.Adj v w))
      Bin(#S, p ^ 2) (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  classical
  have hQS : Disjoint ({u, v} : Finset V) S := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdisjE' : ∀ w ∈ S,
      (∀ x ∈ ({u, v} : Finset V), s(x, w) ∉ E₁) ∧ (∀ z ∈ (∅ : Finset V), s(z, w) ∉ E₁) := by
    intro w hw
    refine ⟨fun x hx he ↦ ?_, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact Set.disjoint_left.mp hdisjE
      ⟨x, by rcases hx with rfl | rfl <;> simp, w, hw, rfl⟩ he
  have hlaw := hasLaw_card_starCylinder_cond_binomialRandom p (Finset.disjoint_empty_right {u, v})
    hQS (Finset.disjoint_empty_left S) hdisjE' hT hpos
  simpa [Finset.card_pair huv] using hlaw

/-- Full-graph common neighbors `(G.commonNeighbors u v).ncard` under `G(V, p)` follow
`Bin(Fintype.card V - 2, p ^ 2)` whenever `u ≠ v`. -/
theorem hasLaw_ncard_commonNeighbors_binomialRandom {V : Type*} [Fintype V]
    (p : unitInterval) {u v : V} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph V ↦ (G.commonNeighbors u v).ncard)
      Bin(Fintype.card V - 2, p ^ 2) G(V, p) := by
  classical
  let S : Finset V := Finset.univ \ {u, v}
  have hcard : #S = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]
  have hlaw := hasLaw_card_commonNeighbor_binomialRandom p huv
    (S := S) (by simp [S]) (by simp [S])
  have heq : (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ G.Adj u w ∧ G.Adj v w)) =
      fun G ↦ (G.commonNeighbors u v).ncard := by
    funext G
    rw [card_filter_eq_ncard]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and, mem_commonNeighbors, S]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨by rintro (rfl | rfl) <;> [exact h.1.ne rfl; exact h.2.ne rfl], h⟩⟩
  rw [heq, hcard] at hlaw
  exact hlaw

/-- Conditioning on `G.Adj u v` (`0 < (p : ℝ)`, `u ≠ v`) preserves the exact
`Bin(Fintype.card V - 2, p ^ 2)` law of `(G.commonNeighbors u v).ncard`. -/
theorem hasLaw_ncard_commonNeighbors_cond_adj_binomialRandom {V : Type*} [Fintype V]
    (p : unitInterval) (hp : 0 < (p : ℝ)) {u v : V} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph V ↦ (G.commonNeighbors u v).ncard)
      Bin(Fintype.card V - 2, p ^ 2) (G(V, p)[|{G : SimpleGraph V | G.Adj u v}]) := by
  classical
  let S : Finset V := Finset.univ \ {u, v}
  have hcard : #S = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]
  let E₁ : Set (Sym2 V) := {s(u, v)}
  let T : Set (Set (Sym2 V)) := {K | s(u, v) ∈ K}
  have hT : MeasurableSet T := measurableSet_mem s(u, v)
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T = {G : SimpleGraph V | G.Adj u v} := by
    ext G; simp [T, E₁]
  have hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0 := by
    rw [hpre]
    let H : SimpleGraph V := fromEdgeSet ({s(u, v)} : Set (Sym2 V))
    have hH : H.edgeSet = ({s(u, v)} : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet]
      exact Disjoint.sdiff_eq_left
        (Set.disjoint_singleton_left.mpr (by simpa [Sym2.mk_isDiag_iff] using huv))
    have hfin : H.edgeSet.Finite := by rw [hH]; exact Set.finite_singleton _
    have hset : {G : SimpleGraph V | G.Adj u v} = {G : SimpleGraph V | H ≤ G} := by
      ext G
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, hH,
        Set.singleton_subset_iff, mem_edgeSet]
    rw [hset, binomialRandom_le p hfin, hH, Set.ncard_singleton, pow_one]
    exact fun h ↦ hp.ne' (by simpa using congrArg ENNReal.toReal h)
  have hdisjE : Disjoint (edgesBetween ({u, v} : Set V) S) E₁ := by
    rw [Set.disjoint_right]
    rintro e he ⟨a, ha, w, hw, heq⟩
    simp only [E₁, Set.mem_singleton_iff] at he
    rw [he] at heq
    have hw' : w ≠ u ∧ w ≠ v := by simpa [S] using hw
    rcases Sym2.eq_iff.mp heq with ⟨_, hvw⟩ | ⟨huw, _⟩
    · exact hw'.2 hvw.symm
    · exact hw'.1 huw.symm
  have hlaw := hasLaw_card_commonNeighbor_cond_binomialRandom p huv
    (S := S) (by simp [S]) (by simp [S]) hdisjE hT hpos
  have heq : (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ G.Adj u w ∧ G.Adj v w)) =
      fun G ↦ (G.commonNeighbors u v).ncard := by
    funext G
    rw [card_filter_eq_ncard]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and, mem_commonNeighbors, S]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨by rintro (rfl | rfl) <;> [exact h.1.ne rfl; exact h.2.ne rfl], h⟩⟩
  rw [heq, hcard, hpre] at hlaw
  exact hlaw

/-- Conditioning on `G.neighborFinset u = N₁` (`u ≠ v`, positive probability),
`(G.commonNeighbors u v).ncard` has exact law `Bin(#(N₁.erase v), p)`. -/
theorem hasLaw_ncard_commonNeighbors_cond_neighborFinset_binomialRandom {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) {u v : V}
    (huv : u ≠ v) (N₁ : Finset V)
    (hpos : G(V, p) {G : SimpleGraph V | G.neighborFinset u = N₁} ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ (G.commonNeighbors u v).ncard)
      Bin(#(N₁.erase v), p) (G(V, p)[|{G : SimpleGraph V | G.neighborFinset u = N₁}]) := by
  let E₁ : Set (Sym2 V) := edgesIncident ({u} : Set V)
  have hdet : ∀ G₁ G₂ : SimpleGraph V,
      G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ →
        (G₁ ∈ {G : SimpleGraph V | G.neighborFinset u = N₁} ↔
         G₂ ∈ {G : SimpleGraph V | G.neighborFinset u = N₁}) := by
    intro G₁ G₂ hEq
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      neighborFinset_eq_of_edgeSet_inter_edgesIncident hEq]
  obtain ⟨T, hT, hpre⟩ := exists_preimage_edgeSet_inter_of_determined hdet
  have huN : u ∉ N₁.erase v := by
    by_contra hu
    have hmem : ∃ G : SimpleGraph V, G.neighborFinset u = N₁ := by
      by_contra hempty; push Not at hempty
      have h0 : {G : SimpleGraph V | G.neighborFinset u = N₁} = ∅ := by
        ext G; exact ⟨fun h ↦ (hempty G h).elim, False.elim⟩
      exact hpos (by rw [h0, measure_empty])
    obtain ⟨G, rfl⟩ := hmem
    exact G.notMem_neighborFinset_self u (Finset.mem_of_mem_erase hu)
  have hdisjE : ∀ z ∈ N₁.erase v, s(v, z) ∉ E₁ := by
    intro z hz hmem
    rcases mk_mem_edgesIncident_iff.mp hmem with h1 | h2
    · exact huv.symm (Set.mem_singleton_iff.mp h1)
    · exact huN (Set.mem_singleton_iff.mp h2 ▸ hz)
  have hlaw := hasLaw_card_fixedEndpointAdj_cond_binomialRandom p v (Finset.notMem_erase v N₁)
    hdisjE hT (hpre ▸ hpos)
  rw [← hpre] at hlaw
  have _ : IsProbabilityMeasure (G(V, p)[|{G : SimpleGraph V | G.neighborFinset u = N₁}]) :=
    cond_isProbabilityMeasure hpos
  have hae : (fun G : SimpleGraph V ↦ (G.commonNeighbors u v).ncard) =ᵐ[
      G(V, p)[|{G : SimpleGraph V | G.neighborFinset u = N₁}]]
      fun G ↦ #((N₁.erase v).filter fun z ↦ G.Adj v z) := by
    have hm : MeasurableSet {G : SimpleGraph V | G.neighborFinset u = N₁} := by
      rw [hpre]; exact (measurable_edgeSet_inter E₁) hT
    refine (ae_cond_mem hm).mono fun G hG ↦ ?_
    dsimp only
    rw [card_filter_eq_ncard]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, mem_commonNeighbors, Finset.mem_coe, Finset.mem_erase]
    have hwN : w ∈ N₁ ↔ G.Adj u w := by rw [← hG, mem_neighborFinset]
    rw [hwN]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2.ne', h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  refine ⟨hlaw.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae, hlaw.map_eq]

/-- **Exclusive common-neighbor law (unconditional)**: for `u ≠ v`, `u, v ∉ S`, `Disjoint W S`,
`u ∉ W`, `v ∉ W`, `#{w ∈ S | G.Adj u w ∧ G.Adj v w ∧ ∀ z ∈ W, ¬ G.Adj z w}` under `G(V, p)` has
exact law `Bin(#S, p ^ 2 * (σ p) ^ #W)`. -/
theorem hasLaw_card_exclusiveCommonNeighbor_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval)
    {u v : V} (huv : u ≠ v) {W S : Finset V} (hWS : Disjoint W S)
    (huW : u ∉ W) (hvW : v ∉ W) (huS : u ∉ S) (hvS : v ∉ S) :
    HasLaw (fun G : SimpleGraph V ↦
        #(S.filter fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ∀ z ∈ W, ¬ G.Adj z w))
      Bin(#S, p ^ 2 * (σ p) ^ #W) G(V, p) := by
  classical
  have hQW : Disjoint ({u, v} : Finset V) W := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hQS : Disjoint ({u, v} : Finset V) S := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hlaw := hasLaw_card_starCylinder_binomialRandom p hQW hQS hWS
  simpa [Finset.card_pair huv, and_assoc] using hlaw

/-- **Exclusive common-neighbor law (conditioned)** under `E₁`-conditioning disjoint from
`edgesBetween (insert u (insert v W)) S`. -/
theorem hasLaw_card_exclusiveCommonNeighbor_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval)
    {u v : V} (huv : u ≠ v) {W S : Finset V} (hWS : Disjoint W S)
    (huW : u ∉ W) (hvW : v ∉ W) (huS : u ∉ S) (hvS : v ∉ S)
    {E₁ : Set (Sym2 V)} (hdisjE : Disjoint (edgesBetween (insert u (insert v W) : Set V) S) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
        #(S.filter fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ∀ z ∈ W, ¬ G.Adj z w))
      Bin(#S, p ^ 2 * (σ p) ^ #W)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  classical
  have hQW : Disjoint ({u, v} : Finset V) W := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hQS : Disjoint ({u, v} : Finset V) S := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdisjE' : ∀ w ∈ S,
      (∀ x ∈ ({u, v} : Finset V), s(x, w) ∉ E₁) ∧ (∀ z ∈ W, s(z, w) ∉ E₁) := by
    intro w hw
    refine ⟨fun x hx he ↦ ?_, fun z hz he ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Set.disjoint_left.mp hdisjE
        ⟨x, by rcases hx with rfl | rfl <;> simp, w, hw, rfl⟩ he
    · exact Set.disjoint_left.mp hdisjE ⟨z, by simp [hz], w, hw, rfl⟩ he
  have hlaw := hasLaw_card_starCylinder_cond_binomialRandom p hQW hQS hWS hdisjE' hT hpos
  simpa [Finset.card_pair huv, and_assoc] using hlaw

/-- **Exclusive neighbor law (unconditional)**: for `u ≠ v` outside `S`,
`#{w ∈ S | G.Adj u w ∧ ¬ G.Adj v w}` under `G(V, p)` has exact law `Bin(#S, p * σ p)`. -/
theorem hasLaw_card_exclusiveNeighbor_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w))
      Bin(#S, p * σ p) G(V, p) := by
  simpa using hasLaw_card_starCylinder_binomialRandom (Q := {u}) (W := {v}) p
    (Finset.disjoint_singleton.mpr huv) (Finset.disjoint_singleton_left.mpr huS)
    (Finset.disjoint_singleton_left.mpr hvS)

/-- **Exclusive neighbor law (conditioned)** under `E₁`-conditioning disjoint from
`edgesBetween {u, v} S`. -/
theorem hasLaw_card_exclusiveNeighbor_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : Disjoint (edgesBetween ({u, v} : Set V) S) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w))
      Bin(#S, p * σ p) (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  have hdisjE' : ∀ w ∈ S,
      (∀ x ∈ ({u} : Finset V), s(x, w) ∉ E₁) ∧ (∀ z ∈ ({v} : Finset V), s(z, w) ∉ E₁) := by
    intro w hw
    refine ⟨fun x hx he ↦ ?_, fun z hz he ↦ ?_⟩
    · rw [Finset.mem_singleton] at hx
      exact Set.disjoint_left.mp hdisjE ⟨x, by simp [hx], w, hw, rfl⟩ he
    · rw [Finset.mem_singleton] at hz
      exact Set.disjoint_left.mp hdisjE ⟨z, by simp [hz], w, hw, rfl⟩ he
  simpa using hasLaw_card_starCylinder_cond_binomialRandom (Q := {u}) (W := {v}) p
    (Finset.disjoint_singleton.mpr huv) (Finset.disjoint_singleton_left.mpr huS)
    (Finset.disjoint_singleton_left.mpr hvS) hdisjE' hT hpos

/-- **Shared `k`-neighbors binomial law (unconditional)**: for `Disjoint Q S`,
`#{w ∈ S | ∀ q ∈ Q, G.Adj q w}` under `G(V, p)` has exact law `Bin(#S, p ^ #Q)`. -/
theorem hasLaw_card_sharedNeighbors_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {Q S : Finset V}
    (hQS : Disjoint Q S) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ ∀ q ∈ Q, G.Adj q w))
      Bin(#S, p ^ #Q) G(V, p) := by
  simpa using hasLaw_card_starCylinder_binomialRandom (W := ∅) p
    (Finset.disjoint_empty_right Q) hQS (Finset.disjoint_empty_left S)

/-- **Shared `k`-neighbors binomial law (conditioned)** under `E₁`-conditioning disjoint from
`edgesBetween Q S`. -/
theorem hasLaw_card_sharedNeighbors_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {Q S : Finset V}
    (hQS : Disjoint Q S) {E₁ : Set (Sym2 V)} (hdisjE : Disjoint (edgesBetween Q S) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ ∀ q ∈ Q, G.Adj q w))
      Bin(#S, p ^ #Q) (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  have hdisjE' : ∀ w ∈ S,
      (∀ x ∈ Q, s(x, w) ∉ E₁) ∧ (∀ z ∈ (∅ : Finset V), s(z, w) ∉ E₁) := fun w hw ↦
    ⟨fun x hx he ↦ Set.disjoint_left.mp hdisjE ⟨x, hx, w, hw, rfl⟩ he,
      fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  simpa using hasLaw_card_starCylinder_cond_binomialRandom (W := ∅) p
    (Finset.disjoint_empty_right Q) hQS (Finset.disjoint_empty_left S) hdisjE' hT hpos

/-- **Shared 4-neighbors binomial law (unconditional)** for pairwise distinct
`u₁, u₂, u₃, u₄ ∉ S`. -/
theorem hasLaw_card_sharedFourNeighbors_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u₁ u₂ u₃ u₄ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄)
    (h34 : u₃ ≠ u₄) {S : Finset V} (h1 : u₁ ∉ S) (h2 : u₂ ∉ S) (h3 : u₃ ∉ S) (h4 : u₄ ∉ S) :
    HasLaw (fun G : SimpleGraph V ↦
        #(S.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w ∧ G.Adj u₄ w))
      Bin(#S, p ^ 4) G(V, p) := by
  classical
  let Q : Finset V := {u₁, u₂, u₃, u₄}
  have hQ : #Q = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hQS : Disjoint Q S := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlaw := hasLaw_card_sharedNeighbors_binomialRandom p hQS
  have heq : (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ ∀ q ∈ Q, G.Adj q w)) =
      fun G ↦ #(S.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w ∧ G.Adj u₄ w) := by
    funext G; congr 1; exact Finset.filter_congr fun w _ ↦ by simp [Q]
  simpa [heq, hQ] using hlaw

/-- **Shared 4-neighbors binomial law (conditioned)** under `E₁`-conditioning disjoint from
`edgesBetween {u₁, u₂, u₃, u₄} S`. -/
theorem hasLaw_card_sharedFourNeighbors_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval)
    {u₁ u₂ u₃ u₄ : V} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h23 : u₂ ≠ u₃)
    (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄) {S : Finset V} (h1 : u₁ ∉ S) (h2 : u₂ ∉ S) (h3 : u₃ ∉ S)
    (h4 : u₄ ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : Disjoint (edgesBetween ({u₁, u₂, u₃, u₄} : Set V) S) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
        #(S.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w ∧ G.Adj u₄ w))
      Bin(#S, p ^ 4) (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  classical
  let Q : Finset V := {u₁, u₂, u₃, u₄}
  have hQ : #Q = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hQS : Disjoint Q S := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlaw := hasLaw_card_sharedNeighbors_cond_binomialRandom p hQS
    (by simpa [Q] using hdisjE) hT hpos
  have heq : (fun G : SimpleGraph V ↦ #(S.filter fun w ↦ ∀ q ∈ Q, G.Adj q w)) =
      fun G ↦ #(S.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w ∧ G.Adj u₄ w) := by
    funext G; congr 1; exact Finset.filter_congr fun w _ ↦ by simp [Q]
  simpa [heq, hQ] using hlaw

/-- Full-graph shared 4-neighbors count on `Finset.univ \ {u₁, u₂, u₃, u₄}` has exact law
`Bin(Fintype.card V - 4, p ^ 4)`. -/
theorem hasLaw_card_sharedFourNeighbors_univ_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {u₁ u₂ u₃ u₄ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄)
    (h34 : u₃ ≠ u₄) :
    HasLaw (fun G : SimpleGraph V ↦
        #((Finset.univ \ {u₁, u₂, u₃, u₄}).filter fun w ↦
          G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w ∧ G.Adj u₄ w))
      Bin(Fintype.card V - 4, p ^ 4) G(V, p) := by
  let S : Finset V := Finset.univ \ {u₁, u₂, u₃, u₄}
  have hQ : #({u₁, u₂, u₃, u₄} : Finset V) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hcard : #S = Fintype.card V - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hQ]
  simpa [hcard] using hasLaw_card_sharedFourNeighbors_binomialRandom p h12 h13 h14 h23 h24 h34
    (S := S) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])

end FiberwiseBinomialSpecializations

section DistanceTwoAndBipartiteFibers

/-- Exact probability that a vertex `w ∉ A ∪ B` is adjacent to at least one vertex in `A` and
at least one vertex in `B`, where `a = #(A \ B)`, `b = #(B \ A)`, and `c = #(A ∩ B)`:
`1 - (1 - p)^c * (1 - (1 - (1 - p)^a) * (1 - (1 - p)^b))`. -/
noncomputable def commonDistTwoProb (p : unitInterval) (a b c : ℕ) : unitInterval :=
  ⟨1 - (1 - (p : ℝ)) ^ c * (1 - (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b)), by
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
    have hq1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 hp0
    have hqa : 0 ≤ (1 - (p : ℝ)) ^ a ∧ (1 - (p : ℝ)) ^ a ≤ 1 :=
      ⟨pow_nonneg hq0 _, pow_le_one₀ hq0 hq1⟩
    have hqb : 0 ≤ (1 - (p : ℝ)) ^ b ∧ (1 - (p : ℝ)) ^ b ≤ 1 :=
      ⟨pow_nonneg hq0 _, pow_le_one₀ hq0 hq1⟩
    have hqc : 0 ≤ (1 - (p : ℝ)) ^ c ∧ (1 - (p : ℝ)) ^ c ≤ 1 :=
      ⟨pow_nonneg hq0 _, pow_le_one₀ hq0 hq1⟩
    have hu : 0 ≤ 1 - (1 - (p : ℝ)) ^ a ∧ 1 - (1 - (p : ℝ)) ^ a ≤ 1 := ⟨by linarith, by linarith⟩
    have hv : 0 ≤ 1 - (1 - (p : ℝ)) ^ b ∧ 1 - (1 - (p : ℝ)) ^ b ≤ 1 := ⟨by linarith, by linarith⟩
    have huv : 0 ≤ (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b) ∧
        (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b) ≤ 1 :=
      ⟨mul_nonneg hu.1 hv.1, by nlinarith⟩
    have hw : 0 ≤ (1 - (p : ℝ)) ^ c * (1 - (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b)) ∧
        (1 - (p : ℝ)) ^ c * (1 - (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b)) ≤ 1 :=
      ⟨mul_nonneg hqc.1 (by linarith), by nlinarith⟩
    exact ⟨by linarith, by linarith⟩⟩

/-- Definitional unfolding of `SimpleGraph.commonDistTwoProb`. -/
theorem commonDistTwoProb_def (p : unitInterval) (a b c : ℕ) :
    (commonDistTwoProb p a b c : ℝ) =
      1 - (1 - (p : ℝ)) ^ c * (1 - (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b)) := rfl

/-- Real-coercion simp lemma for `SimpleGraph.commonDistTwoProb`. -/
@[simp]
theorem coe_commonDistTwoProb (p : unitInterval) (a b c : ℕ) :
    (commonDistTwoProb p a b c : ℝ) =
      1 - (1 - (p : ℝ)) ^ c * (1 - (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b)) := rfl

/-- When `A ∩ B = ∅` (`c = 0`), `commonDistTwoProb` equals `(1 - (1 - p)^a)(1 - (1 - p)^b)`. -/
theorem coe_commonDistTwoProb_zero_right (p : unitInterval) (a b : ℕ) :
    (commonDistTwoProb p a b 0 : ℝ) =
      (1 - (1 - (p : ℝ)) ^ a) * (1 - (1 - (p : ℝ)) ^ b) := by
  simp

private lemma setBernoulli_commonDistTwo_single {V : Type*} [DecidableEq V] (p : unitInterval)
    {A B : Finset V} {w : V} (hwA : w ∉ A) (hwB : w ∉ B) :
    let E : Set (Sym2 V) :=
      (((A ∪ B : Finset V).image (fun z ↦ s(z, w)) : Finset (Sym2 V)) : Set (Sym2 V))
    setBer(E, p).real {K : Set (Sym2 V) | (∃ x ∈ A, s(x, w) ∈ K) ∧ (∃ y ∈ B, s(y, w) ∈ K)} =
      (commonDistTwoProb p (#(A \ B)) (#(B \ A)) (#(A ∩ B)) : ℝ) := by
  intro E
  let C : Finset V := A ∩ B
  let A' : Finset V := A \ B
  let B' : Finset V := B \ A
  let fImg : Finset V → Finset (Sym2 V) := fun F ↦ F.image (fun z ↦ s(z, w))
  have inj_on_U : ∀ F : Finset V, (∀ z ∈ F, z ≠ w) →
      ∀ z₁ ∈ F, ∀ z₂ ∈ F, s(z₁, w) = s(z₂, w) → z₁ = z₂ := by
    intro F hF z₁ hz₁ z₂ hz₂ h
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exfalso; exact hF z₁ hz₁ rfl
  have hUC : ((fImg C : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ E := by
    intro e he; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_union_left B (Finset.mem_inter.mp hz).1))
  have hUA : ((fImg A' : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ E := by
    intro e he; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_union_left B (Finset.mem_sdiff.mp hz).1))
  have hUB : ((fImg B' : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ E := by
    intro e he; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_union_right A (Finset.mem_sdiff.mp hz).1))
  let U : Fin 3 → Set (Sym2 V) := ![((fImg C : Finset (Sym2 V)) : Set (Sym2 V)),
    ((fImg A' : Finset (Sym2 V)) : Set (Sym2 V)), ((fImg B' : Finset (Sym2 V)) : Set (Sym2 V))]
  have hdisj_CA' : Disjoint C A' := by
    rw [Finset.disjoint_left]
    intro z hz h'
    exact (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp hz).2
  have hdisj_CB' : Disjoint C B' := by
    rw [Finset.disjoint_left]
    intro z hz h'
    exact (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp hz).1
  have hdisj_A'B' : Disjoint A' B' := disjoint_sdiff_sdiff
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    have disj_img (F₁ F₂ : Finset V) (hF : Disjoint F₁ F₂) (hFw : ∀ z ∈ F₁, z ≠ w) :
        Disjoint (fImg F₁ : Set (Sym2 V)) (fImg F₂ : Set (Sym2 V)) := by
      rw [Set.disjoint_left]
      intro e h1 h2
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨h12, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hF hz₁ (h12 ▸ hz₂)
      · exact hFw z₁ hz₁ h2.symm
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disj_img C A' hdisj_CA' fun z hz h ↦ hwA (h ▸ (Finset.mem_inter.mp hz).1)
    · exact disj_img C B' hdisj_CB' fun z hz h ↦ hwA (h ▸ (Finset.mem_inter.mp hz).1)
    · exact disj_img A' C hdisj_CA'.symm fun z hz h ↦ hwA (h ▸ (Finset.mem_sdiff.mp hz).1)
    · exact (hij rfl).elim
    · exact disj_img A' B' hdisj_A'B' fun z hz h ↦ hwA (h ▸ (Finset.mem_sdiff.mp hz).1)
    · exact disj_img B' C hdisj_CB'.symm fun z hz h ↦ hwB (h ▸ (Finset.mem_sdiff.mp hz).1)
    · exact disj_img B' A' hdisj_A'B'.symm fun z hz h ↦ hwB (h ▸ (Finset.mem_sdiff.mp hz).1)
    · exact (hij rfl).elim
  have hind := iIndepFun_inter_setBernoulli E p hU_disj
  let EvC : Set (Set (Sym2 V)) := {K | Disjoint (fImg C : Set (Sym2 V)) K}
  let EvA : Set (Set (Sym2 V)) := {K | ¬ Disjoint (fImg A' : Set (Sym2 V)) K}
  let EvB : Set (Set (Sym2 V)) := {K | ¬ Disjoint (fImg B' : Set (Sym2 V)) K}
  have hmC : MeasurableSet EvC := measurableSet_disjoint_finset (fImg C)
  have hmA : MeasurableSet EvA := (measurableSet_disjoint_finset (fImg A')).compl
  have hmB : MeasurableSet EvB := (measurableSet_disjoint_finset (fImg B')).compl
  have heq : {K : Set (Sym2 V) | (∃ x ∈ A, s(x, w) ∈ K) ∧ (∃ y ∈ B, s(y, w) ∈ K)} =
      EvCᶜ ∪ (EvC ∩ (EvA ∩ EvB)) := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
      EvC, EvA, EvB]
    constructor
    · rintro ⟨⟨x, hxA, hxK⟩, ⟨y, hyB, hyK⟩⟩
      by_cases hC : Disjoint (fImg C : Set (Sym2 V)) K
      · right
        refine ⟨hC, Set.not_disjoint_iff.mpr ⟨s(x, w), Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxA, fun hxB ↦
              Set.disjoint_left.mp hC (Finset.mem_coe.mpr
                (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hxA, hxB⟩))) hxK⟩)), hxK⟩,
          Set.not_disjoint_iff.mpr ⟨s(y, w), Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hyB, fun hyA ↦
              Set.disjoint_left.mp hC (Finset.mem_coe.mpr
                (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hyA, hyB⟩))) hyK⟩)), hyK⟩⟩
      · left; exact hC
    · rintro (hC | ⟨_, hA, hB⟩)
      · obtain ⟨_, heC, heK⟩ := Set.not_disjoint_iff.mp hC
        obtain ⟨z, hzC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heC)
        rcases Finset.mem_inter.mp hzC with ⟨hzA, hzB⟩
        exact ⟨⟨z, hzA, heK⟩, ⟨z, hzB, heK⟩⟩
      · obtain ⟨_, heA, hxK⟩ := Set.not_disjoint_iff.mp hA
        obtain ⟨x, hxA', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heA)
        obtain ⟨_, heB, hyK⟩ := Set.not_disjoint_iff.mp hB
        obtain ⟨y, hyB', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heB)
        exact ⟨⟨x, (Finset.mem_sdiff.mp hxA').1, hxK⟩, ⟨y, (Finset.mem_sdiff.mp hyB').1, hyK⟩⟩
  have hdisj_ev : Disjoint EvCᶜ (EvC ∩ (EvA ∩ EvB)) :=
    disjoint_compl_left.mono_right Set.inter_subset_left
  rw [heq, measureReal_union hdisj_ev (hmC.inter (hmA.inter hmB))]
  let sets : Fin 3 → Set (Set (Sym2 V)) := ![{S : Set (Sym2 V) | Disjoint (U 0) S},
    {S : Set (Sym2 V) | ¬ Disjoint (U 1) S}, {S : Set (Sym2 V) | ¬ Disjoint (U 2) S}]
  have hEvC_eq : EvC = (fun K : Set (Sym2 V) ↦ K ∩ U 0) ⁻¹' sets 0 := by
    ext K
    simp only [EvC, sets, Matrix.cons_val_zero, Set.mem_preimage, Set.mem_ofPred_eq, U,
      Set.disjoint_left, Set.mem_inter_iff]
    exact ⟨fun h e he ⟨heK, _⟩ ↦ h he heK, fun h e he heK ↦ h he ⟨heK, he⟩⟩
  have hEvA_eq : EvA = (fun K : Set (Sym2 V) ↦ K ∩ U 1) ⁻¹' sets 1 := by
    ext K
    simp only [EvA, sets, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_preimage,
      Set.mem_ofPred_eq, U, Set.not_disjoint_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨e, he1, he2⟩ ↦ ⟨e, he1, he2, he1⟩, fun ⟨e, he1, he2, _⟩ ↦ ⟨e, he1, he2⟩⟩
  have hEvB_eq : EvB = (fun K : Set (Sym2 V) ↦ K ∩ U 2) ⁻¹' sets 2 := by
    ext K
    simp only [EvB, sets, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Set.mem_preimage, Set.mem_ofPred_eq, U, Set.not_disjoint_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨e, he1, he2⟩ ↦ ⟨e, he1, he2, he1⟩, fun ⟨e, he1, he2, _⟩ ↦ ⟨e, he1, he2⟩⟩
  have hsets : ∀ k ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (sets k) := by
    intro k _
    fin_cases k
    · exact measurableSet_disjoint_finset (fImg C)
    · exact (measurableSet_disjoint_finset (fImg A')).compl
    · exact (measurableSet_disjoint_finset (fImg B')).compl
  have hinter_eq : EvC ∩ (EvA ∩ EvB) =
      ⋂ k ∈ (Finset.univ : Finset (Fin 3)), (fun K : Set (Sym2 V) ↦ K ∩ U k) ⁻¹' sets k := by
    ext K
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage]
    rw [hEvC_eq, hEvA_eq, hEvB_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩ k
      fin_cases k <;> assumption
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hprod := hind.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin 3)) hsets
  rw [← hinter_eq, Fin.prod_univ_three] at hprod
  have hprod_real : setBer(E, p).real (EvC ∩ (EvA ∩ EvB)) =
      setBer(E, p).real EvC * setBer(E, p).real EvA * setBer(E, p).real EvB := by
    rw [measureReal_def, hprod, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, ← measureReal_def,
      ← hEvC_eq, ← hEvA_eq, ← hEvB_eq]
  have hm0 : setBer(E, p).real EvC = (1 - (p : ℝ)) ^ #C := by
    rw [show EvC = {K : Set (Sym2 V) | Disjoint (fImg C : Set (Sym2 V)) K} from rfl,
      setBernoulli_real_disjoint_finset p hUC,
      Finset.card_image_of_injOn (inj_on_U C fun z hz h ↦ hwA (h ▸ (Finset.mem_inter.mp hz).1))]
  have hm1 : setBer(E, p).real EvA = 1 - (1 - (p : ℝ)) ^ #A' := by
    have h1 : setBer(E, p).real EvA =
        1 - setBer(E, p).real {K : Set (Sym2 V) | Disjoint (fImg A' : Set (Sym2 V)) K} := by
      rw [← probReal_compl_eq_one_sub (measurableSet_disjoint_finset (fImg A'))]; rfl
    rw [h1, setBernoulli_real_disjoint_finset p hUA,
      Finset.card_image_of_injOn (inj_on_U A' fun z hz h ↦ hwA (h ▸ (Finset.mem_sdiff.mp hz).1))]
  have hm2 : setBer(E, p).real EvB = 1 - (1 - (p : ℝ)) ^ #B' := by
    have h1 : setBer(E, p).real EvB =
        1 - setBer(E, p).real {K : Set (Sym2 V) | Disjoint (fImg B' : Set (Sym2 V)) K} := by
      rw [← probReal_compl_eq_one_sub (measurableSet_disjoint_finset (fImg B'))]; rfl
    rw [h1, setBernoulli_real_disjoint_finset p hUB,
      Finset.card_image_of_injOn (inj_on_U B' fun z hz h ↦ hwB (h ▸ (Finset.mem_sdiff.mp hz).1))]
  have hmC_compl : setBer(E, p).real EvCᶜ = 1 - (1 - (p : ℝ)) ^ #C := by
    rw [probReal_compl_eq_one_sub hmC, hm0]
  rw [hmC_compl, hprod_real, hm0, hm1, hm2]
  simp only [coe_commonDistTwoProb, A', B', C]
  ring

/-- **Common distance-2 neighborhood law (conditioned)**: for `Disjoint (A ∪ B) R` and an
`E₁`-determined positive-probability event disjoint from `edgesBetween (A ∪ B) R`,
`#{w ∈ R | (∃ x ∈ A, G.Adj x w) ∧ (∃ y ∈ B, G.Adj y w)}` has exact law
`Bin(#R, commonDistTwoProb p (#(A \ B)) (#(B \ A)) (#(A ∩ B)))`. -/
theorem hasLaw_card_commonDistTwo_cond_binomialRandom {V : Type*} [Countable V] [DecidableEq V]
    (p : unitInterval) {A B R : Finset V}
    (hABR : Disjoint (A ∪ B) R) {E₁ : Set (Sym2 V)}
    (hdisjE : Disjoint (edgesBetween ((A ∪ B : Finset V) : Set V) R) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
        #(R.filter fun w ↦ (∃ x ∈ A, G.Adj x w) ∧ (∃ y ∈ B, G.Adj y w)))
      Bin(#R, commonDistTwoProb p (#(A \ B)) (#(B \ A)) (#(A ∩ B)))
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  classical
  let P := G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]
  have _ : IsProbabilityMeasure P := cond_isProbabilityMeasure hpos
  let Ew : R → Set (Sym2 V) := fun w ↦
    (((A ∪ B : Finset V).image (fun z ↦ s(z, w.1)) : Finset (Sym2 V)) : Set (Sym2 V))
  have hdisj_Ew : Pairwise (Function.onFun Disjoint Ew) := by
    intro w₁ w₂ hw
    rw [Function.onFun, Set.disjoint_left]
    intro e h1 h2
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
    · exact hw (Subtype.ext h.symm)
    · exact Finset.disjoint_left.mp hABR hz₁ (h2 ▸ w₂.2)
  have hdisj_E₁ : ∀ w : R, Disjoint E₁ (Ew w) := by
    intro w
    rw [Set.disjoint_right]
    intro e he heE₁
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact Set.disjoint_left.mp hdisjE ⟨z, hz, w.1, w.2, rfl⟩ heE₁
  have hind := iIndepFun_edgeSet_inter_cond_binomialRandom p hdisj_E₁ hdisj_Ew hT hpos
  have hm_exists (S : Finset V) (w : R) :
      MeasurableSet {K : Set (Sym2 V) | ∃ x ∈ S, s(x, w.1) ∈ K} := by
    have heq : {K : Set (Sym2 V) | ∃ x ∈ S, s(x, w.1) ∈ K} =
        ⋃ x ∈ S, {K : Set (Sym2 V) | s(x, w.1) ∈ K} := by ext K; simp
    rw [heq]; exact S.measurableSet_biUnion fun x _ ↦ measurableSet_mem s(x, w.1)
  let f : R → Set (Sym2 V) → ℕ := fun w K ↦
    if (∃ x ∈ A, s(x, w.1) ∈ K) ∧ (∃ y ∈ B, s(y, w.1) ∈ K) then 1 else 0
  have hf (w : R) : Measurable (f w) :=
    Measurable.ite ((hm_exists A w).inter (hm_exists B w)) measurable_const measurable_const
  have hind' : iIndepFun (fun (w : R) (G : SimpleGraph V) ↦ f w (G.edgeSet ∩ Ew w)) P :=
    hind.comp f hf
  let q : unitInterval := commonDistTwoProb p (#(A \ B)) (#(B \ A)) (#(A ∩ B))
  have hber (w : R) :
      HasLaw (fun G : SimpleGraph V ↦ f w (G.edgeSet ∩ Ew w)) Ber((1 : ℕ), 0, q) P := by
    have hsub : Ew w ⊆ Sym2.diagSetᶜ := by
      intro e he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hABR hz (h ▸ w.2)
    have hlaw_w := hasLaw_edgeSet_inter_cond_binomialRandom p (hdisj_E₁ w) hT hpos
    rw [Set.inter_eq_right.mpr hsub] at hlaw_w
    have hwA : w.1 ∉ A := fun h ↦ Finset.disjoint_left.mp hABR (Finset.mem_union_left B h) w.2
    have hwB : w.1 ∉ B := fun h ↦ Finset.disjoint_left.mp hABR (Finset.mem_union_right A h) w.2
    have hprob1 := setBernoulli_commonDistTwo_single p hwA hwB
    have hf_law : HasLaw (f w) Ber((1 : ℕ), 0, q) setBer(Ew w, p) := by
      refine ⟨(hf w).aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
      rw [measureReal_def, Measure.map_apply (hf w) (measurableSet_singleton k), ← measureReal_def,
        ← binomial_one_eq_bernoulliMeasure, binomial_real_singleton]
      have hmS : MeasurableSet
          {K : Set (Sym2 V) | (∃ x ∈ A, s(x, w.1) ∈ K) ∧ (∃ y ∈ B, s(y, w.1) ∈ K)} :=
        (hm_exists A w).inter (hm_exists B w)
      rcases k with _ | _ | k
      · have hpre : f w ⁻¹' {0} =
            ({K : Set (Sym2 V) | (∃ x ∈ A, s(x, w.1) ∈ K) ∧ (∃ y ∈ B, s(y, w.1) ∈ K)})ᶜ := by
          ext K
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
            f]
          split_ifs with h <;> simp [h]
        rw [hpre, probReal_compl_eq_one_sub hmS, hprob1]
        simp [q]
      · have hpre : f w ⁻¹' {1} =
            {K : Set (Sym2 V) | (∃ x ∈ A, s(x, w.1) ∈ K) ∧ (∃ y ∈ B, s(y, w.1) ∈ K)} := by
          ext K
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, f]
          split_ifs with h <;> simp [h]
        rw [hpre, hprob1]
        simp [q]
      · have hpre : f w ⁻¹' {k + 2} = ∅ := by
          ext K; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, f]; split_ifs <;> simp
        rw [hpre, measureReal_empty, Nat.choose_eq_zero_of_lt (by omega)]; simp
    exact hf_law.comp hlaw_w
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind' hber
  have heq : (fun G : SimpleGraph V ↦ ∑ w : R, f w (G.edgeSet ∩ Ew w)) =
      fun G ↦ #(R.filter fun w ↦ (∃ x ∈ A, G.Adj x w) ∧ (∃ y ∈ B, G.Adj y w)) := by
    funext G
    rw [Finset.card_filter, ← Finset.sum_coe_sort R
      (fun w ↦ if (∃ x ∈ A, G.Adj x w) ∧ (∃ y ∈ B, G.Adj y w) then 1 else 0)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h1 : (∃ x ∈ A, s(x, w.1) ∈ G.edgeSet ∩ Ew w) ↔ ∃ x ∈ A, G.Adj x w.1 := by
      refine exists_congr fun x ↦ and_congr_right fun hxA ↦ ?_
      have hxEw : s(x, w.1) ∈ Ew w :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_union_left B hxA))
      simp [hxEw]
    have h2 : (∃ y ∈ B, s(y, w.1) ∈ G.edgeSet ∩ Ew w) ↔ ∃ y ∈ B, G.Adj y w.1 := by
      refine exists_congr fun y ↦ and_congr_right fun hyB ↦ ?_
      have hyEw : s(y, w.1) ∈ Ew w :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_union_right A hyB))
      simp [hyEw]
    simp only [f, h1, h2]
  have hcardR : Fintype.card R = #R := Fintype.card_coe R
  rw [hcardR] at hsum
  rwa [← heq]

/-- **Common distance-2 neighborhood law (unconditional)**: for `Disjoint (A ∪ B) R`,
`#{w ∈ R | (∃ x ∈ A, G.Adj x w) ∧ (∃ y ∈ B, G.Adj y w)}` under `G(V, p)` has exact law
`Bin(#R, commonDistTwoProb p (#(A \ B)) (#(B \ A)) (#(A ∩ B)))`. -/
theorem hasLaw_card_commonDistTwo_binomialRandom {V : Type*} [Countable V] [DecidableEq V]
    (p : unitInterval) {A B R : Finset V}
    (hABR : Disjoint (A ∪ B) R) :
    HasLaw (fun G : SimpleGraph V ↦
        #(R.filter fun w ↦ (∃ x ∈ A, G.Adj x w) ∧ (∃ y ∈ B, G.Adj y w)))
      Bin(#R, commonDistTwoProb p (#(A \ B)) (#(B \ A)) (#(A ∩ B))) G(V, p) := by
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ = Set.univ := rfl
  have hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ) ≠ 0 := by
    rw [hpre, measure_univ]; exact one_ne_zero
  have hcond := hasLaw_card_commonDistTwo_cond_binomialRandom p hABR
    (E₁ := ∅) disjoint_bot_right MeasurableSet.univ hpos
  rwa [hpre, cond_univ] at hcond

/-- Conditioning on `G.neighborFinset u = N₁ ∧ G.neighborFinset v = N₂` (positive probability),
the non-adjacent common distance-2 count `#{w ∈ R | G.edist u w = 2 ∧ G.edist v w = 2}` over
`R = Finset.univ \ ({u, v} ∪ N₁ ∪ N₂)` has exact law
`Bin(#R, commonDistTwoProb p (#(A' \ B')) (#(B' \ A')) (#(A' ∩ B')))` with
`A' = N₁ \ {u, v}`, `B' = N₂ \ {u, v}`. -/
theorem hasLaw_card_edist_two_common_cond_neighborFinset_binomialRandom {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) {u v : V}
    (N₁ N₂ : Finset V)
    (hpos : G(V, p) {G : SimpleGraph V | G.neighborFinset u = N₁ ∧ G.neighborFinset v = N₂} ≠
      0) :
    let R : Finset V := Finset.univ \ ({u, v} ∪ N₁ ∪ N₂)
    let A' : Finset V := N₁ \ {u, v}
    let B' : Finset V := N₂ \ {u, v}
    HasLaw (fun G : SimpleGraph V ↦ #(R.filter fun w ↦ G.edist u w = 2 ∧ G.edist v w = 2))
      Bin(#R, commonDistTwoProb p (#(A' \ B')) (#(B' \ A')) (#(A' ∩ B')))
      (G(V, p)[|{G : SimpleGraph V | G.neighborFinset u = N₁ ∧ G.neighborFinset v = N₂}]) := by
  intro R A' B'
  let E₁ : Set (Sym2 V) := edgesIncident ({u, v} : Set V)
  let Ev : Set (SimpleGraph V) := {G | G.neighborFinset u = N₁ ∧ G.neighborFinset v = N₂}
  have hdet : ∀ G₁ G₂ : SimpleGraph V, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ →
      (G₁ ∈ Ev ↔ G₂ ∈ Ev) := by
    intro G₁ G₂ hEq
    have h₁ : G₁.edgeSet ∩ edgesIncident ({u} : Set V) =
        G₂.edgeSet ∩ edgesIncident ({u} : Set V) := by
      ext e
      have he : e ∈ edgesIncident ({u} : Set V) → e ∈ E₁ := by
        rintro ⟨a, ha, ha'⟩; exact ⟨a, ha, Or.inl (Set.mem_singleton_iff.mp ha')⟩
      have hiff : e ∈ G₁.edgeSet ∩ E₁ ↔ e ∈ G₂.edgeSet ∩ E₁ := hEq ▸ Iff.rfl
      simp only [Set.mem_inter_iff] at hiff ⊢
      exact ⟨fun ⟨hG, h⟩ ↦ ⟨(hiff.mp ⟨hG, he h⟩).1, h⟩,
        fun ⟨hG, h⟩ ↦ ⟨(hiff.mpr ⟨hG, he h⟩).1, h⟩⟩
    have h₂ : G₁.edgeSet ∩ edgesIncident ({v} : Set V) =
        G₂.edgeSet ∩ edgesIncident ({v} : Set V) := by
      ext e
      have he : e ∈ edgesIncident ({v} : Set V) → e ∈ E₁ := by
        rintro ⟨a, ha, ha'⟩; exact ⟨a, ha, Or.inr (Set.mem_singleton_iff.mp ha')⟩
      have hiff : e ∈ G₁.edgeSet ∩ E₁ ↔ e ∈ G₂.edgeSet ∩ E₁ := hEq ▸ Iff.rfl
      simp only [Set.mem_inter_iff] at hiff ⊢
      exact ⟨fun ⟨hG, h⟩ ↦ ⟨(hiff.mp ⟨hG, he h⟩).1, h⟩,
        fun ⟨hG, h⟩ ↦ ⟨(hiff.mpr ⟨hG, he h⟩).1, h⟩⟩
    simp only [Ev, Set.mem_ofPred_eq,
      neighborFinset_eq_of_edgeSet_inter_edgesIncident h₁,
      neighborFinset_eq_of_edgeSet_inter_edgesIncident h₂]
  obtain ⟨T, hT, hpre⟩ := exists_preimage_edgeSet_inter_of_determined hdet
  have hABR : Disjoint (A' ∪ B') R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hxR
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact hxR.1.2 (Finset.mem_sdiff.mp hxA).1
    · exact hxR.2 (Finset.mem_sdiff.mp hxB).1
  have hdisjE : Disjoint (edgesBetween ((A' ∪ B' : Finset V) : Set V) R) E₁ := by
    refine (disjoint_edgesIncident_edgesBetween ?_ ?_).symm
    · rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, A', B'] at hx'
      rcases hx' with ⟨_, hnuv⟩ | ⟨_, hnuv⟩ <;> exact hnuv (by simpa using hx)
    · rw [Set.disjoint_left]
      intro x hx hxR
      simp only [R, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hxR
      rcases hx with rfl | rfl
      · exact hxR.1.1.1 rfl
      · exact hxR.1.1.2 rfl
  have hlaw := hasLaw_card_commonDistTwo_cond_binomialRandom p hABR hdisjE hT (hpre ▸ hpos)
  rw [← hpre] at hlaw
  have _ : IsProbabilityMeasure (G(V, p)[|Ev]) := cond_isProbabilityMeasure hpos
  have hae : (fun G : SimpleGraph V ↦ #(R.filter fun w ↦ G.edist u w = 2 ∧ G.edist v w = 2)) =ᵐ[
      G(V, p)[|Ev]]
      fun G ↦ #(R.filter fun w ↦ (∃ x ∈ A', G.Adj x w) ∧ (∃ y ∈ B', G.Adj y w)) := by
    have hm : MeasurableSet Ev := by rw [hpre]; exact (measurable_edgeSet_inter E₁) hT
    refine (ae_cond_mem hm).mono fun G hG ↦ ?_
    refine congrArg Finset.card (Finset.filter_congr fun w hwR ↦ ?_)
    have hw' : w ≠ u ∧ w ≠ v ∧ w ∉ N₁ ∧ w ∉ N₂ := by
      simpa [R, not_or, and_assoc] using hwR
    have h₁ : G.edist u w = 2 ↔ ∃ x ∈ A', G.Adj x w := by
      rw [G.edist_eq_two_iff]
      simp only [hw'.1.symm, ne_eq, not_false_eq_true, true_and]
      have hnuw : ¬ G.Adj u w := by rw [← G.mem_neighborFinset, hG.1]; exact hw'.2.2.1
      simp only [hnuw, not_false_eq_true, true_and, Set.Nonempty, mem_commonNeighbors]
      constructor
      · rintro ⟨x, hx1, hx2⟩
        have hxu : x ≠ u := hx1.ne'
        have hxv : x ≠ v := fun h ↦
          hw'.2.2.2 (hG.2 ▸ (G.mem_neighborFinset v w).mpr (h ▸ hx2.symm))
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hG.1 ▸ (G.mem_neighborFinset u x).mpr hx1,
          by simp [hxu, hxv]⟩, hx2.symm⟩
      · rintro ⟨x, hxA', hx2⟩
        exact ⟨x, (G.mem_neighborFinset u x).mp (hG.1 ▸ (Finset.mem_sdiff.mp hxA').1), hx2.symm⟩
    have h₂ : G.edist v w = 2 ↔ ∃ y ∈ B', G.Adj y w := by
      rw [G.edist_eq_two_iff]
      simp only [hw'.2.1.symm, ne_eq, not_false_eq_true, true_and]
      have hnvw : ¬ G.Adj v w := by rw [← G.mem_neighborFinset, hG.2]; exact hw'.2.2.2
      simp only [hnvw, not_false_eq_true, true_and, Set.Nonempty, mem_commonNeighbors]
      constructor
      · rintro ⟨y, hy1, hy2⟩
        have hyu : y ≠ u := fun h ↦
          hw'.2.2.1 (hG.1 ▸ (G.mem_neighborFinset u w).mpr (h ▸ hy2.symm))
        have hyv : y ≠ v := hy1.ne'
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hG.2 ▸ (G.mem_neighborFinset v y).mpr hy1,
          by simp [hyu, hyv]⟩, hy2.symm⟩
      · rintro ⟨y, hyB', hy2⟩
        exact ⟨y, (G.mem_neighborFinset v y).mp (hG.2 ▸ (Finset.mem_sdiff.mp hyB').1), hy2.symm⟩
    exact and_congr h₁ h₂
  refine ⟨hlaw.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae, hlaw.map_eq]

/-- The finite set of edges of `G : SimpleGraph V` induced on a subset `U : Finset V`. -/
def inducedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (· ∈ U.sym2)

/-- Definitional unfolding of `SimpleGraph.inducedEdgeFinset`. -/
theorem inducedEdgeFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    G.inducedEdgeFinset U = G.edgeFinset.filter (· ∈ U.sym2) := rfl

/-- Membership characterization of `SimpleGraph.inducedEdgeFinset`. -/
@[simp, grind =]
theorem mem_inducedEdgeFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {e : Sym2 V} :
    e ∈ G.inducedEdgeFinset U ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U := by
  simp [inducedEdgeFinset_def, Finset.mem_sym2_iff]

/-- Cardinality of `G.inducedEdgeFinset U` equals `#(G.induce (U : Set V)).edgeFinset`. -/
theorem card_inducedEdgeFinset_eq_card_induce_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    [Fintype (G.induce (U : Set V)).edgeSet] :
    #(G.inducedEdgeFinset U) = #(G.induce (U : Set V)).edgeFinset := by
  classical
  refine (Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_).symm
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_inducedEdgeFinset_iff]
    refine ⟨he, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.coe_injective h
  · intro e he
    rw [mem_inducedEdgeFinset_iff] at he
    induction e using Sym2.ind with | _ u v =>
    refine ⟨s(⟨u, he.2 u (by simp)⟩, ⟨v, he.2 v (by simp)⟩), ?_, rfl⟩
    simpa [mem_edgeFinset] using he.1

/-- Deterministic upper bound `#(G.inducedEdgeFinset U) ≤ (#U).choose 2`. -/
private lemma card_filter_not_isDiag {α : Type*} [Fintype α] [DecidableEq α] :
    #((Finset.univ : Finset (Sym2 α)).filter fun e : Sym2 α ↦ ¬ e.IsDiag) =
      (Fintype.card α).choose 2 := by
  classical
  simpa [Fintype.card_subtype] using (Sym2.card_subtype_not_diag (α := α))

theorem card_inducedEdgeFinset_le_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    #(G.inducedEdgeFinset U) ≤ (#U).choose 2 := by
  classical
  rw [card_inducedEdgeFinset_eq_card_induce_edgeFinset]
  have hsub : (G.induce (U : Set V)).edgeFinset ⊆
      (Finset.univ : Finset (Sym2 U)).filter (fun e ↦ ¬ e.IsDiag) := by
    intro e he
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ e, (G.induce (U : Set V)).not_isDiag_of_mem_edgeSet (by simpa using he)⟩
  calc
    #(G.induce (U : Set V)).edgeFinset
        ≤ #((Finset.univ : Finset (Sym2 U)).filter (fun e ↦ ¬ e.IsDiag)) := Finset.card_le_card hsub
    _ = (#U).choose 2 := by rw [card_filter_not_isDiag, Fintype.card_coe]

/-- **Conditioned induced-subgraph edge count**: conditioning `G(V, p)` on any `E₁`-determined
positive-probability event disjoint from `edgesWithin (U : Set V)` gives
`#(G.inducedEdgeFinset U) ~ Bin((#U).choose 2, p)`. -/
theorem hasLaw_card_inducedEdgeFinset_cond_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (U : Finset V)
    {E₁ : Set (Sym2 V)} (hdisjE : Disjoint (edgesWithin (U : Set V)) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(G.inducedEdgeFinset U)) Bin((#U).choose 2, p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  let TU : Finset (Sym2 V) := (U.sym2).filter (fun e ↦ ¬ e.IsDiag)
  have hTU_diag : ∀ e ∈ TU, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.mp he).2
  have hTU_disj : Disjoint (TU : Set (Sym2 V)) E₁ := by
    refine hdisjE.mono_left ?_
    intro e he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sym2_iff] at he
    exact he.1
  have hTU_card : #TU = (#U).choose 2 := by
    let f : Sym2 U → Sym2 V := Sym2.map Subtype.val
    have hinj : Function.Injective f := Sym2.map.injective Subtype.coe_injective
    have hbij : #((Finset.univ : Finset (Sym2 U)).filter (fun e ↦ ¬ e.IsDiag)) = #TU := by
      refine Finset.card_bij (fun e _ ↦ f e) ?_ (fun _ _ _ _ h ↦ hinj h) ?_
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        simp only [TU, f, Sym2.map_mk, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
          Sym2.mk_isDiag_iff]
        exact ⟨fun _ h ↦ by rcases h with rfl | rfl <;> exact Subtype.coe_prop _,
          fun h ↦ he (Subtype.ext h)⟩
      · intro e he
        induction e using Sym2.ind with | _ u v =>
        simp only [TU, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
          Sym2.mk_isDiag_iff] at he
        refine ⟨s(⟨u, he.1 u (Or.inl rfl)⟩, ⟨v, he.1 v (Or.inr rfl)⟩), ?_, rfl⟩
        simpa [Sym2.mk_isDiag_iff, Subtype.ext_iff] using he.2
    rw [← hbij, card_filter_not_isDiag, Fintype.card_coe]
  have hlaw := hasLaw_ncard_edgeSet_inter_cond_binomialRandom p hTU_diag hTU_disj hT hpos
  have heq : (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (TU : Set (Sym2 V))).ncard) =
      fun G ↦ #(G.inducedEdgeFinset U) := by
    funext G
    rw [← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_sym2_iff,
      mem_inducedEdgeFinset_iff, TU]
    exact ⟨fun ⟨hG, hU, _⟩ ↦ ⟨hG, hU⟩, fun ⟨hG, hU⟩ ↦ ⟨hG, hU, G.not_isDiag_of_mem_edgeSet hG⟩⟩
  rwa [heq, hTU_card] at hlaw

/-- **Conditioned bipartite edge cut**: for disjoint `A, B : Finset V` and an `E₁`-determined
positive-probability event disjoint from `edgesBetween A B`, the edge count between `A` and `B`
has exact law `Bin(#A * #B, p)`. -/
theorem hasLaw_card_bipartiteEdges_cond_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {A B : Finset V}
    (hAB : Disjoint A B) {E₁ : Set (Sym2 V)}
    (hdisjE : Disjoint (edgesBetween (A : Set V) (B : Set V)) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
        #(G.edgeFinset.filter fun e ↦ ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)))
      Bin(#A * #B, p) (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  let TAB : Finset (Sym2 V) := (A ×ˢ B).image (fun q ↦ s(q.1, q.2))
  have hTAB_diag : ∀ e ∈ TAB, ¬ e.IsDiag := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product] at hab
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hAB hab.1 (h ▸ hab.2)
  have hTAB_disj : Disjoint (TAB : Set (Sym2 V)) E₁ := by
    refine hdisjE.mono_left ?_
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  have hTAB_card : #TAB = #A * #B := by
    rw [← Finset.card_product]
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.coe_product, Set.mem_prod] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact Finset.disjoint_left.mp hAB hp₁.1 (h1 ▸ hp₂.2)
  have hlaw := hasLaw_ncard_edgeSet_inter_cond_binomialRandom p hTAB_diag hTAB_disj hT hpos
  have heq : (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (TAB : Set (Sym2 V))).ncard) =
      fun G ↦ #(G.edgeFinset.filter fun e ↦ ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)) := by
    funext G
    rw [← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset,
      Finset.mem_image, Finset.mem_product, Prod.exists, TAB]
    exact ⟨fun ⟨hG, a, b, ⟨ha, hb⟩, he⟩ ↦ ⟨hG, a, ha, b, hb, he.symm⟩,
      fun ⟨hG, a, ha, b, hb, he⟩ ↦ ⟨hG, a, b, ⟨ha, hb⟩, he.symm⟩⟩
  rwa [heq, hTAB_card] at hlaw

end DistanceTwoAndBipartiteFibers

end SimpleGraph
