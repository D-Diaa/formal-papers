module

public import PaperLib.Combinatorics.Digraph.Boundary
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw

import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Directed First-Passage Percolation on Gossip Networks

Reusable foundations for directed first-passage percolation (FPP) on locally finite gossip
networks with independent exponential edge passage weights:

1. **Gossip networks and edge boundaries**:
   `PaperLib.ProbabilityTheory.GossipNetwork` and `PaperLib.ProbabilityTheory.IsGossipNetwork`,
   directed edges `PaperLib.ProbabilityTheory.GossipNetwork.Edge` and edge rates
   `PaperLib.ProbabilityTheory.GossipNetwork.edgeRate`, incoming edge boundaries
   `PaperLib.ProbabilityTheory.GossipNetwork.inBoundary` and
   `PaperLib.ProbabilityTheory.GossipNetwork.interiorInBoundary`, non-source in-neighbors
   `PaperLib.ProbabilityTheory.GossipNetwork.nonSourceInNeighbors`, vertex-to-set rates
   `PaperLib.ProbabilityTheory.GossipNetwork.vertexToSetRate`, source rate
   `PaperLib.ProbabilityTheory.GossipNetwork.sourceRate`, total boundary rate
   `PaperLib.ProbabilityTheory.GossipNetwork.totalBoundaryRate`, re-indexing identities, and
   induced finite subnetworks `PaperLib.ProbabilityTheory.GossipNetwork.restrictFinset`.
2. **Product exponential measure and first-passage times**:
   sample configurations `PaperLib.ProbabilityTheory.FPPSample`, product exponential measure
   `PaperLib.ProbabilityTheory.fppMeasure`, walk passage times
   `PaperLib.ProbabilityTheory.walkPassageTime`, extended and real-valued set passage times
   `PaperLib.ProbabilityTheory.efppTime` and `PaperLib.ProbabilityTheory.fppTime`, and
   boundary-avoiding passage times `PaperLib.ProbabilityTheory.efppOutsideTime`.
3. **First-entry decomposition and concrete model**:
   decomposition of `efppTime G S` over first-entry boundary edges
   (`PaperLib.ProbabilityTheory.efppTime_eq_iInf_inBoundary`), one-vertex insertion splitting
   (`PaperLib.ProbabilityTheory.efppTime_insert_eq_min`), coordinate-update invariance
   (`PaperLib.ProbabilityTheory.efppTime_insert_update_eq`), and an explicit two-node network
   `PaperLib.ProbabilityTheory.twoNodeNetwork`.

## Main definitions

* `PaperLib.ProbabilityTheory.GossipNetwork`, `PaperLib.ProbabilityTheory.IsGossipNetwork`,
  `PaperLib.ProbabilityTheory.GossipNetwork.Edge`,
  `PaperLib.ProbabilityTheory.GossipNetwork.edgeRate`,
  `PaperLib.ProbabilityTheory.GossipNetwork.inBoundary`,
  `PaperLib.ProbabilityTheory.GossipNetwork.interiorInBoundary`,
  `PaperLib.ProbabilityTheory.GossipNetwork.nonSourceInNeighbors`,
  `PaperLib.ProbabilityTheory.GossipNetwork.vertexToSetRate`,
  `PaperLib.ProbabilityTheory.GossipNetwork.sourceRate`,
  `PaperLib.ProbabilityTheory.GossipNetwork.totalBoundaryRate`,
  `PaperLib.ProbabilityTheory.GossipNetwork.restrictFinset`:
  locally finite directed gossip networks, boundaries, rates, and finite restrictions.
* `PaperLib.ProbabilityTheory.FPPSample`, `PaperLib.ProbabilityTheory.fppMeasure`,
  `PaperLib.ProbabilityTheory.walkPassageTime`, `PaperLib.ProbabilityTheory.efppTime`,
  `PaperLib.ProbabilityTheory.fppTime`, `PaperLib.ProbabilityTheory.boundaryArrowSet`,
  `PaperLib.ProbabilityTheory.efppOutsideTime`:
  product exponential sample space and directed first-passage times.
* `PaperLib.ProbabilityTheory.twoNodeNetwork`, `PaperLib.ProbabilityTheory.twoNodeEdge`:
  concrete two-node unit-rate directed gossip network.

## Main results

* `PaperLib.ProbabilityTheory.GossipNetwork.sum_interiorInBoundary_mul_insert`,
  `PaperLib.ProbabilityTheory.GossipNetwork.sum_interiorInBoundary_eq_sum_nonSourceInNeighbors`,
  `PaperLib.ProbabilityTheory.GossipNetwork.sum_fintype_vertexToSetRate_mul_insert`,
  `PaperLib.ProbabilityTheory.GossipNetwork.totalBoundaryRate_eq_sum_notMem`:
  edge-to-vertex re-indexing and boundary rate decomposition identities.
* `PaperLib.ProbabilityTheory.hasLaw_eval_fppMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_fppMeasure`:
  marginal exponential laws and independence of coordinate edge weights.
* `PaperLib.ProbabilityTheory.efppTime_eq_iInf_inBoundary`,
  `PaperLib.ProbabilityTheory.efppTime_insert_eq_min`,
  `PaperLib.ProbabilityTheory.efppTime_insert_update_eq`:
  first-entry decomposition, one-vertex insertion splitting, and boundary-update invariance.

## Implementation notes

## References

* A. Auffinger, M. Damron, and J. Hanson, *50 Years of First-Passage Percolation*, American
  Mathematical Society, 2017, DOI: 10.1090/ulect/068.
* J. T. Cox and R. T. Durrett, *Some limit theorems for percolation processes with necessary and
  sufficient conditions*, Ann. Probab. **9** (1981), no. 4, 583–603,
  DOI: 10.1214/aop/1176994364.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, DOI: 10.1007/978-3-662-03981-6.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: 10.1007/978-3-030-61871-1.
* R. D. Yates, *The age of gossip in networks*, IEEE International Symposium on Information Theory
  (ISIT), 2021, DOI: 10.1109/isit45174.2021.9517796.

## Tags

first-passage percolation, gossip network, directed graph, exponential distribution
-/

public section

noncomputable section

open Filter Finset MeasureTheory _root_.ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gossip Networks and Edge Boundaries -/

section GossipNetworkDefs

/-- A directed gossip network on vertex type `V`, consisting of an underlying directed graph, a
distinguished source vertex, and pairwise real transmission rates. -/
@[ext]
structure GossipNetwork (V : Type*) where
  /-- The underlying directed graph of communication links. -/
  digraph : Digraph V
  /-- The distinguished source vertex generating updates. -/
  source : V
  /-- The Poisson clock rate along each ordered pair of vertices. -/
  rate : V → V → ℝ

/-- Regularity predicates for a directed gossip network: positive rates on edges, zero rates on
non-edges, no incoming edges into the source, and two-sided local finiteness. -/
class IsGossipNetwork {V : Type*} (G : GossipNetwork V) : Prop where
  /-- Every directed edge carries a strictly positive transmission rate. -/
  rate_pos : ∀ ⦃u v : V⦄, G.digraph.Adj u v → 0 < G.rate u v
  /-- Every non-edge carries zero transmission rate. -/
  rate_eq_zero : ∀ ⦃u v : V⦄, ¬ G.digraph.Adj u v → G.rate u v = 0
  /-- No directed edge enters the distinguished source vertex. -/
  no_in_source : ∀ u : V, ¬ G.digraph.Adj u G.source
  /-- Every vertex has finite out-neighborhood and finite in-neighborhood. -/
  locallyFinite : G.digraph.IsLocallyFinite

/-- Every pairwise rate in a valid gossip network is nonnegative. -/
theorem IsGossipNetwork.rate_nonneg {V : Type*} {G : GossipNetwork V} [IsGossipNetwork G]
    (u v : V) : 0 ≤ G.rate u v := by
  by_cases huv : G.digraph.Adj u v
  · exact (IsGossipNetwork.rate_pos huv).le
  · exact (IsGossipNetwork.rate_eq_zero huv).ge

/-- Every rate into the source vertex vanishes. -/
@[simp]
theorem IsGossipNetwork.rate_source_eq_zero {V : Type*} {G : GossipNetwork V} [IsGossipNetwork G]
    (u : V) : G.rate u G.source = 0 :=
  IsGossipNetwork.rate_eq_zero (IsGossipNetwork.no_in_source u)

/-- A directed edge of `G`, specified by its tail `src`, head `dst`, and adjacency proof `adj`. -/
@[ext]
structure GossipNetwork.Edge {V : Type*} (G : GossipNetwork V) where
  /-- The tail (source) vertex of the directed edge. -/
  src : V
  /-- The head (target) vertex of the directed edge. -/
  dst : V
  /-- Adjacency witness in `G.digraph`. -/
  adj : G.digraph.Adj src dst

/-- Decidable equality on `G.Edge` induced by decidable equality on `V`. -/
instance instDecidableEqGossipNetworkEdge {V : Type*} [DecidableEq V] (G : GossipNetwork V) :
    DecidableEq G.Edge := fun e₁ e₂ ↦
  if h₁ : e₁.src = e₂.src then
    if h₂ : e₁.dst = e₂.dst then isTrue (GossipNetwork.Edge.ext h₁ h₂)
    else isFalse fun h ↦ h₂ (congrArg GossipNetwork.Edge.dst h)
  else isFalse fun h ↦ h₁ (congrArg GossipNetwork.Edge.src h)

/-- Countability of `G.Edge` when the vertex type `V` is countable. -/
instance instCountableGossipNetworkEdge {V : Type*} [Countable V] (G : GossipNetwork V) :
    Countable G.Edge :=
  Function.Injective.countable (f := fun e : G.Edge ↦ (e.src, e.dst)) fun _ _ h ↦
    GossipNetwork.Edge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The transmission rate of a directed edge `e` in `G`. -/
@[expose]
def GossipNetwork.edgeRate {V : Type*} (G : GossipNetwork V) (e : G.Edge) : ℝ :=
  G.rate e.src e.dst

/-- Definitional unfolding of `GossipNetwork.edgeRate`. -/
lemma GossipNetwork.edgeRate_def {V : Type*} (G : GossipNetwork V) (e : G.Edge) :
    G.edgeRate e = G.rate e.src e.dst := rfl

/-- Evaluation of `GossipNetwork.edgeRate` on an explicit edge triple. -/
@[simp]
theorem GossipNetwork.edgeRate_mk {V : Type*} (G : GossipNetwork V) {u v : V}
    (h : G.digraph.Adj u v) : G.edgeRate ⟨u, v, h⟩ = G.rate u v := rfl

/-- Every directed edge in a valid gossip network has strictly positive rate. -/
theorem GossipNetwork.edgeRate_pos {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (e : G.Edge) : 0 < G.edgeRate e :=
  IsGossipNetwork.rate_pos e.adj

/-- Every directed edge in a valid gossip network has nonnegative rate. -/
theorem GossipNetwork.edgeRate_nonneg {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (e : G.Edge) : 0 ≤ G.edgeRate e :=
  (G.edgeRate_pos e).le

end GossipNetworkDefs

section BoundaryAndRates

/-- The finite set of directed edges entering `S` from outside `S`. -/
def GossipNetwork.inBoundary {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) : Finset G.Edge := by
  classical
  exact ((S.biUnion fun v ↦
    (((IsGossipNetwork.locallyFinite (G := G) v).2).toFinset.filter (· ∉ S)).image
      (·, v)).subtype
    (fun p : V × V ↦ G.digraph.Adj p.1 p.2)).image
    fun p ↦ ⟨p.1.1, p.1.2, p.2⟩

/-- Definitional unfolding of `GossipNetwork.inBoundary`. -/
lemma GossipNetwork.inBoundary_def {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) :
    G.inBoundary S = by
      classical
      exact ((S.biUnion fun v ↦
        (((IsGossipNetwork.locallyFinite (G := G) v).2).toFinset.filter (· ∉ S)).image
          (·, v)).subtype
        (fun p : V × V ↦ G.digraph.Adj p.1 p.2)).image
        fun p ↦ ⟨p.1.1, p.1.2, p.2⟩ := by rfl

/-- Membership characterization for `GossipNetwork.inBoundary`. -/
@[simp, grind =]
theorem GossipNetwork.mem_inBoundary_iff {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (e : G.Edge) :
    e ∈ G.inBoundary S ↔ e.src ∉ S ∧ e.dst ∈ S := by
  classical
  rw [G.inBoundary_def, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_subtype, Finset.mem_biUnion] at hp
    rcases hp with ⟨v, hvS, hvImg⟩
    rw [Finset.mem_image] at hvImg
    rcases hvImg with ⟨u, huFilt, huv⟩
    rw [Finset.mem_filter] at huFilt
    have h1 : p.1.1 = u := congrArg Prod.fst huv.symm
    have h2 : p.1.2 = v := congrArg Prod.snd huv.symm
    exact ⟨h1 ▸ huFilt.2, h2 ▸ hvS⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(e.src, e.dst), e.adj⟩, Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr
      ⟨e.dst, h2, Finset.mem_image.mpr ⟨e.src, Finset.mem_filter.mpr ⟨?_, h1⟩, rfl⟩⟩), ?_⟩
    · exact ((IsGossipNetwork.locallyFinite (G := G) e.dst).2).mem_toFinset.mpr
        ((G.digraph.mem_inNeighborSet_iff).mpr e.adj)
    · exact GossipNetwork.Edge.ext rfl rfl

/-- The finite set of directed edges entering `S` from non-source vertices outside `S`. -/
def GossipNetwork.interiorInBoundary {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) : Finset G.Edge := by
  classical
  exact (G.inBoundary S).filter (fun e ↦ e.src ≠ G.source)

/-- Definitional unfolding of `GossipNetwork.interiorInBoundary`. -/
lemma GossipNetwork.interiorInBoundary_def {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) :
    G.interiorInBoundary S = by
      classical
      exact (G.inBoundary S).filter (fun e ↦ e.src ≠ G.source) := by rfl

/-- Membership characterization for `GossipNetwork.interiorInBoundary`. -/
@[grind =]
theorem GossipNetwork.mem_interiorInBoundary_iff {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (e : G.Edge) :
    e ∈ G.interiorInBoundary S ↔ e.src ∉ S ∧ e.dst ∈ S ∧ e.src ≠ G.source := by
  classical
  change e ∈ (G.inBoundary S).filter (fun e ↦ e.src ≠ G.source) ↔ _
  rw [Finset.mem_filter, G.mem_inBoundary_iff]
  tauto

/-- The finite set of non-source vertices outside `S` having at least one edge into `S`. -/
def GossipNetwork.nonSourceInNeighbors {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) : Finset V := by
  classical
  exact (G.interiorInBoundary S).image (fun e ↦ e.src)

/-- Definitional unfolding of `GossipNetwork.nonSourceInNeighbors`. -/
lemma GossipNetwork.nonSourceInNeighbors_def {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V) :
    G.nonSourceInNeighbors S = by
      classical
      exact (G.interiorInBoundary S).image (fun e ↦ e.src) := by rfl

/-- Membership characterization for `GossipNetwork.nonSourceInNeighbors`. -/
@[grind =]
theorem GossipNetwork.mem_nonSourceInNeighbors_iff {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (u : V) :
    u ∈ G.nonSourceInNeighbors S ↔ u ∉ S ∧ u ≠ G.source ∧ ∃ v ∈ S, G.digraph.Adj u v := by
  classical
  change u ∈ (G.interiorInBoundary S).image (fun e ↦ e.src) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [G.mem_interiorInBoundary_iff] at he
    exact ⟨he.1, he.2.2, e.dst, he.2.1, e.adj⟩
  · rintro ⟨huS, hu0, v, hvS, huv⟩
    refine ⟨⟨u, v, huv⟩, ?_, rfl⟩
    exact (G.mem_interiorInBoundary_iff _).mpr ⟨huS, hvS, hu0⟩

/-- Total transmission rate from vertex `u` into `S`, defined to be `0` when `u ∈ S`. -/
def GossipNetwork.vertexToSetRate {V : Type*} (G : GossipNetwork V) (u : V) (S : Finset V) : ℝ := by
  classical
  exact if u ∈ S then 0 else ∑ v ∈ S, G.rate u v

/-- Definitional unfolding of `GossipNetwork.vertexToSetRate`. -/
lemma GossipNetwork.vertexToSetRate_def {V : Type*} (G : GossipNetwork V) (u : V)
    (S : Finset V) :
    G.vertexToSetRate u S = by
      classical
      exact if u ∈ S then 0 else ∑ v ∈ S, G.rate u v := by rfl

/-- `G.vertexToSetRate u S` vanishes when `u ∈ S`. -/
@[simp]
theorem GossipNetwork.vertexToSetRate_of_mem {V : Type*} (G : GossipNetwork V) {u : V}
    {S : Finset V} (hu : u ∈ S) : G.vertexToSetRate u S = 0 := by
  classical
  change (if u ∈ S then (0 : ℝ) else ∑ v ∈ S, G.rate u v) = 0
  exact ite_eq_left hu

/-- `G.vertexToSetRate u S` equals `∑ v ∈ S, G.rate u v` when `u ∉ S`. -/
@[simp]
theorem GossipNetwork.vertexToSetRate_of_notMem {V : Type*} (G : GossipNetwork V) {u : V}
    {S : Finset V} (hu : u ∉ S) : G.vertexToSetRate u S = ∑ v ∈ S, G.rate u v := by
  classical
  change (if u ∈ S then (0 : ℝ) else ∑ v ∈ S, G.rate u v) = ∑ v ∈ S, G.rate u v
  exact ite_eq_right hu

/-- Every vertex-to-set rate in a valid gossip network is nonnegative. -/
theorem GossipNetwork.vertexToSetRate_nonneg {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] (u : V) (S : Finset V) : 0 ≤ G.vertexToSetRate u S := by
  by_cases hu : u ∈ S
  · rw [G.vertexToSetRate_of_mem hu]
  · rw [G.vertexToSetRate_of_notMem hu]
    exact Finset.sum_nonneg fun v _ ↦ IsGossipNetwork.rate_nonneg u v

private lemma GossipNetwork.vertexToSetRate_eq_zero_of_forall_not_adj {V : Type*}
    (G : GossipNetwork V) [IsGossipNetwork G] {u : V} {S : Finset V}
    (h : ∀ v ∈ S, ¬ G.digraph.Adj u v) : G.vertexToSetRate u S = 0 := by
  by_cases hu : u ∈ S
  · exact G.vertexToSetRate_of_mem hu
  · rw [G.vertexToSetRate_of_notMem hu]
    exact Finset.sum_eq_zero fun v hv ↦ IsGossipNetwork.rate_eq_zero (h v hv)

/-- Total transmission rate from the source vertex `G.source` into `S`. -/
def GossipNetwork.sourceRate {V : Type*} (G : GossipNetwork V) (S : Finset V) : ℝ :=
  G.vertexToSetRate G.source S

/-- Definitional unfolding of `GossipNetwork.sourceRate`. -/
lemma GossipNetwork.sourceRate_def {V : Type*} (G : GossipNetwork V) (S : Finset V) :
    G.sourceRate S = G.vertexToSetRate G.source S := by rfl

/-- When `G.source ∉ S`, `G.sourceRate S` equals `∑ v ∈ S, G.rate G.source v`. -/
theorem GossipNetwork.sourceRate_eq_sum {V : Type*} (G : GossipNetwork V) {S : Finset V}
    (h0 : G.source ∉ S) : G.sourceRate S = ∑ v ∈ S, G.rate G.source v :=
  G.vertexToSetRate_of_notMem h0

/-- When `G.source ∈ S`, `G.sourceRate S` vanishes. -/
@[simp]
theorem GossipNetwork.sourceRate_of_mem {V : Type*} (G : GossipNetwork V) {S : Finset V}
    (h0 : G.source ∈ S) : G.sourceRate S = 0 :=
  G.vertexToSetRate_of_mem h0

/-- Total rate of all directed edges entering `S` from outside `S`. -/
def GossipNetwork.totalBoundaryRate {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) : ℝ :=
  ∑ e ∈ G.inBoundary S, G.edgeRate e

/-- Definitional unfolding of `GossipNetwork.totalBoundaryRate`. -/
lemma GossipNetwork.totalBoundaryRate_def {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) :
    G.totalBoundaryRate S = ∑ e ∈ G.inBoundary S, G.edgeRate e := by rfl

/-- Total boundary rate is nonnegative. -/
theorem GossipNetwork.totalBoundaryRate_nonneg {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V) : 0 ≤ G.totalBoundaryRate S :=
  Finset.sum_nonneg fun e _ ↦ G.edgeRate_nonneg e

private lemma GossipNetwork.sum_fiber_inBoundary_eq_vertexToSetRate {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V} {u : V} (hu : u ∉ S) :
    ∑ e ∈ (G.inBoundary S).filter (fun e ↦ e.src = u), G.edgeRate e =
      G.vertexToSetRate u S := by
  rw [G.vertexToSetRate_of_notMem hu]
  let T := (G.inBoundary S).filter (fun e ↦ e.src = u)
  have himg : T.image (fun e ↦ e.dst) ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    exact ((G.mem_inBoundary_iff e).mp (Finset.mem_filter.mp he).1).2
  have hinj : Set.InjOn (fun e : G.Edge ↦ e.dst) T := by
    intro e₁ he₁ e₂ he₂ h12
    exact GossipNetwork.Edge.ext
      ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h12
  have hsum_img : ∑ e ∈ T, G.edgeRate e = ∑ v ∈ T.image (fun e ↦ e.dst), G.rate u v := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [G.edgeRate_def, (Finset.mem_filter.mp he).2]
  rw [hsum_img]
  refine Finset.sum_subset himg fun v hvS hvNot ↦ IsGossipNetwork.rate_eq_zero fun huv ↦ hvNot ?_
  exact Finset.mem_image.mpr ⟨⟨u, v, huv⟩,
    Finset.mem_filter.mpr ⟨(G.mem_inBoundary_iff _).mpr ⟨hu, hvS⟩, rfl⟩, rfl⟩

/-- Decomposition of the total boundary rate into the source rate plus the interior boundary edge
rates when `G.source ∉ S`. -/
theorem GossipNetwork.totalBoundaryRate_eq_sourceRate_add {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) :
    G.totalBoundaryRate S = G.sourceRate S + ∑ e ∈ G.interiorInBoundary S, G.edgeRate e := by
  classical
  rw [G.totalBoundaryRate_def,
    ← Finset.sum_filter_add_sum_filter_not (G.inBoundary S) (fun e ↦ e.src = G.source)]
  have hsrc :
      ∑ e ∈ (G.inBoundary S).filter (fun e ↦ e.src = G.source), G.edgeRate e = G.sourceRate S :=
    G.sum_fiber_inBoundary_eq_vertexToSetRate h0
  have hint :
      (G.inBoundary S).filter (fun e ↦ ¬ e.src = G.source) = G.interiorInBoundary S := by
    ext e
    simp only [Finset.mem_filter, G.mem_inBoundary_iff, G.mem_interiorInBoundary_iff, and_assoc]
  rw [hsrc, hint]

/-- When `G.inBoundary S` is nonempty, `G.totalBoundaryRate S` is strictly positive. -/
theorem GossipNetwork.totalBoundaryRate_pos_of_nonempty_inBoundary {V : Type*}
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V} (hne : (G.inBoundary S).Nonempty) :
    0 < G.totalBoundaryRate S :=
  Finset.sum_pos (fun e _ ↦ G.edgeRate_pos e) hne

/-- If `G.source ∉ S` and some vertex of `S` is reachable from `G.source` along `G.digraph.Adj`,
then `G.inBoundary S` is nonempty. -/
theorem GossipNetwork.nonempty_inBoundary_of_reachable {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    (G.inBoundary S).Nonempty := by
  rcases hreach with ⟨v, hvS, hrv⟩
  obtain ⟨p⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen).mpr hrv
  obtain ⟨x, y, a, _, hx, hy⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := (S : Set V)ᶜ) p h0
      (Set.notMem_compl_iff.mpr hvS)
  refine ⟨⟨x, y, a.down⟩, (G.mem_inBoundary_iff _).mpr ⟨hx, ?_⟩⟩
  simpa using hy

/-- Re-indexing an `interiorInBoundary` sum over `nonSourceInNeighbors`. -/
theorem GossipNetwork.sum_interiorInBoundary_mul_insert {V M : Type*} [DecidableEq V]
    [AddCommMonoid M] [Module ℝ M] (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V)
    (f : Finset V → M) :
    ∑ e ∈ G.interiorInBoundary S, G.edgeRate e • f (insert e.src S) =
      ∑ u ∈ G.nonSourceInNeighbors S, G.vertexToSetRate u S • f (insert u S) := by
  have hmaps : ∀ e ∈ G.interiorInBoundary S, e.src ∈ G.nonSourceInNeighbors S := by
    intro e he
    rw [G.mem_interiorInBoundary_iff] at he
    exact (G.mem_nonSourceInNeighbors_iff e.src).mpr ⟨he.1, he.2.2, e.dst, he.2.1, e.adj⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := (G.mem_nonSourceInNeighbors_iff u).mp hu
  have huS : u ∉ S := hu'.1
  have hu0 : u ≠ G.source := hu'.2.1
  have hcongr :
      ∑ e ∈ (G.interiorInBoundary S).filter (fun e ↦ e.src = u),
          G.edgeRate e • f (insert e.src S) =
        ∑ e ∈ (G.interiorInBoundary S).filter (fun e ↦ e.src = u),
          G.edgeRate e • f (insert u S) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hcongr, ← Finset.sum_smul]
  congr 1
  have hfilt :
      (G.interiorInBoundary S).filter (fun e ↦ e.src = u) =
        (G.inBoundary S).filter (fun e ↦ e.src = u) := by
    ext e
    simp only [Finset.mem_filter, G.mem_interiorInBoundary_iff, G.mem_inBoundary_iff]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, fun h ↦ ⟨⟨h.1.1, h.1.2, h.2 ▸ hu0⟩, h.2⟩⟩
  rw [hfilt]
  exact G.sum_fiber_inBoundary_eq_vertexToSetRate huS

/-- Total rate of interior boundary edges equals the sum of vertex-to-set rates over non-source
in-neighbors. -/
theorem GossipNetwork.sum_interiorInBoundary_eq_sum_nonSourceInNeighbors {V : Type*}
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) :
    ∑ e ∈ G.interiorInBoundary S, G.edgeRate e =
      ∑ u ∈ G.nonSourceInNeighbors S, G.vertexToSetRate u S := by
  classical
  simpa only [smul_eq_mul, mul_one] using
    G.sum_interiorInBoundary_mul_insert S (fun _ ↦ (1 : ℝ))

/-- Re-indexing a `Fintype` sum of `vertexToSetRate u S • f (insert u S)` over non-source
vertices to an `interiorInBoundary` edge sum. -/
theorem GossipNetwork.sum_fintype_vertexToSetRate_mul_insert {V M : Type*} [Fintype V]
    [DecidableEq V] [AddCommMonoid M] [Module ℝ M] (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (f : Finset V → M) :
    ∑ u ∈ Finset.univ.filter (· ≠ G.source), G.vertexToSetRate u S • f (insert u S) =
      ∑ e ∈ G.interiorInBoundary S, G.edgeRate e • f (insert e.src S) := by
  rw [G.sum_interiorInBoundary_mul_insert]
  symm
  refine Finset.sum_subset (fun u hu ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ u, ((G.mem_nonSourceInNeighbors_iff u).mp hu).2.1⟩) ?_
  intro u huFilt huNbr
  rw [Finset.mem_filter] at huFilt
  rw [G.mem_nonSourceInNeighbors_iff] at huNbr
  have hrate : G.vertexToSetRate u S = 0 := by
    by_cases huS : u ∈ S
    · exact G.vertexToSetRate_of_mem huS
    · exact G.vertexToSetRate_eq_zero_of_forall_not_adj fun v hvS huv ↦
        huNbr ⟨huS, huFilt.2, v, hvS, huv⟩
  rw [hrate, zero_smul]

/-- Decomposition of `totalBoundaryRate S` into `sourceRate S` plus the sum of `vertexToSetRate`
over non-source vertices outside `S`. -/
theorem GossipNetwork.totalBoundaryRate_eq_sum_notMem {V : Type*} [Fintype V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) :
    G.totalBoundaryRate S =
      G.sourceRate S +
        ∑ u ∈ (by classical exact Finset.univ.filter (fun u ↦ u ∉ S ∧ u ≠ G.source)),
          G.vertexToSetRate u S := by
  classical
  rw [G.totalBoundaryRate_eq_sourceRate_add h0,
    G.sum_interiorInBoundary_eq_sum_nonSourceInNeighbors]
  congr 1
  refine Finset.sum_subset (fun u hu ↦ ?_) ?_
  · have hu' := (G.mem_nonSourceInNeighbors_iff u).mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu'.1, hu'.2.1⟩
  · intro u huFilt huNbr
    rw [Finset.mem_filter] at huFilt
    rw [G.mem_nonSourceInNeighbors_iff] at huNbr
    exact G.vertexToSetRate_eq_zero_of_forall_not_adj fun v hvS huv ↦
      huNbr ⟨huFilt.2.1, huFilt.2.2, v, hvS, huv⟩

/-- On any finite vertex type, `totalBoundaryRate S` equals the sum of `vertexToSetRate u S` over
all `u ∉ S`. -/
theorem GossipNetwork.totalBoundaryRate_eq_sum_filter_notMem {V : Type*} [Fintype V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) :
    G.totalBoundaryRate S =
      ∑ u ∈ (by classical exact Finset.univ.filter (· ∉ S)), G.vertexToSetRate u S := by
  classical
  rw [G.totalBoundaryRate_def]
  have hmaps : ∀ e ∈ G.inBoundary S, e.src ∈ Finset.univ.filter (· ∉ S) := fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((G.mem_inBoundary_iff e).mp he).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  exact G.sum_fiber_inBoundary_eq_vertexToSetRate (Finset.mem_filter.mp hu).2

end BoundaryAndRates

section Subnetwork

/-- Induced subnetwork of `G` on a finite vertex subset `U` containing `G.source`. -/
@[expose]
def GossipNetwork.restrictFinset {V : Type*} (G : GossipNetwork V) (U : Finset V)
    (h0 : G.source ∈ U) : GossipNetwork U where
  digraph := G.digraph.induce U
  source := ⟨G.source, h0⟩
  rate u v := G.rate u.1 v.1

/-- The underlying digraph of `G.restrictFinset U h0` is `G.digraph.induce U`. -/
@[simp]
theorem GossipNetwork.restrictFinset_digraph {V : Type*} (G : GossipNetwork V) (U : Finset V)
    (h0 : G.source ∈ U) : (G.restrictFinset U h0).digraph = G.digraph.induce U := rfl

/-- The source vertex of `G.restrictFinset U h0` is `⟨G.source, h0⟩`. -/
@[simp]
theorem GossipNetwork.restrictFinset_source {V : Type*} (G : GossipNetwork V) (U : Finset V)
    (h0 : G.source ∈ U) : (G.restrictFinset U h0).source = ⟨G.source, h0⟩ := rfl

/-- The edge rate of `G.restrictFinset U h0` agrees with `G.rate` on underlying vertices. -/
@[simp]
theorem GossipNetwork.restrictFinset_rate {V : Type*} (G : GossipNetwork V) (U : Finset V)
    (h0 : G.source ∈ U) (u v : U) : (G.restrictFinset U h0).rate u v = G.rate u.1 v.1 := rfl

/-- Restricting a valid gossip network to a finite vertex subset containing the source yields a
valid gossip network. -/
instance instIsGossipNetworkRestrictFinset {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (U : Finset V) (h0 : G.source ∈ U) : IsGossipNetwork (G.restrictFinset U h0) where
  rate_pos u v huv :=
    @IsGossipNetwork.rate_pos V G _ u.1 v.1 (Digraph.induce_adj.mp huv)
  rate_eq_zero u v huv :=
    @IsGossipNetwork.rate_eq_zero V G _ u.1 v.1 (mt Digraph.induce_adj.mpr huv)
  no_in_source u huv :=
    @IsGossipNetwork.no_in_source V G _ u.1 (Digraph.induce_adj.mp huv)
  locallyFinite := (IsGossipNetwork.locallyFinite (G := G)).induce ↑U

end Subnetwork

/-! ### 2. Product Exponential Measure and First-Passage Times -/

section ProbabilityAndWalks

/-- Configuration space of real edge passage times on a gossip network `G`. -/
abbrev FPPSample {V : Type*} (G : GossipNetwork V) : Type _ :=
  G.Edge → ℝ

/-- Product exponential probability measure on `FPPSample G`, assigning independent `Exp(rate e)`
weights to all directed edges `e : G.Edge`. -/
def fppMeasure {V : Type*} (G : GossipNetwork V) : Measure (FPPSample G) :=
  Measure.infinitePi fun e : G.Edge ↦ expMeasure (G.edgeRate e)

/-- Definitional unfolding of `fppMeasure`. -/
lemma fppMeasure_def {V : Type*} (G : GossipNetwork V) :
    fppMeasure G = Measure.infinitePi fun e : G.Edge ↦ expMeasure (G.edgeRate e) := by rfl

/-- `fppMeasure G` is a probability measure whenever `IsGossipNetwork G` holds. -/
instance instIsProbabilityMeasureFppMeasure {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G] :
    IsProbabilityMeasure (fppMeasure G) := by
  have hprob : ∀ e : G.Edge, IsProbabilityMeasure (expMeasure (G.edgeRate e)) := fun e ↦
    isProbabilityMeasure_expMeasure (G.edgeRate_pos e)
  rw [fppMeasure_def]
  infer_instance

/-- Under `fppMeasure G`, each edge weight `w e` has law `expMeasure (G.edgeRate e)`. -/
theorem hasLaw_eval_fppMeasure {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (e : G.Edge) :
    HasLaw (fun w : FPPSample G ↦ w e) (expMeasure (G.edgeRate e)) (fppMeasure G) where
  aemeasurable := (measurable_pi_apply e).aemeasurable
  map_eq := by
    have hprob : ∀ e' : G.Edge, IsProbabilityMeasure (expMeasure (G.edgeRate e')) := fun e' ↦
      isProbabilityMeasure_expMeasure (G.edgeRate_pos e')
    exact Measure.infinitePi_map_eval _ e

/-- Under `fppMeasure G`, the coordinate edge weights `(fun e w ↦ w e)` are mutually
independent. -/
theorem iIndepFun_eval_fppMeasure {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G] :
    iIndepFun (fun (e : G.Edge) (w : FPPSample G) ↦ w e) (fppMeasure G) := by
  have hprob : ∀ e : G.Edge, IsProbabilityMeasure (expMeasure (G.edgeRate e)) := fun e ↦
    isProbabilityMeasure_expMeasure (G.edgeRate_pos e)
  exact iIndepFun_infinitePi (X := fun (_ : G.Edge) (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- Total passage time along a directed walk `p` in `G.digraph.AdjHom` under edge weights `w`,
summing `ENNReal.ofReal (w e)` along the traversed edges. -/
def walkPassageTime {V : Type*} (G : GossipNetwork V) {u v : V}
    (p : ArrowWalk G.digraph.AdjHom u v) (w : FPPSample G) : ℝ≥0∞ :=
  @Quiver.Path.rec V ⟨G.digraph.AdjHom⟩ u (fun {_} _ ↦ ℝ≥0∞) 0
    (fun {_ _} _ h acc ↦ acc + ENNReal.ofReal (w ⟨_, _, h.down⟩)) v p

/-- Passage time of the empty walk vanishes. -/
@[simp]
theorem walkPassageTime_nil {V : Type*} (G : GossipNetwork V) (u : V) (w : FPPSample G) :
    walkPassageTime G (ArrowWalk.nil u) w = 0 := by rfl

/-- Passage time of `p.cons h` adds `ENNReal.ofReal (w ⟨x, v, h.down⟩)` to that of `p`. -/
@[simp]
theorem walkPassageTime_cons {V : Type*} (G : GossipNetwork V) {u x v : V}
    (p : ArrowWalk G.digraph.AdjHom u x) (h : G.digraph.AdjHom x v) (w : FPPSample G) :
    walkPassageTime G (p.cons h) w =
      walkPassageTime G p w + ENNReal.ofReal (w ⟨x, v, h.down⟩) := by rfl

/-- Passage time is additive under walk concatenation. -/
@[simp]
theorem walkPassageTime_comp {V : Type*} (G : GossipNetwork V) {u x v : V}
    (p : ArrowWalk G.digraph.AdjHom u x) (q : ArrowWalk G.digraph.AdjHom x v) (w : FPPSample G) :
    walkPassageTime G (p.comp q) w = walkPassageTime G p w + walkPassageTime G q w := by
  induction q with
  | nil => simp
  | cons q h ih =>
    change walkPassageTime G ((p.comp q).cons h) w = _
    rw [walkPassageTime_cons, ih, walkPassageTime_cons, add_assoc]

/-- List-sum representation of `walkPassageTime` over `p.arrows`. -/
theorem walkPassageTime_def {V : Type*} (G : GossipNetwork V) {u v : V}
    (p : ArrowWalk G.digraph.AdjHom u v) (w : FPPSample G) :
    walkPassageTime G p w =
      (p.arrows.map fun a ↦ ENNReal.ofReal (w ⟨a.1, a.2.1, a.2.2.down⟩)).sum := by
  induction p with
  | nil => simp
  | cons p h ih =>
    rw [walkPassageTime_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.sum_append, ih]
    simp

/-- For every fixed walk `p`, `walkPassageTime G p` is measurable on `FPPSample G`. -/
theorem measurable_walkPassageTime {V : Type*} (G : GossipNetwork V) {u v : V}
    (p : ArrowWalk G.digraph.AdjHom u v) : Measurable (walkPassageTime G p) := by
  induction p with
  | nil => exact measurable_const
  | cons p h ih => exact ih.add (measurable_pi_apply _).ennreal_ofReal

private lemma list_sublist_sum_le {l₁ l₂ : List ℝ≥0∞} (h : List.Sublist l₁ l₂) :
    l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => rfl
  | cons _ _ ih =>
    simp only [List.sum_cons]
    exact le_trans ih le_add_self
  | cons_cons a _ ih =>
    simp only [List.sum_cons]
    gcongr

/-- If `p` is a directed path whose arrow list is a subset of `q.arrows`, then the passage time of
`p` is at most that of `q`. -/
theorem walkPassageTime_le_of_isPath_arrows_subset {V : Type*} (G : GossipNetwork V)
    {u v u' v' : V} {p : ArrowWalk G.digraph.AdjHom u v}
    {q : ArrowWalk G.digraph.AdjHom u' v'}
    (hp : p.IsPath) (hsub : p.arrows ⊆ q.arrows) (w : FPPSample G) :
    walkPassageTime G p w ≤ walkPassageTime G q w := by
  rw [walkPassageTime_def, walkPassageTime_def]
  obtain ⟨l, hperm, hsubl⟩ := hp.nodup_arrows.subperm hsub
  let f : (Σ x y, G.digraph.AdjHom x y) → ℝ≥0∞ :=
    fun a ↦ ENNReal.ofReal (w ⟨a.1, a.2.1, a.2.2.down⟩)
  exact (List.Perm.sum_eq (hperm.symm.map f)).le.trans (list_sublist_sum_le (hsubl.map f))

/-- Every finite walk has finite (`< ⊤`) passage time. -/
theorem walkPassageTime_lt_top {V : Type*} (G : GossipNetwork V) {u v : V}
    (p : ArrowWalk G.digraph.AdjHom u v) (w : FPPSample G) : walkPassageTime G p w < ⊤ := by
  induction p with
  | nil => simp
  | cons p h ih =>
    rw [walkPassageTime_cons]
    exact ENNReal.add_lt_top.mpr ⟨ih, ENNReal.ofReal_lt_top⟩

/-- Extended first-passage percolation time from `G.source` to `S`, taking values in `ℝ≥0∞`. -/
def efppTime {V : Type*} (G : GossipNetwork V) (S : Finset V) (w : FPPSample G) : ℝ≥0∞ :=
  ⨅ (v : V) (_ : v ∈ S) (p : ArrowWalk G.digraph.AdjHom G.source v), walkPassageTime G p w

/-- Definitional unfolding of `efppTime`. -/
lemma efppTime_def {V : Type*} (G : GossipNetwork V) (S : Finset V) (w : FPPSample G) :
    efppTime G S w =
      ⨅ (v : V) (_ : v ∈ S) (p : ArrowWalk G.digraph.AdjHom G.source v),
        walkPassageTime G p w := by rfl

private lemma countable_arrowWalk {V : Type*} [Countable V] {Q : V → V → Type*}
    [∀ x y, Subsingleton (Q x y)] (u v : V) : Countable (ArrowWalk Q u v) :=
  Function.Injective.countable (TauCeti.ArrowWalk.vertices_injective (Q := Q))

/-- When `V` is countable, `efppTime G S` is measurable on `FPPSample G`. -/
theorem measurable_efppTime {V : Type*} [Countable V] (G : GossipNetwork V) (S : Finset V) :
    Measurable (efppTime G S) := by
  have hcw : ∀ v : V, Countable (ArrowWalk G.digraph.AdjHom G.source v) := fun v ↦
    countable_arrowWalk G.source v
  refine Measurable.iInf fun v ↦ Measurable.iInf fun _ ↦ Measurable.iInf fun p ↦ ?_
  exact measurable_walkPassageTime G p

/-- `efppTime G S w` is bounded above by the passage time of any walk from `G.source` to a
vertex in `S`. -/
theorem efppTime_le_walkPassageTime {V : Type*} (G : GossipNetwork V) {S : Finset V} {v : V}
    (hv : v ∈ S) (p : ArrowWalk G.digraph.AdjHom G.source v) (w : FPPSample G) :
    efppTime G S w ≤ walkPassageTime G p w :=
  iInf₂_le_of_le v hv (iInf_le _ p)

/-- Extended first-passage time is antitone in the target vertex set `S`. -/
theorem efppTime_anti {V : Type*} (G : GossipNetwork V) {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) (w : FPPSample G) : efppTime G S₂ w ≤ efppTime G S₁ w :=
  le_iInf fun _ ↦ le_iInf fun hv ↦ le_iInf fun p ↦ efppTime_le_walkPassageTime G (hS hv) p w

/-- The extended first-passage time to the empty vertex set is `⊤`. -/
@[simp]
theorem efppTime_empty {V : Type*} (G : GossipNetwork V) (w : FPPSample G) :
    efppTime G ∅ w = ⊤ := by
  simp only [efppTime_def, Finset.notMem_empty, iInf_false, iInf_top]

/-- If some vertex of `S` is reachable from `G.source`, then `efppTime G S w < ⊤`. -/
theorem efppTime_lt_top_of_reachable {V : Type*} (G : GossipNetwork V) {S : Finset V}
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (w : FPPSample G) :
    efppTime G S w < ⊤ := by
  rcases hreach with ⟨v, hvS, hrv⟩
  obtain ⟨p⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen).mpr hrv
  exact (efppTime_le_walkPassageTime G hvS p w).trans_lt (walkPassageTime_lt_top G p w)

/-- Real-valued first-passage percolation time `(efppTime G S w).toReal` from `G.source` to
`S`. -/
def fppTime {V : Type*} (G : GossipNetwork V) (S : Finset V) (w : FPPSample G) : ℝ :=
  (efppTime G S w).toReal

/-- Definitional unfolding of `fppTime`. -/
lemma fppTime_def {V : Type*} (G : GossipNetwork V) (S : Finset V) (w : FPPSample G) :
    fppTime G S w = (efppTime G S w).toReal := by rfl

/-- `fppTime G S w` is always nonnegative. -/
theorem fppTime_nonneg {V : Type*} (G : GossipNetwork V) (S : Finset V) (w : FPPSample G) :
    0 ≤ fppTime G S w :=
  ENNReal.toReal_nonneg

/-- When `V` is countable, `fppTime G S` is measurable on `FPPSample G`. -/
theorem measurable_fppTime {V : Type*} [Countable V] (G : GossipNetwork V) (S : Finset V) :
    Measurable (fppTime G S) :=
  (measurable_efppTime G S).ennreal_toReal

/-- When some vertex of `S` is reachable from `G.source`, `ENNReal.ofReal (fppTime G S w)`
recovers `efppTime G S w`. -/
theorem ofReal_fppTime_eq_efppTime_of_reachable {V : Type*} (G : GossipNetwork V)
    {S : Finset V} (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    (w : FPPSample G) : ENNReal.ofReal (fppTime G S w) = efppTime G S w :=
  ENNReal.ofReal_toReal (efppTime_lt_top_of_reachable G hreach w).ne

/-- The set of arrows in `G.digraph.AdjHom` belonging to `G.inBoundary S`. -/
def boundaryArrowSet {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) : Set (Σ x y, G.digraph.AdjHom x y) :=
  {a | ⟨a.1, a.2.1, a.2.2.down⟩ ∈ G.inBoundary S}

/-- Definitional unfolding of `boundaryArrowSet`. -/
lemma boundaryArrowSet_def {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) :
    boundaryArrowSet G S = {a | ⟨a.1, a.2.1, a.2.2.down⟩ ∈ G.inBoundary S} := by rfl

/-- Membership characterization for `boundaryArrowSet`. -/
@[simp, grind =]
theorem mem_boundaryArrowSet_iff {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (a : Σ x y, G.digraph.AdjHom x y) :
    a ∈ boundaryArrowSet G S ↔ a.1 ∉ S ∧ a.2.1 ∈ S := by
  rw [boundaryArrowSet_def, Set.mem_ofPred_eq, G.mem_inBoundary_iff]

/-- Extended first-passage percolation time from `G.source` to `u` along walks that avoid
`boundaryArrowSet G S`. -/
def efppOutsideTime {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (u : V) (w : FPPSample G) : ℝ≥0∞ :=
  ⨅ p : ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source u,
    walkPassageTime G
      (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom (boundaryArrowSet G S)⟩ V ⟨G.digraph.AdjHom⟩
        (TauCeti.WithoutHom.incl (boundaryArrowSet G S)) G.source u p)
      w

/-- Definitional unfolding of `efppOutsideTime`. -/
lemma efppOutsideTime_def {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (u : V) (w : FPPSample G) :
    efppOutsideTime G S u w =
      ⨅ p : ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source u,
        walkPassageTime G
          (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom (boundaryArrowSet G S)⟩ V
            ⟨G.digraph.AdjHom⟩ (TauCeti.WithoutHom.incl (boundaryArrowSet G S)) G.source u p)
          w := by rfl

/-- The boundary-avoiding passage time from `G.source` to `G.source` is `0`. -/
@[simp]
theorem efppOutsideTime_source {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (w : FPPSample G) : efppOutsideTime G S G.source w = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf_le _ (ArrowWalk.nil G.source)).trans_eq ?_
  exact walkPassageTime_nil G G.source w

/-- When `V` is countable, `efppOutsideTime G S u` is measurable on `FPPSample G`. -/
theorem measurable_efppOutsideTime {V : Type*} [Countable V] (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V) (u : V) : Measurable (efppOutsideTime G S u) := by
  have hcw :
      Countable (ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source u) :=
    countable_arrowWalk G.source u
  refine Measurable.iInf fun p ↦ ?_
  exact measurable_walkPassageTime G _

private lemma arrows_mapPath_withoutHom_incl {V : Type*} {Q : V → V → Type*}
    (F : Set (Σ x y, Q x y)) {u v : V} (p : ArrowWalk (TauCeti.WithoutHom F) u v) :
    TauCeti.ArrowWalk.arrows
      (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom F⟩ V ⟨Q⟩
        (TauCeti.WithoutHom.incl F) u v p) =
      p.arrows.map fun a ↦ ⟨a.1, a.2.1, a.2.2.1⟩ := by
  induction p with
  | nil =>
    have hnil :
        @Prefunctor.mapPath V ⟨TauCeti.WithoutHom F⟩ V ⟨Q⟩
          (TauCeti.WithoutHom.incl F) u u (TauCeti.ArrowWalk.nil u) =
          TauCeti.ArrowWalk.nil u := rfl
    rw [hnil, TauCeti.ArrowWalk.arrows_nil, TauCeti.ArrowWalk.arrows_nil, List.map_nil]
  | @cons x y q e ih =>
    have hcons :
        @Prefunctor.mapPath V ⟨TauCeti.WithoutHom F⟩ V ⟨Q⟩
          (TauCeti.WithoutHom.incl F) u y (TauCeti.ArrowWalk.cons q e) =
          TauCeti.ArrowWalk.cons
            (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom F⟩ V ⟨Q⟩
              (TauCeti.WithoutHom.incl F) u x q)
            e.1 := rfl
    rw [hcons, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, ih, List.map_append]
    rfl

private lemma walkPassageTime_withoutHom_eq_of_eq_on_compl {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V) {u v : V}
    (p : ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) u v) {w₁ w₂ : FPPSample G}
    (hw : ∀ e : G.Edge, e ∉ G.inBoundary S → w₁ e = w₂ e) :
    walkPassageTime G
        (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom (boundaryArrowSet G S)⟩ V ⟨G.digraph.AdjHom⟩
          (TauCeti.WithoutHom.incl (boundaryArrowSet G S)) u v p) w₁ =
      walkPassageTime G
        (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom (boundaryArrowSet G S)⟩ V ⟨G.digraph.AdjHom⟩
          (TauCeti.WithoutHom.incl (boundaryArrowSet G S)) u v p) w₂ := by
  rw [walkPassageTime_def, walkPassageTime_def, arrows_mapPath_withoutHom_incl,
    List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  have hnot : (⟨a.1, a.2.1, a.2.2.1.down⟩ : G.Edge) ∉ G.inBoundary S := a.2.2.2
  simp only [Function.comp_apply]
  rw [hw _ hnot]

/-- `efppOutsideTime G S u w` depends only on the coordinates of `w` outside `G.inBoundary S`. -/
theorem efppOutsideTime_eq_of_eq_on_compl {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (u : V) {w₁ w₂ : FPPSample G}
    (hw : ∀ e : G.Edge, e ∉ G.inBoundary S → w₁ e = w₂ e) :
    efppOutsideTime G S u w₁ = efppOutsideTime G S u w₂ := by
  rw [efppOutsideTime_def, efppOutsideTime_def]
  refine iInf_congr fun p ↦ ?_
  exact walkPassageTime_withoutHom_eq_of_eq_on_compl G S p hw

/-- Splicing `w₂` onto the boundary edges `G.inBoundary S` leaves `efppOutsideTime G S u w₁`
unchanged. -/
theorem efppOutsideTime_eq_efppOutsideTime_splice {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) (u : V)
    (w₁ w₂ : FPPSample G) :
    efppOutsideTime G S u w₁ =
      efppOutsideTime G S u (fun e ↦ if e ∈ G.inBoundary S then w₂ e else w₁ e) := by
  refine efppOutsideTime_eq_of_eq_on_compl G S u fun e he ↦ ?_
  rw [ite_eq_right he]

/-- Updating a coordinate in `G.inBoundary S` leaves `efppOutsideTime G S u` unchanged. -/
@[simp]
theorem efppOutsideTime_update_of_mem_inBoundary {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) (u : V)
    (w : FPPSample G) {e₀ : G.Edge} (he₀ : e₀ ∈ G.inBoundary S) (c : ℝ) :
    efppOutsideTime G S u (Function.update w e₀ c) = efppOutsideTime G S u w := by
  refine efppOutsideTime_eq_of_eq_on_compl G S u fun e he ↦ ?_
  have hne : e ≠ e₀ := fun h ↦ he (h ▸ he₀)
  exact Function.update_of_ne hne c w

end ProbabilityAndWalks

/-! ### 3. First-Entry FPP Decompositions and Two-Node Witness -/

section FirstEntryDecomposition

private lemma exists_first_entry_decomposition {V : Type*} {Q : V → V → Type*}
    (C : Set V) :
    ∀ (n : ℕ) {s t : V} (p : ArrowWalk Q s t), p.length = n → s ∉ C → t ∈ C →
      ∃ (x y : V) (a : Q x y) (p₁ : ArrowWalk Q s x) (p₂ : ArrowWalk Q y t),
        p = p₁.comp (((ArrowWalk.nil x).cons a).comp p₂) ∧
          (∀ z ∈ p₁.vertices, z ∉ C) ∧ y ∈ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t p hn hs ht
    let _ : Quiver V := ⟨Q⟩
    cases p with
    | nil => exact absurd ht hs
    | cons q b =>
      by_cases hq : ∀ u ∈ q.vertices, u ∉ C
      · exact ⟨_, t, b, q, ArrowWalk.nil t, rfl, hq, ht⟩
      · have hex : ∃ u ∈ q.vertices, u ∈ C := by
          by_contra hno
          exact hq fun u hu huC ↦ hno ⟨u, hu, huC⟩
        obtain ⟨u, huq, huC⟩ := hex
        obtain ⟨q₁, q₂, rfl⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ s _ q u huq
        have hlen' : q₁.length < n := by
          have h12 : (q₁.comp q₂).length = q₁.length + q₂.length :=
            @Quiver.Path.length_comp V ⟨Q⟩ s u q₁ _ q₂
          have hqlen : (q₁.comp q₂).length + 1 = n := hn
          omega
        obtain ⟨x, y, a, p₁, p₂', hdecomp, hp₁, hyC⟩ :=
          ih q₁.length hlen' q₁ rfl hs huC
        refine ⟨x, y, a, p₁, (p₂'.comp q₂).cons b, ?_, hp₁, hyC⟩
        rw [hdecomp]
        simp only [Quiver.Path.comp_assoc, Quiver.Path.comp_cons]

private lemma efppOutsideTime_le_of_avoiding {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) {u : V} (p : ArrowWalk G.digraph.AdjHom G.source u)
    (hp : ∀ a ∈ p.arrows, a ∉ boundaryArrowSet G S) (w : FPPSample G) :
    efppOutsideTime G S u w ≤ walkPassageTime G p w := by
  obtain ⟨q, rfl⟩ := TauCeti.WithoutHom.exists_mapPath_incl_eq p hp
  exact iInf_le _ q

private lemma efppTime_eq_iInf_inBoundary_aux {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) (w : FPPSample G) :
    efppTime G S w =
      ⨅ e ∈ G.inBoundary S, (ENNReal.ofReal (w e) + efppOutsideTime G S e.src w) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun e he ↦ ?_
    rw [G.mem_inBoundary_iff] at he
    rw [efppOutsideTime_def]
    by_cases hne :
        Nonempty (ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source e.src)
    · rw [ENNReal.add_iInf]
      refine le_iInf fun q ↦ ?_
      let p : ArrowWalk G.digraph.AdjHom G.source e.dst :=
        TauCeti.ArrowWalk.cons
          (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom (boundaryArrowSet G S)⟩ V ⟨G.digraph.AdjHom⟩
            (TauCeti.WithoutHom.incl (boundaryArrowSet G S)) G.source e.src q)
          ⟨e.adj⟩
      refine (efppTime_le_walkPassageTime G he.2 p w).trans_eq ?_
      rw [walkPassageTime_cons, add_comm]
    · have hemp :
          IsEmpty (ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source e.src) :=
        not_nonempty_iff.mp hne
      simp
  · refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun p ↦ ?_
    obtain ⟨x, y, a, p₁, p₂, rfl, hp₁, hyS⟩ :=
      exists_first_entry_decomposition (S : Set V) p.length p rfl h0 hv
    have hp₁_avoid : ∀ b ∈ p₁.arrows, b ∉ boundaryArrowSet G S := by
      intro b hb hmem
      rw [mem_boundaryArrowSet_iff] at hmem
      have hb_tgt : b.2.1 ∈ p₁.vertices.tail := by
        rw [← TauCeti.ArrowWalk.map_target_arrows]
        exact List.mem_map_of_mem (f := fun c ↦ c.2.1) hb
      exact hp₁ b.2.1 (List.mem_of_mem_tail hb_tgt) hmem.2
    have hxS : x ∉ S := hp₁ x (@Quiver.Path.end_mem_vertices V ⟨G.digraph.AdjHom⟩ G.source x p₁)
    let e : G.Edge := ⟨x, y, a.down⟩
    have heB : e ∈ G.inBoundary S := (G.mem_inBoundary_iff e).mpr ⟨hxS, hyS⟩
    refine (iInf₂_le e heB).trans ?_
    have hout : efppOutsideTime G S e.src w ≤ walkPassageTime G p₁ w :=
      efppOutsideTime_le_of_avoiding G S p₁ hp₁_avoid w
    calc
      ENNReal.ofReal (w e) + efppOutsideTime G S e.src w
          ≤ ENNReal.ofReal (w e) + walkPassageTime G p₁ w := by gcongr
      _ = walkPassageTime G p₁ w + ENNReal.ofReal (w e) := add_comm _ _
      _ ≤ walkPassageTime G p₁ w + (ENNReal.ofReal (w e) + walkPassageTime G p₂ w) := by
        gcongr
        exact le_self_add
      _ = walkPassageTime G (p₁.comp (((ArrowWalk.nil x).cons a).comp p₂)) w := by
        simp [e]

/-- First-entry decomposition of `efppTime G S w`: when `G.source ∉ S`, the first-passage time
to `S` is the infimum over boundary edges `e ∈ G.inBoundary S` of `w e` plus the boundary-avoiding
passage time to `e.src`. -/
theorem efppTime_eq_iInf_inBoundary {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (h0 : G.source ∉ S) (w : FPPSample G) :
    efppTime G S w =
      ⨅ e ∈ G.inBoundary S, (ENNReal.ofReal (w e) + efppOutsideTime G S e.src w) :=
  efppTime_eq_iInf_inBoundary_aux G h0 w

private lemma efppTime_insert_eq_min_aux {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) {e₀ : G.Edge}
    (he₀ : e₀ ∈ G.inBoundary S) (hu₀ : e₀.src ≠ G.source) (w : FPPSample G) :
    efppTime G (insert e₀.src S) w =
      min (efppOutsideTime G S e₀.src w)
        (⨅ e' ∈ (G.inBoundary S).erase e₀,
          (ENNReal.ofReal (w e') + efppOutsideTime G S e'.src w)) := by
  have he₀' := (G.mem_inBoundary_iff e₀).mp he₀
  have hu₀S : e₀.src ∉ S := he₀'.1
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [efppOutsideTime_def]
    refine le_iInf fun q ↦ ?_
    exact efppTime_le_walkPassageTime G (Finset.mem_insert_self e₀.src S) _ w
  · refine le_iInf₂ fun e' he' ↦ ?_
    have he'B : e' ∈ G.inBoundary S := Finset.mem_of_mem_erase he'
    have he'2 : e'.dst ∈ insert e₀.src S :=
      Finset.mem_insert_of_mem ((G.mem_inBoundary_iff e').mp he'B).2
    rw [efppOutsideTime_def]
    by_cases hne :
        Nonempty (ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source e'.src)
    · rw [ENNReal.add_iInf]
      refine le_iInf fun q ↦ ?_
      let p : ArrowWalk G.digraph.AdjHom G.source e'.dst :=
        TauCeti.ArrowWalk.cons
          (@Prefunctor.mapPath V ⟨TauCeti.WithoutHom (boundaryArrowSet G S)⟩ V ⟨G.digraph.AdjHom⟩
            (TauCeti.WithoutHom.incl (boundaryArrowSet G S)) G.source e'.src q)
          ⟨e'.adj⟩
      refine (efppTime_le_walkPassageTime G he'2 p w).trans_eq ?_
      rw [walkPassageTime_cons, add_comm]
    · have hemp :
          IsEmpty (ArrowWalk (TauCeti.WithoutHom (boundaryArrowSet G S)) G.source e'.src) :=
        not_nonempty_iff.mp hne
      simp
  · refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun p ↦ ?_
    have h0' : G.source ∉ (insert e₀.src S : Set V) := by
      simp [h0, hu₀.symm]
    have hv' : v ∈ (insert e₀.src S : Set V) := by simpa using hv
    obtain ⟨x, y, a, p₁, p₂, rfl, hp₁, hy⟩ :=
      exists_first_entry_decomposition (insert e₀.src S : Set V) p.length p rfl h0' hv'
    have hp₁_avoid : ∀ b ∈ p₁.arrows, b ∉ boundaryArrowSet G S := by
      intro b hb hmem
      rw [mem_boundaryArrowSet_iff] at hmem
      have hb_tgt : b.2.1 ∈ p₁.vertices.tail := by
        rw [← TauCeti.ArrowWalk.map_target_arrows]
        exact List.mem_map_of_mem (f := fun c ↦ c.2.1) hb
      exact hp₁ b.2.1 (List.mem_of_mem_tail hb_tgt) (Set.mem_insert_of_mem _ hmem.2)
    have hle_p :
        walkPassageTime G p₁ w + ENNReal.ofReal (w ⟨x, y, a.down⟩) ≤
          walkPassageTime G (p₁.comp (((ArrowWalk.nil x).cons a).comp p₂)) w := by
      simp only [walkPassageTime_comp, walkPassageTime_cons, walkPassageTime_nil, zero_add]
      gcongr
      exact le_self_add
    rcases hy with rfl | hyS
    · refine min_le_of_left_le ?_
      have hp₁a_avoid : ∀ b ∈ (p₁.cons a).arrows, b ∉ boundaryArrowSet G S := by
        intro b hb hmem
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hp₁_avoid b hb hmem
        · rw [mem_boundaryArrowSet_iff] at hmem
          exact hu₀S hmem.2
      refine (efppOutsideTime_le_of_avoiding G S (p₁.cons a) hp₁a_avoid w).trans ?_
      simpa [walkPassageTime_cons] using hle_p
    · refine min_le_of_right_le ?_
      have hx_not : x ∉ (insert e₀.src S : Set V) :=
        hp₁ x (@Quiver.Path.end_mem_vertices V ⟨G.digraph.AdjHom⟩ G.source x p₁)
      have hxne : x ≠ e₀.src := fun h ↦ hx_not (h ▸ Set.mem_insert _ _)
      have hxS : x ∉ S := fun h ↦ hx_not (Set.mem_insert_of_mem _ h)
      let e' : G.Edge := ⟨x, y, a.down⟩
      have he'B : e' ∈ G.inBoundary S := (G.mem_inBoundary_iff e').mpr ⟨hxS, hyS⟩
      have he'ne : e' ≠ e₀ := fun h ↦ hxne (congrArg (fun z : G.Edge ↦ z.src) h)
      refine (iInf₂_le e' (Finset.mem_erase.mpr ⟨he'ne, he'B⟩)).trans ?_
      have hout : efppOutsideTime G S e'.src w ≤ walkPassageTime G p₁ w :=
        efppOutsideTime_le_of_avoiding G S p₁ hp₁_avoid w
      calc
        ENNReal.ofReal (w e') + efppOutsideTime G S e'.src w
            ≤ ENNReal.ofReal (w e') + walkPassageTime G p₁ w := by gcongr
        _ = walkPassageTime G p₁ w + ENNReal.ofReal (w e') := add_comm _ _
        _ ≤ walkPassageTime G (p₁.comp (((ArrowWalk.nil x).cons a).comp p₂)) w := hle_p

/-- One-vertex insertion decomposition: inserting the tail `e₀.src` of a non-source boundary edge
`e₀ ∈ G.inBoundary S` expresses `efppTime G (insert e₀.src S) w` as the minimum of
`efppOutsideTime G S e₀.src w` and the infimum over `(G.inBoundary S).erase e₀`. -/
theorem efppTime_insert_eq_min {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) (w : FPPSample G)
    {e₀ : G.Edge} (he₀ : e₀ ∈ G.inBoundary S) (hu₀ : e₀.src ≠ G.source) :
    efppTime G (insert e₀.src S) w =
      min (efppOutsideTime G S e₀.src w)
        (⨅ e' ∈ (G.inBoundary S).erase e₀,
          (ENNReal.ofReal (w e') + efppOutsideTime G S e'.src w)) :=
  efppTime_insert_eq_min_aux G h0 he₀ hu₀ w

/-- Updating the weight of a non-source boundary edge `e₀ ∈ G.inBoundary S` does not change
`efppTime G (insert e₀.src S)`. -/
theorem efppTime_insert_update_eq {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) {e₀ : G.Edge}
    (he₀ : e₀ ∈ G.inBoundary S) (hu₀ : e₀.src ≠ G.source) (w : FPPSample G) (c : ℝ) :
    efppTime G (insert e₀.src S) (Function.update w e₀ c) =
      efppTime G (insert e₀.src S) w := by
  rw [efppTime_insert_eq_min_aux G h0 he₀ hu₀ (Function.update w e₀ c),
    efppTime_insert_eq_min_aux G h0 he₀ hu₀ w]
  have hcomp : ∀ e : G.Edge, e ∉ G.inBoundary S → Function.update w e₀ c e = w e := by
    intro e he
    have hne : e ≠ e₀ := fun h ↦ he (h ▸ he₀)
    exact Function.update_of_ne hne c w
  congr 1
  · exact efppOutsideTime_eq_of_eq_on_compl G S e₀.src hcomp
  · refine iInf_congr fun e' ↦ iInf_congr fun he' ↦ ?_
    have hne : e' ≠ e₀ := Finset.ne_of_mem_erase he'
    rw [Function.update_of_ne hne, efppOutsideTime_eq_of_eq_on_compl G S e'.src hcomp]

/-! #### Concrete Two-Node Network Model -/

/-- A concrete two-node directed gossip network on `Fin 2` with source `0` and a single unit-rate
directed edge `(0, 1)`. -/
@[expose]
def twoNodeNetwork : GossipNetwork (Fin 2) where
  digraph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  source := 0
  rate u v := if u = 0 ∧ v = 1 then 1 else 0

/-- `twoNodeNetwork` satisfies `IsGossipNetwork`. -/
instance instIsGossipNetworkTwoNodeNetwork : IsGossipNetwork twoNodeNetwork where
  rate_pos u v huv := by
    have huv' : u = 0 ∧ v = 1 := huv
    change 0 < if u = 0 ∧ v = 1 then (1 : ℝ) else 0
    rw [ite_eq_left huv']
    norm_num
  rate_eq_zero u v huv := by
    change (if u = 0 ∧ v = 1 then (1 : ℝ) else 0) = 0
    exact ite_eq_right huv
  no_in_source u huv := Fin.zero_ne_one huv.2
  locallyFinite := Digraph.IsLocallyFinite.of_finite twoNodeNetwork.digraph

/-- The unique directed edge `(0, 1)` of `twoNodeNetwork`. -/
@[expose]
def twoNodeEdge : twoNodeNetwork.Edge :=
  ⟨0, 1, ⟨rfl, rfl⟩⟩

/-- Every directed edge of `twoNodeNetwork` equals `twoNodeEdge`. -/
theorem eq_twoNodeEdge (e : twoNodeNetwork.Edge) : e = twoNodeEdge := by
  rcases e with ⟨u, v, hu, hv⟩
  exact GossipNetwork.Edge.ext hu hv

/-- The incoming edge boundary of `{1}` in `twoNodeNetwork` is the singleton `{twoNodeEdge}`. -/
@[simp]
theorem twoNodeNetwork_inBoundary_singleton_one :
    twoNodeNetwork.inBoundary ({1} : Finset (Fin 2)) = {twoNodeEdge} := by
  ext e
  rcases eq_twoNodeEdge e with rfl
  simp [twoNodeEdge]

/-- The interior boundary of `{1}` in `twoNodeNetwork` is empty. -/
@[simp]
theorem twoNodeNetwork_interiorInBoundary_singleton_one :
    twoNodeNetwork.interiorInBoundary ({1} : Finset (Fin 2)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases eq_twoNodeEdge e with rfl
  rw [twoNodeNetwork.mem_interiorInBoundary_iff] at he
  exact he.2.2 rfl

/-- The source rate into `{1}` in `twoNodeNetwork` is `1`. -/
@[simp]
theorem twoNodeNetwork_sourceRate_singleton_one :
    twoNodeNetwork.sourceRate ({1} : Finset (Fin 2)) = 1 := by
  rw [twoNodeNetwork.sourceRate_eq_sum (by decide)]
  simp [twoNodeNetwork]

/-- The total boundary rate of `{1}` in `twoNodeNetwork` is `1`. -/
@[simp]
theorem twoNodeNetwork_totalBoundaryRate_singleton_one :
    twoNodeNetwork.totalBoundaryRate ({1} : Finset (Fin 2)) = 1 := by
  rw [twoNodeNetwork.totalBoundaryRate_def, twoNodeNetwork_inBoundary_singleton_one,
    Finset.sum_singleton]
  rfl

/-- The extended first-passage time to `{1}` in `twoNodeNetwork` equals
`ENNReal.ofReal (w twoNodeEdge)`. -/
@[simp]
theorem twoNodeNetwork_efppTime_singleton_one (w : FPPSample twoNodeNetwork) :
    efppTime twoNodeNetwork ({1} : Finset (Fin 2)) w = ENNReal.ofReal (w twoNodeEdge) := by
  rw [efppTime_eq_iInf_inBoundary_aux twoNodeNetwork (by decide) w,
    twoNodeNetwork_inBoundary_singleton_one]
  simp only [Finset.mem_singleton, iInf_iInf_eq_left]
  change ENNReal.ofReal (w twoNodeEdge) +
      efppOutsideTime twoNodeNetwork {1} twoNodeNetwork.source w =
    ENNReal.ofReal (w twoNodeEdge)
  rw [efppOutsideTime_source, add_zero]

/-- For nonnegative edge weights, the real-valued first-passage time to `{1}` in `twoNodeNetwork`
equals `w twoNodeEdge`. -/
theorem twoNodeNetwork_fppTime_singleton_one (w : FPPSample twoNodeNetwork)
    (hw : 0 ≤ w twoNodeEdge) :
    fppTime twoNodeNetwork ({1} : Finset (Fin 2)) w = w twoNodeEdge := by
  rw [fppTime_def, twoNodeNetwork_efppTime_singleton_one, ENNReal.toReal_ofReal hw]

end FirstEntryDecomposition

end PaperLib.ProbabilityTheory
