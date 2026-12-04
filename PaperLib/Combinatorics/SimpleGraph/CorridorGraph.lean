/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Basic

/-!
# Corridor-Projected Metric Graphs

This module develops the foundational metric and combinatorial theory of corridor-projected
networks under standard Lean axioms: a finite or general family of sites `S` and a corridor graph
`G` on vertex set `V` embedded in a pseudometric space `X` via position maps `sitePos : S → X` and
`corridorPos : V → X`, coupled by a projection `proj : S → V`.

## Main definitions

- `PaperLib.SimpleGraph.IsNearestCorridorProj`: metric nearest-corridor projections.
- `PaperLib.SimpleGraph.feederLength`, `PaperLib.SimpleGraph.totalFeederLength`: per-site and
  total feeder lengths.
- `PaperLib.SimpleGraph.corridorSubgraphLength`, `PaperLib.SimpleGraph.corridorNetworkLength`: total
  metric length of a corridor subgraph and combined corridor-plus-feeder network length.
- `PaperLib.SimpleGraph.corridorSpokeGraph`,
  `PaperLib.SimpleGraph.corridorSpokeGraphInlEmbedding`: the spoke-and-corridor graph on `V ⊕ S`
  and its canonical corridor embedding.
- `PaperLib.SimpleGraph.Walk.metricLength`, `PaperLib.SimpleGraph.corridorSpokeWalk`: metric walk
  length and canonical spoke-and-corridor walk lift.

## Main results

- `PaperLib.SimpleGraph.exists_isNearestCorridorProj`: existence of nearest-corridor projections
  whenever the corridor vertex set is finite and nonempty.
- `PaperLib.SimpleGraph.totalFeederLength_le_of_isNearestCorridorProj`,
  `PaperLib.SimpleGraph.totalFeederLength_lt_of_isNearestCorridorProj`: global and strict
  optimality of nearest-corridor projections.
- `PaperLib.SimpleGraph.corridorSubgraphLength_mono`,
  `PaperLib.SimpleGraph.corridorSubgraphLength_sup_add_inf`: monotonicity and modularity of
  corridor subgraph length.
- `PaperLib.SimpleGraph.corridorSpokeGraph_neighborSet_inr`,
  `PaperLib.SimpleGraph.corridorSpokeGraph_reachable_iff`,
  `PaperLib.SimpleGraph.corridorSpokeGraph_reachable_inl_iff`,
  `PaperLib.SimpleGraph.corridorSpokeGraph_connected_of_connected`,
  `PaperLib.SimpleGraph.corridorSpokeGraph_connected_iff`: pendant leaf neighborhoods and exact
  preservation of reachability and connectivity.
- `PaperLib.SimpleGraph.dist_le_walk_metricLength`,
  `PaperLib.SimpleGraph.dist_le_corridor_route`,
  `PaperLib.SimpleGraph.Walk.IsTrail.metricLength_le_corridorSubgraphLength`: triangle inequality
  lower bounds for direct vs. corridor-routed travel, and trail-length bounds.

## References

- G. Narasimhan and M. Smid, *Geometric Spanner Networks*, Cambridge University Press, 2007,
  doi:10.1017/cbo9780511546884.
- I. Althöfer, G. Das, D. Dobkin, D. Joseph, and J. Soares, *On sparse spanners of weighted
  graphs*, Discrete Comput. Geom. 9 (1993), no. 1, 81–100, doi:10.1007/bf02189308.
- P. Bose and M. Smid, *On plane geometric spanners: A survey and open problems*, Comput. Geom. 46
  (2013), no. 7, 818–830, doi:10.1016/j.comgeo.2013.04.002.
- M. Brazil, R. L. Graham, D. A. Thomas, and M. Zachariasen, *On the history of the Euclidean
  Steiner tree problem*, Arch. Hist. Exact Sci. 68 (2013), no. 3, 327–354,
  doi:10.1007/s00407-013-0127-z.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Nearest-corridor metric projections and feeder lengths -/

section NearestCorridorProj

variable {S V X : Type*} [PseudoMetricSpace X]

/-- A projection `proj : S → V` is a nearest-corridor projection for site positions `sitePos` and
corridor vertex positions `corridorPos` in a pseudometric space `X` if every site `s : S` achieves
minimum distance to `corridorPos` at `proj s`. -/
def IsNearestCorridorProj (sitePos : S → X) (corridorPos : V → X) (proj : S → V) : Prop :=
  ∀ s : S, ∀ v : V, dist (sitePos s) (corridorPos (proj s)) ≤ dist (sitePos s) (corridorPos v)

lemma isNearestCorridorProj_def (sitePos : S → X) (corridorPos : V → X) (proj : S → V) :
    IsNearestCorridorProj sitePos corridorPos proj =
      (∀ s : S, ∀ v : V,
        dist (sitePos s) (corridorPos (proj s)) ≤ dist (sitePos s) (corridorPos v)) := by
  unfold IsNearestCorridorProj; rfl

@[grind =]
lemma isNearestCorridorProj_iff (sitePos : S → X) (corridorPos : V → X) (proj : S → V) :
    IsNearestCorridorProj sitePos corridorPos proj ↔
      ∀ s : S, ∀ v : V,
        dist (sitePos s) (corridorPos (proj s)) ≤ dist (sitePos s) (corridorPos v) := Iff.rfl

/-- Applying a nearest-corridor projection witness at a site `s` and corridor vertex `v`. -/
lemma IsNearestCorridorProj.le {sitePos : S → X} {corridorPos : V → X} {proj : S → V}
    (h : IsNearestCorridorProj sitePos corridorPos proj) (s : S) (v : V) :
    dist (sitePos s) (corridorPos (proj s)) ≤ dist (sitePos s) (corridorPos v) :=
  h s v

/-- Any two nearest-corridor projections yield identical site-to-corridor distances at every
site. -/
theorem IsNearestCorridorProj.dist_eq {sitePos : S → X} {corridorPos : V → X} {proj₁ proj₂ : S → V}
    (h₁ : IsNearestCorridorProj sitePos corridorPos proj₁)
    (h₂ : IsNearestCorridorProj sitePos corridorPos proj₂) (s : S) :
    dist (sitePos s) (corridorPos (proj₁ s)) = dist (sitePos s) (corridorPos (proj₂ s)) :=
  le_antisymm (h₁ s (proj₂ s)) (h₂ s (proj₁ s))

/-- When site positions coincide with corridor positions, the identity map is a nearest-corridor
projection. -/
theorem isNearestCorridorProj_id_self (corridorPos : V → X) :
    IsNearestCorridorProj corridorPos corridorPos id := fun v w ↦ by
  simp

/-- Precomposing a nearest-corridor projection with any reindexing of sites preserves the
nearest-corridor property. -/
theorem IsNearestCorridorProj.comp {S' : Type*} {sitePos : S → X} {corridorPos : V → X}
    {proj : S → V} (h : IsNearestCorridorProj sitePos corridorPos proj) (f : S' → S) :
    IsNearestCorridorProj (sitePos ∘ f) corridorPos (proj ∘ f) := fun s v ↦
  h (f s) v

/-- Nearest-corridor projections are invariant under reindexing the corridor vertex set by an
equivalence `e : V ≃ V'`. -/
theorem isNearestCorridorProj_comp_equiv_iff {V' : Type*} (sitePos : S → X) (corridorPos : V → X)
    (proj : S → V) (e : V ≃ V') :
    IsNearestCorridorProj sitePos (corridorPos ∘ e.symm) (e ∘ proj) ↔
      IsNearestCorridorProj sitePos corridorPos proj := by
  constructor
  · intro h s v
    simpa using h s (e v)
  · intro h s v'
    simpa using h s (e.symm v')

/-- Every family of sites admits a nearest-corridor projection into any finite nonempty set of
corridor vertices in a pseudometric space. -/
theorem exists_isNearestCorridorProj [Finite V] [Nonempty V]
    (sitePos : S → X) (corridorPos : V → X) :
    ∃ proj : S → V, IsNearestCorridorProj sitePos corridorPos proj := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hex : ∀ s : S, ∃ v : V,
      ∀ w : V, dist (sitePos s) (corridorPos v) ≤ dist (sitePos s) (corridorPos w) := by
    intro s
    obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ
      (fun w : V ↦ dist (sitePos s) (corridorPos w)) Finset.univ_nonempty
    exact ⟨v, fun w ↦ hv w (Finset.mem_univ w)⟩
  choose proj hproj using hex
  exact ⟨proj, hproj⟩

/-- Feeder length of a site `s` under projection `proj`: the metric distance from `sitePos s` to
its assigned corridor vertex `corridorPos (proj s)`. -/
def feederLength (sitePos : S → X) (corridorPos : V → X) (proj : S → V) (s : S) : ℝ :=
  dist (sitePos s) (corridorPos (proj s))

lemma feederLength_def (sitePos : S → X) (corridorPos : V → X) (proj : S → V) :
    feederLength sitePos corridorPos proj =
      fun s ↦ dist (sitePos s) (corridorPos (proj s)) := by
  unfold feederLength; rfl

@[simp, grind =]
lemma feederLength_apply (sitePos : S → X) (corridorPos : V → X) (proj : S → V) (s : S) :
    feederLength sitePos corridorPos proj s = dist (sitePos s) (corridorPos (proj s)) := by
  unfold feederLength; rfl

/-- Every feeder length is nonnegative. -/
theorem feederLength_nonneg (sitePos : S → X) (corridorPos : V → X) (proj : S → V) (s : S) :
    0 ≤ feederLength sitePos corridorPos proj s :=
  dist_nonneg

/-- A site located at its projected corridor vertex has zero feeder length. -/
theorem feederLength_eq_zero_of_eq {sitePos : S → X} {corridorPos : V → X} {proj : S → V} {s : S}
    (h : sitePos s = corridorPos (proj s)) :
    feederLength sitePos corridorPos proj s = 0 := by
  simp [h]

/-- A nearest-corridor projection minimizes `feederLength` at every site `s` against every
alternative projection `proj'`. -/
theorem feederLength_le_of_isNearestCorridorProj {sitePos : S → X} {corridorPos : V → X}
    {proj : S → V} (h : IsNearestCorridorProj sitePos corridorPos proj) (proj' : S → V) (s : S) :
    feederLength sitePos corridorPos proj s ≤ feederLength sitePos corridorPos proj' s :=
  h s (proj' s)

/-- Any two nearest-corridor projections have identical feeder lengths at every site. -/
theorem feederLength_eq_of_isNearestCorridorProj {sitePos : S → X} {corridorPos : V → X}
    {proj₁ proj₂ : S → V}
    (h₁ : IsNearestCorridorProj sitePos corridorPos proj₁)
    (h₂ : IsNearestCorridorProj sitePos corridorPos proj₂) (s : S) :
    feederLength sitePos corridorPos proj₁ s = feederLength sitePos corridorPos proj₂ s :=
  h₁.dist_eq h₂ s

end NearestCorridorProj

section TotalFeederLength

variable {S V X : Type*} [Fintype S] [PseudoMetricSpace X]

/-- Total feeder length of a finite family of sites `S` under projection `proj : S → V`. -/
def totalFeederLength (sitePos : S → X) (corridorPos : V → X) (proj : S → V) : ℝ :=
  ∑ s : S, feederLength sitePos corridorPos proj s

lemma totalFeederLength_def (sitePos : S → X) (corridorPos : V → X) (proj : S → V) :
    totalFeederLength sitePos corridorPos proj =
      ∑ s : S, feederLength sitePos corridorPos proj s := by
  unfold totalFeederLength; rfl

/-- Expanding `totalFeederLength` directly as a sum of metric distances. -/
theorem totalFeederLength_eq_sum_dist (sitePos : S → X) (corridorPos : V → X) (proj : S → V) :
    totalFeederLength sitePos corridorPos proj =
      ∑ s : S, dist (sitePos s) (corridorPos (proj s)) := by
  unfold totalFeederLength feederLength; rfl

/-- Total feeder length is always nonnegative. -/
theorem totalFeederLength_nonneg (sitePos : S → X) (corridorPos : V → X) (proj : S → V) :
    0 ≤ totalFeederLength sitePos corridorPos proj :=
  Finset.sum_nonneg fun s _ ↦ feederLength_nonneg sitePos corridorPos proj s

/-- Total feeder length vanishes when every site coincides with its projected corridor vertex. -/
theorem totalFeederLength_eq_zero_of_eq {sitePos : S → X} {corridorPos : V → X} {proj : S → V}
    (h : ∀ s : S, sitePos s = corridorPos (proj s)) :
    totalFeederLength sitePos corridorPos proj = 0 :=
  Finset.sum_eq_zero fun s _ ↦ feederLength_eq_zero_of_eq (h s)

/-- Global optimality of nearest-corridor projections: `totalFeederLength` under a nearest-corridor
projection is at most that of any other projection `proj' : S → V`. -/
theorem totalFeederLength_le_of_isNearestCorridorProj {sitePos : S → X} {corridorPos : V → X}
    {proj : S → V} (h : IsNearestCorridorProj sitePos corridorPos proj) (proj' : S → V) :
    totalFeederLength sitePos corridorPos proj ≤ totalFeederLength sitePos corridorPos proj' :=
  Finset.sum_le_sum fun s _ ↦ feederLength_le_of_isNearestCorridorProj h proj' s

/-- All nearest-corridor projections achieve the same total feeder length. -/
theorem totalFeederLength_eq_of_isNearestCorridorProj {sitePos : S → X} {corridorPos : V → X}
    {proj₁ proj₂ : S → V}
    (h₁ : IsNearestCorridorProj sitePos corridorPos proj₁)
    (h₂ : IsNearestCorridorProj sitePos corridorPos proj₂) :
    totalFeederLength sitePos corridorPos proj₁ = totalFeederLength sitePos corridorPos proj₂ :=
  le_antisymm (totalFeederLength_le_of_isNearestCorridorProj h₁ proj₂)
    (totalFeederLength_le_of_isNearestCorridorProj h₂ proj₁)

/-- Strict optimality of nearest-corridor projections: if `proj` is a nearest-corridor projection
and `proj'` is strictly farther at some site `s₀`, then `proj` has strictly smaller total feeder
length than `proj'`. -/
theorem totalFeederLength_lt_of_isNearestCorridorProj {sitePos : S → X} {corridorPos : V → X}
    {proj proj' : S → V} (h : IsNearestCorridorProj sitePos corridorPos proj)
    {s₀ : S}
    (hs₀ : dist (sitePos s₀) (corridorPos (proj s₀)) < dist (sitePos s₀) (corridorPos (proj' s₀))) :
    totalFeederLength sitePos corridorPos proj < totalFeederLength sitePos corridorPos proj' :=
  Finset.sum_lt_sum (fun s _ ↦ feederLength_le_of_isNearestCorridorProj h proj' s)
    ⟨s₀, Finset.mem_univ s₀, hs₀⟩

/-- Total feeder length is invariant under reindexing the site set via `e : S' ≃ S`. -/
theorem totalFeederLength_comp_equiv {S' : Type*} [Fintype S'] (sitePos : S → X)
    (corridorPos : V → X) (proj : S → V) (e : S' ≃ S) :
    totalFeederLength (sitePos ∘ e) corridorPos (proj ∘ e) =
      totalFeederLength sitePos corridorPos proj :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

end TotalFeederLength

/-! ### Corridor subgraph and combined network length -/

section CorridorSubgraphLength

variable {V X : Type*} [PseudoMetricSpace X]

private def edgeMetricWeight (corridorPos : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ dist (corridorPos u) (corridorPos v), fun _ _ ↦ dist_comm _ _⟩

private lemma edgeMetricWeight_nonneg (corridorPos : V → X) (e : Sym2 V) :
    0 ≤ edgeMetricWeight corridorPos e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

/-- Total metric length of the edges of a corridor graph `G` with finitely many edges, embedded in
a pseudometric space `X` via `corridorPos : V → X`. -/
def corridorSubgraphLength (G : SimpleGraph V) (corridorPos : V → X) [Fintype G.edgeSet] : ℝ :=
  ∑ e : G.edgeSet,
    Sym2.lift ⟨fun u v ↦ dist (corridorPos u) (corridorPos v), fun _ _ ↦ dist_comm _ _⟩ e.1

lemma corridorSubgraphLength_def (G : SimpleGraph V) (corridorPos : V → X) [Fintype G.edgeSet] :
    corridorSubgraphLength G corridorPos =
      ∑ e : G.edgeSet,
        Sym2.lift ⟨fun u v ↦ dist (corridorPos u) (corridorPos v), fun _ _ ↦ dist_comm _ _⟩
          e.1 := by
  unfold corridorSubgraphLength; rfl

/-- Expressing `corridorSubgraphLength` as a `Finset.sum` over `G.edgeFinset`. -/
theorem corridorSubgraphLength_eq_sum_edgeFinset (G : SimpleGraph V) (corridorPos : V → X)
    [Fintype G.edgeSet] :
    corridorSubgraphLength G corridorPos =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ dist (corridorPos u) (corridorPos v), fun _ _ ↦ dist_comm _ _⟩ e := by
  classical
  rw [corridorSubgraphLength_def, ← Finset.sum_coe_sort G.edgeFinset]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset.symm) _ _ fun _ ↦ rfl

/-- The metric length of any corridor subgraph is nonnegative. -/
theorem corridorSubgraphLength_nonneg (G : SimpleGraph V) (corridorPos : V → X)
    [Fintype G.edgeSet] :
    0 ≤ corridorSubgraphLength G corridorPos :=
  Finset.sum_nonneg fun e _ ↦ edgeMetricWeight_nonneg corridorPos e.1

/-- The empty corridor graph has zero metric length. -/
@[simp, grind =]
theorem corridorSubgraphLength_bot (corridorPos : V → X)
    [Fintype (⊥ : SimpleGraph V).edgeSet] :
    corridorSubgraphLength (⊥ : SimpleGraph V) corridorPos = 0 := by
  rw [corridorSubgraphLength_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  exact False.elim (by simpa using e.2)

/-- Corridor subgraph length is monotone under subgraph inclusion `G ≤ H`. -/
theorem corridorSubgraphLength_mono {G H : SimpleGraph V} (hGH : G ≤ H) (corridorPos : V → X)
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    corridorSubgraphLength G corridorPos ≤ corridorSubgraphLength H corridorPos := by
  classical
  rw [corridorSubgraphLength_eq_sum_edgeFinset G, corridorSubgraphLength_eq_sum_edgeFinset H]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦
    edgeMetricWeight_nonneg corridorPos e
  intro e he
  exact H.mem_edgeFinset.mpr (edgeSet_mono hGH (G.mem_edgeFinset.mp he))

/-- Modularity (inclusion-exclusion) of corridor subgraph length for union and intersection of
subgraphs. -/
theorem corridorSubgraphLength_sup_add_inf (G H : SimpleGraph V) (corridorPos : V → X)
    [Fintype (G ⊔ H).edgeSet] [Fintype (G ⊓ H).edgeSet] [Fintype G.edgeSet] [Fintype H.edgeSet] :
    corridorSubgraphLength (G ⊔ H) corridorPos + corridorSubgraphLength (G ⊓ H) corridorPos =
      corridorSubgraphLength G corridorPos + corridorSubgraphLength H corridorPos := by
  classical
  rw [corridorSubgraphLength_eq_sum_edgeFinset (G ⊔ H),
    corridorSubgraphLength_eq_sum_edgeFinset (G ⊓ H),
    corridorSubgraphLength_eq_sum_edgeFinset G,
    corridorSubgraphLength_eq_sum_edgeFinset H]
  have hsup : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e; simp
  have hinf : (G ⊓ H).edgeFinset = G.edgeFinset ∩ H.edgeFinset := by
    ext e; simp
  rw [hsup, hinf]
  exact Finset.sum_union_inter

/-- Subadditivity of corridor subgraph length under graph union `G ⊔ H`. -/
theorem corridorSubgraphLength_sup_le (G H : SimpleGraph V) (corridorPos : V → X)
    [Fintype (G ⊔ H).edgeSet] [Fintype G.edgeSet] [Fintype H.edgeSet] :
    corridorSubgraphLength (G ⊔ H) corridorPos ≤
      corridorSubgraphLength G corridorPos + corridorSubgraphLength H corridorPos := by
  classical
  have hfin : (G ⊓ H).edgeSet.Finite :=
    Set.toFinite G.edgeSet |>.subset (edgeSet_mono inf_le_left)
  let _ : Fintype (G ⊓ H).edgeSet := hfin.fintype
  have hmod := corridorSubgraphLength_sup_add_inf G H corridorPos
  have hinf := corridorSubgraphLength_nonneg (G ⊓ H) corridorPos
  linarith

/-- Combined total length of a corridor-projected network: the sum of total feeder length and
corridor subgraph length. -/
def corridorNetworkLength {S : Type*} [Fintype S] (G : SimpleGraph V)
    (sitePos : S → X) (corridorPos : V → X) (proj : S → V) [Fintype G.edgeSet] : ℝ :=
  totalFeederLength sitePos corridorPos proj + corridorSubgraphLength G corridorPos

lemma corridorNetworkLength_def {S : Type*} [Fintype S] (G : SimpleGraph V)
    (sitePos : S → X) (corridorPos : V → X) (proj : S → V) [Fintype G.edgeSet] :
    corridorNetworkLength G sitePos corridorPos proj =
      totalFeederLength sitePos corridorPos proj + corridorSubgraphLength G corridorPos := by
  unfold corridorNetworkLength; rfl

/-- Combined corridor network length is nonnegative. -/
theorem corridorNetworkLength_nonneg {S : Type*} [Fintype S] (G : SimpleGraph V)
    (sitePos : S → X) (corridorPos : V → X) (proj : S → V) [Fintype G.edgeSet] :
    0 ≤ corridorNetworkLength G sitePos corridorPos proj :=
  add_nonneg (totalFeederLength_nonneg sitePos corridorPos proj)
    (corridorSubgraphLength_nonneg G corridorPos)

/-- On the empty corridor graph, the combined network length equals the total feeder length. -/
@[simp, grind =]
theorem corridorNetworkLength_bot {S : Type*} [Fintype S] (sitePos : S → X)
    (corridorPos : V → X) (proj : S → V) [Fintype (⊥ : SimpleGraph V).edgeSet] :
    corridorNetworkLength (⊥ : SimpleGraph V) sitePos corridorPos proj =
      totalFeederLength sitePos corridorPos proj := by
  rw [corridorNetworkLength_def, corridorSubgraphLength_bot, add_zero]

/-- Combined corridor network length is monotone in the corridor subgraph `G ≤ H`. -/
theorem corridorNetworkLength_mono_graph {S : Type*} [Fintype S] {G H : SimpleGraph V}
    (hGH : G ≤ H) (sitePos : S → X) (corridorPos : V → X) (proj : S → V)
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    corridorNetworkLength G sitePos corridorPos proj ≤
      corridorNetworkLength H sitePos corridorPos proj :=
  add_le_add le_rfl (corridorSubgraphLength_mono hGH corridorPos)

/-- For a fixed corridor graph `G`, a nearest-corridor projection minimizes `corridorNetworkLength`
over all projections `proj' : S → V`. -/
theorem corridorNetworkLength_le_of_isNearestCorridorProj {S : Type*} [Fintype S]
    (G : SimpleGraph V) {sitePos : S → X} {corridorPos : V → X} {proj : S → V}
    (h : IsNearestCorridorProj sitePos corridorPos proj) (proj' : S → V) [Fintype G.edgeSet] :
    corridorNetworkLength G sitePos corridorPos proj ≤
      corridorNetworkLength G sitePos corridorPos proj' :=
  add_le_add (totalFeederLength_le_of_isNearestCorridorProj h proj') le_rfl

/-- For a fixed corridor graph `G`, a nearest-corridor projection achieves strictly smaller
`corridorNetworkLength` than any alternative projection that is strictly farther at some site. -/
theorem corridorNetworkLength_lt_of_isNearestCorridorProj {S : Type*} [Fintype S]
    (G : SimpleGraph V) {sitePos : S → X} {corridorPos : V → X} {proj proj' : S → V}
    (h : IsNearestCorridorProj sitePos corridorPos proj) {s₀ : S}
    (hs₀ : dist (sitePos s₀) (corridorPos (proj s₀)) < dist (sitePos s₀) (corridorPos (proj' s₀)))
    [Fintype G.edgeSet] :
    corridorNetworkLength G sitePos corridorPos proj <
      corridorNetworkLength G sitePos corridorPos proj' :=
  add_lt_add_of_lt_of_le (totalFeederLength_lt_of_isNearestCorridorProj h hs₀) le_rfl

end CorridorSubgraphLength

/-! ### Spoke-and-corridor graph and connectivity -/

section CorridorSpokeGraph

variable {V S : Type*}

/-- The spoke-and-corridor graph on `V ⊕ S` obtained from a corridor graph `G` on `V` by
attaching each site `Sum.inr s` via a single pendant spoke edge to its projected corridor vertex
`Sum.inl (proj s)`. -/
@[expose] def corridorSpokeGraph (G : SimpleGraph V) (proj : S → V) : SimpleGraph (V ⊕ S) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr s => proj s = v
    | .inr s, .inl v => proj s = v
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | s) (v | t) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | s) h
    · exact h.ne rfl
    · exact h⟩

@[simp, grind =]
lemma corridorSpokeGraph_adj_inl_inl (G : SimpleGraph V) (proj : S → V) (u v : V) :
    (corridorSpokeGraph G proj).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
lemma corridorSpokeGraph_adj_inl_inr (G : SimpleGraph V) (proj : S → V) (v : V) (s : S) :
    (corridorSpokeGraph G proj).Adj (Sum.inl v) (Sum.inr s) ↔ proj s = v := Iff.rfl

@[simp, grind =]
lemma corridorSpokeGraph_adj_inr_inl (G : SimpleGraph V) (proj : S → V) (s : S) (v : V) :
    (corridorSpokeGraph G proj).Adj (Sum.inr s) (Sum.inl v) ↔ proj s = v := Iff.rfl

@[simp, grind =]
lemma corridorSpokeGraph_adj_inr_inr (G : SimpleGraph V) (proj : S → V) (s₁ s₂ : S) :
    (corridorSpokeGraph G proj).Adj (Sum.inr s₁) (Sum.inr s₂) ↔ False := Iff.rfl

/-- Decidability of adjacency in `corridorSpokeGraph G proj` when `G.Adj` and equality on `V` are
decidable. -/
instance instDecidableRelCorridorSpokeGraphAdj (G : SimpleGraph V) (proj : S → V)
    [DecidableRel G.Adj] [DecidableEq V] :
    DecidableRel (corridorSpokeGraph G proj).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl v, .inr s => inferInstanceAs (Decidable (proj s = v))
  | .inr s, .inl v => inferInstanceAs (Decidable (proj s = v))
  | .inr _, .inr _ => isFalse id

/-- `corridorSpokeGraph` is monotone in the underlying corridor graph `G`. -/
theorem corridorSpokeGraph_mono {G H : SimpleGraph V} (hGH : G ≤ H) (proj : S → V) :
    corridorSpokeGraph G proj ≤ corridorSpokeGraph H proj := by
  rintro (u | s) (v | t) h
  · exact hGH h
  · exact h
  · exact h
  · exact h

/-- Every site vertex `Sum.inr s` in `corridorSpokeGraph G proj` has unique neighbor
`Sum.inl (proj s)`. -/
@[simp, grind =]
theorem corridorSpokeGraph_neighborSet_inr (G : SimpleGraph V) (proj : S → V) (s : S) :
    (corridorSpokeGraph G proj).neighborSet (Sum.inr s) = {Sum.inl (proj s)} := by
  ext x
  cases x with
  | inl v =>
    simp only [mem_neighborSet, corridorSpokeGraph_adj_inr_inl, Set.mem_singleton_iff,
      Sum.inl.injEq, eq_comm]
  | inr t =>
    simp

/-- The neighborhood of a corridor vertex `Sum.inl v` in `corridorSpokeGraph G proj` consists of
its corridor neighbors in `G` together with all sites projecting onto `v`. -/
theorem corridorSpokeGraph_neighborSet_inl (G : SimpleGraph V) (proj : S → V) (v : V) :
    (corridorSpokeGraph G proj).neighborSet (Sum.inl v) =
      Sum.inl '' G.neighborSet v ∪ Sum.inr '' {s : S | proj s = v} := by
  ext x
  cases x with
  | inl u =>
    simp [mem_neighborSet]
  | inr s =>
    simp [mem_neighborSet]

/-- Every site vertex `Sum.inr s` in `corridorSpokeGraph G proj` is a pendant leaf of degree `1`. -/
@[simp, grind =]
theorem corridorSpokeGraph_degree_inr (G : SimpleGraph V) (proj : S → V) (s : S)
    [Fintype ((corridorSpokeGraph G proj).neighborSet (Sum.inr s))] :
    (corridorSpokeGraph G proj).degree (Sum.inr s) = 1 := by
  rw [← card_neighborSet_eq_degree]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [corridorSpokeGraph_neighborSet_inr])]
  simp

/-- The canonical graph embedding `Sum.inl : G ↪g corridorSpokeGraph G proj` identifying the
corridor graph as an induced subgraph of its spoke-and-corridor extension. -/
def corridorSpokeGraphInlEmbedding (G : SimpleGraph V) (proj : S → V) :
    G ↪g corridorSpokeGraph G proj where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

lemma corridorSpokeGraphInlEmbedding_def (G : SimpleGraph V) (proj : S → V) :
    (corridorSpokeGraphInlEmbedding G proj : V → V ⊕ S) = Sum.inl := by
  unfold corridorSpokeGraphInlEmbedding; rfl

@[simp, grind =]
lemma corridorSpokeGraphInlEmbedding_apply (G : SimpleGraph V) (proj : S → V) (v : V) :
    corridorSpokeGraphInlEmbedding G proj v = Sum.inl v := by
  unfold corridorSpokeGraphInlEmbedding; rfl

private lemma corridorSpokeGraph_reachable_to_elim (G : SimpleGraph V) (proj : S → V) :
    ∀ x : V ⊕ S, (corridorSpokeGraph G proj).Reachable x (Sum.inl (Sum.elim id proj x))
  | .inl _ => Reachable.rfl
  | .inr s => Adj.reachable ((corridorSpokeGraph_adj_inr_inl G proj s (proj s)).mpr rfl)

private lemma corridorSpokeGraph_reachable_elim_of_walk (G : SimpleGraph V) (proj : S → V)
    {a b : V ⊕ S} (p : (corridorSpokeGraph G proj).Walk a b) :
    G.Reachable (Sum.elim id proj a) (Sum.elim id proj b) := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y z hxy _ ih =>
    have hstep : G.Reachable (Sum.elim id proj x) (Sum.elim id proj y) := by
      cases x <;> cases y
      · exact Adj.reachable hxy
      · simp only [Sum.elim_inl, id_eq, Sum.elim_inr]
        rw [← (corridorSpokeGraph_adj_inl_inr G proj _ _).mp hxy]
      · simp only [Sum.elim_inr, Sum.elim_inl, id_eq]
        rw [(corridorSpokeGraph_adj_inr_inl G proj _ _).mp hxy]
      · exact False.elim hxy
    exact hstep.trans ih

/-- Reachability in `corridorSpokeGraph G proj` between arbitrary vertices `a, b : V ⊕ S` is
equivalent to reachability in `G` between their retracted corridor vertices
`Sum.elim id proj a` and `Sum.elim id proj b`. -/
theorem corridorSpokeGraph_reachable_iff (G : SimpleGraph V) (proj : S → V) (a b : V ⊕ S) :
    (corridorSpokeGraph G proj).Reachable a b ↔
      G.Reachable (Sum.elim id proj a) (Sum.elim id proj b) := by
  constructor
  · rintro ⟨p⟩
    exact corridorSpokeGraph_reachable_elim_of_walk G proj p
  · intro ⟨w⟩
    have hmid : (corridorSpokeGraph G proj).Reachable
        (Sum.inl (Sum.elim id proj a)) (Sum.inl (Sum.elim id proj b)) :=
      ⟨w.map (corridorSpokeGraphInlEmbedding G proj).toHom⟩
    exact (corridorSpokeGraph_reachable_to_elim G proj a).trans
      (hmid.trans (corridorSpokeGraph_reachable_to_elim G proj b).symm)

/-- Reachability between corridor vertices in `corridorSpokeGraph G proj` coincides with
reachability in `G`. -/
@[simp, grind =]
theorem corridorSpokeGraph_reachable_inl_iff (G : SimpleGraph V) (proj : S → V) (u v : V) :
    (corridorSpokeGraph G proj).Reachable (Sum.inl u) (Sum.inl v) ↔ G.Reachable u v := by
  simpa using corridorSpokeGraph_reachable_iff G proj (Sum.inl u) (Sum.inl v)

/-- Reachability between site vertices in `corridorSpokeGraph G proj` coincides with reachability
in `G` between their projected corridor vertices. -/
@[simp, grind =]
theorem corridorSpokeGraph_reachable_inr_iff (G : SimpleGraph V) (proj : S → V) (s₁ s₂ : S) :
    (corridorSpokeGraph G proj).Reachable (Sum.inr s₁) (Sum.inr s₂) ↔
      G.Reachable (proj s₁) (proj s₂) := by
  simpa using corridorSpokeGraph_reachable_iff G proj (Sum.inr s₁) (Sum.inr s₂)

/-- Two sites whose projected corridor vertices are reachable in `G` are reachable in
`corridorSpokeGraph G proj`. -/
theorem corridorSpokeGraph_reachable_inr {G : SimpleGraph V} {proj : S → V} {s₁ s₂ : S}
    (h : G.Reachable (proj s₁) (proj s₂)) :
    (corridorSpokeGraph G proj).Reachable (Sum.inr s₁) (Sum.inr s₂) :=
  (corridorSpokeGraph_reachable_inr_iff G proj s₁ s₂).mpr h

/-- `corridorSpokeGraph G proj` is preconnected if and only if `G` is preconnected. -/
theorem corridorSpokeGraph_preconnected_iff (G : SimpleGraph V) (proj : S → V) :
    (corridorSpokeGraph G proj).Preconnected ↔ G.Preconnected := by
  constructor
  · intro h u v
    exact (corridorSpokeGraph_reachable_inl_iff G proj u v).mp (h (Sum.inl u) (Sum.inl v))
  · intro h a b
    exact (corridorSpokeGraph_reachable_iff G proj a b).mpr
      (h (Sum.elim id proj a) (Sum.elim id proj b))

/-- If the corridor graph `G` is connected, then its spoke-and-corridor graph is connected. -/
theorem corridorSpokeGraph_connected_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (proj : S → V) :
    (corridorSpokeGraph G proj).Connected :=
  have : Nonempty (V ⊕ S) := hG.nonempty.map Sum.inl
  Connected.mk ((corridorSpokeGraph_preconnected_iff G proj).mpr hG.preconnected)

/-- The spoke-and-corridor graph `corridorSpokeGraph G proj` is connected if and only if the
corridor graph `G` is connected. -/
theorem corridorSpokeGraph_connected_iff (G : SimpleGraph V) (proj : S → V) :
    (corridorSpokeGraph G proj).Connected ↔ G.Connected := by
  constructor
  · intro h
    have : Nonempty V := h.nonempty.map (Sum.elim id proj)
    exact Connected.mk ((corridorSpokeGraph_preconnected_iff G proj).mp h.preconnected)
  · intro h
    exact corridorSpokeGraph_connected_of_connected h proj

end CorridorSpokeGraph

/-! ### Walk metric length and corridor routing lower bounds -/

section WalkMetricLength

variable {V X : Type*} [PseudoMetricSpace X]

/-- Total metric length of a walk `p : G.Walk u v` under a vertex embedding `pos : V → X` into a
pseudometric space `X`. -/
def Walk.metricLength {G : SimpleGraph V} (pos : V → X) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => dist (pos u) (pos v) + Walk.metricLength pos p

@[simp, grind =]
lemma Walk.metricLength_nil {G : SimpleGraph V} (pos : V → X) (u : V) :
    Walk.metricLength pos (Walk.nil : G.Walk u u) = 0 := by
  unfold Walk.metricLength; rfl

@[simp, grind =]
lemma Walk.metricLength_cons {G : SimpleGraph V} (pos : V → X) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    Walk.metricLength pos (Walk.cons h p) = dist (pos u) (pos v) + Walk.metricLength pos p := by
  conv_lhs => unfold Walk.metricLength

@[simp, grind =]
lemma Walk.metricLength_copy {G : SimpleGraph V} (pos : V → X) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    Walk.metricLength pos (p.copy hu hv) = Walk.metricLength pos p := by
  subst hu; subst hv; rfl

@[simp, grind =]
lemma Walk.metricLength_append {G : SimpleGraph V} (pos : V → X) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    Walk.metricLength pos (p.append q) = Walk.metricLength pos p + Walk.metricLength pos q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

@[simp, grind =]
lemma Walk.metricLength_concat {G : SimpleGraph V} (pos : V → X) {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) :
    Walk.metricLength pos (p.concat h) = Walk.metricLength pos p + dist (pos v) (pos z) := by
  rw [Walk.concat_eq_append, Walk.metricLength_append, Walk.metricLength_cons,
    Walk.metricLength_nil, add_zero]

@[simp, grind =]
lemma Walk.metricLength_reverse {G : SimpleGraph V} (pos : V → X) {u v : V}
    (p : G.Walk u v) :
    Walk.metricLength pos p.reverse = Walk.metricLength pos p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, Walk.metricLength_append, ih, Walk.metricLength_cons,
      Walk.metricLength_nil, add_zero, Walk.metricLength_cons, dist_comm, add_comm]

@[simp, grind =]
lemma Walk.metricLength_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (pos : W → X) {u v : V} (p : G.Walk u v) :
    Walk.metricLength pos (p.map f) = Walk.metricLength (pos ∘ f) p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- The metric length of any walk in a pseudometric space is nonnegative. -/
theorem Walk.metricLength_nonneg {G : SimpleGraph V} (pos : V → X) {u v : V}
    (p : G.Walk u v) :
    0 ≤ Walk.metricLength pos p := by
  induction p with
  | nil => simp
  | cons h p ih => exact add_nonneg dist_nonneg ih

private lemma Walk.metricLength_dropUntil_le [DecidableEq V] {G : SimpleGraph V}
    (pos : V → X) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    Walk.metricLength pos (p.dropUntil z hz) ≤ Walk.metricLength pos p := by
  have hsplit := congrArg (Walk.metricLength pos) (p.take_spec hz)
  rw [Walk.metricLength_append] at hsplit
  linarith [Walk.metricLength_nonneg pos (p.takeUntil z hz)]

/-- Removing cycles via `SimpleGraph.Walk.bypass` does not increase metric walk length. -/
theorem Walk.metricLength_bypass_le [DecidableEq V] {G : SimpleGraph V}
    (pos : V → X) {u v : V} (p : G.Walk u v) :
    Walk.metricLength pos p.bypass ≤ Walk.metricLength pos p := by
  induction p with
  | nil => simp [Walk.bypass]
  | cons h p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · exact ((Walk.metricLength_dropUntil_le pos p.bypass hs).trans ih).trans
        (le_add_of_nonneg_left dist_nonneg)
    · exact add_le_add_right ih (dist (pos _) (pos _))

/-- Expressing `Walk.metricLength` as the sum of edge metric weights along `p.edges`. -/
theorem Walk.metricLength_eq_sum_edges {G : SimpleGraph V} (pos : V → X) {u v : V}
    (p : G.Walk u v) :
    Walk.metricLength pos p =
      (p.edges.map (Sym2.lift
        ⟨fun a b ↦ dist (pos a) (pos b), fun _ _ ↦ dist_comm _ _⟩)).sum := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- Every trail in a corridor graph with finitely many edges has metric length at most the total
metric length `corridorSubgraphLength` of the graph. -/
theorem Walk.IsTrail.metricLength_le_corridorSubgraphLength {G : SimpleGraph V}
    (corridorPos : V → X) [Fintype G.edgeSet] {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    Walk.metricLength corridorPos p ≤ corridorSubgraphLength G corridorPos := by
  classical
  rw [Walk.metricLength_eq_sum_edges, corridorSubgraphLength_eq_sum_edgeFinset]
  have hlist : (p.edges.map (edgeMetricWeight corridorPos)).sum =
      ∑ e ∈ p.edges.toFinset, edgeMetricWeight corridorPos e :=
    (List.sum_toFinset _ hp.edges_nodup).symm
  change (p.edges.map (edgeMetricWeight corridorPos)).sum ≤
    ∑ e ∈ G.edgeFinset, edgeMetricWeight corridorPos e
  rw [hlist]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦
    edgeMetricWeight_nonneg corridorPos e
  intro e he
  exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))

/-- Geodesic / triangle inequality lower bound for a walk: the direct distance between the
endpoints of any walk is at most its metric length. -/
theorem dist_le_walk_metricLength {G : SimpleGraph V} (pos : V → X) {u v : V}
    (p : G.Walk u v) :
    dist (pos u) (pos v) ≤ Walk.metricLength pos p := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.metricLength_cons]
    exact (dist_triangle (pos a) (pos b) (pos c)).trans (add_le_add le_rfl ih)

/-- Corridor routing lower bound: for any two sites `s₁, s₂ : S` and any corridor walk
`w : G.Walk (proj s₁) (proj s₂)`, the direct metric distance between `sitePos s₁` and `sitePos s₂`
is bounded above by the sum of the two feeder lengths and the corridor walk length. -/
theorem dist_le_corridor_route {S : Type*} {G : SimpleGraph V}
    (sitePos : S → X) (corridorPos : V → X) (proj : S → V) {s₁ s₂ : S}
    (w : G.Walk (proj s₁) (proj s₂)) :
    dist (sitePos s₁) (sitePos s₂) ≤
      feederLength sitePos corridorPos proj s₁ +
      Walk.metricLength corridorPos w +
      feederLength sitePos corridorPos proj s₂ := by
  have h1 := dist_triangle (sitePos s₁) (corridorPos (proj s₁)) (sitePos s₂)
  have h2 := dist_triangle (corridorPos (proj s₁)) (corridorPos (proj s₂)) (sitePos s₂)
  have h3 := dist_le_walk_metricLength corridorPos w
  rw [dist_comm (corridorPos (proj s₂)) (sitePos s₂)] at h2
  simp only [feederLength_apply]
  linarith

/-- The canonical walk in `corridorSpokeGraph G proj` from site `Sum.inr s₁` to site `Sum.inr s₂`
induced by a corridor walk `w : G.Walk (proj s₁) (proj s₂)`. -/
def corridorSpokeWalk {S : Type*} (G : SimpleGraph V) (proj : S → V) {s₁ s₂ : S}
    (w : G.Walk (proj s₁) (proj s₂)) :
    (corridorSpokeGraph G proj).Walk (Sum.inr s₁) (Sum.inr s₂) :=
  Walk.cons ((corridorSpokeGraph_adj_inr_inl G proj s₁ (proj s₁)).mpr rfl)
    (((w.map (corridorSpokeGraphInlEmbedding G proj).toHom).copy
        (corridorSpokeGraphInlEmbedding_apply G proj (proj s₁))
        (corridorSpokeGraphInlEmbedding_apply G proj (proj s₂))).concat
      ((corridorSpokeGraph_adj_inl_inr G proj (proj s₂) s₂).mpr rfl))

/-- The metric length of `corridorSpokeWalk` under the combined embedding
`Sum.elim corridorPos sitePos` equals the feeder-plus-corridor-plus-feeder route length. -/
@[simp, grind =]
theorem corridorSpokeWalk_metricLength {S : Type*} (G : SimpleGraph V)
    (sitePos : S → X) (corridorPos : V → X) (proj : S → V) {s₁ s₂ : S}
    (w : G.Walk (proj s₁) (proj s₂)) :
    Walk.metricLength (Sum.elim corridorPos sitePos) (corridorSpokeWalk G proj w) =
      feederLength sitePos corridorPos proj s₁ +
      Walk.metricLength corridorPos w +
      feederLength sitePos corridorPos proj s₂ := by
  dsimp only [corridorSpokeWalk]
  rw [Walk.metricLength_cons, Walk.metricLength_concat, Walk.metricLength_copy,
    Walk.metricLength_map]
  simp only [Sum.elim_inr, Sum.elim_inl, feederLength_apply, dist_comm (corridorPos (proj s₂))]
  have hcomp : Sum.elim corridorPos sitePos ∘ (corridorSpokeGraphInlEmbedding G proj).toHom =
      corridorPos := by
    funext v
    simp [corridorSpokeGraphInlEmbedding_apply]
  rw [hcomp, add_assoc]

/-- Any walk in `corridorSpokeGraph G proj` between distinct sites `Sum.inr s₁` and `Sum.inr s₂`
must traverse both feeder spokes and bridge their projected corridor vertices, giving a sharper
corridor-mediated lower bound on its metric length. -/
theorem feeder_add_dist_add_feeder_le_spoke_walk {S : Type*} {G : SimpleGraph V}
    (sitePos : S → X) (corridorPos : V → X) (proj : S → V) {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (p : (corridorSpokeGraph G proj).Walk (Sum.inr s₁) (Sum.inr s₂)) :
    feederLength sitePos corridorPos proj s₁ +
      dist (corridorPos (proj s₁)) (corridorPos (proj s₂)) +
      feederLength sitePos corridorPos proj s₂ ≤
      Walk.metricLength (Sum.elim corridorPos sitePos) p := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ b _ h1 q =>
    cases b with
    | inr t => exact False.elim h1
    | inl v₁ =>
      have hv₁ : proj s₁ = v₁ := (corridorSpokeGraph_adj_inr_inl G proj s₁ v₁).mp h1
      subst hv₁
      cases hq : q.reverse with
      | @cons _ c _ h2 r =>
        cases c with
        | inr t => exact False.elim h2
        | inl v₂ =>
          have hv₂ : proj s₂ = v₂ := (corridorSpokeGraph_adj_inr_inl G proj s₂ v₂).mp h2
          subst hv₂
          have hq_len : Walk.metricLength (Sum.elim corridorPos sitePos) q =
              dist (sitePos s₂) (corridorPos (proj s₂)) +
                Walk.metricLength (Sum.elim corridorPos sitePos) r := by
            rw [← Walk.metricLength_reverse, hq, Walk.metricLength_cons]
            rfl
          have hr_dist : dist (corridorPos (proj s₁)) (corridorPos (proj s₂)) ≤
              Walk.metricLength (Sum.elim corridorPos sitePos) r := by
            rw [dist_comm]
            exact dist_le_walk_metricLength (Sum.elim corridorPos sitePos) r
          rw [Walk.metricLength_cons, hq_len]
          simp only [Sum.elim_inr, Sum.elim_inl, feederLength_apply]
          linarith

end WalkMetricLength

/-! ### Nontrivial positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ` (`Fin 2`): the identity projection `0 ↦ 0`, `1 ↦ 1` is a
nearest-corridor projection for sites at `1 / 2, 3 / 2` and corridor vertices at `0, 2`. -/
private theorem witness_isNearestCorridorProj :
    IsNearestCorridorProj (fun i : Fin 2 ↦ (i : ℕ) + (1 : ℝ) / 2)
      (fun i : Fin 2 ↦ (2 * (i : ℕ) : ℝ)) id := by
  intro s v
  fin_cases s <;> fin_cases v <;> norm_num [Real.dist_eq]

/-- Negative witness on `ℝ` (`Fin 2`): the swapped projection `i ↦ 1 - i` is not a
nearest-corridor projection for sites at `1 / 2, 3 / 2` and corridor vertices at `0, 2`. -/
private theorem witness_not_isNearestCorridorProj :
    ¬ IsNearestCorridorProj (fun i : Fin 2 ↦ (i : ℕ) + (1 : ℝ) / 2)
      (fun i : Fin 2 ↦ (2 * (i : ℕ) : ℝ)) (fun i : Fin 2 ↦ 1 - i) := by
  intro h
  have h0 := h 0 0
  norm_num [Real.dist_eq] at h0

/-- Witness of strict total feeder optimality on `ℝ` (`Fin 2`): the nearest-corridor projection
achieves total feeder length `1`, strictly less than the swapped projection's total feeder
length `3`. -/
private theorem witness_totalFeederLength_strict :
    let sitePos : Fin 2 → ℝ := fun i ↦ (i : ℕ) + 1 / 2
    let corridorPos : Fin 2 → ℝ := fun i ↦ 2 * (i : ℕ)
    totalFeederLength sitePos corridorPos id = 1 ∧
    totalFeederLength sitePos corridorPos (fun i ↦ 1 - i) = 3 ∧
    totalFeederLength sitePos corridorPos id <
      totalFeederLength sitePos corridorPos (fun i ↦ 1 - i) := by
  intro sitePos corridorPos
  have h1 : totalFeederLength sitePos corridorPos id = 1 := by
    norm_num [sitePos, corridorPos, totalFeederLength_eq_sum_dist, Fin.sum_univ_two, Real.dist_eq]
  have h2 : totalFeederLength sitePos corridorPos (fun i ↦ 1 - i) = 3 := by
    norm_num [sitePos, corridorPos, totalFeederLength_eq_sum_dist, Fin.sum_univ_two, Real.dist_eq]
  exact ⟨h1, h2, by linarith⟩

/-- Witness of strict corridor-vs-direct routing slack on `ℝ` (`Fin 2`): routing between sites at
`1 / 2` and `3 / 2` through corridor vertices at `0` and `2` has length `3`, strictly exceeding
their direct distance `1`. -/
private theorem witness_strict_corridor_routing_slack :
    let sitePos : Fin 2 → ℝ := fun i ↦ (i : ℕ) + 1 / 2
    let corridorPos : Fin 2 → ℝ := fun i ↦ 2 * (i : ℕ)
    ∃ w : (⊤ : SimpleGraph (Fin 2)).Walk (0 : Fin 2) 1,
      dist (sitePos 0) (sitePos 1) <
        feederLength sitePos corridorPos id 0 +
        Walk.metricLength corridorPos w +
        feederLength sitePos corridorPos id 1 := by
  intro sitePos corridorPos
  refine ⟨Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) Walk.nil, ?_⟩
  norm_num [sitePos, corridorPos, Real.dist_eq]

/-- Witness of geodesic tightness on `ℝ` (`Fin 2`): when sites coincide with the corridor vertices
`0` and `2`, the single-edge corridor route achieves equality with the direct distance `2`. -/
private theorem witness_corridor_routing_tight :
    let corridorPos : Fin 2 → ℝ := fun i ↦ 2 * (i : ℕ)
    ∃ w : (⊤ : SimpleGraph (Fin 2)).Walk (0 : Fin 2) 1,
      dist (corridorPos 0) (corridorPos 1) =
        feederLength corridorPos corridorPos id 0 +
        Walk.metricLength corridorPos w +
        feederLength corridorPos corridorPos id 1 := by
  intro corridorPos
  refine ⟨Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) Walk.nil, ?_⟩
  norm_num [corridorPos, Real.dist_eq]

/-- Positive and negative connectivity witnesses for `corridorSpokeGraph` on `Fin 2`: connected on
the complete corridor graph `⊤` and disconnected on the empty corridor graph `⊥`. -/
private theorem witness_corridorSpokeGraph_connected_and_not_connected :
    (corridorSpokeGraph (⊤ : SimpleGraph (Fin 2)) id).Connected ∧
    ¬ (corridorSpokeGraph (⊥ : SimpleGraph (Fin 2)) id).Connected := by
  constructor
  · exact corridorSpokeGraph_connected_of_connected _root_.SimpleGraph.connected_top id
  · rw [corridorSpokeGraph_connected_iff]
    intro h
    obtain ⟨w⟩ := h (0 : Fin 2) 1
    cases w with
    | cons hadj _ => exact hadj

end Witnesses

end PaperLib.SimpleGraph
