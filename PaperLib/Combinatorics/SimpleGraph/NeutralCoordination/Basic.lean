/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.Partition.Finpartition

/-!
# Neutral Coordination Games, Equilibrium Partitions, and Indecomposable Graphs

This module develops the foundational theory of neutral coordination games on simple graphs
`SimpleGraph V`, their pure-strategy Nash equilibria, induced fiber partitions, equilibrium
partitions, and indecomposable graphs:

1. **Coordination payoffs, best responses, Nash equilibria, and consensus profiles**:
   `PaperLib.SimpleGraph.coordPayoff`, `PaperLib.SimpleGraph.bestResponseSet`,
   `PaperLib.SimpleGraph.bestResponseFinset`, `PaperLib.SimpleGraph.IsCoordNashEquilibrium`, and
   `PaperLib.SimpleGraph.IsConsensusProfile`, together with degree bounds, total payoff
   conservation, graph-isomorphism equivariance, injective color relabeling, nonemptiness of
   best-response sets, consensus equilibrium sufficiency, and the deterministic
   $\varepsilon$-inertia best-response fixed-point characterization.
2. **Fiber partitions, equilibrium partitions, and indecomposable graphs**:
   `PaperLib.SimpleGraph.fiberPartition`, `PaperLib.SimpleGraph.IsEquilibriumPartition`,
   `PaperLib.SimpleGraph.Iso.part_mapFinpartition_apply`, and
   `PaperLib.SimpleGraph.IsIndecomposable`, including the intrinsic part-coloring and
   neighbor-count characterizations, `DecidablePred`/`Decidable` instances on finite graphs,
   graph-isomorphism invariance, and decomposability of disconnected graphs.
3. **Structural partition lemmas and complete / almost-complete graphs**:
   absence of singleton parts under positive minimum degree or nontrivial connectivity,
   stability of equilibrium partitions under edge-closed refinements, single-part and simultaneous
   connected-component refinements (`PaperLib.SimpleGraph.refinePartConnected` and
   `PaperLib.SimpleGraph.connectedPartRefinement`), and indecomposability of complete graphs `⊤`
   and almost-complete graphs `PaperLib.SimpleGraph.topMinusEdge` (and all $n$-vertex graphs with
   at least $\binom{n}{2} - 1$ edges for $n \ge 3$), alongside sharpness witnesses.

## Main definitions

- `PaperLib.SimpleGraph.coordPayoff`: coordination payoff of a strategy at a vertex.
- `PaperLib.SimpleGraph.bestResponseSet`, `PaperLib.SimpleGraph.bestResponseFinset`:
  best-response correspondence at a vertex (as a `Set` and as a `Finset`).
- `PaperLib.SimpleGraph.IsCoordNashEquilibrium`: pure-strategy Nash equilibrium of a neutral
  coordination game.
- `PaperLib.SimpleGraph.IsConsensusProfile`: constant (consensus) strategy profile.
- `PaperLib.SimpleGraph.fiberPartition`: finite partition of `Finset.univ` into nonempty color
  fibers.
- `PaperLib.SimpleGraph.IsEquilibriumPartition`: vertex partition induced by a coordination Nash
  equilibrium.
- `PaperLib.SimpleGraph.IsIndecomposable`: finite simple graph whose only equilibrium partition
  is the trivial partition `⊤`.
- `PaperLib.SimpleGraph.induceReachableSetoid`, `PaperLib.SimpleGraph.componentFinpartition`,
  `PaperLib.SimpleGraph.refinePartConnected`, `PaperLib.SimpleGraph.connectedPartRefinement`:
  connected-component partitions and refinements of equilibrium partitions.
- `PaperLib.SimpleGraph.topMinusEdge`: almost-complete graph obtained from `⊤` by deleting a
  single unordered pair.

## Main results

- `PaperLib.SimpleGraph.coordPayoff_le_degree`,
  `PaperLib.SimpleGraph.sum_coordPayoff_eq_degree`,
  `PaperLib.SimpleGraph.coordPayoff_congr_adj`,
  `PaperLib.SimpleGraph.coordPayoff_comp_injective`,
  `PaperLib.SimpleGraph.Iso.coordPayoff_apply`
- `PaperLib.SimpleGraph.bestResponseSet_nonempty`,
  `PaperLib.SimpleGraph.bestResponseFinset_nonempty`,
  `PaperLib.SimpleGraph.isCoordNashEquilibrium_const`,
  `PaperLib.SimpleGraph.isCoordNashEquilibrium_comp_injective_iff`,
  `PaperLib.SimpleGraph.isCoordNashEquilibrium_comp_injective`,
  `PaperLib.SimpleGraph.Iso.isCoordNashEquilibrium_iff`,
  `PaperLib.SimpleGraph.isDeterministicFixedPoint_iff_isCoordNashEquilibrium`,
  `PaperLib.SimpleGraph.isConsensusProfile_iff_exists_const`,
  `PaperLib.SimpleGraph.IsConsensusProfile.isCoordNashEquilibrium`
- `PaperLib.SimpleGraph.mem_part_fiberPartition_iff`,
  `PaperLib.SimpleGraph.part_fiberPartition_eq_filter`,
  `PaperLib.SimpleGraph.fiberPartition_part_self`,
  `PaperLib.SimpleGraph.fiberPartition_comp_injective`
- `PaperLib.SimpleGraph.isEquilibriumPartition_iff_part`,
  `PaperLib.SimpleGraph.isEquilibriumPartition_iff_forall_parts`,
  `PaperLib.SimpleGraph.isEquilibriumPartition_top`,
  `PaperLib.SimpleGraph.Iso.part_mapFinpartition_apply`,
  `PaperLib.SimpleGraph.Iso.isEquilibriumPartition_iff`
- `PaperLib.SimpleGraph.isIndecomposable_iff_unique`,
  `PaperLib.SimpleGraph.Iso.isIndecomposable_iff`,
  `PaperLib.SimpleGraph.not_isIndecomposable_of_not_connected`
- `PaperLib.SimpleGraph.card_part_ne_one_of_minDegree_pos`,
  `PaperLib.SimpleGraph.card_part_ne_one_of_connected`,
  `PaperLib.SimpleGraph.isEquilibriumPartition_of_edgeClosed_refinement`,
  `PaperLib.SimpleGraph.isConnected_induce_of_mem_componentFinpartition`,
  `PaperLib.SimpleGraph.isEquilibriumPartition_refinePartConnected`,
  `PaperLib.SimpleGraph.isEquilibriumPartition_connectedPartRefinement`,
  `PaperLib.SimpleGraph.isConnected_induce_of_mem_connectedPartRefinement`
- `PaperLib.SimpleGraph.isIndecomposable_top`,
  `PaperLib.SimpleGraph.isIndecomposable_topMinusEdge`,
  `PaperLib.SimpleGraph.isIndecomposable_of_choose_two_sub_one_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.not_isIndecomposable_bot_fin_two`

## References

- H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993), no. 1, 57–84,
  doi:10.2307/2951778.
- E. Goles and J. Olivos, *Periodic behaviour of generalized threshold functions*, Discrete
  Mathematics 30 (1980), no. 2, 187–189, doi:10.1016/0012-365x(80)90121-1.
- R. Diestel, *Graph Theory*, 5th ed., Springer, Berlin, 2017, doi:10.1007/978-3-662-53622-3.
- B. Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press, Cambridge, 2001,
  doi:10.1017/cbo9780511814068.

## Tags

coordination game, Nash equilibrium, equilibrium partition, indecomposable graph, simple graph
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Payoffs, Best Responses, Nash Equilibria, and Consensus -/

section PayoffAndNash

variable {V W C D : Type*}

/-- The coordination payoff of color `c` at vertex `v` under color profile `u` in `G`, defined as
the number of neighbors of `v` assigned color `c`. -/
def coordPayoff (G : SimpleGraph V) (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [DecidableEq C] : ℕ :=
  #((G.neighborFinset v).filter (fun x ↦ u x = c))

/-- Definitional expansion of `PaperLib.SimpleGraph.coordPayoff`. -/
lemma coordPayoff_def (G : SimpleGraph V) (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [DecidableEq C] :
    coordPayoff G u v c = #((G.neighborFinset v).filter (fun x ↦ u x = c)) := by
  unfold coordPayoff
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.coordPayoff` as the cardinality of a filtered neighbor
finset. -/
@[grind =]
theorem coordPayoff_eq_card_filter (G : SimpleGraph V) (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [DecidableEq C] :
    coordPayoff G u v c = #((G.neighborFinset v).filter (fun x ↦ u x = c)) := by
  unfold coordPayoff
  rfl

/-- The coordination payoff of any color at `v` is bounded above by the degree of `v`. -/
theorem coordPayoff_le_degree (G : SimpleGraph V) (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [DecidableEq C] :
    coordPayoff G u v c ≤ G.degree v := by
  rw [coordPayoff_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- Summing coordination payoffs at vertex `v` over all colors in a finite palette equals the
degree of `v`. -/
theorem sum_coordPayoff_eq_degree (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [Fintype C] [DecidableEq C] :
    ∑ c : C, coordPayoff G u v c = G.degree v := by
  have hsum : ∑ c : C, coordPayoff G u v c =
      ∑ c ∈ (G.neighborFinset v).image u,
        #((G.neighborFinset v).filter (fun x ↦ u x = c)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
    rw [coordPayoff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hux
    exact hc (Finset.mem_image.mpr ⟨x, hx, hux⟩)
  calc ∑ c : C, coordPayoff G u v c
      = ∑ c ∈ (G.neighborFinset v).image u,
          #((G.neighborFinset v).filter (fun x ↦ u x = c)) := hsum
    _ = ∑ c ∈ (G.neighborFinset v).image u,
          #((G.neighborFinset v).filter (fun x ↦ u x = c)) • (1 : ℕ) := by simp
    _ = ∑ _ ∈ G.neighborFinset v, (1 : ℕ) :=
          (Finset.sum_comp (fun _ : C ↦ 1) u (s := G.neighborFinset v)).symm
    _ = #(G.neighborFinset v) := by simp
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- Coordination payoff at `v` depends only on the adjacency relation at `v`. -/
theorem coordPayoff_congr_adj {G H : SimpleGraph V} (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet v)] [DecidableEq C]
    (h : ∀ x : V, G.Adj v x ↔ H.Adj v x) :
    coordPayoff G u v c = coordPayoff H u v c := by
  simp only [coordPayoff_def]
  congr 1
  ext x
  simp [h x]

/-- Graph isomorphisms preserve coordination payoffs under transport of vertex profiles. -/
theorem Iso.coordPayoff_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] [DecidableEq C] :
    coordPayoff H (u ∘ e.symm) (e v) c = coordPayoff G u v c := by
  simp only [coordPayoff_def]
  have hmap : (H.neighborFinset (e v)).filter (fun y ↦ (u ∘ e.symm) y = c) =
      ((G.neighborFinset v).filter (fun x ↦ u x = c)).map e.toEquiv.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, mem_neighborFinset, Function.comp_apply, Finset.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨hadj, huc⟩
      refine ⟨e.symm y, ⟨?_, huc⟩, e.apply_symm_apply y⟩
      exact e.map_adj_iff.mp (by simpa [e.apply_symm_apply] using hadj)
    · rintro ⟨x, ⟨hadj, huc⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr hadj, by simpa using huc⟩
  rw [hmap, Finset.card_map]

/-- The set of best-response colors for vertex `v` under profile `u` in `G`. -/
@[expose] def bestResponseSet (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [DecidableEq C] : Set C :=
  {c : C | ∀ c' : C, coordPayoff G u v c' ≤ coordPayoff G u v c}

/-- Definitional expansion of `PaperLib.SimpleGraph.bestResponseSet`. -/
lemma bestResponseSet_def (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [DecidableEq C] :
    bestResponseSet G u v = {c : C | ∀ c' : C, coordPayoff G u v c' ≤ coordPayoff G u v c} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.bestResponseSet`. -/
@[grind =]
theorem mem_bestResponseSet_iff (G : SimpleGraph V) (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [DecidableEq C] :
    c ∈ bestResponseSet G u v ↔ ∀ c' : C, coordPayoff G u v c' ≤ coordPayoff G u v c :=
  Iff.rfl

/-- Every vertex has at least one best-response color whenever the color type is nonempty (even
when the color type is infinite). -/
theorem bestResponseSet_nonempty (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [DecidableEq C] [Nonempty C] :
    (bestResponseSet G u v).Nonempty := by
  rcases (G.neighborFinset v).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨c₀⟩ := ‹Nonempty C›
    refine ⟨c₀, fun c' ↦ ?_⟩
    simp [coordPayoff_def, hemp]
  · obtain ⟨x₀, _, hx₀⟩ :=
      Finset.exists_max_image (G.neighborFinset v) (fun x ↦ coordPayoff G u v (u x)) hne
    refine ⟨u x₀, fun c' ↦ ?_⟩
    by_cases hc' : ∃ x ∈ G.neighborFinset v, u x = c'
    · obtain ⟨x, hx, rfl⟩ := hc'
      exact hx₀ x hx
    · push Not at hc'
      have hzero : coordPayoff G u v c' = 0 := by
        rw [coordPayoff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact hc'
      rw [hzero]
      exact Nat.zero_le _

/-- The finite set of best-response colors for vertex `v` under profile `u` in `G` over a finite
color type `C`. -/
def bestResponseFinset (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [Fintype C] [DecidableEq C] : Finset C :=
  Finset.univ.filter (fun c ↦ ∀ c' : C, coordPayoff G u v c' ≤ coordPayoff G u v c)

/-- Definitional expansion of `PaperLib.SimpleGraph.bestResponseFinset`. -/
lemma bestResponseFinset_def (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [Fintype C] [DecidableEq C] :
    bestResponseFinset G u v =
      Finset.univ.filter (fun c ↦ ∀ c' : C, coordPayoff G u v c' ≤ coordPayoff G u v c) := by
  unfold bestResponseFinset
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.bestResponseFinset`. -/
@[grind =]
theorem mem_bestResponseFinset_iff (G : SimpleGraph V) (u : V → C) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [Fintype C] [DecidableEq C] :
    c ∈ bestResponseFinset G u v ↔ ∀ c' : C, coordPayoff G u v c' ≤ coordPayoff G u v c := by
  simp only [bestResponseFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finset of best-response colors at any vertex is nonempty whenever `C` is nonempty. -/
theorem bestResponseFinset_nonempty (G : SimpleGraph V) (u : V → C) (v : V)
    [Fintype (G.neighborSet v)] [Fintype C] [DecidableEq C] [Nonempty C] :
    (bestResponseFinset G u v).Nonempty := by
  obtain ⟨c, hc⟩ := bestResponseSet_nonempty G u v
  exact ⟨c, (mem_bestResponseFinset_iff G u v c).mpr hc⟩

/-- A vertex coloring `u : V → C` is a *coordination Nash equilibrium* of `G` if every vertex
plays a best response to its neighbors' colors. -/
@[expose] def IsCoordNashEquilibrium (G : SimpleGraph V) (u : V → C)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] : Prop :=
  ∀ v : V, u v ∈ bestResponseSet G u v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCoordNashEquilibrium`. -/
lemma isCoordNashEquilibrium_def (G : SimpleGraph V) (u : V → C)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] :
    IsCoordNashEquilibrium G u = (∀ v : V, u v ∈ bestResponseSet G u v) := rfl

/-- Payoff-inequality characterization of `PaperLib.SimpleGraph.IsCoordNashEquilibrium`. -/
@[grind =]
theorem isCoordNashEquilibrium_iff (G : SimpleGraph V) (u : V → C)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] :
    IsCoordNashEquilibrium G u ↔
      ∀ (v : V) (c : C), coordPayoff G u v c ≤ coordPayoff G u v (u v) :=
  Iff.rfl

/-- Every constant color profile is a coordination Nash equilibrium. -/
theorem isCoordNashEquilibrium_const (G : SimpleGraph V) (c : C)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] :
    IsCoordNashEquilibrium G (fun _ : V ↦ c) := by
  intro v c'
  rw [coordPayoff_def, coordPayoff_def, Finset.filter_true_of_mem (fun _ _ ↦ rfl)]
  exact Finset.card_filter_le _ _

/-- Post-composing a profile and target strategy with an injective color relabeling preserves
coordination payoffs. -/
theorem coordPayoff_comp_injective {G : SimpleGraph V} {u : V → C} {f : C → D}
    (hf : Function.Injective f) (v : V) (c : C)
    [Fintype (G.neighborSet v)] [DecidableEq C] [DecidableEq D] :
    coordPayoff G (f ∘ u) v (f c) = coordPayoff G u v c := by
  simp only [coordPayoff_def, Function.comp_apply, hf.eq_iff]

/-- Post-composing a profile with an injective color relabeling preserves and reflects
coordination Nash equilibria. -/
theorem isCoordNashEquilibrium_comp_injective_iff {G : SimpleGraph V} {u : V → C} {f : C → D}
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] [DecidableEq D]
    (hf : Function.Injective f) :
    IsCoordNashEquilibrium G (f ∘ u) ↔ IsCoordNashEquilibrium G u := by
  constructor
  · intro hfu v c
    simpa only [Function.comp_apply, coordPayoff_comp_injective hf] using hfu v (f c)
  · intro hu v d
    rw [Function.comp_apply, coordPayoff_comp_injective hf]
    by_cases hd : ∃ c : C, f c = d
    · obtain ⟨c, rfl⟩ := hd
      rw [coordPayoff_comp_injective hf]
      exact hu v c
    · push Not at hd
      have hzero : coordPayoff G (f ∘ u) v d = 0 := by
        rw [coordPayoff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hfx
        exact hd (u x) hfx
      rw [hzero]
      exact Nat.zero_le _

/-- Post-composing a coordination Nash equilibrium with an injective color relabeling preserves
the equilibrium property. -/
theorem isCoordNashEquilibrium_comp_injective {G : SimpleGraph V} {u : V → C} {f : C → D}
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C] [DecidableEq D]
    (hf : Function.Injective f) (hu : IsCoordNashEquilibrium G u) :
    IsCoordNashEquilibrium G (f ∘ u) :=
  (isCoordNashEquilibrium_comp_injective_iff hf).mpr hu

/-- Graph isomorphisms preserve and reflect coordination Nash equilibria. -/
theorem Iso.isCoordNashEquilibrium_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V → C) [∀ v, Fintype (G.neighborSet v)]
    [∀ w, Fintype (H.neighborSet w)] [DecidableEq C] :
    IsCoordNashEquilibrium H (u ∘ e.symm) ↔ IsCoordNashEquilibrium G u := by
  simp only [PaperLib.SimpleGraph.isCoordNashEquilibrium_iff]
  constructor
  · intro hH v c
    have h1 := hH (e v) c
    rw [Iso.coordPayoff_apply e, Function.comp_apply, e.symm_apply_apply,
      Iso.coordPayoff_apply e] at h1
    exact h1
  · intro hG w c
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [Iso.coordPayoff_apply e, Function.comp_apply, e.symm_apply_apply,
      Iso.coordPayoff_apply e]
    exact hG v c

/-- Deterministic $\varepsilon$-inertia fixed-point characterization: for any update profile `u'`
that retains `u v` whenever `u v` is already a best response and otherwise selects a best
response, `u'` is a fixed point (`u' = u`) if and only if `u` is a coordination Nash
equilibrium. -/
theorem isDeterministicFixedPoint_iff_isCoordNashEquilibrium (G : SimpleGraph V) (u u' : V → C)
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C]
    (hstep : ∀ v : V, (u v ∈ bestResponseSet G u v → u' v = u v) ∧
      u' v ∈ bestResponseSet G u v) :
    u' = u ↔ IsCoordNashEquilibrium G u := by
  refine ⟨fun heq v ↦ ?_, fun hne ↦ funext fun v ↦ (hstep v).1 (hne v)⟩
  rw [← congrFun heq v]
  exact (hstep v).2

/-- A color profile `u : V → C` is a *consensus profile* if all vertices receive the same color. -/
@[expose] def IsConsensusProfile (u : V → C) : Prop :=
  ∀ x y : V, u x = u y

/-- Definitional expansion of `PaperLib.SimpleGraph.IsConsensusProfile`. -/
lemma isConsensusProfile_def (u : V → C) :
    IsConsensusProfile u = (∀ x y : V, u x = u y) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsConsensusProfile`. -/
@[grind =]
theorem isConsensusProfile_iff (u : V → C) :
    IsConsensusProfile u ↔ ∀ x y : V, u x = u y :=
  Iff.rfl

/-- Every constant color profile is a consensus profile. -/
theorem isConsensusProfile_const (c : C) :
    IsConsensusProfile (fun _ : V ↦ c) :=
  fun _ _ ↦ rfl

/-- Over a nonempty vertex type, a profile is a consensus profile if and only if it is constant. -/
theorem isConsensusProfile_iff_exists_const (u : V → C) [Nonempty V] :
    IsConsensusProfile u ↔ ∃ c : C, u = fun _ ↦ c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨u v₀, funext fun x ↦ h x v₀⟩
  · rintro ⟨c, rfl⟩
    exact isConsensusProfile_const c

/-- Every consensus profile is a coordination Nash equilibrium on any locally finite graph. -/
theorem IsConsensusProfile.isCoordNashEquilibrium {G : SimpleGraph V} {u : V → C}
    [∀ v, Fintype (G.neighborSet v)] [DecidableEq C]
    (hu : IsConsensusProfile u) : IsCoordNashEquilibrium G u := by
  intro v c'
  rw [coordPayoff_def, coordPayoff_def]
  have htrue : (G.neighborFinset v).filter (fun x ↦ u x = u v) = G.neighborFinset v :=
    Finset.filter_true_of_mem fun x _ ↦ hu x v
  rw [htrue]
  exact Finset.card_filter_le _ _

end PayoffAndNash

/-! ### 2. Fiber Partitions, Equilibrium Partitions, and Indecomposable Graphs -/

section PartitionsAndIndecomposability

variable {V W C D : Type*}

private lemma finpartition_eq_of_part_eq [Fintype V] [DecidableEq V]
    {P₁ P₂ : Finpartition (Finset.univ : Finset V)} (h : ∀ v : V, P₁.part v = P₂.part v) :
    P₁ = P₂ := by
  ext q
  constructor
  · intro hq
    obtain ⟨v, hv⟩ := P₁.nonempty_of_mem_parts hq
    rw [← P₁.part_eq_of_mem hq hv, h v]
    exact P₂.part_mem.mpr (Finset.mem_univ v)
  · intro hq
    obtain ⟨v, hv⟩ := P₂.nonempty_of_mem_parts hq
    rw [← P₂.part_eq_of_mem hq hv, ← h v]
    exact P₁.part_mem.mpr (Finset.mem_univ v)

private lemma part_top_eq_univ [Fintype V] [DecidableEq V] (u : V) :
    (⊤ : Finpartition (Finset.univ : Finset V)).part u = Finset.univ :=
  Finset.mem_singleton.mp
    (Finpartition.parts_top_subset _
      ((⊤ : Finpartition (Finset.univ : Finset V)).part_mem.mpr (Finset.mem_univ u)))

private lemma finpartition_eq_top_of_univ_mem [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (huniv : Finset.univ ∈ P.parts) :
    P = ⊤ := by
  refine le_antisymm le_top fun q hq ↦ ?_
  have hq_eq : q = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hq)
  exact ⟨Finset.univ, huniv, hq_eq.le⟩

/-- The finite partition of `Finset.univ` into the nonempty fibers of `u : V → C`. -/
noncomputable def fiberPartition [Fintype V] [DecidableEq V] (u : V → C) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker u) Finset.univ

/-- Characterization of `PaperLib.SimpleGraph.fiberPartition` via `Finpartition.ofSetSetoid`. -/
theorem fiberPartition_eq_ofSetSetoid [Fintype V] [DecidableEq V] (u : V → C)
    [DecidableRel (Setoid.ker u).r] :
    fiberPartition u = Finpartition.ofSetSetoid (Setoid.ker u) Finset.univ := by
  unfold fiberPartition
  convert rfl

/-- Membership in the fiber part containing `v` characterizes equal colors. -/
@[simp, grind =]
theorem mem_part_fiberPartition_iff [Fintype V] [DecidableEq V] (u : V → C) (v x : V) :
    x ∈ (fiberPartition u).part v ↔ u v = u x := by
  simp [fiberPartition, Finpartition.mem_part_ofSetSetoid_iff_rel]

/-- Explicit filter expression for the part of `fiberPartition u` containing `v`. -/
theorem part_fiberPartition_eq_filter [Fintype V] [DecidableEq V] [DecidableEq C]
    (u : V → C) (v : V) :
    (fiberPartition u).part v = Finset.univ.filter (fun x ↦ u x = u v) := by
  ext x
  simp [mem_part_fiberPartition_iff, eq_comm]

/-- Taking the fiber partition of `P.part` recovers `P`. -/
@[simp]
theorem fiberPartition_part_self [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    fiberPartition P.part = P := by
  refine finpartition_eq_of_part_eq fun v ↦ ?_
  ext x
  rw [mem_part_fiberPartition_iff,
    P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ v), eq_comm]

/-- Post-composing a profile with an injective map leaves its fiber partition unchanged. -/
theorem fiberPartition_comp_injective [Fintype V] [DecidableEq V] (u : V → C)
    {f : C → D} (hf : Function.Injective f) :
    fiberPartition (f ∘ u) = fiberPartition u := by
  refine finpartition_eq_of_part_eq fun v ↦ ?_
  ext x
  simp [mem_part_fiberPartition_iff, hf.eq_iff]

/-- A finite vertex partition `P` of `G` is an *equilibrium partition* if it arises as the fiber
partition of some coordination Nash equilibrium of `G`. -/
@[expose] def IsEquilibriumPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∃ (C : Type) (_ : DecidableEq C) (u : V → C),
    IsCoordNashEquilibrium G u ∧ fiberPartition u = P

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEquilibriumPartition`. -/
lemma isEquilibriumPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    IsEquilibriumPartition G P =
      (∃ (C : Type) (_ : DecidableEq C) (u : V → C),
        IsCoordNashEquilibrium G u ∧ fiberPartition u = P) := rfl

/-- A partition `P` is an equilibrium partition of `G` if and only if the canonical part-assignment
map `P.part : V → Finset V` is a coordination Nash equilibrium of `G`. -/
theorem isEquilibriumPartition_iff_part [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)} :
    IsEquilibriumPartition G P ↔ IsCoordNashEquilibrium G P.part := by
  constructor
  · rintro ⟨C, _, u, hu, rfl⟩ v q
    by_cases hq : q ∈ (fiberPartition u).parts
    · obtain ⟨w, hw⟩ := (fiberPartition u).nonempty_of_mem_parts hq
      have hq_eq : q = (fiberPartition u).part w :=
        ((fiberPartition u).part_eq_of_mem hq hw).symm
      rw [hq_eq]
      have hpay_w : coordPayoff G (fiberPartition u).part v ((fiberPartition u).part w) =
          coordPayoff G u v (u w) := by
        simp only [coordPayoff_def]
        congr 1
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
        intro _
        rw [← (fiberPartition u).mem_part_iff_part_eq_part (Finset.mem_univ x)
          (Finset.mem_univ w), mem_part_fiberPartition_iff, eq_comm]
      have hpay_v : coordPayoff G (fiberPartition u).part v ((fiberPartition u).part v) =
          coordPayoff G u v (u v) := by
        simp only [coordPayoff_def]
        congr 1
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
        intro _
        rw [← (fiberPartition u).mem_part_iff_part_eq_part (Finset.mem_univ x)
          (Finset.mem_univ v), mem_part_fiberPartition_iff, eq_comm]
      rw [hpay_w, hpay_v]
      exact hu v (u w)
    · have hzero : coordPayoff G (fiberPartition u).part v q = 0 := by
        rw [coordPayoff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hq (hx ▸ (fiberPartition u).part_mem.mpr (Finset.mem_univ x))
      rw [hzero]
      exact Nat.zero_le _
  · intro hpart
    let e : {q : Finset V // q ∈ P.parts} ≃ Fin #P.parts := P.parts.equivFin
    let u : V → Fin #P.parts := fun v ↦ e ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
    have hu_eq : ∀ x y : V, u x = u y ↔ P.part x = P.part y := by
      intro x y
      simp only [u, e.injective.eq_iff, Subtype.mk.injEq]
    have hfib : fiberPartition u = P := by
      refine finpartition_eq_of_part_eq fun v ↦ ?_
      ext x
      rw [mem_part_fiberPartition_iff, hu_eq,
        P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ v), eq_comm]
    refine ⟨Fin #P.parts, inferInstance, u, fun v c ↦ ?_, hfib⟩
    obtain ⟨⟨q, hq⟩, rfl⟩ := e.surjective c
    have hc_pay : coordPayoff G u v (e ⟨q, hq⟩) = coordPayoff G P.part v q := by
      simp only [coordPayoff_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
      intro _
      simp only [u, e.injective.eq_iff, Subtype.mk.injEq]
    have hv_pay : coordPayoff G u v (u v) = coordPayoff G P.part v (P.part v) := by
      simp only [coordPayoff_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
      intro _
      exact hu_eq x v
    rw [hc_pay, hv_pay]
    exact hpart v q

/-- Neighbor-count characterization of equilibrium partitions: `P` is an equilibrium partition of
`G` if and only if every vertex has at least as many neighbors in its own part as in any other
part of `P`. -/
theorem isEquilibriumPartition_iff_forall_parts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)} :
    IsEquilibriumPartition G P ↔
      ∀ v : V, ∀ q ∈ P.parts,
        #((G.neighborFinset v).filter (· ∈ q)) ≤ #((G.neighborFinset v).filter (· ∈ P.part v)) := by
  rw [isEquilibriumPartition_iff_part, isCoordNashEquilibrium_iff]
  have hpart_self : ∀ v : V,
      coordPayoff G P.part v (P.part v) = #((G.neighborFinset v).filter (· ∈ P.part v)) := by
    intro v
    simp only [coordPayoff_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
    intro _
    exact (P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ v)).symm
  constructor
  · intro h v q hq
    have hq_pay : coordPayoff G P.part v q = #((G.neighborFinset v).filter (· ∈ q)) := by
      simp only [coordPayoff_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
      intro _
      exact P.part_eq_iff_mem hq
    rw [← hq_pay, ← hpart_self v]
    exact h v q
  · intro h v q
    by_cases hq : q ∈ P.parts
    · have hq_pay : coordPayoff G P.part v q = #((G.neighborFinset v).filter (· ∈ q)) := by
        simp only [coordPayoff_def]
        congr 1
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
        intro _
        exact P.part_eq_iff_mem hq
      rw [hq_pay, hpart_self v]
      exact h v q hq
    · have hzero : coordPayoff G P.part v q = 0 := by
        rw [coordPayoff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hq (hx ▸ P.part_mem.mpr (Finset.mem_univ x))
      rw [hzero]
      exact Nat.zero_le _

instance instDecidablePredIsEquilibriumPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    DecidablePred (IsEquilibriumPartition G) :=
  fun _ ↦ decidable_of_iff' _ isEquilibriumPartition_iff_forall_parts

private lemma isEquilibriumPartition_of_eq [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (h : G = H) (hP : IsEquilibriumPartition G P) :
    IsEquilibriumPartition H P := by
  rw [isEquilibriumPartition_iff_part] at hP ⊢
  intro v q
  rw [← coordPayoff_congr_adj (G := G) (H := H) P.part v q (fun x ↦ by rw [h]),
    ← coordPayoff_congr_adj (G := G) (H := H) P.part v (P.part v) (fun x ↦ by rw [h])]
  exact hP v q

/-- The trivial one-part partition `⊤` is always an equilibrium partition. -/
theorem isEquilibriumPartition_top [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsEquilibriumPartition G ⊤ := by
  refine ⟨Unit, inferInstance, fun _ ↦ (), isCoordNashEquilibrium_const G (), ?_⟩
  refine le_antisymm le_top fun q hq ↦ ?_
  have hq_eq : q = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hq)
  obtain ⟨v, _⟩ := (⊤ : Finpartition (Finset.univ : Finset V)).nonempty_of_mem_parts hq
  refine ⟨(fiberPartition (fun _ : V ↦ ())).part v,
    (fiberPartition (fun _ : V ↦ ())).part_mem.mpr (Finset.mem_univ v), ?_⟩
  rw [hq_eq]
  intro x _
  simp

/-- The part of `e.mapFinpartition P` containing `e v` is the image of `P.part v` under `e`. -/
theorem Iso.part_mapFinpartition_apply [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    (e.mapFinpartition P).part (e v) = (P.part v).map e.toEquiv.toEmbedding := by
  apply (e.mapFinpartition P).part_eq_of_mem
  · rw [e.parts_mapFinpartition, Finset.mem_map]
    exact ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v), rfl⟩
  · exact Finset.mem_map.mpr ⟨v, P.mem_part (Finset.mem_univ v), rfl⟩

/-- Graph isomorphisms preserve and reflect equilibrium partitions. -/
theorem Iso.isEquilibriumPartition_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (P : Finpartition (Finset.univ : Finset V)) :
    IsEquilibriumPartition H (e.mapFinpartition P) ↔ IsEquilibriumPartition G P := by
  rw [isEquilibriumPartition_iff_forall_parts, isEquilibriumPartition_iff_forall_parts]
  have hcard : ∀ (v : V) (q : Finset V),
      #((H.neighborFinset (e v)).filter (· ∈ q.map e.toEquiv.toEmbedding)) =
        #((G.neighborFinset v).filter (· ∈ q)) := by
    intro v q
    have hmap : (H.neighborFinset (e v)).filter (· ∈ q.map e.toEquiv.toEmbedding) =
        ((G.neighborFinset v).filter (· ∈ q)).map e.toEquiv.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨hadj, x, hxq, rfl⟩
        exact ⟨x, ⟨e.map_adj_iff.mp hadj, hxq⟩, rfl⟩
      · rintro ⟨x, ⟨hadj, hxq⟩, rfl⟩
        exact ⟨e.map_adj_iff.mpr hadj, x, hxq, rfl⟩
    rw [hmap, Finset.card_map]
  constructor
  · intro hH v q hq
    have h1 := hH (e v) (q.map e.toEquiv.toEmbedding)
      (by rw [e.parts_mapFinpartition, Finset.mem_map]; exact ⟨q, hq, rfl⟩)
    rw [Iso.part_mapFinpartition_apply e P v, hcard v q, hcard v (P.part v)] at h1
    exact h1
  · intro hG w q' hq'
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [e.parts_mapFinpartition, Finset.mem_map] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    change #((H.neighborFinset (e v)).filter (· ∈ q.map e.toEquiv.toEmbedding)) ≤
      #((H.neighborFinset (e v)).filter (· ∈ (e.mapFinpartition P).part (e v)))
    rw [Iso.part_mapFinpartition_apply e P v, hcard v q, hcard v (P.part v)]
    exact hG v q hq

/-- A finite simple graph `G` is *indecomposable* if the trivial partition `⊤` is its only
equilibrium partition. -/
@[expose] def IsIndecomposable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ P : Finpartition (Finset.univ : Finset V), IsEquilibriumPartition G P → P = ⊤

/-- Definitional expansion of `PaperLib.SimpleGraph.IsIndecomposable`. -/
lemma isIndecomposable_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIndecomposable G =
      (∀ P : Finpartition (Finset.univ : Finset V), IsEquilibriumPartition G P → P = ⊤) := rfl

/-- `G` is indecomposable if and only if it admits a unique equilibrium partition. -/
theorem isIndecomposable_iff_unique [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIndecomposable G ↔
      ∃! P : Finpartition (Finset.univ : Finset V), IsEquilibriumPartition G P := by
  refine ⟨fun h ↦ ⟨⊤, isEquilibriumPartition_top G, h⟩, ?_⟩
  rintro ⟨P₀, _, huniq⟩ P hP
  exact (huniq P hP).trans (huniq ⊤ (isEquilibriumPartition_top G)).symm

instance instDecidableIsIndecomposable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Decidable (IsIndecomposable G) :=
  inferInstanceAs
    (Decidable (∀ P : Finpartition (Finset.univ : Finset V), IsEquilibriumPartition G P → P = ⊤))

private lemma symm_mapFinpartition_mapFinpartition [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (P : Finpartition (Finset.univ : Finset V)) :
    e.symm.mapFinpartition (e.mapFinpartition P) = P :=
  e.symm_mapFinpartition P

/-- Graph isomorphisms preserve and reflect indecomposability. -/
theorem Iso.isIndecomposable_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsIndecomposable H ↔ IsIndecomposable G := by
  have hmap_top : e.mapFinpartition (⊤ : Finpartition (Finset.univ : Finset V)) = ⊤ := by
    apply le_antisymm le_top
    intro q hq
    have hq_eq : q = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hq)
    obtain ⟨w, _⟩ := (⊤ : Finpartition (Finset.univ : Finset W)).nonempty_of_mem_parts hq
    obtain ⟨v, rfl⟩ := e.surjective w
    refine ⟨(e.mapFinpartition ⊤).part (e v),
      (e.mapFinpartition ⊤).part_mem.mpr (Finset.mem_univ (e v)), ?_⟩
    rw [hq_eq, Iso.part_mapFinpartition_apply e, part_top_eq_univ v]
    intro y _
    obtain ⟨x, rfl⟩ := e.surjective y
    exact Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩
  constructor
  · intro hH P hP
    have h1 := hH (e.mapFinpartition P) ((Iso.isEquilibriumPartition_iff e P).mpr hP)
    have h2 := congrArg e.symm.mapFinpartition h1
    have h3 := congrArg e.symm.mapFinpartition hmap_top
    rw [symm_mapFinpartition_mapFinpartition e ⊤] at h3
    rw [symm_mapFinpartition_mapFinpartition e P, ← h3] at h2
    exact h2
  · intro hG Q hQ
    have h1 := hG (e.symm.mapFinpartition Q) ((Iso.isEquilibriumPartition_iff e.symm Q).mpr hQ)
    have h2 := congrArg e.mapFinpartition h1
    have hsymm' : e.mapFinpartition (e.symm.mapFinpartition Q) = Q := by
      have h3 := symm_mapFinpartition_mapFinpartition e.symm Q
      have he : e.symm.symm = e := RelIso.ext fun _ ↦ rfl
      rwa [he] at h3
    rwa [hsymm', hmap_top] at h2

/-- A disconnected nonempty finite graph is never indecomposable, as its connected components form
a nontrivial equilibrium partition. -/
theorem not_isIndecomposable_of_not_connected [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnc : ¬ G.Connected) :
    ¬ IsIndecomposable G := by
  intro hind
  have hnpc : ¬ G.Preconnected := fun hpc ↦ hnc ⟨hpc⟩
  simp only [Preconnected, not_forall] at hnpc
  obtain ⟨u, v, huv⟩ := hnpc
  let P := fiberPartition G.connectedComponentMk
  have hP : IsEquilibriumPartition G P := by
    rw [isEquilibriumPartition_iff_part]
    intro x q
    rw [coordPayoff_def, coordPayoff_def]
    have htrue : (G.neighborFinset x).filter (fun y ↦ P.part y = P.part x) =
        G.neighborFinset x := by
      refine Finset.filter_true_of_mem fun y hy ↦ ?_
      rw [mem_neighborFinset] at hy
      have hmk : G.connectedComponentMk x = G.connectedComponentMk y :=
        ConnectedComponent.connectedComponentMk_eq_of_adj hy
      have hymem : y ∈ P.part x := (mem_part_fiberPartition_iff G.connectedComponentMk x y).mpr hmk
      exact P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hymem
    rw [htrue]
    exact Finset.card_filter_le _ _
  have htop : P = ⊤ := hind P hP
  have hv_mem : v ∈ P.part u := by
    rw [htop, part_top_eq_univ u]
    exact Finset.mem_univ v
  rw [mem_part_fiberPartition_iff, ConnectedComponent.eq] at hv_mem
  exact huv hv_mem

end PartitionsAndIndecomposability

/-! ### 3. Structural Partition Lemmas and Complete / Almost-Complete Graphs -/

section StructuralAndComplete

variable {V : Type*}

/-- In any equilibrium partition of a finite graph with positive minimum degree, no part is a
singleton. -/
theorem card_part_ne_one_of_minDegree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : 0 < G.minDegree)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsEquilibriumPartition G P) :
    ∀ q ∈ P.parts, q.card ≠ 1 := by
  intro q hq hcard
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  have hv_part : P.part v = {v} := P.part_eq_of_mem hq (Finset.mem_singleton_self v)
  have hself_zero : #((G.neighborFinset v).filter (· ∈ P.part v)) = 0 := by
    rw [hv_part, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxv
    rw [mem_neighborFinset] at hx
    rw [Finset.mem_singleton] at hxv
    exact G.ne_of_adj hx hxv.symm
  have hdeg_v : 0 < G.degree v := lt_of_lt_of_le hdeg (G.minDegree_le_degree v)
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_v
  obtain ⟨w, hw⟩ := hdeg_v
  have hle := isEquilibriumPartition_iff_forall_parts.mp hP v (P.part w)
    (P.part_mem.mpr (Finset.mem_univ w))
  rw [hself_zero, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle
  exact hle hw (P.mem_part (Finset.mem_univ w))

/-- In any equilibrium partition of a connected finite graph on at least two vertices, no part is a
singleton. -/
theorem card_part_ne_one_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 1 < Fintype.card V) {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsEquilibriumPartition G P) :
    ∀ q ∈ P.parts, q.card ≠ 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact card_part_ne_one_of_minDegree_pos hconn.preconnected.minDegree_pos_of_nontrivial hP

/-- Any refinement `P' ≤ P` that splits no internal edges of `P` preserves the equilibrium
partition property. -/
theorem isEquilibriumPartition_of_edgeClosed_refinement [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P P' : Finpartition (Finset.univ : Finset V)} (hle : P' ≤ P)
    (hclosed : ∀ u v : V, G.Adj u v → P.part u = P.part v → P'.part u = P'.part v)
    (hP : IsEquilibriumPartition G P) :
    IsEquilibriumPartition G P' := by
  have hpart_sub : ∀ x : V, P'.part x ⊆ P.part x := by
    intro x
    obtain ⟨c, hc, hsub⟩ := hle (P'.part_mem.mpr (Finset.mem_univ x))
    have hx_c : x ∈ c := hsub (P'.mem_part (Finset.mem_univ x))
    rwa [P.part_eq_of_mem hc hx_c]
  rw [isEquilibriumPartition_iff_forall_parts] at hP ⊢
  intro v q' hq'
  obtain ⟨q, hq, hq'_sub⟩ := hle hq'
  have hself_eq : (G.neighborFinset v).filter (· ∈ P'.part v) =
      (G.neighborFinset v).filter (· ∈ P.part v) := by
    ext x
    simp only [Finset.mem_filter, mem_neighborFinset, and_congr_right_iff]
    intro hadj
    constructor
    · intro hx
      exact hpart_sub v hx
    · intro hx
      have hpart_eq : P.part v = P.part x :=
        ((P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ v)).mp hx).symm
      exact (P'.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ v)).mpr
        (hclosed v x hadj hpart_eq).symm
  rw [hself_eq]
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (hP v q hq)
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hq'_sub hx.2⟩

/-- Equivalence relation on `V` identifying vertices of `S` that lie in the same connected
component of `G.induce (S : Set V)`, and identifying vertices outside `S` only with themselves. -/
@[expose] def induceReachableSetoid (G : SimpleGraph V) (S : Finset V) : Setoid V where
  r x y :=
    (∃ (hx : x ∈ S) (hy : y ∈ S), (G.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (x ∉ S ∧ x = y)
  iseqv :=
    { refl := fun x ↦ by
        classical
        by_cases hx : x ∈ S
        · exact Or.inl ⟨hx, hx, Reachable.refl _⟩
        · exact Or.inr ⟨hx, rfl⟩
      symm := by
        rintro x y (⟨hx, hy, h⟩ | ⟨hx, rfl⟩)
        · exact Or.inl ⟨hy, hx, h.symm⟩
        · exact Or.inr ⟨hx, rfl⟩
      trans := by
        rintro x y z (⟨hx, hy, hxy⟩ | ⟨hx, rfl⟩) (⟨hy', hz, hyz⟩ | ⟨hy_not, rfl⟩)
        · exact Or.inl ⟨hx, hz, hxy.trans hyz⟩
        · exact absurd hy hy_not
        · exact absurd hy' hx
        · exact Or.inr ⟨hx, rfl⟩ }

/-- Partition of a vertex subset `S : Finset V` into the vertex sets of the connected components
of the induced subgraph `G.induce (S : Set V)`. -/
noncomputable def componentFinpartition (G : SimpleGraph V) (S : Finset V) [DecidableEq V] :
    Finpartition S := by
  classical
  exact Finpartition.ofSetSetoid (induceReachableSetoid G S) S

/-- Characterization of `PaperLib.SimpleGraph.componentFinpartition` via
`Finpartition.ofSetSetoid`. -/
theorem componentFinpartition_eq_ofSetSetoid (G : SimpleGraph V) (S : Finset V) [DecidableEq V]
    [DecidableRel (induceReachableSetoid G S).r] :
    componentFinpartition G S = Finpartition.ofSetSetoid (induceReachableSetoid G S) S := by
  unfold componentFinpartition
  convert rfl

/-- Membership in the connected-component part of `componentFinpartition G S` containing `a`. -/
theorem mem_part_componentFinpartition_iff (G : SimpleGraph V) (S : Finset V) [DecidableEq V]
    (a b : V) :
    b ∈ (componentFinpartition G S).part a ↔
      ∃ (ha : a ∈ S) (hb : b ∈ S), (G.induce (S : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [componentFinpartition, Finpartition.mem_part_ofSetSetoid_iff_rel]
  constructor
  · rintro ⟨ha, hb, ⟨_, _, hr⟩ | ⟨hna, _⟩⟩
    · exact ⟨ha, hb, hr⟩
    · exact absurd ha hna
  · rintro ⟨ha, hb, hr⟩
    exact ⟨ha, hb, Or.inl ⟨ha, hb, hr⟩⟩

private lemma liftWalkToComponent {G : SimpleGraph V} {S q : Finset V}
    (hclosed : ∀ ⦃u v : V⦄, u ∈ q → v ∈ S → G.Adj u v → v ∈ q) :
    ∀ {u v : (S : Set V)} (huq : u.1 ∈ q), (G.induce (S : Set V)).Walk u v →
      ∃ (hvq : v.1 ∈ q), Nonempty ((G.induce (q : Set V)).Walk ⟨u.1, huq⟩ ⟨v.1, hvq⟩)
  | _, _, huq, .nil => ⟨huq, ⟨.nil⟩⟩
  | u, _, huq, .cons (v := w) hadj rest => by
    have hnext : w.1 ∈ q := hclosed huq w.2 hadj
    obtain ⟨hvq, ⟨wrest⟩⟩ := liftWalkToComponent hclosed hnext rest
    have hadj' : (G.induce (q : Set V)).Adj ⟨u.1, huq⟩ ⟨w.1, hnext⟩ := hadj
    exact ⟨hvq, ⟨.cons hadj' wrest⟩⟩

/-- Every part of `componentFinpartition G S` induces a connected subgraph of `G`. -/
theorem isConnected_induce_of_mem_componentFinpartition (G : SimpleGraph V) (S : Finset V)
    [DecidableEq V] {q : Finset V} (hq : q ∈ (componentFinpartition G S).parts) :
    (G.induce (q : Set V)).Connected := by
  obtain ⟨a, haq⟩ := (componentFinpartition G S).nonempty_of_mem_parts hq
  have haS : a ∈ S := (componentFinpartition G S).le hq haq
  have hq_eq : q = (componentFinpartition G S).part a :=
    ((componentFinpartition G S).part_eq_of_mem hq haq).symm
  have hclosed : ∀ ⦃u v : V⦄, u ∈ q → v ∈ S → G.Adj u v → v ∈ q := by
    intro u v huq hvS hadj
    rw [hq_eq, mem_part_componentFinpartition_iff] at huq ⊢
    obtain ⟨_, huS, hru⟩ := huq
    exact ⟨haS, hvS, hru.trans (Adj.reachable hadj)⟩
  have hne : Nonempty (q : Set V) := ⟨⟨a, haq⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hx' : x ∈ (componentFinpartition G S).part a := hq_eq ▸ hx
  have hy' : y ∈ (componentFinpartition G S).part a := hq_eq ▸ hy
  obtain ⟨_, hxS, hrx⟩ := (mem_part_componentFinpartition_iff G S a x).mp hx'
  obtain ⟨_, hyS, hry⟩ := (mem_part_componentFinpartition_iff G S a y).mp hy'
  obtain ⟨w⟩ := hrx.symm.trans hry
  obtain ⟨hyq, ⟨wq⟩⟩ := liftWalkToComponent hclosed hx w
  exact ⟨wq⟩

private lemma part_bind_of_mem [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V))
    (Q : ∀ q ∈ P.parts, Finpartition q) {q : Finset V} (hq : q ∈ P.parts)
    {x : V} (hx : x ∈ q) :
    (P.bind Q).part x = (Q q hq).part x := by
  apply (P.bind Q).part_eq_of_mem
  · exact Finpartition.mem_bind.mpr ⟨q, hq, (Q q hq).part_mem.mpr hx⟩
  · exact (Q q hq).mem_part hx

private lemma bind_le_self [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V))
    (Q : ∀ q ∈ P.parts, Finpartition q) :
    P.bind Q ≤ P := by
  intro b hb
  obtain ⟨q, hq, hbq⟩ := Finpartition.mem_bind.mp hb
  exact ⟨q, hq, (Q q hq).le hbq⟩

/-- Single-part connected-component refinement of `P` at `A`: splits the part `A`
(when `A ∈ P.parts`) into its connected components in `G` while leaving all other parts of `P`
unchanged. -/
noncomputable def refinePartConnected [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (A : Finset V) :
    Finpartition (Finset.univ : Finset V) :=
  P.bind fun q hq ↦
    if q = A then componentFinpartition G q else Finpartition.indiscrete (P.ne_bot hq)

/-- Definitional expansion of `PaperLib.SimpleGraph.refinePartConnected`. -/
lemma refinePartConnected_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (A : Finset V) :
    refinePartConnected G P A =
      P.bind (fun q hq ↦
        if q = A then componentFinpartition G q else Finpartition.indiscrete (P.ne_bot hq)) := by
  unfold refinePartConnected
  rfl

/-- Simultaneous connected-component refinement of `P`: splits every part of `P` into its
connected components in `G`. -/
noncomputable def connectedPartRefinement [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    Finpartition (Finset.univ : Finset V) :=
  P.bind fun q _ ↦ componentFinpartition G q

/-- Definitional expansion of `PaperLib.SimpleGraph.connectedPartRefinement`. -/
lemma connectedPartRefinement_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    connectedPartRefinement G P = P.bind (fun q _ ↦ componentFinpartition G q) := by
  unfold connectedPartRefinement
  rfl

/-- Refining a single part of an equilibrium partition into its connected components yields an
equilibrium partition. -/
theorem isEquilibriumPartition_refinePartConnected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsEquilibriumPartition G P)
    (A : Finset V) :
    IsEquilibriumPartition G (refinePartConnected G P A) := by
  refine isEquilibriumPartition_of_edgeClosed_refinement (bind_le_self P _) ?_ hP
  intro u v hadj hpuv
  let q := P.part u
  have hq : q ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u)
  have hu : u ∈ q := P.mem_part (Finset.mem_univ u)
  have hv : v ∈ q := by
    dsimp only [q]
    rw [hpuv]
    exact P.mem_part (Finset.mem_univ v)
  simp only [refinePartConnected, part_bind_of_mem P _ hq hu, part_bind_of_mem P _ hq hv]
  split_ifs with hqA
  · apply (componentFinpartition G q).part_eq_of_mem
    · exact (componentFinpartition G q).part_mem.mpr hv
    · rw [mem_part_componentFinpartition_iff]
      exact ⟨hv, hu, Adj.reachable hadj.symm⟩
  · have hind_u : (Finpartition.indiscrete (P.ne_bot hq)).part u = q :=
      Finpartition.part_eq_of_mem _ (Finset.mem_singleton_self _) hu
    have hind_v : (Finpartition.indiscrete (P.ne_bot hq)).part v = q :=
      Finpartition.part_eq_of_mem _ (Finset.mem_singleton_self _) hv
    exact hind_u.trans hind_v.symm

/-- Simultaneously refining every part of an equilibrium partition into its connected components
yields an equilibrium partition. -/
theorem isEquilibriumPartition_connectedPartRefinement [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsEquilibriumPartition G P) :
    IsEquilibriumPartition G (connectedPartRefinement G P) := by
  refine isEquilibriumPartition_of_edgeClosed_refinement (bind_le_self P _) ?_ hP
  intro u v hadj hpuv
  let q := P.part u
  have hq : q ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u)
  have hu : u ∈ q := P.mem_part (Finset.mem_univ u)
  have hv : v ∈ q := by
    dsimp only [q]
    rw [hpuv]
    exact P.mem_part (Finset.mem_univ v)
  simp only [connectedPartRefinement, part_bind_of_mem P _ hq hu, part_bind_of_mem P _ hq hv]
  apply (componentFinpartition G q).part_eq_of_mem
  · exact (componentFinpartition G q).part_mem.mpr hv
  · rw [mem_part_componentFinpartition_iff]
    exact ⟨hv, hu, Adj.reachable hadj.symm⟩

/-- Every part of the simultaneous connected-component refinement `connectedPartRefinement G P`
induces a connected subgraph of `G`. -/
theorem isConnected_induce_of_mem_connectedPartRefinement [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    {q : Finset V} (hq : q ∈ (connectedPartRefinement G P).parts) :
    (G.induce (q : Set V)).Connected := by
  obtain ⟨S, _, hqS⟩ := Finpartition.mem_bind.mp hq
  exact isConnected_induce_of_mem_componentFinpartition G S hqS

/-- Every finite complete graph `⊤` is indecomposable. -/
theorem isIndecomposable_top [Fintype V] [DecidableEq V] :
    IsIndecomposable (⊤ : SimpleGraph V) := by
  intro P hP
  rcases isEmpty_or_nonempty V with hemp | ⟨⟨v⟩⟩
  · ext q
    constructor <;> intro hq <;> obtain ⟨v, _⟩ := Finpartition.nonempty_of_mem_parts _ hq <;>
      exact isEmptyElim v
  · set A := P.part v
    have hA : A ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
    have hvA : v ∈ A := P.mem_part (Finset.mem_univ v)
    by_cases hA_univ : A = Finset.univ
    · rw [hA_univ] at hA
      exact finpartition_eq_top_of_univ_mem hA
    · have hsub : A ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hA_univ⟩
      obtain ⟨w, _, hwA⟩ := Finset.exists_of_ssubset hsub
      set B := P.part w
      have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ w)
      have hwB : w ∈ B := P.mem_part (Finset.mem_univ w)
      have hAB : A ≠ B := fun heq ↦ hwA (heq ▸ hwB)
      have hdisj : Disjoint A B := P.disjoint hA hB hAB
      have h_le_A : #B ≤ #A - 1 := by
        have h1 := isEquilibriumPartition_iff_forall_parts.mp hP v B hB
        have hfB : ((⊤ : SimpleGraph V).neighborFinset v).filter (· ∈ B) = B := by
          ext x
          simp only [Finset.mem_filter, neighborFinset_top, Finset.mem_compl,
            Finset.mem_singleton, and_iff_right_iff_imp]
          rintro hxB rfl
          exact Finset.disjoint_left.mp hdisj hvA hxB
        have hfA : ((⊤ : SimpleGraph V).neighborFinset v).filter (· ∈ A) = A.erase v := by
          ext x
          simp only [Finset.mem_filter, neighborFinset_top, Finset.mem_compl,
            Finset.mem_singleton, Finset.mem_erase]
        rw [hfB, hfA, Finset.card_erase_of_mem hvA] at h1
        exact h1
      have h_le_B : #A ≤ #B - 1 := by
        have h1 := isEquilibriumPartition_iff_forall_parts.mp hP w A hA
        have hfA : ((⊤ : SimpleGraph V).neighborFinset w).filter (· ∈ A) = A := by
          ext x
          simp only [Finset.mem_filter, neighborFinset_top, Finset.mem_compl,
            Finset.mem_singleton, and_iff_right_iff_imp]
          exact fun hxA hxw ↦ hwA (hxw ▸ hxA)
        have hfB : ((⊤ : SimpleGraph V).neighborFinset w).filter (· ∈ B) = B.erase w := by
          ext x
          simp only [Finset.mem_filter, neighborFinset_top, Finset.mem_compl,
            Finset.mem_singleton, Finset.mem_erase]
        rw [hfA, hfB, Finset.card_erase_of_mem hwB] at h1
        exact h1
      have hA_pos : 1 ≤ #A := Finset.card_pos.mpr ⟨v, hvA⟩
      have hB_pos : 1 ≤ #B := Finset.card_pos.mpr ⟨w, hwB⟩
      omega

/-- The almost-complete graph `topMinusEdge u v` obtained from `⊤` by deleting the single
unordered pair `s(u, v)` (which equals `⊤` when `u = v`). -/
@[expose] def topMinusEdge (u v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ s(x, y) ≠ s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.topMinusEdge`. -/
lemma topMinusEdge_def (u v x y : V) :
    (topMinusEdge u v).Adj x y = (x ≠ y ∧ s(x, y) ≠ s(u, v)) := rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.topMinusEdge`. -/
@[simp, grind =]
theorem topMinusEdge_adj (u v x y : V) :
    (topMinusEdge u v).Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(u, v) :=
  Iff.rfl

instance instDecidableRelTopMinusEdgeAdj [DecidableEq V] (u v : V) :
    DecidableRel (topMinusEdge u v).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ s(x, y) ≠ s(u, v)))

/-- Symmetry of `PaperLib.SimpleGraph.topMinusEdge` in its two endpoint parameters. -/
theorem topMinusEdge_comm (u v : V) : topMinusEdge u v = topMinusEdge v u := by
  ext x y
  simp [Sym2.eq_swap]

/-- Deleting a diagonal pair `s(u, u)` from `⊤` leaves `⊤` unchanged. -/
theorem topMinusEdge_self (u : V) : topMinusEdge u u = ⊤ := by
  ext x y
  simp only [topMinusEdge_adj, top_adj, and_iff_left_iff_imp, ne_eq, Sym2.eq_iff]
  rintro hxy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hxy rfl

/-- Relation between `PaperLib.SimpleGraph.topMinusEdge` and `SimpleGraph.deleteEdges`. -/
theorem topMinusEdge_eq_deleteEdges (u v : V) :
    topMinusEdge u v = (⊤ : SimpleGraph V).deleteEdges {s(u, v)} := by
  ext x y
  simp

private lemma exists_adj_topMinusEdge [Fintype V] (u v : V)
    (hcard : 3 ≤ Fintype.card V) (w : V) :
    ∃ z : V, (topMinusEdge u v).Adj w z := by
  classical
  let T : Finset V := if w = u then {u, v} else {w, u}
  have hT_le : #T ≤ 2 := by
    dsimp only [T]
    split_ifs <;> exact Finset.card_le_two
  have hsdiff_pos : 0 < #(Finset.univ \ T) := by
    have hle := Finset.le_card_sdiff T (Finset.univ : Finset V)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
  refine ⟨z, ?_, ?_⟩
  · rintro rfl
    dsimp only [T] at hz
    split_ifs at hz with hwu
    · subst hwu
      exact hz (Finset.mem_insert_self _ _)
    · exact hz (Finset.mem_insert_self _ _)
  · intro heq
    rw [Sym2.eq_iff] at heq
    dsimp only [T] at hz
    split_ifs at hz with hwu
    · rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hz (Finset.mem_insert_self _ _)
    · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hwu rfl
      · exact hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Every almost-complete graph `topMinusEdge u v` on at least `3` vertices is indecomposable. -/
theorem isIndecomposable_topMinusEdge [Fintype V] [DecidableEq V] (u v : V)
    (hcard : 3 ≤ Fintype.card V) :
    IsIndecomposable (topMinusEdge u v) := by
  by_cases huv : u = v
  · subst huv
    intro P hP
    exact isIndecomposable_top P (isEquilibriumPartition_of_eq (topMinusEdge_self u) hP)
  · intro P hP
    have hne : Nonempty V := ⟨u⟩
    have hmin_pos : 0 < (topMinusEdge u v).minDegree := by
      refine le_minDegree_of_forall_le_degree _ 1 fun w ↦ ?_
      obtain ⟨z, hz⟩ := exists_adj_topMinusEdge u v hcard w
      exact hz.degree_pos_left
    have hcard_ge_two : ∀ q ∈ P.parts, 2 ≤ #q := by
      intro q hq
      have hne1 := card_part_ne_one_of_minDegree_pos hmin_pos hP q hq
      have hpos : 1 ≤ #q := Finset.card_pos.mpr (P.nonempty_of_mem_parts hq)
      omega
    have hnot_sub_pair : ∀ C ∈ P.parts, ¬ C ⊆ {u, v} := by
      intro C hC hCsub
      have hC_eq : C = {u, v} :=
        Finset.eq_of_subset_of_card_le hCsub (Finset.card_le_two.trans (hcard_ge_two C hC))
      have huC : u ∈ C := hC_eq ▸ Finset.mem_insert_self u {v}
      have hpart_u : P.part u = C := P.part_eq_of_mem hC huC
      have hself_zero : #(((topMinusEdge u v).neighborFinset u).filter (· ∈ P.part u)) = 0 := by
        rw [hpart_u, hC_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hyuv
        rw [mem_neighborFinset, topMinusEdge_adj] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyuv
        rcases hyuv with rfl | rfl
        · exact hy.1 rfl
        · exact hy.2 rfl
      obtain ⟨z, hz⟩ := exists_adj_topMinusEdge u v hcard u
      have hle := isEquilibriumPartition_iff_forall_parts.mp hP u (P.part z)
        (P.part_mem.mpr (Finset.mem_univ z))
      rw [hself_zero, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle
      exact hle ((mem_neighborFinset _ _ _).mpr hz) (P.mem_part (Finset.mem_univ z))
    have hlt_of_outside : ∀ {A B : Finset V}, A ∈ P.parts → B ∈ P.parts → A ≠ B →
        ∀ {x : V}, x ∈ A → x ≠ u → x ≠ v → #B < #A := by
      intro A B hA hB hAB x hxA hxu hxv
      have hpart_x : P.part x = A := P.part_eq_of_mem hA hxA
      have hdisj : Disjoint A B := P.disjoint hA hB hAB
      have hnb_x : (topMinusEdge u v).neighborFinset x = Finset.univ.erase x := by
        ext y
        simp only [mem_neighborFinset, topMinusEdge_adj, Finset.mem_erase, Finset.mem_univ,
          and_true, ne_eq]
        refine ⟨fun h hxy ↦ h.1 hxy.symm, fun h ↦ ⟨Ne.symm h, fun heq ↦ ?_⟩⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨hx_eq, _⟩
        · exact hxu rfl
        · exact hxv hx_eq
      have hfA : ((topMinusEdge u v).neighborFinset x).filter (· ∈ P.part x) = A.erase x := by
        rw [hpart_x, hnb_x]
        ext y
        simp [and_comm]
      have hfB : ((topMinusEdge u v).neighborFinset x).filter (· ∈ B) = B := by
        rw [hnb_x]
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          and_iff_right_iff_imp]
        rintro hyB rfl
        exact Finset.disjoint_left.mp hdisj hxA hyB
      have h1 := isEquilibriumPartition_iff_forall_parts.mp hP x B hB
      rw [hfA, hfB, Finset.card_erase_of_mem hxA] at h1
      have hA_pos : 1 ≤ #A := Finset.card_pos.mpr ⟨x, hxA⟩
      omega
    set A := P.part u
    have hA : A ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u)
    by_cases hA_univ : A = Finset.univ
    · rw [hA_univ] at hA
      exact finpartition_eq_top_of_univ_mem hA
    · have hsub : A ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hA_univ⟩
      obtain ⟨w₀, _, hw₀A⟩ := Finset.exists_of_ssubset hsub
      set B := P.part w₀
      have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ w₀)
      have hw₀B : w₀ ∈ B := P.mem_part (Finset.mem_univ w₀)
      have hAB : A ≠ B := fun heq ↦ hw₀A (heq ▸ hw₀B)
      obtain ⟨x, hxA, hxuv⟩ := Finset.not_subset.mp (hnot_sub_pair A hA)
      obtain ⟨y, hyB, hyuv⟩ := Finset.not_subset.mp (hnot_sub_pair B hB)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxuv hyuv
      have hBA : #B < #A := hlt_of_outside hA hB hAB hxA hxuv.1 hxuv.2
      have hAB_lt : #A < #B := hlt_of_outside hB hA hAB.symm hyB hyuv.1 hyuv.2
      omega

/-- Every finite graph on `n ≥ 3` vertices with at least `n.choose 2 - 1` edges is
indecomposable. -/
theorem isIndecomposable_of_choose_two_sub_one_le_card_edgeFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hedges : (Fintype.card V).choose 2 - 1 ≤ #G.edgeFinset) :
    IsIndecomposable G := by
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have hsdiff_le : #((⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset) ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_edgeFinset_top_eq_card_choose_two]
    omega
  rcases ((⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset).eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · have htop : G = ⊤ := by
      rw [← edgeFinset_inj]
      exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    intro P hP
    exact isIndecomposable_top P (isEquilibriumPartition_of_eq htop hP)
  · rcases e with ⟨u, v⟩
    change s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset at he
    have hG_eq : G = topMinusEdge u v := by
      ext x y
      simp only [topMinusEdge_adj, ne_eq]
      constructor
      · intro hadj
        refine ⟨G.ne_of_adj hadj, fun heq ↦ ?_⟩
        have hmem_sdiff : s(x, y) ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
          rwa [heq]
        exact (Finset.mem_sdiff.mp hmem_sdiff).2 (mem_edgeFinset.mpr hadj)
      · rintro ⟨hxy, hne⟩
        by_contra hnot
        have hmem_sdiff : s(x, y) ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxy, fun hmem ↦ hnot (mem_edgeFinset.mp hmem)⟩
        exact hne (Finset.card_le_one.mp hsdiff_le s(x, y) hmem_sdiff s(u, v) he)
    intro P hP
    exact isIndecomposable_topMinusEdge u v hcard P (isEquilibriumPartition_of_eq hG_eq hP)

/-- Sharpness witness for the `3 ≤ Fintype.card V` threshold: on `Fin 2`, the edgeless graph `⊥`
has `(2).choose 2 - 1 = 0` edges (`⊥ = topMinusEdge 0 1`), yet is not indecomposable. -/
theorem not_isIndecomposable_bot_fin_two :
    ¬ IsIndecomposable (⊥ : SimpleGraph (Fin 2)) := by
  refine not_isIndecomposable_of_not_connected ?_
  exact not_connected_bot

end StructuralAndComplete

end PaperLib.SimpleGraph
