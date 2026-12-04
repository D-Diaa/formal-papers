module

public import PaperLib.Combinatorics.SimpleGraph.Density
public import PaperLib.Combinatorics.Digraph.Basic

import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Fractional Orientations and Allocations of Simple Graphs

This module develops fractional orientations (here called *$m$-allocations*) of finite simple
graphs and establishes their fundamental structural properties:

1. **Allocations**: `SimpleGraph.IsAllocation G m θ` specifies a nonnegative weight assignment
   `θ : V → V → ℝ` supported on the edges of `G` with `θ u v + θ v u = 1` on each edge and
   outgoing row sums `∑ v, θ u v ≤ m` at every vertex, together with induced edge-counting
   identities (`IsAllocation.sum_induce_eq_card_edgeFinset`).
2. **Integral digraph and fractional subgraph**: `SimpleGraph.integralDigraph G θ` (arcs with
   `θ u v = 1`), `SimpleGraph.integralGraph G θ` (its underlying simple graph), and
   `SimpleGraph.fracGraph G θ` (edges with `0 < θ u v < 1`), which partition `G` whenever `θ` is
   an allocation, together with outdegree bounds `outDegree ≤ ⌊m⌋₊` and subdigraph-deletion
   weight bounds (`IsAllocation.sum_sub_frac_eq_integral`,
   `IsAllocation.sum_sdiff_eq_sub_outDegree`).
3. **Max-flow min-cut characterization**: `SimpleGraph.maximalDensity_le_iff_exists_isAllocation`
   proves via `TauCeti.Flow` that `G.maximalDensity ≤ m` if and only if `G` admits an
   `m`-allocation (for `0 ≤ m`).
4. **Cycle-shift lemma**: `SimpleGraph.shiftEps` and `SimpleGraph.shiftAllocation` redistribute
   weights around a cycle `c` of `G` while preserving `m`-allocations, characterizing the
   resulting changes to `integralDigraph` and `fracGraph` and showing strict shrinkage of
   `fracGraph` when shifting along a cycle of `fracGraph`.
5. **Concrete witnesses**: positive and negative witnesses on `completeGraph (Fin 3)` and
   `completeGraph (Fin 4)`.

## Main declarations

- `SimpleGraph.IsAllocation`, `isAllocation_def`, `isAllocation_iff`,
  `IsAllocation.sum_induce_eq_card_edgeFinset`, `IsAllocation.sum_induce_eq_ncard_edgeSet`
- `SimpleGraph.integralDigraph`, `SimpleGraph.fracGraph`, `SimpleGraph.integralGraph`,
  `IsAllocation.isOriented_integralDigraph`, `IsAllocation.fracGraph_sup_integralGraph`,
  `disjoint_fracGraph_integralGraph`, `IsAllocation.outDegree_integralDigraph_le_floor`,
  `IsAllocation.sum_sub_frac_eq_integral`, `IsAllocation.sum_sdiff_eq_sub_outDegree`
- `SimpleGraph.maximalDensity_le_iff_exists_isAllocation`
- `SimpleGraph.shiftEps`, `SimpleGraph.shiftAllocation`, `shiftAllocation_isAllocation`,
  `integralDigraph_shiftAllocation_adj_iff`, `fracGraph_shiftAllocation_adj_iff`,
  `fracGraph_shiftAllocation_lt_of_cycle`
- Witnesses: `exists_isAllocation_one_completeGraph_fin_three`,
  `exists_isAllocation_three_halves_completeGraph_fin_four`,
  `not_exists_isAllocation_one_completeGraph_fin_four`
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace SimpleGraph

/-! ### 1. Allocations -/

section Allocations

variable {V : Type*}

/-- A function `θ : V → V → ℝ` is an *$m$-allocation* of a finite simple graph `G` if
`0 ≤ θ u v ≤ 1` everywhere, `θ u v = 0` on non-edges, `θ u v + θ v u = 1` on every edge of `G`,
and every vertex `u` has total outgoing weight `∑ v : V, θ u v ≤ m`. -/
def IsAllocation [Fintype V] (G : SimpleGraph V) (m : ℝ) (θ : V → V → ℝ) : Prop :=
  (∀ u v, θ u v ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ u v, ¬ G.Adj u v → θ u v = 0) ∧
    (∀ u v, G.Adj u v → θ u v + θ v u = 1) ∧
    (∀ u, ∑ v : V, θ u v ≤ m)

theorem isAllocation_def [Fintype V] (G : SimpleGraph V) (m : ℝ) (θ : V → V → ℝ) :
    G.IsAllocation m θ =
      ((∀ u v, θ u v ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ u v, ¬ G.Adj u v → θ u v = 0) ∧
        (∀ u v, G.Adj u v → θ u v + θ v u = 1) ∧
        (∀ u, ∑ v : V, θ u v ≤ m)) := rfl

@[simp, grind =]
theorem isAllocation_iff [Fintype V] (G : SimpleGraph V) (m : ℝ) (θ : V → V → ℝ) :
    G.IsAllocation m θ ↔
      (∀ u v, θ u v ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ u v, ¬ G.Adj u v → θ u v = 0) ∧
        (∀ u v, G.Adj u v → θ u v + θ v u = 1) ∧
        (∀ u, ∑ v : V, θ u v ≤ m) := Iff.rfl

section BasicAPI

variable [Fintype V] {G : SimpleGraph V} {m : ℝ} {θ : V → V → ℝ}

/-- Every weight of an `m`-allocation lies in `[0, 1]`. -/
theorem IsAllocation.mem_Icc (h : G.IsAllocation m θ) (u v : V) :
    θ u v ∈ Set.Icc (0 : ℝ) 1 := h.1 u v

/-- Every weight of an `m`-allocation is nonnegative. -/
theorem IsAllocation.nonneg (h : G.IsAllocation m θ) (u v : V) : 0 ≤ θ u v :=
  (h.1 u v).1

/-- Every weight of an `m`-allocation is at most `1`. -/
theorem IsAllocation.le_one (h : G.IsAllocation m θ) (u v : V) : θ u v ≤ 1 :=
  (h.1 u v).2

/-- An `m`-allocation vanishes on non-adjacent vertex pairs. -/
theorem IsAllocation.eq_zero_of_not_adj (h : G.IsAllocation m θ) {u v : V}
    (hadj : ¬ G.Adj u v) : θ u v = 0 := h.2.1 u v hadj

/-- An `m`-allocation vanishes on diagonal pairs `(u, u)`. -/
theorem IsAllocation.self_eq_zero (h : G.IsAllocation m θ) (u : V) : θ u u = 0 :=
  h.eq_zero_of_not_adj (G.loopless.irrefl u)

/-- Weights in opposite directions along an edge of `G` sum to `1`. -/
theorem IsAllocation.add_symm_eq_one (h : G.IsAllocation m θ) {u v : V} (hadj : G.Adj u v) :
    θ u v + θ v u = 1 := h.2.2.1 u v hadj

/-- Reverse-direction weight on an edge equals `1 - θ u v`. -/
theorem IsAllocation.symm_eq_one_sub (h : G.IsAllocation m θ) {u v : V} (hadj : G.Adj u v) :
    θ v u = 1 - θ u v := by
  linarith [h.add_symm_eq_one hadj]

/-- The total outgoing weight at any vertex is at most `m`. -/
theorem IsAllocation.sum_out_le (h : G.IsAllocation m θ) (u : V) : ∑ v : V, θ u v ≤ m :=
  h.2.2.2 u

/-- On a nonempty vertex type, any `m`-allocation forces `0 ≤ m`. -/
theorem IsAllocation.nonneg_m [Nonempty V] (h : G.IsAllocation m θ) : 0 ≤ m := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (Finset.sum_nonneg fun v _ ↦ h.nonneg u v).trans (h.sum_out_le u)

/-- Any `m`-allocation is also an `m'`-allocation for `m ≤ m'`. -/
theorem IsAllocation.mono_m (h : G.IsAllocation m θ) {m' : ℝ} (hm : m ≤ m') :
    G.IsAllocation m' θ :=
  ⟨h.1, h.2.1, h.2.2.1, fun u ↦ (h.sum_out_le u).trans hm⟩

/-- Restricting an `m`-allocation of `G` to a spanning subgraph `H ≤ G` (zeroing non-edges of
`H`) yields an `m`-allocation of `H`. -/
theorem IsAllocation.restrict_of_le (h : G.IsAllocation m θ) {H : SimpleGraph V} (hHG : H ≤ G)
    [DecidableRel H.Adj] :
    H.IsAllocation m (fun u v ↦ if H.Adj u v then θ u v else 0) := by
  refine ⟨fun u v ↦ ?_, fun u v hadj ↦ by simp [hadj], fun u v hadj ↦ ?_, fun u ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact h.mem_Icc u v
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp only
    simp only [hadj, ↓reduceIte, hadj.symm]
    exact h.add_symm_eq_one (hHG hadj)
  · exact (Finset.sum_le_sum fun v _ ↦ by
      dsimp only
      split_ifs
      · exact le_rfl
      · exact h.nonneg u v).trans (h.sum_out_le u)

/-- Inducing an `m`-allocation on a vertex finset `U` gives an `m`-allocation of `G.induce U`. -/
theorem IsAllocation.induce (h : G.IsAllocation m θ) (U : Finset V) :
    (G.induce (U : Set V)).IsAllocation m (fun u v ↦ θ u.1 v.1) := by
  refine ⟨fun u v ↦ h.mem_Icc u.1 v.1, fun u v hadj ↦ h.eq_zero_of_not_adj hadj,
    fun u v hadj ↦ h.add_symm_eq_one hadj, fun u ↦ ?_⟩
  calc
    ∑ v : (U : Set V), θ u.1 v.1 = ∑ v ∈ U, θ u.1 v := Finset.sum_coe_sort U (fun v ↦ θ u.1 v)
    _ ≤ ∑ v : V, θ u.1 v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun v _ _ ↦ h.nonneg u.1 v
    _ ≤ m := h.sum_out_le u.1

/-- For any vertex subset `U : Finset V`, the total weight allocated within `U` equals the number
of edges of the induced subgraph `G[U]`. -/
theorem IsAllocation.sum_induce_eq_card_edgeFinset (h : G.IsAllocation m θ) (U : Finset V)
    [DecidableRel G.Adj] :
    ∑ u ∈ U, ∑ v ∈ U, θ u v = (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
  classical
  have htwice : 2 * ∑ u ∈ U, ∑ v ∈ U, θ u v =
      ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then (1 : ℝ) else 0) := by
    have hcomm : ∑ u ∈ U, ∑ v ∈ U, θ u v = ∑ u ∈ U, ∑ v ∈ U, θ v u := Finset.sum_comm
    calc
      2 * ∑ u ∈ U, ∑ v ∈ U, θ u v =
          (∑ u ∈ U, ∑ v ∈ U, θ u v) + (∑ u ∈ U, ∑ v ∈ U, θ v u) := by linarith
      _ = ∑ u ∈ U, ∑ v ∈ U, (θ u v + θ v u) := by
        simp_rw [← Finset.sum_add_distrib]
      _ = ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hadj
        · exact h.add_symm_eq_one hadj
        · rw [h.eq_zero_of_not_adj hadj, h.eq_zero_of_not_adj (fun hvu ↦ hadj hvu.symm),
            add_zero]
  have hdeg : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then (1 : ℝ) else 0) =
      ((2 * #(G.induce (U : Set V)).edgeFinset : ℕ) : ℝ) := by
    have hnat : ∑ u ∈ U, #(U.filter (G.Adj u)) = 2 * #(G.induce (U : Set V)).edgeFinset := by
      rw [← (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_coe.mp w.2, (mem_neighborFinset (G.induce (U : Set V)) u w).mp hw⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
          (mem_neighborFinset (G.induce (U : Set V)) u ⟨w, (Finset.mem_filter.mp hw).1⟩).mpr
            (Finset.mem_filter.mp hw).2, rfl⟩)).symm
    rw [← hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [Nat.cast_mul, Nat.cast_ofNat] at hdeg
  linarith

/-- `Set.ncard` form of `IsAllocation.sum_induce_eq_card_edgeFinset`, requiring no
`DecidableRel` instance. -/
theorem IsAllocation.sum_induce_eq_ncard_edgeSet (h : G.IsAllocation m θ) (U : Finset V) :
    ∑ u ∈ U, ∑ v ∈ U, θ u v = ((G.induce (U : Set V)).edgeSet.ncard : ℝ) := by
  classical
  rw [← (G.induce (U : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  exact h.sum_induce_eq_card_edgeFinset U

/-- Summing an allocation over all ordered pairs of vertices gives `#G.edgeFinset`. -/
theorem IsAllocation.sum_eq_card_edgeFinset (h : G.IsAllocation m θ) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, θ u v = (#G.edgeFinset : ℝ) := by
  classical
  have hU := h.sum_induce_eq_card_edgeFinset Finset.univ
  have hcard : #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset = #G.edgeFinset := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he ⊢; exact he)
      (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he
        exact ⟨s(⟨a, Finset.mem_univ a⟩, ⟨b, Finset.mem_univ b⟩), mem_edgeFinset.mpr he, rfl⟩)
  simpa [hcard] using hU

/-- If `G.maximalDensity = 0`, then any allocation `θ` of `G` vanishes identically. -/
theorem IsAllocation.eq_zero_of_maximalDensity_eq_zero (h : G.IsAllocation m θ)
    (hzero : G.maximalDensity = 0) (u v : V) : θ u v = 0 := by
  classical
  by_cases hadj : G.Adj u v
  · exfalso
    have hS : ({u, v} : Finset V).Nonempty := ⟨u, Finset.mem_insert_self u {v}⟩
    have hle := G.ncard_edgeSet_induce_div_le_maximalDensity hS
    rw [hzero] at hle
    have hpos : 0 < (G.induce (({u, v} : Finset V) : Set V)).edgeSet.ncard := by
      rw [← (G.induce (({u, v} : Finset V) : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_pos.mpr
        ⟨s(⟨u, by simp⟩, ⟨v, by simp⟩), mem_edgeFinset.mpr hadj⟩
    have hdiv : (0 : ℝ) <
        ((G.induce (({u, v} : Finset V) : Set V)).edgeSet.ncard : ℝ) /
          (#({u, v} : Finset V) : ℝ) :=
      div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hS.card_pos)
    linarith
  · exact h.eq_zero_of_not_adj hadj

end BasicAPI

/-- If `G.maximalDensity = 0`, then the identically zero weight function is a `0`-allocation. -/
theorem isAllocation_zero_of_maximalDensity_eq_zero [Fintype V] {G : SimpleGraph V}
    (hzero : G.maximalDensity = 0) : G.IsAllocation 0 0 := by
  classical
  refine ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ rfl, fun u v hadj ↦ ?_,
    fun _ ↦ by simp⟩
  exfalso
  have hS : ({u, v} : Finset V).Nonempty := ⟨u, Finset.mem_insert_self u {v}⟩
  have hle := G.ncard_edgeSet_induce_div_le_maximalDensity hS
  rw [hzero] at hle
  have hpos : 0 < (G.induce (({u, v} : Finset V) : Set V)).edgeSet.ncard := by
    rw [← (G.induce (({u, v} : Finset V) : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_pos.mpr ⟨s(⟨u, by simp⟩, ⟨v, by simp⟩), mem_edgeFinset.mpr hadj⟩
  have hdiv : (0 : ℝ) <
      ((G.induce (({u, v} : Finset V) : Set V)).edgeSet.ncard : ℝ) /
        (#({u, v} : Finset V) : ℝ) :=
    div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hS.card_pos)
  linarith

/-- If `G.maximalDensity = 0`, then `G` admits a `0`-allocation. -/
theorem IsAllocation.exists_zero_of_maximalDensity_eq_zero [Fintype V] {G : SimpleGraph V}
    (hzero : G.maximalDensity = 0) : ∃ θ : V → V → ℝ, G.IsAllocation 0 θ :=
  ⟨0, isAllocation_zero_of_maximalDensity_eq_zero hzero⟩

end Allocations

/-! ### 2. Integral Digraph and Fractional Subgraph -/

section IntegralAndFractional

variable {V : Type*}

/-- The *integral digraph* $D_\theta$ associated to `θ : V → V → ℝ` on `G`, having a directed arc
`(u, v)` whenever `G.Adj u v` and `θ u v = 1`. -/
def integralDigraph (G : SimpleGraph V) (θ : V → V → ℝ) : Digraph V where
  Adj u v := G.Adj u v ∧ θ u v = 1

lemma integralDigraph_def (G : SimpleGraph V) (θ : V → V → ℝ) :
    G.integralDigraph θ = ⟨fun u v ↦ G.Adj u v ∧ θ u v = 1⟩ := rfl

@[simp, grind =]
theorem integralDigraph_adj (G : SimpleGraph V) (θ : V → V → ℝ) (u v : V) :
    (G.integralDigraph θ).Adj u v ↔ G.Adj u v ∧ θ u v = 1 := .rfl

/-- The *fractional subgraph* $F_\theta$ associated to `θ : V → V → ℝ` on `G`, consisting of
edges `{u, v}` where both `θ u v` and `θ v u` lie strictly in `(0, 1)`. When `θ` is an
allocation of `G`, this simplifies to `G.Adj u v ∧ 0 < θ u v ∧ θ u v < 1`. -/
def fracGraph (G : SimpleGraph V) (θ : V → V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ 0 < θ u v ∧ θ u v < 1 ∧ 0 < θ v u ∧ θ v u < 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

lemma fracGraph_def (G : SimpleGraph V) (θ : V → V → ℝ) :
    G.fracGraph θ =
      { Adj := fun u v ↦ G.Adj u v ∧ 0 < θ u v ∧ θ u v < 1 ∧ 0 < θ v u ∧ θ v u < 1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := rfl

@[simp, grind =]
theorem fracGraph_adj (G : SimpleGraph V) (θ : V → V → ℝ) (u v : V) :
    (G.fracGraph θ).Adj u v ↔
      G.Adj u v ∧ 0 < θ u v ∧ θ u v < 1 ∧ 0 < θ v u ∧ θ v u < 1 := .rfl

/-- The *integral simple graph* underlying `G.integralDigraph θ`. -/
def integralGraph (G : SimpleGraph V) (θ : V → V → ℝ) : SimpleGraph V :=
  (G.integralDigraph θ).toSimpleGraphInclusive

lemma integralGraph_def (G : SimpleGraph V) (θ : V → V → ℝ) :
    G.integralGraph θ = (G.integralDigraph θ).toSimpleGraphInclusive := rfl

@[simp, grind =]
theorem integralGraph_adj (G : SimpleGraph V) (θ : V → V → ℝ) (u v : V) :
    (G.integralGraph θ).Adj u v ↔ G.Adj u v ∧ (θ u v = 1 ∨ θ v u = 1) := by
  simp only [integralGraph, Digraph.toSimpleGraphInclusive, fromRel_adj, integralDigraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hadj, h1⟩ ↦ ⟨hadj, .inl h1⟩)
    (fun ⟨hadj, h1⟩ ↦ ⟨hadj.symm, .inr h1⟩), fun ⟨hadj, h1⟩ ↦ ⟨hadj.ne, ?_⟩⟩
  rcases h1 with h1 | h1
  · exact .inl ⟨hadj, h1⟩
  · exact .inr ⟨hadj.symm, h1⟩

/-- The integral digraph `G.integralDigraph θ` is a subdigraph of `G.toDigraph`. -/
theorem integralDigraph_le_toDigraph (G : SimpleGraph V) (θ : V → V → ℝ) :
    G.integralDigraph θ ≤ G.toDigraph := fun _ _ h ↦ h.1

/-- The fractional subgraph `G.fracGraph θ` is a subgraph of `G`. -/
theorem fracGraph_le (G : SimpleGraph V) (θ : V → V → ℝ) : G.fracGraph θ ≤ G :=
  fun _ _ h ↦ h.1

/-- The integral graph `G.integralGraph θ` is a subgraph of `G`. -/
theorem integralGraph_le (G : SimpleGraph V) (θ : V → V → ℝ) : G.integralGraph θ ≤ G :=
  fun _ _ h ↦ ((integralGraph_adj G θ _ _).mp h).1

/-- The fractional and integral subgraphs of `G` are edge-disjoint. -/
theorem disjoint_fracGraph_integralGraph (G : SimpleGraph V) (θ : V → V → ℝ) :
    Disjoint (G.fracGraph θ) (G.integralGraph θ) := by
  rw [disjoint_iff]
  ext u v
  simp only [inf_adj, fracGraph_adj, integralGraph_adj, bot_adj, iff_false, not_and]
  rintro ⟨_, h0, h1, h0', h1'⟩ _ (h | h) <;> linarith

section AllocationSubgraphs

variable [Fintype V] {G : SimpleGraph V} {m : ℝ} {θ : V → V → ℝ}

/-- For an allocation `θ` of `G`, adjacency in `G.fracGraph θ` reduces to
`G.Adj u v ∧ 0 < θ u v ∧ θ u v < 1`. -/
theorem IsAllocation.fracGraph_adj (h : G.IsAllocation m θ) {u v : V} :
    (G.fracGraph θ).Adj u v ↔ G.Adj u v ∧ 0 < θ u v ∧ θ u v < 1 := by
  rw [SimpleGraph.fracGraph_adj]
  refine ⟨fun ⟨hadj, h0, h1, _⟩ ↦ ⟨hadj, h0, h1⟩, fun ⟨hadj, h0, h1⟩ ↦ ?_⟩
  have hsum := h.add_symm_eq_one hadj
  exact ⟨hadj, h0, h1, by linarith, by linarith⟩

/-- The integral digraph `G.integralDigraph θ` of an allocation `θ` is oriented (asymmetric). -/
theorem IsAllocation.isOriented_integralDigraph (h : G.IsAllocation m θ) :
    (G.integralDigraph θ).IsOriented := by
  intro u v huv hvu
  rw [integralDigraph_adj] at huv hvu
  linarith [h.add_symm_eq_one huv.1]

/-- `G.integralDigraph θ` is an orientation of `G.integralGraph θ`. -/
theorem IsAllocation.isOrientationOf_integralDigraph_integralGraph (h : G.IsAllocation m θ) :
    (G.integralDigraph θ).IsOrientationOf (G.integralGraph θ) :=
  ⟨h.isOriented_integralDigraph, rfl⟩

/-- The fractional and integral subgraphs of an allocation partition the edges of `G`. -/
theorem IsAllocation.fracGraph_sup_integralGraph (h : G.IsAllocation m θ) :
    G.fracGraph θ ⊔ G.integralGraph θ = G := by
  refine le_antisymm (sup_le (fracGraph_le G θ) (integralGraph_le G θ)) fun u v hadj ↦ ?_
  rw [sup_adj, h.fracGraph_adj, integralGraph_adj]
  have h0 : 0 ≤ θ u v := h.nonneg u v
  have h1 : θ u v ≤ 1 := h.le_one u v
  have hsum : θ u v + θ v u = 1 := h.add_symm_eq_one hadj
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · exact .inr ⟨hadj, .inr (by linarith)⟩
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact .inr ⟨hadj, .inl h1'⟩
    · exact .inl ⟨hadj, h0', h1'⟩

/-- Every vertex has integral outdegree at most `m` in `G.integralDigraph θ`. -/
theorem IsAllocation.outDegree_integralDigraph_le (h : G.IsAllocation m θ) (v : V) :
    ((G.integralDigraph θ).outDegree v : ℝ) ≤ m := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  calc
    ∑ w : V, ((if (G.integralDigraph θ).Adj v w then 1 else 0 : ℕ) : ℝ)
        ≤ ∑ w : V, θ v w := Finset.sum_le_sum fun w _ ↦ by
      split_ifs with hadj
      · rw [integralDigraph_adj] at hadj; simp [hadj.2]
      · simpa using h.nonneg v w
    _ ≤ m := h.sum_out_le v

/-- Every vertex has integral outdegree at most `⌊m⌋₊` in `G.integralDigraph θ`. -/
theorem IsAllocation.outDegree_integralDigraph_le_floor (h : G.IsAllocation m θ) (v : V) :
    (G.integralDigraph θ).outDegree v ≤ ⌊m⌋₊ :=
  Nat.le_floor (h.outDegree_integralDigraph_le v)

/-- At each vertex `u`, the total outgoing weight minus the outgoing weight on fractional edges
equals the integral outdegree `(G.integralDigraph θ).outDegree u`. -/
theorem IsAllocation.sum_sub_frac_eq_integral (h : G.IsAllocation m θ)
    [DecidableRel (G.fracGraph θ).Adj] (u : V) :
    (∑ v : V, θ u v) - ∑ v ∈ (G.fracGraph θ).neighborFinset u, θ u v =
      ((G.integralDigraph θ).outDegree u : ℝ) := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  have hfrac : ∑ v ∈ (G.fracGraph θ).neighborFinset u, θ u v =
      ∑ v : V, if (G.fracGraph θ).Adj u v then θ u v else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hfrac, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hadj : G.Adj u v
  · have h0 : 0 ≤ θ u v := h.nonneg u v
    have h1 : θ u v ≤ 1 := h.le_one u v
    have hfrac_iff := h.fracGraph_adj (u := u) (v := v)
    by_cases hlt0 : 0 < θ u v
    · by_cases hlt1 : θ u v < 1
      · have hf : (G.fracGraph θ).Adj u v := hfrac_iff.mpr ⟨hadj, hlt0, hlt1⟩
        have hi : ¬ (G.integralDigraph θ).Adj u v := by
          rw [integralDigraph_adj]; rintro ⟨_, heq⟩; linarith
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hf hn), sub_self,
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi)]
        norm_num
      · have heq1 : θ u v = 1 := le_antisymm h1 (not_lt.mp hlt1)
        have hf : ¬ (G.fracGraph θ).Adj u v := by rw [hfrac_iff]; rintro ⟨_, _, h'⟩; linarith
        have hi : (G.integralDigraph θ).Adj u v := (integralDigraph_adj G θ u v).mpr ⟨hadj, heq1⟩
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hf), sub_zero,
          ite_eq_left_iff.mpr (fun hn ↦ absurd hi hn), heq1]
        norm_num
    · have heq0 : θ u v = 0 := le_antisymm (not_lt.mp hlt0) h0
      have hf : ¬ (G.fracGraph θ).Adj u v := by rw [hfrac_iff]; rintro ⟨_, h', _⟩; linarith
      have hi : ¬ (G.integralDigraph θ).Adj u v := by
        rw [integralDigraph_adj]; rintro ⟨_, heq⟩; linarith
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hf), sub_zero,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi), heq0]
      norm_num
  · have hf : ¬ (G.fracGraph θ).Adj u v := fun hf' ↦ hadj (fracGraph_le G θ hf')
    have hi : ¬ (G.integralDigraph θ).Adj u v := fun hi' ↦
      hadj (integralDigraph_le_toDigraph G θ hi')
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hf), sub_zero,
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi), h.eq_zero_of_not_adj hadj]
    norm_num

/-- Deleting the underlying edges of any subdigraph `H ≤ G.integralDigraph θ` lowers the outgoing
weight at every vertex `u` by exactly `H.outDegree u`. -/
theorem IsAllocation.sum_sdiff_eq_sub_outDegree (h : G.IsAllocation m θ) {H : Digraph V}
    (hHD : H ≤ G.integralDigraph θ) [DecidableRel H.Adj] (u : V) :
    (∑ v : V, if H.Adj u v ∨ H.Adj v u then 0 else θ u v) =
      (∑ v : V, θ u v) - (H.outDegree u : ℝ) := by
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : H.Adj u v
  · have hD := (integralDigraph_adj G θ u v).mp (hHD huv)
    simp [huv, hD.2]
  · by_cases hvu : H.Adj v u
    · have hD := (integralDigraph_adj G θ v u).mp (hHD hvu)
      have h0 : θ u v = 0 := by linarith [h.add_symm_eq_one hD.1.symm, hD.2]
      simp [huv, hvu, h0]
    · simp [huv, hvu]

/-- Corollary of `IsAllocation.sum_sdiff_eq_sub_outDegree`: after deleting the underlying edges of
any subdigraph `H ≤ G.integralDigraph θ`, the outgoing weight at `u` is at most
`m - (H.outDegree u : ℝ)`. -/
theorem IsAllocation.sum_sdiff_le_sub_outDegree (h : G.IsAllocation m θ) {H : Digraph V}
    (hHD : H ≤ G.integralDigraph θ) [DecidableRel H.Adj] (u : V) :
    (∑ v : V, if H.Adj u v ∨ H.Adj v u then 0 else θ u v) ≤ m - (H.outDegree u : ℝ) := by
  rw [h.sum_sdiff_eq_sub_outDegree hHD u]
  exact sub_le_sub_right (h.sum_out_le u) _

end AllocationSubgraphs

end IntegralAndFractional

/-! ### 3. Max-Flow Min-Cut Characterization of Allocations -/

section MaxDensityCharacterization

variable {V : Type*}

private abbrev AllocNode (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Type _ :=
  Unit ⊕ Unit ⊕ V ⊕ G.edgeFinset

private abbrev allocSource {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    AllocNode V G := Sum.inl ()

private abbrev allocSink {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    AllocNode V G := Sum.inr (Sum.inl ())

private abbrev allocVertex {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (v : V) : AllocNode V G := Sum.inr (Sum.inr (Sum.inl v))

private abbrev allocEdge {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (e : G.edgeFinset) : AllocNode V G := Sum.inr (Sum.inr (Sum.inr e))

private abbrev allocCard {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    AllocNode V G → AllocNode V G → ℕ :=
  Sum.elim
    (fun _ ↦ Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))))
    (Sum.elim
      (fun _ _ ↦ 0)
      (Sum.elim
        (fun _ ↦ Sum.elim (fun _ ↦ 0)
          (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))))
        (fun _ ↦ Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))))

private abbrev AllocArrow {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (x y : AllocNode V G) : Type :=
  Fin (allocCard x y)

private abbrev arr0 : Fin 1 := 0

private def allocCapVal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (m : ℝ) : AllocNode V G → AllocNode V G → ℝ :=
  Sum.elim
    (fun _ ↦ Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ m) (fun _ ↦ 0))))
    (Sum.elim
      (fun _ _ ↦ 0)
      (Sum.elim
        (fun v ↦ Sum.elim (fun _ ↦ 0)
          (Sum.elim (fun _ ↦ 0)
            (Sum.elim (fun _ ↦ 0) (fun e ↦ if v ∈ e.1 then (#G.edgeFinset : ℝ) + 1 else 0))))
        (fun _ ↦ Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))))

private def allocCap {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (m : ℝ) : TauCeti.Assignment (AllocArrow (G := G)) ℝ :=
  fun x y _ ↦ allocCapVal m x y

private lemma allocCap_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ allocCap (G := G) m := by
  intro x y _
  rcases x with _ | _ | v | e <;> rcases y with _ | _ | w | e' <;>
    simp only [allocCap, allocCapVal, Sum.elim_inl, Sum.elim_inr]
  all_goals first | exact le_rfl | exact hm | exact zero_le_one | (split_ifs <;> positivity)

private lemma arrowSum_allocCap_erase_sink {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (m : ℝ) :
    TauCeti.arrowSum (allocCap (G := G) m)
        (Finset.univ.erase allocSink) (Finset.univ.erase allocSink)ᶜ =
      (#G.edgeFinset : ℝ) := by
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp [allocCap, allocCapVal, Fintype.sum_sum_type]

private lemma arrowSum_allocCap_cut {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (m : ℝ) {S : Finset (AllocNode V G)}
    (hs : allocSource ∈ S) (ht : allocSink ∉ S) :
    TauCeti.arrowSum (allocCap (G := G) m) S Sᶜ =
      (∑ v : V, if allocVertex v ∉ S then m else 0) +
        (∑ v : V, ∑ e : G.edgeFinset,
          if allocVertex v ∈ S ∧ allocEdge e ∉ S then
            (if v ∈ e.1 then (#G.edgeFinset : ℝ) + 1 else 0)
          else 0) +
        (∑ e : G.edgeFinset, if allocEdge e ∈ S then (1 : ℝ) else 0) := by
  have hstep : TauCeti.arrowSum (allocCap (G := G) m) S Sᶜ =
      ∑ x : AllocNode V G, ∑ y : AllocNode V G,
        if x ∈ S ∧ y ∉ S then (allocCard x y : ℝ) * allocCapVal m x y else 0 := by
    rw [TauCeti.arrowSum_eq_sum_ite]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : x ∈ S ∧ y ∉ S
    · have hc : x ∈ S ∧ y ∈ Sᶜ := ⟨h.1, Finset.mem_compl.mpr h.2⟩
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      trans ∑ _a : AllocArrow x y, allocCapVal m x y
      · refine Finset.sum_congr rfl fun _ _ ↦ ite_eq_left_iff.mpr (fun h' ↦ absurd hc h')
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · have hc : ¬ (x ∈ S ∧ y ∈ Sᶜ) := fun h' ↦ h ⟨h'.1, Finset.mem_compl.mp h'.2⟩
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr (fun h' ↦ absurd h' hc)
  rw [hstep]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, allocCard, Sum.elim_inl, Sum.elim_inr,
    allocCapVal, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, ite_self, hs, ht,
    true_and, false_and, and_true, not_true_eq_false, not_false_eq_true,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [← add_assoc]

private lemma sum_allocArrow_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : AllocNode V G} (h : allocCard x y = 0)
    (g : AllocArrow x y → ℝ) : (∑ a : AllocArrow x y, g a) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ False.elim (by have := a.isLt; omega)

private lemma sum_allocArrow_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : AllocNode V G} (h : allocCard x y = 1)
    (g : AllocArrow x y → ℝ) : (∑ a : AllocArrow x y, g a) = g ⟨0, h ▸ Nat.zero_lt_one⟩ :=
  Fintype.sum_eq_single ⟨0, h ▸ Nat.zero_lt_one⟩ fun a ha ↦
    False.elim (ha (Fin.ext (by have := a.isLt; omega)))

private lemma excessAt_sink_alloc {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : TauCeti.Assignment (AllocArrow (G := G)) ℝ) :
    TauCeti.excessAt f allocSink =
      ∑ e : G.edgeFinset, f (x := allocEdge e) (y := allocSink) arr0 := by
  rw [TauCeti.excessAt_def]
  refine Eq.trans ?_ (rfl : (∑ e : G.edgeFinset,
      f (x := allocEdge e) (y := allocSink) ⟨0, Nat.zero_lt_one⟩) = _)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  rw [sum_allocArrow_eq_zero (x := Sum.inl ()) (y := allocSink) rfl,
    sum_allocArrow_eq_zero (x := Sum.inr (Sum.inl ())) (y := allocSink) rfl,
    sum_allocArrow_eq_zero (x := allocSink) (y := Sum.inl ()) rfl]
  simp_rw [sum_allocArrow_eq_zero (x := Sum.inr (Sum.inr (Sum.inl _))) (y := allocSink) rfl,
    sum_allocArrow_eq_zero (x := allocSink) (y := Sum.inr (Sum.inr (Sum.inl _))) rfl,
    sum_allocArrow_eq_zero (x := allocSink) (y := Sum.inr (Sum.inr (Sum.inr _))) rfl,
    sum_allocArrow_eq_one (x := Sum.inr (Sum.inr (Sum.inr _))) (y := allocSink) rfl]
  simp only [Finset.sum_const_zero, add_zero, zero_add, sub_zero]

private lemma excessAt_edge_alloc {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : TauCeti.Assignment (AllocArrow (G := G)) ℝ) (e : G.edgeFinset) :
    TauCeti.excessAt f (allocEdge e) =
      (∑ v : V, f (x := allocVertex v) (y := allocEdge e) arr0) -
        f (x := allocEdge e) (y := allocSink) arr0 := by
  rw [TauCeti.excessAt_def]
  refine Eq.trans ?_ (rfl : ((∑ v : V,
      f (x := allocVertex v) (y := allocEdge e) ⟨0, Nat.zero_lt_one⟩) -
      f (x := allocEdge e) (y := allocSink) ⟨0, Nat.zero_lt_one⟩) = _)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  rw [sum_allocArrow_eq_zero (x := Sum.inl ()) (y := allocEdge e) rfl,
    sum_allocArrow_eq_zero (x := Sum.inr (Sum.inl ())) (y := allocEdge e) rfl,
    sum_allocArrow_eq_zero (x := allocEdge e) (y := Sum.inl ()) rfl,
    sum_allocArrow_eq_one (x := allocEdge e) (y := Sum.inr (Sum.inl ())) rfl]
  simp_rw [sum_allocArrow_eq_one (x := Sum.inr (Sum.inr (Sum.inl _))) (y := allocEdge e) rfl,
    sum_allocArrow_eq_zero (x := Sum.inr (Sum.inr (Sum.inr _))) (y := allocEdge e) rfl,
    sum_allocArrow_eq_zero (x := allocEdge e) (y := Sum.inr (Sum.inr (Sum.inl _))) rfl,
    sum_allocArrow_eq_zero (x := allocEdge e) (y := Sum.inr (Sum.inr (Sum.inr _))) rfl]
  simp only [Finset.sum_const_zero, add_zero, zero_add]

private lemma excessAt_vertex_alloc {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : TauCeti.Assignment (AllocArrow (G := G)) ℝ) (u : V) :
    TauCeti.excessAt f (allocVertex u) =
      f (x := allocSource) (y := allocVertex u) arr0 -
        ∑ e : G.edgeFinset, f (x := allocVertex u) (y := allocEdge e) arr0 := by
  rw [TauCeti.excessAt_def]
  refine Eq.trans ?_ (rfl : (f (x := allocSource) (y := allocVertex u) ⟨0, Nat.zero_lt_one⟩ -
      ∑ e : G.edgeFinset, f (x := allocVertex u) (y := allocEdge e) ⟨0, Nat.zero_lt_one⟩) = _)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  rw [sum_allocArrow_eq_one (x := Sum.inl ()) (y := allocVertex u) rfl,
    sum_allocArrow_eq_zero (x := Sum.inr (Sum.inl ())) (y := allocVertex u) rfl,
    sum_allocArrow_eq_zero (x := allocVertex u) (y := Sum.inl ()) rfl,
    sum_allocArrow_eq_zero (x := allocVertex u) (y := Sum.inr (Sum.inl ())) rfl]
  simp_rw [sum_allocArrow_eq_zero (x := Sum.inr (Sum.inr (Sum.inl _))) (y := allocVertex u) rfl,
    sum_allocArrow_eq_zero (x := Sum.inr (Sum.inr (Sum.inr _))) (y := allocVertex u) rfl,
    sum_allocArrow_eq_zero (x := allocVertex u) (y := Sum.inr (Sum.inr (Sum.inl _))) rfl,
    sum_allocArrow_eq_one (x := allocVertex u) (y := Sum.inr (Sum.inr (Sum.inr _))) rfl]
  simp only [Finset.sum_const_zero, add_zero, zero_add]

private lemma allocFlow_val_eq_card_edgeFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℝ} (hm : 0 ≤ m) (hG : G.maximalDensity ≤ m)
    (f : TauCeti.Flow (allocCap (G := G) m) allocSource allocSink)
    {S : Finset (AllocNode V G)} (hs : allocSource ∈ S) (ht : allocSink ∉ S)
    (hfval : f.val = TauCeti.arrowSum (allocCap (G := G) m) S Sᶜ) :
    f.val = (#G.edgeFinset : ℝ) := by
  have hst : (allocSource (G := G)) ≠ allocSink := by simp [allocSource, allocSink]
  have hf_le : f.val ≤ (#G.edgeFinset : ℝ) := by
    have hcut := f.val_le_arrowSum (S := Finset.univ.erase allocSink)
      (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩) (Finset.notMem_erase _ _)
    rwa [arrowSum_allocCap_erase_sink] at hcut
  have hcut_eq := arrowSum_allocCap_cut m hs ht
  rw [← hfval] at hcut_eq
  have hterm1 : 0 ≤ ∑ v : V, if allocVertex v ∉ S then m else 0 :=
    Finset.sum_nonneg fun v _ ↦ by by_cases hv : allocVertex v ∉ S <;> simp [hv, hm]
  have hterm3 : 0 ≤ ∑ e : G.edgeFinset, if allocEdge e ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num
  have hterm2_nonneg : ∀ v : V, ∀ e : G.edgeFinset,
      0 ≤ if allocVertex v ∈ S ∧ allocEdge e ∉ S then
        (if v ∈ e.1 then (#G.edgeFinset : ℝ) + 1 else 0) else 0 := fun v e ↦ by
    split_ifs <;> positivity
  have hno_cross : ∀ v : V, ∀ e : G.edgeFinset,
      allocVertex v ∈ S → allocEdge e ∉ S → v ∉ e.1 := by
    intro v e hvS heS hve
    have hsingle : (#G.edgeFinset : ℝ) + 1 ≤
        ∑ v' : V, ∑ e' : G.edgeFinset,
          if allocVertex v' ∈ S ∧ allocEdge e' ∉ S then
            (if v' ∈ e'.1 then (#G.edgeFinset : ℝ) + 1 else 0) else 0 := by
      have h1 : (#G.edgeFinset : ℝ) + 1 ≤
          ∑ e' : G.edgeFinset,
            if allocVertex v ∈ S ∧ allocEdge e' ∉ S then
              (if v ∈ e'.1 then (#G.edgeFinset : ℝ) + 1 else 0) else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (fun e' _ ↦ hterm2_nonneg v e')
          (Finset.mem_univ e))
        simp [hvS, heS, hve]
      exact h1.trans (Finset.single_le_sum (fun v' _ ↦
        Finset.sum_nonneg fun e' _ ↦ hterm2_nonneg v' e') (Finset.mem_univ v))
    linarith
  let A : Finset V := Finset.univ.filter fun v ↦ allocVertex v ∉ S
  let F : Finset G.edgeFinset := Finset.univ.filter fun e ↦ allocEdge e ∈ S
  let EA : Finset G.edgeFinset := Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ A
  have hEA_compl_sub : EAᶜ ⊆ F := by
    intro e he
    simp only [EA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at he
    obtain ⟨v, hve, hvA⟩ := he
    have hvS : allocVertex v ∈ S := by simpa [A] using hvA
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    by_contra heS
    exact hno_cross v e hvS heS hve
  have hEA_eq_ind : #(G.induce (A : Set V)).edgeFinset = #EA := by
    refine Finset.card_bij
      (fun e' he' ↦ (⟨Sym2.map Subtype.val e', by
        induction e' using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he' ⊢; exact he'⟩ : G.edgeFinset))
      (fun e' he' ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
        obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv
        exact w.2)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      (fun e he ↦ by
        have heEA := (Finset.mem_filter.mp he).2
        rcases e with ⟨e1, he1⟩
        induction e1 using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he1
        have huA : u ∈ A := heEA u (by simp)
        have hvA : v ∈ A := heEA v (by simp)
        exact ⟨s(⟨u, huA⟩, ⟨v, hvA⟩), mem_edgeFinset.mpr huv, Subtype.ext rfl⟩)
  have hEA_card : (#EA : ℝ) ≤ (#A : ℝ) * m := by
    by_cases hAne : A.Nonempty
    · have hmd := (G.maximalDensity_le_iff hm).mp hG A hAne
      have hAr : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
      have hnc : ((G.induce (A : Set V)).edgeSet.ncard : ℝ) = (#EA : ℝ) := by
        rw [← (G.induce (A : Set V)).coe_edgeFinset, Set.ncard_coe_finset, hEA_eq_ind]
      rw [hnc] at hmd
      linarith [(div_le_iff₀ hAr).mp hmd]
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hEA0 : EA = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases e with ⟨e1, he1⟩
        induction e1 using Sym2.ind with | _ u v =>
        have huA := (Finset.mem_filter.mp he).2 u (by simp)
        simp [hAne] at huA
      simp [hAne, hEA0]
  have hcard_split : #EA + #EAᶜ = #G.edgeFinset := by
    rw [Finset.card_add_card_compl, Fintype.card_coe]
  have hEA_compl_le_F : (#EAᶜ : ℝ) ≤ (#F : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hEA_compl_sub)
  have hterm1_eq : ∑ v : V, (if allocVertex v ∉ S then m else 0) = (#A : ℝ) * m := by
    rw [← Finset.sum_filter]; simp [A]
  have hterm3_eq : ∑ e : G.edgeFinset, (if allocEdge e ∈ S then (1 : ℝ) else 0) = (#F : ℝ) := by
    rw [← Finset.sum_filter]; simp [F]
  have hf_ge : (#G.edgeFinset : ℝ) ≤ f.val := by
    have hsum2_nonneg : 0 ≤ ∑ v : V, ∑ e : G.edgeFinset,
        if allocVertex v ∈ S ∧ allocEdge e ∉ S then
          (if v ∈ e.1 then (#G.edgeFinset : ℝ) + 1 else 0) else 0 :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ hterm2_nonneg v e
    have hcard_r : (#EA : ℝ) + (#EAᶜ : ℝ) = (#G.edgeFinset : ℝ) := by exact_mod_cast hcard_split
    linarith
  exact le_antisymm hf_le hf_ge

private lemma exists_isAllocation_of_allocFlow_val_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℝ}
    (f : TauCeti.Flow (allocCap (G := G) m) allocSource allocSink)
    (hf_eq : f.val = (#G.edgeFinset : ℝ)) :
    ∃ θ : V → V → ℝ, G.IsAllocation m θ := by
  have hsink_val : ∑ e : G.edgeFinset, f.toFun (x := allocEdge e) (y := allocSink) arr0 =
      (#G.edgeFinset : ℝ) := by
    rw [← excessAt_sink_alloc, ← TauCeti.BoundedFlow.val_def]
    exact hf_eq
  have hedge_sat : ∀ e : G.edgeFinset,
      f.toFun (x := allocEdge e) (y := allocSink) arr0 = 1 := by
    intro e
    have hle1 : ∀ e' : G.edgeFinset,
        f.toFun (x := allocEdge e') (y := allocSink) arr0 ≤ 1 :=
      fun e' ↦ f.le_upper (x := allocEdge e') (y := allocSink) arr0
    by_contra hne
    have hlt : f.toFun (x := allocEdge e) (y := allocSink) arr0 < 1 :=
      lt_of_le_of_ne (hle1 e) hne
    have hsum_lt : ∑ e' : G.edgeFinset, f.toFun (x := allocEdge e') (y := allocSink) arr0 <
        ∑ _e' : G.edgeFinset, (1 : ℝ) :=
      Finset.sum_lt_sum (fun e' _ ↦ hle1 e') ⟨e, Finset.mem_univ e, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one] at hsum_lt
    linarith
  have hinflow_edge : ∀ e : G.edgeFinset,
      ∑ v : V, f.toFun (x := allocVertex v) (y := allocEdge e) arr0 = 1 := by
    intro e
    have hcons := f.conserve (allocEdge e) (by simp [allocEdge, allocSource])
      (by simp [allocEdge, allocSink])
    rw [excessAt_edge_alloc, hedge_sat e, sub_eq_zero] at hcons
    exact hcons
  have hzero_noninc : ∀ (v : V) (e : G.edgeFinset), v ∉ e.1 →
      f.toFun (x := allocVertex v) (y := allocEdge e) arr0 = 0 := by
    intro v e hve
    have h0 := f.nonneg (x := allocVertex v) (y := allocEdge e) arr0
    have hle := f.le_upper (x := allocVertex v) (y := allocEdge e) arr0
    change f.toFun (x := allocVertex v) (y := allocEdge e) arr0 ≤
      allocCapVal m (allocVertex v) (allocEdge e) at hle
    simp only [allocVertex, allocEdge, allocCapVal, Sum.elim_inl, Sum.elim_inr,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hve)] at hle
    exact le_antisymm hle h0
  let θ : V → V → ℝ := fun u v ↦
    if h : G.Adj u v then
      f.toFun (x := allocVertex u) (y := allocEdge ⟨s(u, v), mem_edgeFinset.mpr h⟩) arr0
    else 0
  refine ⟨θ, ?_⟩
  have hedge_pair : ∀ {u v : V} (h : G.Adj u v), θ u v + θ v u = 1 := by
    intro u v huv
    let e : G.edgeFinset := ⟨s(u, v), mem_edgeFinset.mpr huv⟩
    have he_swap : (⟨s(v, u), mem_edgeFinset.mpr huv.symm⟩ : G.edgeFinset) = e :=
      Subtype.ext Sym2.eq_swap
    have hsum1 := hinflow_edge e
    have hsub : ∑ w : V, f.toFun (x := allocVertex w) (y := allocEdge e) arr0 =
        f.toFun (x := allocVertex u) (y := allocEdge e) arr0 +
          f.toFun (x := allocVertex v) (y := allocEdge e) arr0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase u).erase v,
          f.toFun (x := allocVertex w) (y := allocEdge e) arr0 = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ hzero_noninc w e ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hw
        simp only [e, Sym2.mem_iff]
        rintro (rfl | rfl)
        · exact hw.2.1 rfl
        · exact hw.1 rfl
      rw [hrest, add_zero]
    have hθu : θ u v = f.toFun (x := allocVertex u) (y := allocEdge e) arr0 := by
      simp [θ, huv, e]
    have hθv : θ v u = f.toFun (x := allocVertex v) (y := allocEdge e) arr0 := by
      simp only [θ, huv.symm, ↓reduceDIte]
      have heq : ∀ e₁ e₂ : G.edgeFinset, e₁ = e₂ →
          f.toFun (x := allocVertex v) (y := allocEdge e₁) arr0 =
            f.toFun (x := allocVertex v) (y := allocEdge e₂) arr0 := by
        rintro _ _ rfl; rfl
      exact heq _ _ he_swap
    linarith
  refine ⟨fun u v ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj ↦ hedge_pair hadj, fun u ↦ ?_⟩
  · by_cases hadj : G.Adj u v
    · have h0 : 0 ≤ θ u v := by
        simp only [θ, hadj, ↓reduceDIte]
        exact f.nonneg (x := allocVertex u)
          (y := allocEdge ⟨s(u, v), mem_edgeFinset.mpr hadj⟩) arr0
      have h0' : 0 ≤ θ v u := by
        simp only [θ, hadj.symm, ↓reduceDIte]
        exact f.nonneg (x := allocVertex v)
          (y := allocEdge ⟨s(v, u), mem_edgeFinset.mpr hadj.symm⟩) arr0
      exact ⟨h0, by linarith [hedge_pair hadj]⟩
    · simp [θ, hadj]
  · simp [θ, hadj]
  · have hcons := f.conserve (allocVertex u) (by simp [allocVertex, allocSource])
      (by simp [allocVertex, allocSink])
    rw [excessAt_vertex_alloc, sub_eq_zero] at hcons
    have hm_le : f.toFun (x := allocSource) (y := allocVertex u) arr0 ≤ m :=
      f.le_upper (x := allocSource) (y := allocVertex u) arr0
    have hsum_le : ∑ v : V, θ u v ≤
        ∑ e : G.edgeFinset, f.toFun (x := allocVertex u) (y := allocEdge e) arr0 := by
      have hfilt : ∑ v : V, θ u v = ∑ v ∈ G.neighborFinset u, θ u v := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := G.Adj u)]
        have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.Adj u v), θ u v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [θ, (Finset.mem_filter.mp hv).2]
        rw [h0, add_zero]
        refine Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl
      rw [hfilt]
      let S_u : Finset G.edgeFinset := Finset.univ.filter fun e : G.edgeFinset ↦ u ∈ e.1
      have hbij : ∑ v ∈ G.neighborFinset u, θ u v =
          ∑ e ∈ S_u, f.toFun (x := allocVertex u) (y := allocEdge e) arr0 := by
        refine Finset.sum_bij (fun v hv ↦
            (⟨s(u, v), mem_edgeFinset.mpr ((mem_neighborFinset G u v).mp hv)⟩ : G.edgeFinset))
          (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun v₁ hv₁ v₂ _ heq ↦ by
            have hsym : s(u, v₁) = s(u, v₂) := congrArg Subtype.val heq
            rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, hvu⟩
            · exact h
            · exact absurd hvu.symm ((mem_neighborFinset G u v₁).mp hv₁).ne)
          (fun e he ↦ by
            rcases e with ⟨e1, he1⟩
            induction e1 using Sym2.ind with | _ a b =>
            have hu : u ∈ s(a, b) := (Finset.mem_filter.mp he).2
            have hadj : G.Adj a b := mem_edgeFinset.mp he1
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact ⟨b, (mem_neighborFinset G u b).mpr hadj, rfl⟩
            · exact ⟨a, (mem_neighborFinset G u a).mpr hadj.symm, Subtype.ext Sym2.eq_swap⟩)
          (fun v hv ↦ by simp [θ, (mem_neighborFinset G u v).mp hv])
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_u) fun e _ _ ↦
        f.nonneg (x := allocVertex u) (y := allocEdge e) arr0
    linarith

private lemma maximalDensity_le_of_isAllocation [Fintype V] {G : SimpleGraph V} {m : ℝ}
    (hm : 0 ≤ m) {θ : V → V → ℝ} (hθ : G.IsAllocation m θ) :
    G.maximalDensity ≤ m := by
  rw [G.maximalDensity_le_iff hm]
  intro S hS
  have hsum := hθ.sum_induce_eq_ncard_edgeSet S
  have hbd : ∑ u ∈ S, ∑ v ∈ S, θ u v ≤ (#S : ℝ) * m := by
    calc
      ∑ u ∈ S, ∑ v ∈ S, θ u v ≤ ∑ u ∈ S, ∑ v : V, θ u v :=
        Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ ↦ hθ.nonneg u v
      _ ≤ ∑ _u ∈ S, m := Finset.sum_le_sum fun u _ ↦ hθ.sum_out_le u
      _ = (#S : ℝ) * m := by simp
  have hSr : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  exact (div_le_iff₀ hSr).mpr (by linarith)

/-- **Max-flow min-cut characterization of allocations**: for `0 ≤ m`, a finite simple graph `G`
satisfies `G.maximalDensity ≤ m` if and only if `G` admits an `m`-allocation. -/
theorem maximalDensity_le_iff_exists_isAllocation [Fintype V] {G : SimpleGraph V} {m : ℝ}
    (hm : 0 ≤ m) :
    G.maximalDensity ≤ m ↔ ∃ θ : V → V → ℝ, G.IsAllocation m θ := by
  classical
  refine ⟨fun hG ↦ ?_, fun ⟨_, hθ⟩ ↦ maximalDensity_le_of_isAllocation hm hθ⟩
  have hst : (allocSource (G := G)) ≠ allocSink := by simp [allocSource, allocSink]
  obtain ⟨f, S, hs, ht, hfval⟩ :=
    TauCeti.Flow.exists_val_eq_arrowSum (cap := allocCap (G := G) m) hst (allocCap_nonneg hm)
  exact exists_isAllocation_of_allocFlow_val_eq f
    (allocFlow_val_eq_card_edgeFinset hm hG f hs ht hfval)

end MaxDensityCharacterization

/-! ### 4. Cycle-Shift Lemma -/

section CycleShift

variable {V : Type*}

/-- Minimum edge weight $\varepsilon = \min_{(x, y) \in c} \theta(x, y)$ along the directed
traversal `c.darts` of a closed walk `c` (returning `0` if `c` is empty). -/
noncomputable def shiftEps (G : SimpleGraph V) (θ : V → V → ℝ) {u₀ : V}
    (c : G.Walk u₀ u₀) : ℝ :=
  match c.darts with
  | [] => 0
  | d :: ds => ds.foldl (fun acc e ↦ min acc (θ e.fst e.snd)) (θ d.fst d.snd)

lemma shiftEps_def (G : SimpleGraph V) (θ : V → V → ℝ) {u₀ : V} (c : G.Walk u₀ u₀) :
    G.shiftEps θ c =
      match c.darts with
      | [] => 0
      | d :: ds => ds.foldl (fun acc e ↦ min acc (θ e.fst e.snd)) (θ d.fst d.snd) := rfl

private lemma foldl_min_le_init (θ : V → V → ℝ) (G : SimpleGraph V) :
    ∀ (l : List G.Dart) (a : ℝ),
      l.foldl (fun acc e ↦ min acc (θ e.fst e.snd)) a ≤ a
  | [], _ => le_rfl
  | d :: ds, a => (foldl_min_le_init θ G ds (min a (θ d.fst d.snd))).trans (min_le_left _ _)

private lemma foldl_min_le_of_mem (θ : V → V → ℝ) (G : SimpleGraph V) :
    ∀ (l : List G.Dart) (a : ℝ) {e : G.Dart}, e ∈ l →
      l.foldl (fun acc x ↦ min acc (θ x.fst x.snd)) a ≤ θ e.fst e.snd
  | d :: ds, a, e, he => by
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (foldl_min_le_init θ G ds _).trans (min_le_right _ _)
    · exact foldl_min_le_of_mem θ G ds _ hmem

private lemma le_foldl_min_iff (θ : V → V → ℝ) (G : SimpleGraph V) :
    ∀ (l : List G.Dart) (a r : ℝ),
      r ≤ l.foldl (fun acc x ↦ min acc (θ x.fst x.snd)) a ↔
        r ≤ a ∧ ∀ e ∈ l, r ≤ θ e.fst e.snd
  | [], a, r => by simp
  | d :: ds, a, r => by
    rw [List.foldl_cons, le_foldl_min_iff θ G ds, le_min_iff, List.forall_mem_cons]
    tauto

private lemma exists_eq_foldl_min (θ : V → V → ℝ) (G : SimpleGraph V) :
    ∀ (l : List G.Dart) (a : ℝ),
      l.foldl (fun acc x ↦ min acc (θ x.fst x.snd)) a = a ∨
        ∃ e ∈ l, θ e.fst e.snd = l.foldl (fun acc x ↦ min acc (θ x.fst x.snd)) a
  | [], a => .inl rfl
  | d :: ds, a => by
    rw [List.foldl_cons]
    rcases exists_eq_foldl_min θ G ds (min a (θ d.fst d.snd)) with h | ⟨e, he, heq⟩
    · rw [h]
      rcases min_choice a (θ d.fst d.snd) with hmin | hmin
      · exact .inl hmin
      · exact .inr ⟨d, List.mem_cons_self, hmin.symm⟩
    · exact .inr ⟨e, List.mem_cons_of_mem d he, heq⟩

private lemma darts_ne_nil_of_isCycle {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) : c.darts ≠ [] := by
  rw [ne_eq, Walk.darts_eq_nil]
  exact hc.not_nil

/-- `G.shiftEps θ c` is at most the weight of every dart on `c`. -/
theorem shiftEps_le_of_mem_darts {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V}
    {c : G.Walk u₀ u₀} {d : G.Dart} (hd : d ∈ c.darts) :
    G.shiftEps θ c ≤ θ d.fst d.snd := by
  rw [shiftEps_def]
  cases h : c.darts with
  | nil => simp [h] at hd
  | cons d₀ ds =>
    rw [h] at hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact foldl_min_le_init θ G ds _
    · exact foldl_min_le_of_mem θ G ds _ hmem

/-- A real `r` is at most `G.shiftEps θ c` iff it bounds every dart weight along `c`. -/
theorem le_shiftEps_iff {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) {r : ℝ} :
    r ≤ G.shiftEps θ c ↔ ∀ d ∈ c.darts, r ≤ θ d.fst d.snd := by
  rw [shiftEps_def]
  cases h : c.darts with
  | nil => exact absurd h (darts_ne_nil_of_isCycle hc)
  | cons d₀ ds =>
    rw [le_foldl_min_iff, List.forall_mem_cons]

/-- Every cycle `c` has a dart attaining the minimum weight `G.shiftEps θ c`. -/
theorem exists_mem_darts_eq_shiftEps {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ d ∈ c.darts, θ d.fst d.snd = G.shiftEps θ c := by
  rw [shiftEps_def]
  cases h : c.darts with
  | nil => exact absurd h (darts_ne_nil_of_isCycle hc)
  | cons d₀ ds =>
    rcases exists_eq_foldl_min θ G ds (θ d₀.fst d₀.snd) with heq | ⟨e, he, heq⟩
    · exact ⟨d₀, List.mem_cons_self, heq.symm⟩
    · exact ⟨e, List.mem_cons_of_mem d₀ he, heq⟩

/-- `G.shiftEps θ c` is positive iff every dart weight along `c` is positive. -/
theorem shiftEps_pos_iff {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) :
    0 < G.shiftEps θ c ↔ ∀ d ∈ c.darts, 0 < θ d.fst d.snd := by
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := exists_mem_darts_eq_shiftEps θ hc
  refine ⟨fun h d hd ↦ lt_of_lt_of_le h (shiftEps_le_of_mem_darts θ hd), fun h ↦ ?_⟩
  rw [← hd₀_eq]
  exact h d₀ hd₀

/-- For any `m`-allocation `θ`, `G.shiftEps θ c` is nonnegative. -/
theorem IsAllocation.shiftEps_nonneg [Fintype V] {G : SimpleGraph V} {m : ℝ} {θ : V → V → ℝ}
    (hθ : G.IsAllocation m θ) {u₀ : V} (c : G.Walk u₀ u₀) : 0 ≤ G.shiftEps θ c := by
  rw [shiftEps_def]
  cases h : c.darts with
  | nil => exact le_rfl
  | cons d₀ ds =>
    rw [le_foldl_min_iff]
    exact ⟨hθ.nonneg d₀.fst d₀.snd, fun e _ ↦ hθ.nonneg e.fst e.snd⟩

/-- For any `m`-allocation `θ` and cycle `c`, `G.shiftEps θ c ≤ 1`. -/
theorem IsAllocation.shiftEps_le_one [Fintype V] {G : SimpleGraph V} {m : ℝ} {θ : V → V → ℝ}
    (hθ : G.IsAllocation m θ) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    G.shiftEps θ c ≤ 1 := by
  obtain ⟨d₀, _, hd₀⟩ := exists_mem_darts_eq_shiftEps θ hc
  rw [← hd₀]
  exact hθ.le_one d₀.fst d₀.snd

/-- Cycle-shifted weight function obtained from `θ` by subtracting `shiftEps G θ c` on every
forward dart of `c` and adding `shiftEps G θ c` on every reverse dart of `c`. -/
noncomputable def shiftAllocation (G : SimpleGraph V) (θ : V → V → ℝ) {u₀ : V}
    (c : G.Walk u₀ u₀) (u v : V) : ℝ :=
  @dite ℝ (G.Adj u v) (Classical.propDecidable _)
    (fun h ↦
      @ite ℝ ((⟨(u, v), h⟩ : G.Dart) ∈ c.darts) (Classical.propDecidable _)
        (θ u v - G.shiftEps θ c)
        (@ite ℝ ((⟨(v, u), h.symm⟩ : G.Dart) ∈ c.darts) (Classical.propDecidable _)
          (θ u v + G.shiftEps θ c) (θ u v)))
    (fun _ ↦ θ u v)

private lemma isCycle_dart_symm_notMem {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) {d : G.Dart} (hd : d ∈ c.darts) : d.symm ∉ c.darts := by
  intro hsymm
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hd
  have hmem : d.symm ∈ l₁ ∨ d.symm ∈ l₂ := by
    have := hl ▸ hsymm
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h1 | heq | h2
    · exact .inl h1
    · exact absurd heq (Dart.symm_ne d)
    · exact .inr h2
  have hedges : c.edges = l₁.map Dart.edge ++ d.edge :: l₂.map Dart.edge := by
    rw [Walk.edges_eq_map_darts, hl, List.map_append, List.map_cons]
  have hnodup := hc.isTrail.edges_nodup
  rw [hedges, List.nodup_append] at hnodup
  rcases hmem with h1 | h2
  · exact hnodup.2.2 d.edge (d.edge_symm ▸ List.mem_map_of_mem h1) d.edge List.mem_cons_self rfl
  · exact (List.nodup_cons.mp hnodup.2.1).1 (d.edge_symm ▸ List.mem_map_of_mem h2)

private lemma isCycle_dart_fst_inj {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) {d₁ d₂ : G.Dart} (h₁ : d₁ ∈ c.darts) (h₂ : d₂ ∈ c.darts)
    (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  have hnodup : (c.darts.map (·.fst)).Nodup := by
    rw [c.map_fst_darts]; exact hc.nodup_dropLast_support
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h₁
  have hm : d₂ ∈ l₁ ∨ d₂ = d₁ ∨ d₂ ∈ l₂ := by
    simpa [hl] using h₂
  rw [hl, List.map_append, List.map_cons, List.nodup_append] at hnodup
  rcases hm with h | rfl | h
  · exfalso
    exact hnodup.2.2 d₁.fst (hfst ▸ List.mem_map_of_mem h) d₁.fst List.mem_cons_self rfl
  · rfl
  · exfalso
    exact (List.nodup_cons.mp hnodup.2.1).1 (hfst ▸ List.mem_map_of_mem h)

private lemma isCycle_dart_snd_inj {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    (hc : c.IsCycle) {d₁ d₂ : G.Dart} (h₁ : d₁ ∈ c.darts) (h₂ : d₂ ∈ c.darts)
    (hsnd : d₁.snd = d₂.snd) : d₁ = d₂ := by
  have hnodup : (c.darts.map (·.snd)).Nodup := by
    rw [c.map_snd_darts]; exact hc.support_nodup
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h₁
  have hm : d₂ ∈ l₁ ∨ d₂ = d₁ ∨ d₂ ∈ l₂ := by
    simpa [hl] using h₂
  rw [hl, List.map_append, List.map_cons, List.nodup_append] at hnodup
  rcases hm with h | rfl | h
  · exfalso
    exact hnodup.2.2 d₁.snd (hsnd ▸ List.mem_map_of_mem h) d₁.snd List.mem_cons_self rfl
  · rfl
  · exfalso
    exact (List.nodup_cons.mp hnodup.2.1).1 (hsnd ▸ List.mem_map_of_mem h)

private lemma isCycle_exists_out_iff_exists_in {G : SimpleGraph V} {u₀ : V} {c : G.Walk u₀ u₀}
    (u : V) : (∃ d ∈ c.darts, d.fst = u) ↔ (∃ d ∈ c.darts, d.snd = u) := by
  have h1 : (∃ d ∈ c.darts, d.fst = u) ↔ u ∈ c.darts.map (·.fst) := by simp
  have h2 : (∃ d ∈ c.darts, d.snd = u) ↔ u ∈ c.darts.map (·.snd) := by simp
  rw [h1, h2, c.map_fst_darts, c.map_snd_darts]
  exact c.tail_support_perm_dropLast_support.symm.mem_iff

theorem shiftAllocation_apply_of_mem_darts {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V}
    {c : G.Walk u₀ u₀} {d : G.Dart} (hd : d ∈ c.darts) :
    G.shiftAllocation θ c d.fst d.snd = θ d.fst d.snd - G.shiftEps θ c := by
  have hd' : (⟨(d.fst, d.snd), d.adj⟩ : G.Dart) ∈ c.darts := by simpa using hd
  simp [shiftAllocation, d.adj, hd']

theorem shiftAllocation_apply_of_symm_mem_darts {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {d : G.Dart} (hd : d ∈ c.darts) :
    G.shiftAllocation θ c d.snd d.fst = θ d.snd d.fst + G.shiftEps θ c := by
  have hns : (⟨(d.snd, d.fst), d.adj.symm⟩ : G.Dart) ∉ c.darts := by
    intro hm
    rw [show (⟨(d.snd, d.fst), d.adj.symm⟩ : G.Dart) = d.symm from Dart.ext _ _ rfl] at hm
    exact isCycle_dart_symm_notMem hc hd hm
  have hd' : (⟨(d.fst, d.snd), d.adj⟩ : G.Dart) ∈ c.darts := by simpa using hd
  simp [shiftAllocation, d.adj.symm, hns, hd']

theorem shiftAllocation_apply_of_not_mem_darts {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V}
    {c : G.Walk u₀ u₀} {u v : V} (h : G.Adj u v) (h1 : (⟨(u, v), h⟩ : G.Dart) ∉ c.darts)
    (h2 : (⟨(v, u), h.symm⟩ : G.Dart) ∉ c.darts) :
    G.shiftAllocation θ c u v = θ u v := by
  simp [shiftAllocation, h, h1, h2]

theorem shiftAllocation_apply_of_not_adj {G : SimpleGraph V} (θ : V → V → ℝ) {u₀ : V}
    (c : G.Walk u₀ u₀) {u v : V} (h : ¬ G.Adj u v) :
    G.shiftAllocation θ c u v = θ u v := by
  simp [shiftAllocation, h]

/-- Shifting weights along a cycle `c` preserves every vertex's total outgoing weight. -/
theorem sum_shiftAllocation_eq [Fintype V] (G : SimpleGraph V) (θ : V → V → ℝ) {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) (u : V) :
    ∑ v : V, G.shiftAllocation θ c u v = ∑ v : V, θ u v := by
  classical
  by_cases hout : ∃ d ∈ c.darts, d.fst = u
  · obtain ⟨d_out, hd_out, hout_fst⟩ := hout
    obtain ⟨d_in, hd_in, hin_snd⟩ := (isCycle_exists_out_iff_exists_in (c := c) u).mp
      ⟨d_out, hd_out, hout_fst⟩
    let v₁ : V := d_out.snd
    let v₂ : V := d_in.fst
    have hne : v₁ ≠ v₂ := by
      intro heq
      have hsymm : d_in = d_out.symm :=
        Dart.ext _ _ (Prod.ext heq.symm (hin_snd.trans hout_fst.symm))
      exact isCycle_dart_symm_notMem hc hd_out (hsymm ▸ hd_in)
    have hv1_val : G.shiftAllocation θ c u v₁ = θ u v₁ - G.shiftEps θ c := by
      subst hout_fst
      exact shiftAllocation_apply_of_mem_darts θ hd_out
    have hv2_val : G.shiftAllocation θ c u v₂ = θ u v₂ + G.shiftEps θ c := by
      rw [← hin_snd]
      exact shiftAllocation_apply_of_symm_mem_darts θ hc hd_in
    have hother : ∀ v : V, v ≠ v₁ → v ≠ v₂ → G.shiftAllocation θ c u v = θ u v := by
      intro v hv1 hv2
      by_cases hadj : G.Adj u v
      · refine shiftAllocation_apply_of_not_mem_darts θ hadj (fun hm ↦ hv1 ?_) (fun hm ↦ hv2 ?_)
        · have heq := isCycle_dart_fst_inj hc hm hd_out hout_fst.symm
          exact congrArg (·.snd) heq
        · have heq := isCycle_dart_snd_inj hc hm hd_in hin_snd.symm
          exact congrArg (·.fst) heq
      · exact shiftAllocation_apply_of_not_adj θ c hadj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v₂⟩)]
    have hsum_rest : ∑ v ∈ (Finset.univ.erase v₁).erase v₂, G.shiftAllocation θ c u v =
        ∑ v ∈ (Finset.univ.erase v₁).erase v₂, θ u v :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        exact hother v hv.2.1 hv.1
    rw [hsum_rest, hv1_val, hv2_val]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v₂⟩)]
    ring
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · refine shiftAllocation_apply_of_not_mem_darts θ hadj
        (fun hm ↦ hout ⟨_, hm, rfl⟩)
        (fun hm ↦ ?_)
      obtain ⟨d, hd, hfst⟩ := (isCycle_exists_out_iff_exists_in (c := c) u).mpr ⟨_, hm, rfl⟩
      exact hout ⟨d, hd, hfst⟩
    · exact shiftAllocation_apply_of_not_adj θ c hadj

/-- **Cycle-Shift Lemma (`shiftAllocation_isAllocation`)**: shifting an `m`-allocation `θ` along
any cycle `c` of `G` produces another `m`-allocation `G.shiftAllocation θ c`. -/
theorem shiftAllocation_isAllocation [Fintype V] {G : SimpleGraph V} {m : ℝ} {θ : V → V → ℝ}
    (hθ : G.IsAllocation m θ) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    G.IsAllocation m (G.shiftAllocation θ c) := by
  have hε0 : 0 ≤ G.shiftEps θ c := hθ.shiftEps_nonneg c
  have hε1 : G.shiftEps θ c ≤ 1 := hθ.shiftEps_le_one hc
  refine ⟨fun u v ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj ↦ ?_, fun u ↦ ?_⟩
  · by_cases hadj : G.Adj u v
    · by_cases h1 : (⟨(u, v), hadj⟩ : G.Dart) ∈ c.darts
      · have huv := shiftAllocation_apply_of_mem_darts θ h1
        change G.shiftAllocation θ c u v = _ at huv
        rw [huv]
        have hle := shiftEps_le_of_mem_darts θ h1
        exact ⟨sub_nonneg.mpr hle, by linarith [hθ.le_one u v]⟩
      · by_cases h2 : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ c.darts
        · have huv := shiftAllocation_apply_of_symm_mem_darts θ hc h2
          change G.shiftAllocation θ c u v = _ at huv
          rw [huv]
          have hle := shiftEps_le_of_mem_darts θ h2
          exact ⟨by linarith [hθ.nonneg u v], by linarith [hθ.add_symm_eq_one hadj]⟩
        · rw [shiftAllocation_apply_of_not_mem_darts θ hadj h1 h2]
          exact hθ.mem_Icc u v
    · rw [shiftAllocation_apply_of_not_adj θ c hadj]
      exact hθ.mem_Icc u v
  · rw [shiftAllocation_apply_of_not_adj θ c hadj]
    exact hθ.eq_zero_of_not_adj hadj
  · by_cases h1 : (⟨(u, v), hadj⟩ : G.Dart) ∈ c.darts
    · have huv := shiftAllocation_apply_of_mem_darts θ h1
      have hvu := shiftAllocation_apply_of_symm_mem_darts θ hc h1
      change G.shiftAllocation θ c u v = _ at huv
      change G.shiftAllocation θ c v u = _ at hvu
      linarith [hθ.add_symm_eq_one hadj]
    · by_cases h2 : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ c.darts
      · have huv := shiftAllocation_apply_of_symm_mem_darts θ hc h2
        have hvu := shiftAllocation_apply_of_mem_darts θ h2
        change G.shiftAllocation θ c u v = _ at huv
        change G.shiftAllocation θ c v u = _ at hvu
        linarith [hθ.add_symm_eq_one hadj]
      · rw [shiftAllocation_apply_of_not_mem_darts θ hadj h1 h2,
          shiftAllocation_apply_of_not_mem_darts θ hadj.symm h2 h1]
        exact hθ.add_symm_eq_one hadj
  · rw [sum_shiftAllocation_eq G θ hc u]
    exact hθ.sum_out_le u

/-- Exact characterization of the integral digraph of `G.shiftAllocation θ c` when
`0 < G.shiftEps θ c`: forward darts of `c` are removed from `G.integralDigraph θ`, while
reverse darts of `c` whose forward weight equals `G.shiftEps θ c` are added. -/
theorem integralDigraph_shiftAllocation_adj_iff [Fintype V] {G : SimpleGraph V} {m : ℝ}
    {θ : V → V → ℝ} (hθ : G.IsAllocation m θ) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hε : 0 < G.shiftEps θ c) (u v : V) :
    (G.integralDigraph (G.shiftAllocation θ c)).Adj u v ↔
      ∃ h : G.Adj u v,
        ((G.integralDigraph θ).Adj u v ∧ (⟨(u, v), h⟩ : G.Dart) ∉ c.darts) ∨
          ((⟨(v, u), h.symm⟩ : G.Dart) ∈ c.darts ∧ θ v u = G.shiftEps θ c) := by
  rw [integralDigraph_adj]
  constructor
  · rintro ⟨hadj, heq⟩
    refine ⟨hadj, ?_⟩
    by_cases h1 : (⟨(u, v), hadj⟩ : G.Dart) ∈ c.darts
    · exfalso
      have huv := shiftAllocation_apply_of_mem_darts θ h1
      change G.shiftAllocation θ c u v = _ at huv
      linarith [hθ.le_one u v]
    · by_cases h2 : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ c.darts
      · refine .inr ⟨h2, ?_⟩
        have huv := shiftAllocation_apply_of_symm_mem_darts θ hc h2
        change G.shiftAllocation θ c u v = _ at huv
        linarith [hθ.add_symm_eq_one hadj]
      · refine .inl ⟨(integralDigraph_adj G θ u v).mpr ⟨hadj, ?_⟩, h1⟩
        rwa [shiftAllocation_apply_of_not_mem_darts θ hadj h1 h2] at heq
  · rintro ⟨hadj, (⟨hD, h1⟩ | ⟨h2, heq⟩)⟩
    · refine ⟨hadj, ?_⟩
      have h2 : (⟨(v, u), hadj.symm⟩ : G.Dart) ∉ c.darts := by
        intro hmem
        have hle := shiftEps_le_of_mem_darts θ hmem
        have h1' := (integralDigraph_adj G θ u v).mp hD
        linarith [hθ.add_symm_eq_one hadj]
      rw [shiftAllocation_apply_of_not_mem_darts θ hadj h1 h2]
      exact ((integralDigraph_adj G θ u v).mp hD).2
    · refine ⟨hadj, ?_⟩
      have huv := shiftAllocation_apply_of_symm_mem_darts θ hc h2
      change G.shiftAllocation θ c u v = _ at huv
      linarith [hθ.add_symm_eq_one hadj]

/-- Exact characterization of the fractional subgraph of `G.shiftAllocation θ c` when
`0 < G.shiftEps θ c`. -/
theorem fracGraph_shiftAllocation_adj_iff [Fintype V] {G : SimpleGraph V} {m : ℝ}
    {θ : V → V → ℝ} (hθ : G.IsAllocation m θ) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hε : 0 < G.shiftEps θ c) (u v : V) :
    (G.fracGraph (G.shiftAllocation θ c)).Adj u v ↔
      ∃ h : G.Adj u v,
        ((⟨(u, v), h⟩ : G.Dart) ∈ c.darts ∧ G.shiftEps θ c < θ u v) ∨
          ((⟨(v, u), h.symm⟩ : G.Dart) ∈ c.darts ∧ G.shiftEps θ c < θ v u) ∨
          ((⟨(u, v), h⟩ : G.Dart) ∉ c.darts ∧ (⟨(v, u), h.symm⟩ : G.Dart) ∉ c.darts ∧
            (G.fracGraph θ).Adj u v) := by
  have hθ' := shiftAllocation_isAllocation hθ hc
  rw [hθ'.fracGraph_adj]
  constructor
  · rintro ⟨hadj, h0, h1⟩
    refine ⟨hadj, ?_⟩
    by_cases hmem1 : (⟨(u, v), hadj⟩ : G.Dart) ∈ c.darts
    · have huv := shiftAllocation_apply_of_mem_darts θ hmem1
      change G.shiftAllocation θ c u v = _ at huv
      exact .inl ⟨hmem1, by linarith⟩
    · by_cases hmem2 : (⟨(v, u), hadj.symm⟩ : G.Dart) ∈ c.darts
      · have huv := shiftAllocation_apply_of_symm_mem_darts θ hc hmem2
        change G.shiftAllocation θ c u v = _ at huv
        exact .inr (.inl ⟨hmem2, by linarith [hθ.add_symm_eq_one hadj]⟩)
      · rw [shiftAllocation_apply_of_not_mem_darts θ hadj hmem1 hmem2] at h0 h1
        exact .inr (.inr ⟨hmem1, hmem2, hθ.fracGraph_adj.mpr ⟨hadj, h0, h1⟩⟩)
  · rintro ⟨hadj, (⟨hmem1, hlt⟩ | ⟨hmem2, hlt⟩ | ⟨hmem1, hmem2, hfrac⟩)⟩
    · have huv := shiftAllocation_apply_of_mem_darts θ hmem1
      change G.shiftAllocation θ c u v = _ at huv
      exact ⟨hadj, by linarith, by linarith [hθ.le_one u v]⟩
    · have huv := shiftAllocation_apply_of_symm_mem_darts θ hc hmem2
      change G.shiftAllocation θ c u v = _ at huv
      exact ⟨hadj, by linarith [hθ.nonneg u v, hε],
        by linarith [hθ.add_symm_eq_one hadj, hlt]⟩
    · rw [shiftAllocation_apply_of_not_mem_darts θ hadj hmem1 hmem2]
      exact hθ.fracGraph_adj.mp hfrac

/-- If `c` is a cycle in `G.fracGraph θ`, then `0 < G.shiftEps θ c < 1` and shifting `θ` along
`c` produces a strictly smaller fractional subgraph `G.fracGraph (G.shiftAllocation θ c) <
G.fracGraph θ` with strictly fewer edges. -/
theorem fracGraph_shiftAllocation_lt_of_cycle [Fintype V] {G : SimpleGraph V} {m : ℝ}
    {θ : V → V → ℝ} (hθ : G.IsAllocation m θ) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hc_frac : ∀ d ∈ c.darts, (G.fracGraph θ).Adj d.fst d.snd) :
    0 < G.shiftEps θ c ∧ G.shiftEps θ c < 1 ∧
      G.fracGraph (G.shiftAllocation θ c) < G.fracGraph θ ∧
      (G.fracGraph (G.shiftAllocation θ c)).edgeSet.ncard < (G.fracGraph θ).edgeSet.ncard := by
  classical
  have hε0 : 0 < G.shiftEps θ c := (shiftEps_pos_iff θ hc).mpr fun d hd ↦
    (hθ.fracGraph_adj.mp (hc_frac d hd)).2.1
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := exists_mem_darts_eq_shiftEps θ hc
  have hε1 : G.shiftEps θ c < 1 := by
    rw [← hd₀_eq]
    exact (hθ.fracGraph_adj.mp (hc_frac d₀ hd₀)).2.2
  have hle : G.fracGraph (G.shiftAllocation θ c) ≤ G.fracGraph θ := by
    intro u v huv
    obtain ⟨hadj, (⟨hmem1, _⟩ | ⟨hmem2, _⟩ | ⟨_, _, hfrac⟩)⟩ :=
      (fracGraph_shiftAllocation_adj_iff hθ hc hε0 u v).mp huv
    · exact hc_frac ⟨(u, v), hadj⟩ hmem1
    · exact (hc_frac ⟨(v, u), hadj.symm⟩ hmem2).symm
    · exact hfrac
  have hnot : ¬ (G.fracGraph (G.shiftAllocation θ c)).Adj d₀.fst d₀.snd := by
    intro hadj'
    obtain ⟨hadj, (⟨_, hlt⟩ | ⟨hmem2, _⟩ | ⟨hmem1, _, _⟩)⟩ :=
      (fracGraph_shiftAllocation_adj_iff hθ hc hε0 d₀.fst d₀.snd).mp hadj'
    · linarith
    · rw [show (⟨(d₀.snd, d₀.fst), d₀.adj.symm⟩ : G.Dart) = d₀.symm from Dart.ext _ _ rfl] at hmem2
      exact isCycle_dart_symm_notMem hc hd₀ hmem2
    · exact hmem1 (by simpa using hd₀)
  have hlt_graph : G.fracGraph (G.shiftAllocation θ c) < G.fracGraph θ :=
    lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hc_frac d₀ hd₀)
  have hcard_lt : (G.fracGraph (G.shiftAllocation θ c)).edgeSet.ncard <
      (G.fracGraph θ).edgeSet.ncard := by
    rw [← (G.fracGraph (G.shiftAllocation θ c)).coe_edgeFinset,
      ← (G.fracGraph θ).coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨edgeFinset_mono hle, fun heq ↦ hnot ?_⟩)
    have hmem : s(d₀.fst, d₀.snd) ∈ (G.fracGraph (G.shiftAllocation θ c)).edgeFinset := by
      rw [heq, mem_edgeFinset]
      exact hc_frac d₀ hd₀
    exact mem_edgeFinset.mp hmem
  exact ⟨hε0, hε1, hlt_graph, hcard_lt⟩

end CycleShift

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `completeGraph (Fin 3)` ($K_3$) admits a `1`-allocation
(oriented cyclically $0 \to 1 \to 2 \to 0$). -/
theorem exists_isAllocation_one_completeGraph_fin_three :
    ∃ θ : Fin 3 → Fin 3 → ℝ, (completeGraph (Fin 3)).IsAllocation 1 θ := by
  let θ : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 else 0
  refine ⟨θ, fun u v ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj ↦ ?_, fun u ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [θ]
  · fin_cases u <;> fin_cases v <;> simp_all [completeGraph, θ]
  · fin_cases u <;> fin_cases v <;> simp_all [completeGraph, θ]
  · fin_cases u <;> simp [θ]

/-- Positive witness on `Fin 4`: `completeGraph (Fin 4)` ($K_4$) admits a `(3 / 2)`-allocation
(assigning $1 / 2$ to each directed edge). -/
theorem exists_isAllocation_three_halves_completeGraph_fin_four :
    ∃ θ : Fin 4 → Fin 4 → ℝ, (completeGraph (Fin 4)).IsAllocation (3 / 2) θ := by
  let θ : Fin 4 → Fin 4 → ℝ := fun u v ↦ if u ≠ v then 1 / 2 else 0
  refine ⟨θ, fun u v ↦ ?_, fun u v hadj ↦ ?_, fun u v hadj ↦ ?_, fun u ↦ ?_⟩
  · by_cases h : u = v
    · simp [θ, h]
    · simp [θ, h]; norm_num
  · simp [completeGraph] at hadj; simp [θ, hadj]
  · simp only [completeGraph, top_adj] at hadj
    simp [θ, hadj, hadj.symm]; norm_num
  · fin_cases u <;> (simp [θ, Fin.sum_univ_four]; norm_num)

/-- Negative witness on `Fin 4`: `completeGraph (Fin 4)` ($K_4$) admits no `1`-allocation,
since $m(K_4) = 3 / 2 > 1$. -/
theorem not_exists_isAllocation_one_completeGraph_fin_four :
    ¬ ∃ θ : Fin 4 → Fin 4 → ℝ, (completeGraph (Fin 4)).IsAllocation 1 θ := by
  rw [← maximalDensity_le_iff_exists_isAllocation (by norm_num : (0 : ℝ) ≤ 1)]
  have hm : (completeGraph (Fin 4)).maximalDensity = 3 / 2 := by
    simpa [completeGraph] using (maximalDensity_top (V := Fin 4)).trans (by norm_num)
  linarith

end Witnesses

end SimpleGraph
