/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Moduli.EnhancedLevelGraph
public import PaperLib.Combinatorics.FlowPolytope.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Data.Fin.Rev

/-!
# Leaky Covers of Metric Line Graphs, Cut-Slope Laws, and Ordered-Digraph Flows

Combinatorial theory of $k$-leaky covers on `TauCeti.DualGraph`, governing piecewise integer
affine maps from tropical curves to subdivided metric line graphs with log-canonical vertex
leakage `k * G.logCanonicalDegree v`. All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.DualGraph.LeakyCover`: $k$-leaky covers on a dual graph `G` with integer marking
  degree vector `x`, carrying a surjective target position map `targetPos`, positive edge slopes
  `slope`, non-horizontality, and vertex $k$-leaky log-canonical balancing.
* `TauCeti.DualGraph.LeakyCover.halfEdgeSlope`,
  `TauCeti.DualGraph.LeakyCover.localDegree`: signed half-edge slopes and local flag degree
  vectors at vertices.
* `TauCeti.DualGraph.LeakyCover.transportIso`, `TauCeti.DualGraph.LeakyCover.reverse`:
  transport along dual-graph isomorphisms and orientation reversal sending `(k, x)` to `(-k, -x)`.
* `TauCeti.DualGraph.LeakyCover.Aut`, `TauCeti.DualGraph.LeakyCover.edgePermSubgroup`,
  `TauCeti.DualGraph.LeakyCover.edgeSlopeProd`, `TauCeti.DualGraph.LeakyCover.edgeWeight`:
  leaky-cover automorphism subgroup of `HalfEdgeAut G`, parallel-edge slope-preserving
  permutations, edge-slope product, and rational tropical multiplicity weight.
* `TauCeti.DualGraph.LeakyCover.toOrderedDigraph`,
  `TauCeti.DualGraph.LeakyCover.toCanonicalOrderedDigraph`: induced `FlowPolytope.OrderedDigraph`
  under strict linear refinements of `targetPos` (canonical when `targetPos` is bijective).

## Main results

* `TauCeti.DualGraph.LeakyCover.not_isLoop`,
  `TauCeti.DualGraph.LeakyCover.numLevels_lt_card_vertex`,
  `TauCeti.DualGraph.LeakyCover.bijective_targetPos_iff_card_vertex_eq`: loop absence,
  target-level cardinality bounds, and injectivity/bijectivity equivalence.
* `TauCeti.DualGraph.LeakyCover.sum_degree_eq_k_mul_euler`,
  `TauCeti.DualGraph.LeakyCover.sum_cut_halfEdgeSlope`,
  `TauCeti.DualGraph.LeakyCover.slope_eq_of_unique_cut_edge`,
  `TauCeti.DualGraph.sum_logCanonicalDegree_of_tree_cut`,
  `TauCeti.DualGraph.LeakyCover.slope_eq_of_tree_cut`,
  `TauCeti.DualGraph.LeakyCover.slope_eq_of_genus_zero_tree_cut`: global $k$-leaky degree law,
  arbitrary vertex-cut balance, unique bridge cut-slope formula, and tree cut-slope formulas.
* `TauCeti.DualGraph.nonempty_leakyCover_neg_iff`: orientation-reversal duality for existence of
  leaky covers.
* `TauCeti.DualGraph.LeakyCover.toGraphAutHom_injective`,
  `TauCeti.DualGraph.LeakyCover.vertexEquiv_eq_one_of_injective_targetPos`,
  `TauCeti.DualGraph.LeakyCover.branchPerm_eq_one_of_mem_aut`,
  `TauCeti.DualGraph.LeakyCover.edgePermSubgroupEquivOfInjective`: automorphism rigidity and
  parallel-edge subgroup isomorphism.
* `TauCeti.DualGraph.LeakyCover.sum_src_sub_sum_dst_slope_eq`: exact vertex flow conservation on
  the induced `FlowPolytope.OrderedDigraph`.
* `TauCeti.DualGraph.twoVertexFourMarkedGraph`,
  `TauCeti.DualGraph.twoVertexFourMarkedLeakyCover`,
  `TauCeti.DualGraph.nonempty_twoVertexFourMarkedLeakyCover`,
  `TauCeti.DualGraph.isEmpty_twoVertexFourMarkedLeakyCover_unbalanced`: concrete `[Nontrivial]`
  positive and negative leaky-cover witnesses with `edgeSlopeProd = 3`, `card Aut = 1`, and
  `edgeWeight = 3`.

## References

* M. Bainbridge, D. Chen, Q. Gendron, S. Grushevsky, and M. Möller, *Compactification of strata
  of Abelian differentials*, Duke Math. J. 167 (2018), no. 12, 2347–2416,
  doi:10.1215/00127094-2018-0012.
* E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*
  (2011), Grundlehren der mathematischen Wissenschaften 268, Springer,
  doi:10.1007/978-3-540-69392-5.
* J. Harris and I. Morrison, *Moduli of Curves* (1998), Graduate Texts in Mathematics 187,
  Springer, doi:10.1007/b98867.
-/

public section

namespace TauCeti.DualGraph

open Finset Function

universe u u' u'' v

/-! ### 1. Core `LeakyCover` structure, signed half-edge slopes, and local degrees -/

section LeakyCoverCore

variable {ι : Type v}

/-- A **$k$-leaky cover** on a dual graph `G` with integer marking degree vector `x : ι → ℤ`
consists of a surjective target-position map `targetPos : G.Vertex → Fin (numLevels + 1)` onto an
ordered `(numLevels + 1)`-vertex line subdivision together with positive integer edge expansion
factors `slope : G.Edge → ℕ` such that every bounded edge maps non-horizontally between distinct
target positions and every vertex satisfies the $k$-leaky log-canonical balancing condition. -/
structure LeakyCover [Fintype ι] (G : DualGraph.{u, v} ι) (k : ℤ) (x : ι → ℤ) where
  /-- Number `c` of positive target steps, so the subdivided target has `numLevels + 1`
  vertices. -/
  numLevels : ℕ
  /-- Ordered target position `targetPos v ∈ Fin (numLevels + 1)` of each component `v`. -/
  targetPos : G.Vertex → Fin (numLevels + 1)
  /-- Every target vertex in `Fin (numLevels + 1)` is hit by at least one vertex of `G`. -/
  surjective_targetPos : Function.Surjective targetPos
  /-- Positive integer expansion factor (slope) `ω(e)` along each bounded edge `e`. -/
  slope : G.Edge → ℕ
  /-- Every bounded edge has strictly positive expansion factor `0 < slope e`. -/
  slope_pos (e : G.Edge) : 0 < slope e
  /-- Every bounded edge connects vertices at distinct target positions (nonzero slope). -/
  nonHorizontal (e : G.Edge) : targetPos (G.endpoint e 0) ≠ targetPos (G.endpoint e 1)
  /-- Vertex $k$-leaky balancing: signed marked degrees plus signed incident half-edge slopes equal
  `k * (2 * g(v) - 2 + val(v) + n(v))`. -/
  vertexLeakyBalance (v : G.Vertex) :
    (∑ a ∈ Finset.univ.filter (G.marking · = v), x a) +
      (∑ h ∈ G.halfEdgesAt v,
        if targetPos (G.endpoint h.1 h.2.rev) < targetPos (G.endpoint h.1 h.2) then (slope h.1 : ℤ)
        else -(slope h.1 : ℤ)) =
      k * (2 * (G.genus v : ℤ) - 2 + (G.valence v : ℤ) + (G.numMarkings v : ℤ))

namespace LeakyCover

variable [Fintype ι] {G : DualGraph.{u, v} ι} {k : ℤ} {x : ι → ℤ}

/-- Extensionality for `LeakyCover`: two leaky covers are equal if and only if they have the same
`numLevels`, the same underlying `ℕ`-valued `targetPos` at every vertex, and the same `slope` on
every edge. -/
@[ext] theorem ext {π₁ π₂ : LeakyCover G k x} (hL : π₁.numLevels = π₂.numLevels)
    (hpos : ∀ v : G.Vertex, (π₁.targetPos v : ℕ) = (π₂.targetPos v : ℕ))
    (hslope : ∀ e : G.Edge, π₁.slope e = π₂.slope e) : π₁ = π₂ := by
  cases π₁ with | mk c₁ tp₁ _ sl₁ _ _ _ =>
  cases π₂ with | mk c₂ tp₂ _ sl₂ _ _ _ =>
  dsimp only at hL hpos hslope
  subst hL
  obtain rfl : tp₁ = tp₂ := funext fun v ↦ Fin.ext (hpos v)
  obtain rfl : sl₁ = sl₂ := funext hslope
  rfl

/-- Every bounded edge of a leaky cover has nonzero expansion factor. -/
theorem slope_ne_zero (π : LeakyCover G k x) (e : G.Edge) : π.slope e ≠ 0 :=
  (π.slope_pos e).ne'

/-- Every bounded edge `e` separates its two endpoints `(e, i)` and `(e, i.rev)` under
`π.targetPos`. -/
theorem targetPos_endpoint_ne_rev (π : LeakyCover G k x) (e : G.Edge) (i : Fin 2) :
    π.targetPos (G.endpoint e i) ≠ π.targetPos (G.endpoint e i.rev) := by
  fin_cases i
  exacts [π.nonHorizontal e, (π.nonHorizontal e).symm]

/-- Signed **half-edge slope** at a half-edge `h = (e, i)` attached to `v = G.endpoint e i`:
`+(π.slope e : ℤ)` when the opposite branch `G.endpoint e i.rev` lies strictly to the left of `v`,
and `-(π.slope e : ℤ)` when the opposite branch lies strictly to the right of `v`. -/
@[expose] def halfEdgeSlope (π : LeakyCover G k x) (h : G.Edge × Fin 2) : ℤ :=
  if π.targetPos (G.endpoint h.1 h.2.rev) < π.targetPos (G.endpoint h.1 h.2) then
    (π.slope h.1 : ℤ)
  else -(π.slope h.1 : ℤ)

/-- Defining equation for `LeakyCover.halfEdgeSlope`. -/
lemma halfEdgeSlope_def (π : LeakyCover G k x) (h : G.Edge × Fin 2) :
    π.halfEdgeSlope h =
      if π.targetPos (G.endpoint h.1 h.2.rev) < π.targetPos (G.endpoint h.1 h.2) then
        (π.slope h.1 : ℤ)
      else -(π.slope h.1 : ℤ) := rfl

/-- On an outgoing rightward half-edge `(e, i)`
(`targetPos (endpoint e i) < targetPos (endpoint e i.rev)`), `halfEdgeSlope` is `-(π.slope e)`. -/
theorem halfEdgeSlope_of_lt {π : LeakyCover G k x} {e : G.Edge} {i : Fin 2}
    (hlt : π.targetPos (G.endpoint e i) < π.targetPos (G.endpoint e i.rev)) :
    π.halfEdgeSlope (e, i) = -(π.slope e : ℤ) := by
  simp [halfEdgeSlope_def, not_lt_of_gt hlt]

/-- On an incoming leftward half-edge `(e, i)`
(`targetPos (endpoint e i.rev) < targetPos (endpoint e i)`), `halfEdgeSlope` is `π.slope e`. -/
theorem halfEdgeSlope_of_gt {π : LeakyCover G k x} {e : G.Edge} {i : Fin 2}
    (hgt : π.targetPos (G.endpoint e i.rev) < π.targetPos (G.endpoint e i)) :
    π.halfEdgeSlope (e, i) = (π.slope e : ℤ) := by
  simp [halfEdgeSlope_def, hgt]

/-- Every half-edge slope is nonzero, since `0 < π.slope e`. -/
theorem halfEdgeSlope_ne_zero (π : LeakyCover G k x) (h : G.Edge × Fin 2) :
    π.halfEdgeSlope h ≠ 0 := by
  have hpos := π.slope_pos h.1
  rw [halfEdgeSlope_def]
  split_ifs <;> omega

/-- Opposite half-edges `(e, i)` and `(e, i.rev)` of any bounded edge carry opposite signed slopes
summing to `0`. -/
@[simp, grind =] theorem halfEdgeSlope_add_rev (π : LeakyCover G k x) (e : G.Edge) (i : Fin 2) :
    π.halfEdgeSlope (e, i) + π.halfEdgeSlope (e, i.rev) = 0 := by
  rcases lt_or_gt_of_ne (π.targetPos_endpoint_ne_rev e i) with h | h
  · rw [π.halfEdgeSlope_of_lt h, π.halfEdgeSlope_of_gt (by simpa using h)]
    ring
  · rw [π.halfEdgeSlope_of_gt h, π.halfEdgeSlope_of_lt (by simpa using h)]
    ring

/-- Vertex $k$-leaky balancing expressed via `halfEdgeSlope` and `G.logCanonicalDegree`. -/
theorem vertexLeakyBalance_eq (π : LeakyCover G k x) (v : G.Vertex) :
    (∑ a ∈ Finset.univ.filter (G.marking · = v), x a) +
      (∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h) = k * G.logCanonicalDegree v := by
  rw [logCanonicalDegree_def]
  exact π.vertexLeakyBalance v

/-- A dual graph admitting a leaky cover has no loop edges, since `nonHorizontal` separates the
endpoints of every edge. -/
theorem not_isLoop (π : LeakyCover G k x) (e : G.Edge) : ¬ G.IsLoop e := fun hloop ↦
  π.nonHorizontal e (congrArg π.targetPos (isLoop_iff.mp hloop))

/-- The loop finset `G.loopFinset` of any dual graph admitting a leaky cover is empty. -/
theorem loopFinset_eq_empty (π : LeakyCover G k x) : G.loopFinset = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ π.not_isLoop e (mem_loopFinset_iff.mp he)

/-- Because `π.targetPos : G.Vertex → Fin (π.numLevels + 1)` is surjective, the number of positive
steps `π.numLevels` is strictly less than `Fintype.card G.Vertex`. -/
theorem numLevels_lt_card_vertex (π : LeakyCover G k x) :
    π.numLevels < Fintype.card G.Vertex := by
  have hle := Fintype.card_le_of_surjective π.targetPos π.surjective_targetPos
  rw [Fintype.card_fin] at hle
  omega

/-- For a leaky cover `π`, the surjective map `π.targetPos` is bijective (equivalently injective)
if and only if `Fintype.card G.Vertex = π.numLevels + 1`. -/
theorem bijective_targetPos_iff_card_vertex_eq (π : LeakyCover G k x) :
    Function.Bijective π.targetPos ↔ Fintype.card G.Vertex = π.numLevels + 1 :=
  ⟨fun hbij ↦ by simpa [Fintype.card_fin] using Fintype.card_of_bijective hbij, fun hcard ↦
    (Fintype.bijective_iff_surjective_and_card π.targetPos).mpr
      ⟨π.surjective_targetPos, by rw [hcard, Fintype.card_fin]⟩⟩

/-- Injectivity of `π.targetPos` is equivalent to bijectivity, since `π.targetPos` is
surjective. -/
theorem injective_targetPos_iff_bijective (π : LeakyCover G k x) :
    Function.Injective π.targetPos ↔ Function.Bijective π.targetPos :=
  ⟨fun hinj ↦ ⟨hinj, π.surjective_targetPos⟩, fun hbij ↦ hbij.1⟩

/-- The **local degree vector** at a vertex `v : G.Vertex` on the disjoint union of markings
incident to `v` and bounded half-edges incident to `v`. -/
@[expose] def localDegree (π : LeakyCover G k x) (v : G.Vertex) :
    {a : ι // G.marking a = v} ⊕ G.halfEdgesAt v → ℤ
  | Sum.inl a => x a.1
  | Sum.inr h => π.halfEdgeSlope h.1

/-- Defining equation for `LeakyCover.localDegree`. -/
lemma localDegree_def (π : LeakyCover G k x) (v : G.Vertex)
    (s : {a : ι // G.marking a = v} ⊕ G.halfEdgesAt v) :
    π.localDegree v s = match s with
      | Sum.inl a => x a.1
      | Sum.inr h => π.halfEdgeSlope h.1 := rfl

/-- Evaluation of `LeakyCover.localDegree` on a marked leg `Sum.inl a`. -/
@[simp, grind =] theorem localDegree_inl (π : LeakyCover G k x) (v : G.Vertex)
    (a : {a : ι // G.marking a = v}) : π.localDegree v (Sum.inl a) = x a.1 := rfl

/-- Evaluation of `LeakyCover.localDegree` on an incident half-edge `Sum.inr h`. -/
@[simp, grind =] theorem localDegree_inr (π : LeakyCover G k x) (v : G.Vertex)
    (h : G.halfEdgesAt v) : π.localDegree v (Sum.inr h) = π.halfEdgeSlope h.1 := rfl

/-- The local degrees across all flags (marked legs and bounded half-edges) attached to `v` sum to
`k * G.logCanonicalDegree v`. -/
theorem sum_localDegree_eq (π : LeakyCover G k x) (v : G.Vertex) :
    ∑ s : {a : ι // G.marking a = v} ⊕ G.halfEdgesAt v, π.localDegree v s =
      k * G.logCanonicalDegree v := by
  rw [Fintype.sum_sum_type]
  have hmark : (∑ a : {a : ι // G.marking a = v}, x a.1) =
      ∑ a ∈ Finset.univ.filter (G.marking · = v), x a := by
    rw [← Finset.sum_subtype (Finset.univ.filter (G.marking · = v))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) x]
  have hhalf : (∑ h : G.halfEdgesAt v, π.halfEdgeSlope h.1) =
      ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h := Finset.sum_coe_sort (G.halfEdgesAt v) _
  simp only [localDegree_inl, localDegree_inr, hmark, hhalf]
  exact π.vertexLeakyBalance_eq v

end LeakyCover

end LeakyCoverCore

/-! ### 2. Global degree law, vertex cuts, tree cut-slopes, transport, and reversal -/

section GlobalAndCutLaws

private lemma sum_fiber_mem_eq {α β M : Type*} [Fintype α] [DecidableEq β] [AddCommMonoid M]
    (f : α → β) (S : Finset β) (w : α → M) :
    (∑ v ∈ S, ∑ a ∈ Finset.univ.filter (f · = v), w a) =
      ∑ a ∈ Finset.univ.filter (f · ∈ S), w a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S)
    (s := Finset.univ.filter (f · ∈ S)) (fun a ha ↦ (Finset.mem_filter.mp ha).2) w]
  refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ hv, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

private lemma unique_cut_halfEdge_singleton {ι : Type v} {G : DualGraph.{u, v} ι}
    {S : Finset G.Vertex} {e : G.Edge} {i : Fin 2} (hi : G.endpoint e i ∈ S)
    (hirev : G.endpoint e i.rev ∉ S)
    (huniq : ∀ e' : G.Edge, ∀ j : Fin 2, G.endpoint e' j ∈ S → G.endpoint e' j.rev ∉ S → e' = e) :
    Finset.univ.filter
      (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∉ S) =
      {(e, i)} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hi, hirev], fun h hh ↦ ?_⟩
  obtain ⟨hS, hnotS⟩ := (Finset.mem_filter.mp hh).2
  obtain rfl : h.1 = e := huniq h.1 h.2 hS hnotS
  rcases Fin.fin_two_eq_or_eq_rev i h.2 with hj | hj
  · exact Prod.ext rfl hj
  · exfalso
    rw [hj] at hS
    exact hirev hS

variable {ι : Type v} [Fintype ι]

namespace LeakyCover

variable {G : DualGraph.{u, v} ι} {k : ℤ} {x : ι → ℤ}

/-- **Global $k$-leaky degree law**: the marked end degrees sum to
`k * (2 * (G.arithmeticGenus : ℤ) - 2 + (Fintype.card ι : ℤ))`. -/
theorem sum_degree_eq_k_mul_euler (π : LeakyCover G k x) :
    ∑ a : ι, x a = k * (2 * (G.arithmeticGenus : ℤ) - 2 + (Fintype.card ι : ℤ)) := by
  -- Step 1: Sum vertex balancing over all vertices of `G`.
  have hsum : (∑ v : G.Vertex, ∑ a ∈ Finset.univ.filter (G.marking · = v), x a) +
      (∑ v : G.Vertex, ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h) =
      k * ∑ v : G.Vertex, G.logCanonicalDegree v := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ π.vertexLeakyBalance_eq v
  -- Step 2: Partition markings across vertices and cancel opposite half-edge pairs.
  have hmark := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := G.marking)
    (fun _ _ ↦ Finset.mem_univ _) x
  have hhalf : (∑ v : G.Vertex, ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h) = 0 := by
    simp_rw [halfEdgesAt_def]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2) (fun _ _ ↦ Finset.mem_univ _)
      π.halfEdgeSlope, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun e _ ↦ (Fin.sum_univ_two _).trans (π.halfEdgeSlope_add_rev e 0)
  rw [hmark, hhalf, add_zero, G.sum_logCanonicalDegree] at hsum
  exact hsum

/-- **General vertex-cut balance identity**: for any vertex subset `S : Finset G.Vertex`, the sum of
marked degrees on `S` plus the signed half-edge slopes of half-edges attached to `S` whose opposite
branch lies outside `S` equals `k * ∑ v ∈ S, G.logCanonicalDegree v`. -/
theorem sum_cut_halfEdgeSlope (π : LeakyCover G k x) (S : Finset G.Vertex) :
    (∑ v ∈ S, ∑ a ∈ Finset.univ.filter (G.marking · = v), x a) +
      (∑ h ∈ Finset.univ.filter
        (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∉ S),
        π.halfEdgeSlope h) =
      k * ∑ v ∈ S, G.logCanonicalDegree v := by
  -- Step 1: Sum vertex balancing over `v ∈ S`.
  have hsum : (∑ v ∈ S, ∑ a ∈ Finset.univ.filter (G.marking · = v), x a) +
      (∑ v ∈ S, ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h) =
      k * ∑ v ∈ S, G.logCanonicalDegree v := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ π.vertexLeakyBalance_eq v
  -- Step 2: Partition incident half-edges into internal edges of `S` and cut half-edges.
  have hhalfS : (∑ v ∈ S, ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h) =
      ∑ h ∈ Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S),
        π.halfEdgeSlope h := by
    simp_rw [halfEdgesAt_def]
    exact sum_fiber_mem_eq (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2) S π.halfEdgeSlope
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S))
    (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2.rev ∈ S) π.halfEdgeSlope).symm
  simp only [Finset.filter_filter] at hsplit
  -- Step 3: Cancel internal edge pairs inside `S`.
  have hint : (∑ h ∈ Finset.univ.filter
      (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∈ S),
      π.halfEdgeSlope h) = 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases h0 : G.endpoint e 0 ∈ S <;> by_cases h1 : G.endpoint e 1 ∈ S
    · simp only [show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl,
        h0, h1, and_self, ↓reduceIte]
      exact π.halfEdgeSlope_add_rev e 0
    all_goals simp [show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl, h0, h1]
  rw [hhalfS, hsplit, hint, zero_add] at hsum
  exact hsum

/-- Fiberwise simplification of marked degrees over a vertex subset `S : Finset G.Vertex`. -/
theorem sum_marking_mem_eq (G : DualGraph.{u, v} ι) (S : Finset G.Vertex) (w : ι → ℤ) :
    (∑ v ∈ S, ∑ a ∈ Finset.univ.filter (G.marking · = v), w a) =
      ∑ a ∈ Finset.univ.filter (G.marking · ∈ S), w a :=
  sum_fiber_mem_eq G.marking S w

/-- **Unique bridge cut-slope formula**: if `e` is the unique edge crossing `(S, Sᶜ)` with
`G.endpoint e i ∈ S`, `G.endpoint e i.rev ∉ S`, and `e` directed rightward out of `S`
(`π.targetPos (G.endpoint e i) < π.targetPos (G.endpoint e i.rev)`), then
`(π.slope e : ℤ) = (∑ a with G.marking a ∈ S, x a) - k * ∑ v ∈ S, G.logCanonicalDegree v`. -/
theorem slope_eq_of_unique_cut_edge (π : LeakyCover G k x) {S : Finset G.Vertex}
    {e : G.Edge} {i : Fin 2} (hi : G.endpoint e i ∈ S) (hirev : G.endpoint e i.rev ∉ S)
    (huniq : ∀ e' : G.Edge, ∀ j : Fin 2, G.endpoint e' j ∈ S → G.endpoint e' j.rev ∉ S → e' = e)
    (hdir : π.targetPos (G.endpoint e i) < π.targetPos (G.endpoint e i.rev)) :
    (π.slope e : ℤ) =
      (∑ a ∈ Finset.univ.filter (G.marking · ∈ S), x a) -
        k * ∑ v ∈ S, G.logCanonicalDegree v := by
  have hcut := π.sum_cut_halfEdgeSlope S
  rw [sum_marking_mem_eq, unique_cut_halfEdge_singleton hi hirev huniq, Finset.sum_singleton,
    π.halfEdgeSlope_of_lt hdir] at hcut
  linarith

end LeakyCover

/-- **Tree-cut log-canonical sum identity**: if `(S, Sᶜ)` is crossed by a unique bridge edge `e`
(`G.endpoint e i ∈ S`, `G.endpoint e i.rev ∉ S`) and the induced subgraph on `S` is a tree
(`#{e' | endpoint e' 0 ∈ S ∧ endpoint e' 1 ∈ S} + 1 = S.card`), then
`∑ v ∈ S, G.logCanonicalDegree v = 2 * ∑ v ∈ S, G.genus v - 1 + #{a | G.marking a ∈ S}`. -/
theorem sum_logCanonicalDegree_of_tree_cut {G : DualGraph.{u, v} ι} {S : Finset G.Vertex}
    {e : G.Edge} {i : Fin 2} (hi : G.endpoint e i ∈ S) (hirev : G.endpoint e i.rev ∉ S)
    (huniq : ∀ e' : G.Edge, ∀ j : Fin 2, G.endpoint e' j ∈ S → G.endpoint e' j.rev ∉ S → e' = e)
    (htree : (Finset.univ.filter
      (fun e' : G.Edge ↦ G.endpoint e' 0 ∈ S ∧ G.endpoint e' 1 ∈ S)).card + 1 = S.card) :
    ∑ v ∈ S, G.logCanonicalDegree v =
      2 * (∑ v ∈ S, (G.genus v : ℤ)) - 1 +
        ((Finset.univ.filter (G.marking · ∈ S)).card : ℤ) := by
  -- Step 1: Express total valence on `S` as `2 * |E_S| + 1 = 2 * |S| - 1`.
  have hvalS : ∑ v ∈ S, G.valence v =
      2 * (Finset.univ.filter
        (fun e' : G.Edge ↦ G.endpoint e' 0 ∈ S ∧ G.endpoint e' 1 ∈ S)).card + 1 := by
    have h1 : ∑ v ∈ S, G.valence v =
        (Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S)).card := by
      simpa only [valence_def, Finset.sum_const, smul_eq_mul, mul_one] using
        sum_fiber_mem_eq (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2) S (fun _ ↦ (1 : ℕ))
    have hsplit : (Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S)).card =
        (Finset.univ.filter
          (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∈ S)).card +
        (Finset.univ.filter
          (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∉ S)).card := by
      simpa only [Finset.filter_filter, Finset.sum_const, smul_eq_mul, mul_one] using
        (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S))
          (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2.rev ∈ S) (fun _ ↦ (1 : ℕ))).symm
    have hintCard : (Finset.univ.filter
        (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∈ S)).card =
        2 * (Finset.univ.filter
          (fun e' : G.Edge ↦ G.endpoint e' 0 ∈ S ∧ G.endpoint e' 1 ∈ S)).card := by
      let E_S := Finset.univ.filter (fun e' : G.Edge ↦ G.endpoint e' 0 ∈ S ∧ G.endpoint e' 1 ∈ S)
      have heq : Finset.univ.filter
          (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S ∧ G.endpoint h.1 h.2.rev ∈ S) =
          E_S ×ˢ (Finset.univ : Finset (Fin 2)) := by
        ext ⟨e', j⟩
        fin_cases j <;> simp [E_S, show (0 : Fin 2).rev = 1 from rfl,
          show (1 : Fin 2).rev = 0 from rfl, and_comm]
      rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [h1, hsplit, hintCard, unique_cut_halfEdge_singleton hi hirev huniq, Finset.card_singleton]
  -- Step 2: Combine valence and marking counts into the sum of log-canonical degrees.
  have hmarkS : ∑ v ∈ S, G.numMarkings v = (Finset.univ.filter (G.marking · ∈ S)).card := by
    simpa only [numMarkings_def, Finset.sum_const, smul_eq_mul, mul_one] using
      sum_fiber_mem_eq G.marking S (fun _ ↦ (1 : ℕ))
  have hvalZ : (∑ v ∈ S, (G.valence v : ℤ)) = 2 * (S.card : ℤ) - 1 := by
    have h1 : (∑ v ∈ S, (G.valence v : ℤ)) = ((∑ v ∈ S, G.valence v : ℕ) : ℤ) :=
      (Nat.cast_sum S G.valence).symm
    omega
  have hmarkZ : (∑ v ∈ S, (G.numMarkings v : ℤ)) =
      ((Finset.univ.filter (G.marking · ∈ S)).card : ℤ) := by
    rw [← Nat.cast_sum, hmarkS]
  simp only [logCanonicalDegree_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linarith

namespace LeakyCover

variable {G : DualGraph.{u, v} ι} {k : ℤ} {x : ι → ℤ}

/-- **Tree cut-slope formula**: if `(S, Sᶜ)` is crossed by a unique rightward-directed bridge edge
`e` (`G.endpoint e i ∈ S`, `G.endpoint e i.rev ∉ S`,
`π.targetPos (G.endpoint e i) < π.targetPos (G.endpoint e i.rev)`) and the induced subgraph on `S`
is a tree, then `(π.slope e : ℤ)` is uniquely determined by the genera and marked legs in `S`. -/
theorem slope_eq_of_tree_cut (π : LeakyCover G k x) {S : Finset G.Vertex}
    {e : G.Edge} {i : Fin 2} (hi : G.endpoint e i ∈ S) (hirev : G.endpoint e i.rev ∉ S)
    (huniq : ∀ e' : G.Edge, ∀ j : Fin 2, G.endpoint e' j ∈ S → G.endpoint e' j.rev ∉ S → e' = e)
    (htree : (Finset.univ.filter
      (fun e' : G.Edge ↦ G.endpoint e' 0 ∈ S ∧ G.endpoint e' 1 ∈ S)).card + 1 = S.card)
    (hdir : π.targetPos (G.endpoint e i) < π.targetPos (G.endpoint e i.rev)) :
    (π.slope e : ℤ) =
      (∑ a ∈ Finset.univ.filter (G.marking · ∈ S), x a) -
        k * (2 * (∑ v ∈ S, (G.genus v : ℤ)) - 1 +
          ((Finset.univ.filter (G.marking · ∈ S)).card : ℤ)) := by
  rw [π.slope_eq_of_unique_cut_edge hi hirev huniq hdir,
    sum_logCanonicalDegree_of_tree_cut hi hirev huniq htree]

/-- **Genus-zero tree cut-slope corollary**: when every vertex in the tree component `S` has genus
`0`, the unique rightward bridge edge `e` out of `S` has slope
`(∑ a with G.marking a ∈ S, x a) - k * (#{a | G.marking a ∈ S} - 1)`. -/
theorem slope_eq_of_genus_zero_tree_cut (π : LeakyCover G k x) {S : Finset G.Vertex}
    {e : G.Edge} {i : Fin 2} (hi : G.endpoint e i ∈ S) (hirev : G.endpoint e i.rev ∉ S)
    (huniq : ∀ e' : G.Edge, ∀ j : Fin 2, G.endpoint e' j ∈ S → G.endpoint e' j.rev ∉ S → e' = e)
    (htree : (Finset.univ.filter
      (fun e' : G.Edge ↦ G.endpoint e' 0 ∈ S ∧ G.endpoint e' 1 ∈ S)).card + 1 = S.card)
    (hdir : π.targetPos (G.endpoint e i) < π.targetPos (G.endpoint e i.rev))
    (hg0 : ∀ v ∈ S, G.genus v = 0) :
    (π.slope e : ℤ) =
      (∑ a ∈ Finset.univ.filter (G.marking · ∈ S), x a) -
        k * (((Finset.univ.filter (G.marking · ∈ S)).card : ℤ) - 1) := by
  have hgsum : ∑ v ∈ S, (G.genus v : ℤ) = 0 := Finset.sum_eq_zero fun v hv ↦ by simp [hg0 v hv]
  rw [π.slope_eq_of_tree_cut hi hirev huniq htree hdir, hgsum]
  ring

/-- Transport a leaky cover `π` along a dual-graph isomorphism `f : G.Iso H`. -/
@[expose] def transportIso (π : LeakyCover G k x) {H : DualGraph.{u', v} ι} (f : G.Iso H) :
    LeakyCover H k x where
  numLevels := π.numLevels
  targetPos w := π.targetPos (f.vertexEquiv.symm w)
  surjective_targetPos d :=
    let ⟨v, hv⟩ := π.surjective_targetPos d
    ⟨f.vertexEquiv v, by simpa using hv⟩
  slope e' := π.slope (f.edgeEquiv.symm e')
  slope_pos e' := π.slope_pos (f.edgeEquiv.symm e')
  nonHorizontal e' hEq := π.nonHorizontal (f.edgeEquiv.symm e') <| by
    rcases Sym2.eq_iff.mp (f.symm.mk_endpoint_edgeEquiv e') with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [Iso.symm_vertexEquiv, Iso.symm_edgeEquiv] at h0 h1
    · rw [h0, h1, hEq]
    · rw [h0, h1, hEq.symm]
  vertexLeakyBalance w := by
    let v := f.vertexEquiv.symm w
    have hmark : Finset.univ.filter (H.marking · = w) = Finset.univ.filter (G.marking · = v) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, v, ← f.vertexEquiv_marking a,
        ← Equiv.eq_symm_apply]
    have hhalf : (∑ h ∈ H.halfEdgesAt w,
        if π.targetPos (f.vertexEquiv.symm (H.endpoint h.1 h.2.rev)) <
            π.targetPos (f.vertexEquiv.symm (H.endpoint h.1 h.2)) then
          (π.slope (f.edgeEquiv.symm h.1) : ℤ)
        else -(π.slope (f.edgeEquiv.symm h.1) : ℤ)) =
        ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h := by
      simp only [halfEdgesAt_def, Finset.sum_filter, Fintype.sum_prod_type, ← f.edgeEquiv.sum_comp]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hvw : f.vertexEquiv v = w := f.vertexEquiv.apply_symm_apply w
      rcases Sym2.eq_iff.mp (f.mk_endpoint_edgeEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp only [Fin.sum_univ_two, show (0 : Fin 2).rev = 1 from rfl,
          show (1 : Fin 2).rev = 0 from rfl, h0, h1, ← hvw, Equiv.symm_apply_apply,
          f.vertexEquiv.injective.eq_iff, halfEdgeSlope_def, add_comm]
    have hrhs : 2 * (H.genus w : ℤ) - 2 + (H.valence w : ℤ) + (H.numMarkings w : ℤ) =
        G.logCanonicalDegree v := by
      rw [← H.logCanonicalDegree_def w,
        show w = f.vertexEquiv v from (f.vertexEquiv.apply_symm_apply w).symm,
        f.logCanonicalDegree_vertexEquiv v]
    rw [hmark, hhalf, hrhs]
    exact π.vertexLeakyBalance_eq v

/-- Transport along `f : G.Iso H` preserves `numLevels`. -/
@[simp, grind =] theorem transportIso_numLevels (π : LeakyCover G k x)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) : (π.transportIso f).numLevels = π.numLevels := rfl

/-- Transport along `f : G.Iso H` carries `π.targetPos v` to `(π.transportIso f).targetPos`. -/
@[simp, grind =] theorem transportIso_targetPos (π : LeakyCover G k x)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (v : G.Vertex) :
    (π.transportIso f).targetPos (f.vertexEquiv v) = π.targetPos v := by
  simp [transportIso]

/-- Transport along `f : G.Iso H` carries `π.slope e` to `(π.transportIso f).slope`. -/
@[simp, grind =] theorem transportIso_slope (π : LeakyCover G k x)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (e : G.Edge) :
    (π.transportIso f).slope (f.edgeEquiv e) = π.slope e := by
  simp [transportIso]

/-- Transport along the identity isomorphism `Iso.refl G` fixes `π`. -/
@[simp, grind =] theorem transportIso_refl (π : LeakyCover G k x) :
    π.transportIso (Iso.refl G) = π := by
  ext <;> simp [transportIso]

/-- Transport is functorial with respect to composition `f.trans g` of dual-graph isomorphisms. -/
@[simp, grind =] theorem transportIso_trans (π : LeakyCover G k x) {H : DualGraph.{u', v} ι}
    {K : DualGraph.{u'', v} ι} (f : G.Iso H) (g : H.Iso K) :
    (π.transportIso f).transportIso g = π.transportIso (f.trans g) := by
  ext <;> simp [transportIso]

/-- **Orientation reversal** of a leaky cover `π`, reversing target order via `Fin.rev` while
negating both the leakiness parameter `k` and the marking degree vector `x`. -/
@[expose] def reverse (π : LeakyCover G k x) : LeakyCover G (-k) (-x) where
  numLevels := π.numLevels
  targetPos v := (π.targetPos v).rev
  surjective_targetPos d :=
    let ⟨v, hv⟩ := π.surjective_targetPos d.rev
    ⟨v, by simp [hv]⟩
  slope := π.slope
  slope_pos := π.slope_pos
  nonHorizontal e hEq := π.nonHorizontal e (Fin.rev_injective hEq)
  vertexLeakyBalance v := by
    have hbal := π.vertexLeakyBalance v
    have hmark : (∑ a ∈ Finset.univ.filter (G.marking · = v), (-x) a) =
        -(∑ a ∈ Finset.univ.filter (G.marking · = v), x a) := by
      simp [Pi.neg_apply, Finset.sum_neg_distrib]
    have hhalf : (∑ h ∈ G.halfEdgesAt v,
        if (π.targetPos (G.endpoint h.1 h.2.rev)).rev <
            (π.targetPos (G.endpoint h.1 h.2)).rev then (π.slope h.1 : ℤ)
        else -(π.slope h.1 : ℤ)) =
        -(∑ h ∈ G.halfEdgesAt v,
          if π.targetPos (G.endpoint h.1 h.2.rev) < π.targetPos (G.endpoint h.1 h.2) then
            (π.slope h.1 : ℤ)
          else -(π.slope h.1 : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [Fin.rev_lt_rev]
      rcases lt_or_gt_of_ne (π.targetPos_endpoint_ne_rev h.1 h.2) with hlt | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hgt, not_lt_of_gt hgt]
    rw [hmark, hhalf]
    linarith

/-- Orientation reversal preserves `numLevels`. -/
@[simp, grind =] theorem reverse_numLevels (π : LeakyCover G k x) :
    π.reverse.numLevels = π.numLevels := rfl

/-- Orientation reversal reverses `targetPos` via `Fin.rev`. -/
@[simp, grind =] theorem reverse_targetPos (π : LeakyCover G k x) (v : G.Vertex) :
    π.reverse.targetPos v = (π.targetPos v).rev := rfl

/-- Orientation reversal preserves `slope`. -/
@[simp, grind =] theorem reverse_slope (π : LeakyCover G k x) (e : G.Edge) :
    π.reverse.slope e = π.slope e := rfl

/-- Orientation reversal negates every signed half-edge slope. -/
@[simp] theorem reverse_halfEdgeSlope (π : LeakyCover G k x) (h : G.Edge × Fin 2) :
    π.reverse.halfEdgeSlope h = -π.halfEdgeSlope h := by
  rcases lt_or_gt_of_ne (π.targetPos_endpoint_ne_rev h.1 h.2) with hlt | hgt
  · have hrev : π.reverse.targetPos (G.endpoint h.1 h.2.rev) <
        π.reverse.targetPos (G.endpoint h.1 h.2) := Fin.rev_lt_rev.mpr hlt
    rw [π.halfEdgeSlope_of_lt hlt, π.reverse.halfEdgeSlope_of_gt hrev, reverse_slope, neg_neg]
  · have hrev : π.reverse.targetPos (G.endpoint h.1 h.2) <
        π.reverse.targetPos (G.endpoint h.1 h.2.rev) := Fin.rev_lt_rev.mpr hgt
    rw [π.halfEdgeSlope_of_gt hgt, π.reverse.halfEdgeSlope_of_lt hrev, reverse_slope]

/-- Double orientation reversal recovers `π` up to `neg_neg` casts on `-(-k)` and `-(-x)`. -/
@[simp] theorem reverse_reverse (π : LeakyCover G k x) :
    (neg_neg k ▸ neg_neg x ▸ π.reverse.reverse : LeakyCover G k x) = π := by
  suffices ∀ (k' : ℤ) (x' : ι → ℤ) (hk' : k' = k) (hx' : x' = x) (π' : LeakyCover G k' x'),
      π'.numLevels = π.numLevels →
      (∀ v : G.Vertex, (π'.targetPos v : ℕ) = (π.targetPos v : ℕ)) →
      (∀ e : G.Edge, π'.slope e = π.slope e) →
      (hk' ▸ hx' ▸ π' : LeakyCover G k x) = π from
    this (-(-k)) (-(-x)) (neg_neg k) (neg_neg x) π.reverse.reverse rfl (fun v ↦ by simp)
      (fun _ ↦ rfl)
  rintro _ _ rfl rfl π' hL hpos hsl
  exact ext hL hpos hsl

end LeakyCover

/-- Existence of a `(-k)`-leaky cover with degree `-x` is equivalent to existence of a `k`-leaky
cover with degree `x`. -/
@[simp] theorem nonempty_leakyCover_neg_iff {G : DualGraph.{u, v} ι} {k : ℤ} {x : ι → ℤ} :
    Nonempty (LeakyCover G (-k) (-x)) ↔ Nonempty (LeakyCover G k x) :=
  ⟨fun ⟨π⟩ ↦ ⟨by simpa only [neg_neg] using π.reverse⟩, fun ⟨π⟩ ↦ ⟨π.reverse⟩⟩

end GlobalAndCutLaws

/-! ### 3. Automorphism group, edge-slope weights, and ordered-digraph flow bridge -/

section AutAndFlowBridge

variable {ι : Type v} [Fintype ι]

namespace LeakyCover

variable {G : DualGraph.{u, v} ι} {k : ℤ} {x : ι → ℤ}

/-- The **automorphism subgroup** `π.Aut` of a leaky cover `π` inside `HalfEdgeAut G`, consisting
of half-edge automorphisms preserving both `π.targetPos` on vertices and `π.slope` on edges. -/
@[expose] def Aut (π : LeakyCover G k x) : Subgroup (HalfEdgeAut G) where
  carrier := {φ : HalfEdgeAut G |
    (∀ v : G.Vertex, π.targetPos (φ.vertexEquiv v) = π.targetPos v) ∧
      (∀ e : G.Edge, π.slope (φ.edgeEquiv e) = π.slope e)}
  one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' {φ' φ} hφ' hφ := ⟨fun v ↦ by simp [hφ'.1, hφ.1], fun e ↦ by simp [hφ'.2, hφ.2]⟩
  inv_mem' {φ} hφ :=
    ⟨fun v ↦ by simpa using (hφ.1 (φ.vertexEquiv⁻¹ v)).symm,
     fun e ↦ by simpa using (hφ.2 (φ.edgeEquiv⁻¹ e)).symm⟩

/-- Carrier description of `LeakyCover.Aut`. -/
lemma aut_def (π : LeakyCover G k x) :
    (π.Aut : Set (HalfEdgeAut G)) = {φ : HalfEdgeAut G |
      (∀ v : G.Vertex, π.targetPos (φ.vertexEquiv v) = π.targetPos v) ∧
        (∀ e : G.Edge, π.slope (φ.edgeEquiv e) = π.slope e)} := rfl

/-- Characterization of membership in the leaky-cover automorphism subgroup `π.Aut`. -/
@[simp, grind =] theorem mem_aut_iff {π : LeakyCover G k x} {φ : HalfEdgeAut G} :
    φ ∈ π.Aut ↔ (∀ v : G.Vertex, π.targetPos (φ.vertexEquiv v) = π.targetPos v) ∧
      (∀ e : G.Edge, π.slope (φ.edgeEquiv e) = π.slope e) := Iff.rfl

/-- Decidable membership in `π.Aut`. -/
instance instDecidablePredMemAut (π : LeakyCover G k x) :
    DecidablePred (· ∈ π.Aut) :=
  fun φ ↦ inferInstanceAs (Decidable ((∀ v, π.targetPos (φ.vertexEquiv v) = π.targetPos v) ∧
    (∀ e, π.slope (φ.edgeEquiv e) = π.slope e)))

/-- Computable `Fintype` instance on `π.Aut` inherited from `HalfEdgeAut G` and decidable
membership. -/
instance instFintypeAut (π : LeakyCover G k x) : Fintype π.Aut :=
  Subtype.fintype (· ∈ π.Aut)

/-- The automorphism group `π.Aut` of any leaky cover has strictly positive cardinality. -/
theorem card_aut_pos (π : LeakyCover G k x) : 0 < Fintype.card π.Aut :=
  Fintype.card_pos_iff.mpr ⟨1⟩

private lemma perm_fin_two_eq_one_or_revPerm (τ : Equiv.Perm (Fin 2)) :
    τ = 1 ∨ τ = Fin.revPerm := by
  revert τ
  decide

/-- Because `π` forbids loop edges (`loopFinset_eq_empty`), the forgetful homomorphism
`toGraphAutHom G : HalfEdgeAut G →* G.Iso G` is injective. -/
theorem toGraphAutHom_injective (π : LeakyCover G k x) :
    Function.Injective (toGraphAutHom G) :=
  (bijective_toGraphAutHom_of_loopFinset_eq_empty π.loopFinset_eq_empty).injective

/-- Restriction of `toGraphAutHom G` to `π.Aut` is injective: any `φ ∈ π.Aut` is uniquely
determined by `(φ.vertexEquiv, φ.edgeEquiv)`. -/
theorem toGraphAutHom_injective_on_aut (π : LeakyCover G k x) :
    Function.Injective ((toGraphAutHom G).comp π.Aut.subtype) :=
  π.toGraphAutHom_injective.comp Subtype.val_injective

/-- If `π.targetPos` is injective, every `φ ∈ π.Aut` acts as the identity on `G.Vertex`. -/
theorem vertexEquiv_eq_one_of_injective_targetPos {π : LeakyCover G k x}
    (hinj : Function.Injective π.targetPos) {φ : HalfEdgeAut G} (hφ : φ ∈ π.Aut) :
    φ.vertexEquiv = 1 := by
  ext v
  exact hinj ((mem_aut_iff.mp hφ).1 v)

/-- If `π.targetPos` is bijective, every `φ ∈ π.Aut` acts as the identity on `G.Vertex`. -/
theorem vertexEquiv_eq_one_of_bijective_targetPos {π : LeakyCover G k x}
    (hbij : Function.Bijective π.targetPos) {φ : HalfEdgeAut G} (hφ : φ ∈ π.Aut) :
    φ.vertexEquiv = 1 :=
  π.vertexEquiv_eq_one_of_injective_targetPos hbij.1 hφ

/-- For any `φ ∈ π.Aut`, if `φ.edgeEquiv e` preserves the target position of branch `0` (in
particular if `φ.edgeEquiv e = e`), `nonHorizontal` forces `φ.branchPerm e = 1`. -/
theorem branchPerm_eq_one_of_endpoint_zero_eq {π : LeakyCover G k x} {φ : HalfEdgeAut G}
    (hφ : φ ∈ π.Aut) {e : G.Edge} (he0 : π.targetPos (G.endpoint (φ.edgeEquiv e) 0) =
      π.targetPos (G.endpoint e 0)) :
    φ.branchPerm e = 1 := by
  rcases perm_fin_two_eq_one_or_revPerm (φ.branchPerm e) with hτ | hτ
  · exact hτ
  · exfalso
    have hend := congrArg π.targetPos (φ.endpoint_edgeEquiv e 1)
    rw [hτ, show Fin.revPerm (1 : Fin 2) = 0 from rfl, (mem_aut_iff.mp hφ).1, he0] at hend
    exact π.nonHorizontal e hend

/-- Whenever every edge of `G` is canonically oriented from smaller to larger `π.targetPos`
(`∀ e, π.targetPos (G.endpoint e 0) < π.targetPos (G.endpoint e 1)`), every `φ ∈ π.Aut` has
`φ.branchPerm e = 1` on every edge `e`. -/
theorem branchPerm_eq_one_of_mem_aut {π : LeakyCover G k x} {φ : HalfEdgeAut G}
    (hφ : φ ∈ π.Aut) (hord : ∀ e' : G.Edge,
      π.targetPos (G.endpoint e' 0) < π.targetPos (G.endpoint e' 1)) (e : G.Edge) :
    φ.branchPerm e = 1 := by
  rcases perm_fin_two_eq_one_or_revPerm (φ.branchPerm e) with hτ | hτ
  · exact hτ
  · exfalso
    have hend0 := congrArg π.targetPos (φ.endpoint_edgeEquiv e 0)
    have hend1 := congrArg π.targetPos (φ.endpoint_edgeEquiv e 1)
    rw [hτ, show Fin.revPerm (0 : Fin 2) = 1 from rfl, (mem_aut_iff.mp hφ).1] at hend0
    rw [hτ, show Fin.revPerm (1 : Fin 2) = 0 from rfl, (mem_aut_iff.mp hφ).1] at hend1
    have hlt2 := hord (φ.edgeEquiv e)
    rw [hend0, hend1] at hlt2
    exact lt_asymm (hord e) hlt2

/-- When `π.targetPos` is injective and every edge is oriented with `targetPos (endpoint e 0) <
targetPos (endpoint e 1)`, every `φ ∈ π.Aut` satisfies `φ.vertexEquiv = 1`, `φ.branchPerm e = 1`,
and preserves both ordered endpoints of every edge. -/
theorem branchPerm_eq_one_of_injective_targetPos {π : LeakyCover G k x}
    (hinj : Function.Injective π.targetPos) {φ : HalfEdgeAut G} (hφ : φ ∈ π.Aut)
    (hord : ∀ e' : G.Edge, π.targetPos (G.endpoint e' 0) < π.targetPos (G.endpoint e' 1))
    (e : G.Edge) :
    φ.branchPerm e = 1 ∧ G.endpoint (φ.edgeEquiv e) 0 = G.endpoint e 0 ∧
      G.endpoint (φ.edgeEquiv e) 1 = G.endpoint e 1 := by
  have hb := π.branchPerm_eq_one_of_mem_aut hφ hord e
  have hV := π.vertexEquiv_eq_one_of_injective_targetPos hinj hφ
  have h0 := φ.endpoint_edgeEquiv e 0
  have h1 := φ.endpoint_edgeEquiv e 1
  rw [hb, hV] at h0 h1
  exact ⟨hb, h0, h1⟩

/-- Subgroup of edge permutations `Equiv.Perm G.Edge` preserving both ordered endpoints and edge
slopes of `π`. -/
@[expose] def edgePermSubgroup (π : LeakyCover G k x) : Subgroup (Equiv.Perm G.Edge) where
  carrier := {σ : Equiv.Perm G.Edge | ∀ e : G.Edge,
    G.endpoint (σ e) 0 = G.endpoint e 0 ∧ G.endpoint (σ e) 1 = G.endpoint e 1 ∧
      π.slope (σ e) = π.slope e}
  one_mem' _ := ⟨rfl, rfl, rfl⟩
  mul_mem' {σ₁ σ₂} h₁ h₂ e :=
    ⟨(h₁ (σ₂ e)).1.trans (h₂ e).1, (h₁ (σ₂ e)).2.1.trans (h₂ e).2.1,
     (h₁ (σ₂ e)).2.2.trans (h₂ e).2.2⟩
  inv_mem' {σ} h e :=
    ⟨by simpa using (h (σ⁻¹ e)).1.symm, by simpa using (h (σ⁻¹ e)).2.1.symm,
     by simpa using (h (σ⁻¹ e)).2.2.symm⟩

/-- When `π.targetPos` is injective and every edge is oriented left-to-right, `π.Aut` is canonically
isomorphic as a group to `π.edgePermSubgroup` (parallel-edge permutations preserving `slope`). -/
@[expose] def edgePermSubgroupEquivOfInjective (π : LeakyCover G k x)
    (hinj : Function.Injective π.targetPos)
    (hord : ∀ e' : G.Edge, π.targetPos (G.endpoint e' 0) < π.targetPos (G.endpoint e' 1)) :
    π.Aut ≃* π.edgePermSubgroup where
  toFun φ := ⟨φ.1.edgeEquiv, fun e ↦
    let ⟨_, h0, h1⟩ := π.branchPerm_eq_one_of_injective_targetPos hinj φ.2 hord e
    ⟨h0, h1, (mem_aut_iff.mp φ.2).2 e⟩⟩
  invFun σ := ⟨⟨1, σ.1, fun _ ↦ 1,
    fun e i ↦ by fin_cases i; exacts [(σ.2 e).1, (σ.2 e).2.1], fun _ ↦ rfl, fun _ ↦ rfl⟩,
    mem_aut_iff.mpr ⟨fun _ ↦ rfl, fun e ↦ (σ.2 e).2.2⟩⟩
  left_inv φ := by
    apply Subtype.ext
    refine HalfEdgeAut.ext
      (π.vertexEquiv_eq_one_of_injective_targetPos hinj φ.2).symm rfl (funext fun e ↦ ?_)
    exact (π.branchPerm_eq_one_of_injective_targetPos hinj φ.2 hord e).1.symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Underlying edge permutation of `edgePermSubgroupEquivOfInjective`. -/
@[simp, grind =] theorem edgePermSubgroupEquivOfInjective_apply (π : LeakyCover G k x)
    (hinj : Function.Injective π.targetPos)
    (hord : ∀ e' : G.Edge, π.targetPos (G.endpoint e' 0) < π.targetPos (G.endpoint e' 1))
    (φ : π.Aut) : (π.edgePermSubgroupEquivOfInjective hinj hord φ).1 = φ.1.edgeEquiv := rfl

/-- The **edge-slope product** `∏ e : G.Edge, π.slope e` of all expansion factors of `π`. -/
@[expose] def edgeSlopeProd (π : LeakyCover G k x) : ℕ := ∏ e : G.Edge, π.slope e

/-- Defining equation for `LeakyCover.edgeSlopeProd`. -/
lemma edgeSlopeProd_def (π : LeakyCover G k x) : π.edgeSlopeProd = ∏ e : G.Edge, π.slope e := rfl

/-- The edge-slope product of any leaky cover is strictly positive. -/
theorem edgeSlopeProd_pos (π : LeakyCover G k x) : 0 < π.edgeSlopeProd :=
  Finset.prod_pos fun e _ ↦ π.slope_pos e

/-- Transport along a dual-graph isomorphism preserves `edgeSlopeProd`. -/
@[simp, grind =] theorem edgeSlopeProd_transportIso (π : LeakyCover G k x)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) :
    (π.transportIso f).edgeSlopeProd = π.edgeSlopeProd := by
  rw [edgeSlopeProd_def, edgeSlopeProd_def, ← f.edgeEquiv.prod_comp]
  exact Finset.prod_congr rfl fun e _ ↦ π.transportIso_slope f e

/-- Orientation reversal preserves `edgeSlopeProd`. -/
@[simp, grind =] theorem edgeSlopeProd_reverse (π : LeakyCover G k x) :
    π.reverse.edgeSlopeProd = π.edgeSlopeProd := rfl

/-- Orientation reversal preserves the leaky-cover automorphism subgroup identically. -/
@[simp] theorem aut_reverse (π : LeakyCover G k x) : π.reverse.Aut = π.Aut := by
  ext φ
  simp only [mem_aut_iff, reverse_targetPos, reverse_slope]
  exact and_congr_left' (forall_congr' fun _ ↦ Fin.rev_injective.eq_iff)

/-- Orientation reversal preserves `Fintype.card Aut`. -/
theorem card_aut_reverse (π : LeakyCover G k x) :
    Fintype.card π.reverse.Aut = Fintype.card π.Aut :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [aut_reverse])

/-- The **automorphism-weighted tropical multiplicity**
`(π.edgeSlopeProd : ℚ) / (Fintype.card π.Aut : ℚ)` of a leaky cover `π`. -/
@[expose] def edgeWeight (π : LeakyCover G k x) : ℚ :=
  (π.edgeSlopeProd : ℚ) / (Fintype.card π.Aut : ℚ)

/-- Defining equation for `LeakyCover.edgeWeight`. -/
lemma edgeWeight_def (π : LeakyCover G k x) :
    π.edgeWeight = (π.edgeSlopeProd : ℚ) / (Fintype.card π.Aut : ℚ) := rfl

/-- The automorphism-weighted tropical multiplicity `π.edgeWeight` is strictly positive. -/
theorem edgeWeight_pos (π : LeakyCover G k x) : 0 < π.edgeWeight :=
  div_pos (Nat.cast_pos.mpr π.edgeSlopeProd_pos) (Nat.cast_pos.mpr π.card_aut_pos)

/-- Orientation reversal preserves the rational tropical multiplicity `edgeWeight`. -/
@[simp, grind =] theorem edgeWeight_reverse (π : LeakyCover G k x) :
    π.reverse.edgeWeight = π.edgeWeight := by
  rw [edgeWeight_def, edgeWeight_def, edgeSlopeProd_reverse, card_aut_reverse]

/-- Given any total vertex ordering `order : G.Vertex ≃ Fin m` that strictly refines `π.targetPos`
(`∀ u w, π.targetPos u < π.targetPos w → order u < order w`), `π` induces a canonical
`FlowPolytope.OrderedDigraph m G.Edge` orienting every edge from its smaller to its larger
endpoint. -/
@[expose] def toOrderedDigraph (π : LeakyCover G k x) {m : ℕ} (order : G.Vertex ≃ Fin m)
    (hcompat : ∀ u w : G.Vertex, π.targetPos u < π.targetPos w → order u < order w) :
    FlowPolytope.OrderedDigraph m G.Edge where
  src e := min (order (G.endpoint e 0)) (order (G.endpoint e 1))
  dst e := max (order (G.endpoint e 0)) (order (G.endpoint e 1))
  src_lt_dst e := by
    rcases lt_or_gt_of_ne (π.nonHorizontal e) with hlt | hgt
    · have h := hcompat _ _ hlt
      rwa [min_eq_left h.le, max_eq_right h.le]
    · have h := hcompat _ _ hgt
      rwa [min_eq_right h.le, max_eq_left h.le]

/-- Source vertex index of an edge in `π.toOrderedDigraph order hcompat`. -/
@[simp, grind =] theorem toOrderedDigraph_src (π : LeakyCover G k x) {m : ℕ}
    (order : G.Vertex ≃ Fin m)
    (hcompat : ∀ u w : G.Vertex, π.targetPos u < π.targetPos w → order u < order w) (e : G.Edge) :
    (π.toOrderedDigraph order hcompat).src e =
      min (order (G.endpoint e 0)) (order (G.endpoint e 1)) := rfl

/-- Destination vertex index of an edge in `π.toOrderedDigraph order hcompat`. -/
@[simp, grind =] theorem toOrderedDigraph_dst (π : LeakyCover G k x) {m : ℕ}
    (order : G.Vertex ≃ Fin m)
    (hcompat : ∀ u w : G.Vertex, π.targetPos u < π.targetPos w → order u < order w) (e : G.Edge) :
    (π.toOrderedDigraph order hcompat).dst e =
      max (order (G.endpoint e 0)) (order (G.endpoint e 1)) := rfl

/-- When `π.targetPos` is bijective (`Fintype.card G.Vertex = π.numLevels + 1`), `π` canonically
determines an `OrderedDigraph (π.numLevels + 1) G.Edge` with zero auxiliary choices. -/
@[expose] noncomputable def toCanonicalOrderedDigraph (π : LeakyCover G k x)
    (hbij : Function.Bijective π.targetPos) :
    FlowPolytope.OrderedDigraph (π.numLevels + 1) G.Edge :=
  π.toOrderedDigraph (Equiv.ofBijective π.targetPos hbij) fun _ _ h ↦ h

/-- Source target level of an edge in `π.toCanonicalOrderedDigraph hbij`. -/
@[simp, grind =] theorem toCanonicalOrderedDigraph_src (π : LeakyCover G k x)
    (hbij : Function.Bijective π.targetPos) (e : G.Edge) :
    (π.toCanonicalOrderedDigraph hbij).src e =
      min (π.targetPos (G.endpoint e 0)) (π.targetPos (G.endpoint e 1)) := rfl

/-- Destination target level of an edge in `π.toCanonicalOrderedDigraph hbij`. -/
@[simp, grind =] theorem toCanonicalOrderedDigraph_dst (π : LeakyCover G k x)
    (hbij : Function.Bijective π.targetPos) (e : G.Edge) :
    (π.toCanonicalOrderedDigraph hbij).dst e =
      max (π.targetPos (G.endpoint e 0)) (π.targetPos (G.endpoint e 1)) := rfl

private lemma ite_endpoint_eq_sub_eq {α : Type*} [DecidableEq α] {u₀ u₁ v : α} (hne : u₀ ≠ u₁)
    (s : ℤ) :
    (if u₁ = v then s else 0) - (if u₀ = v then s else 0) =
      (if u₀ = v then -s else 0) + (if u₁ = v then s else 0) := by
  by_cases h0 : u₀ = v <;> by_cases h1 : u₁ = v
  · exact absurd (h0.trans h1.symm) hne
  all_goals simp [h0, h1]

private lemma edge_dst_sub_src_slope_eq (π : LeakyCover G k x) {m : ℕ}
    (order : G.Vertex ≃ Fin m)
    (hcompat : ∀ u w : G.Vertex, π.targetPos u < π.targetPos w → order u < order w)
    (j : Fin m) (e : G.Edge) :
    (if (π.toOrderedDigraph order hcompat).dst e = j then (π.slope e : ℤ) else 0) -
      (if (π.toOrderedDigraph order hcompat).src e = j then (π.slope e : ℤ) else 0) =
      ∑ i : Fin 2, if G.endpoint e i = order.symm j then π.halfEdgeSlope (e, i) else 0 := by
  let H := π.toOrderedDigraph order hcompat
  let v := order.symm j
  have hne : G.endpoint e 0 ≠ G.endpoint e 1 := fun h ↦ π.not_isLoop e (isLoop_iff.mpr h)
  have hjv : ∀ u : G.Vertex, order u = j ↔ u = v := fun _ ↦ (order.eq_symm_apply).symm
  rcases lt_or_gt_of_ne (π.nonHorizontal e) with hlt | hgt
  · have hord := hcompat _ _ hlt
    rw [Fin.sum_univ_two, show H.src e = order (G.endpoint e 0) from min_eq_left hord.le,
      show H.dst e = order (G.endpoint e 1) from max_eq_right hord.le,
      π.halfEdgeSlope_of_lt hlt, π.halfEdgeSlope_of_gt (by simpa using hlt)]
    simp only [hjv]
    exact ite_endpoint_eq_sub_eq hne (π.slope e : ℤ)
  · have hord := hcompat _ _ hgt
    rw [Fin.sum_univ_two, show H.src e = order (G.endpoint e 1) from min_eq_right hord.le,
      show H.dst e = order (G.endpoint e 0) from max_eq_left hord.le,
      π.halfEdgeSlope_of_gt hgt, π.halfEdgeSlope_of_lt (by simpa using hgt)]
    simp only [hjv]
    simpa only [add_comm] using ite_endpoint_eq_sub_eq hne.symm (π.slope e : ℤ)

/-- **Ordered-digraph flow conservation theorem**: for `H = π.toOrderedDigraph order hcompat` and
every index `j : Fin m` (representing `v = order.symm j`), the net outgoing minus incoming slope
flow at `j` equals `(∑ a with G.marking a = v, x a) - k * G.logCanonicalDegree v`. -/
theorem sum_src_sub_sum_dst_slope_eq (π : LeakyCover G k x) {m : ℕ} (order : G.Vertex ≃ Fin m)
    (hcompat : ∀ u w : G.Vertex, π.targetPos u < π.targetPos w → order u < order w) (j : Fin m) :
    (∑ e ∈ Finset.univ.filter ((π.toOrderedDigraph order hcompat).src · = j), (π.slope e : ℤ)) -
      (∑ e ∈ Finset.univ.filter ((π.toOrderedDigraph order hcompat).dst · = j), (π.slope e : ℤ)) =
      (∑ a ∈ Finset.univ.filter (G.marking · = order.symm j), x a) -
        k * G.logCanonicalDegree (order.symm j) := by
  let H := π.toOrderedDigraph order hcompat
  let v := order.symm j
  have hbal := π.vertexLeakyBalance_eq v
  have hsum : (∑ e ∈ Finset.univ.filter (H.dst · = j), (π.slope e : ℤ)) -
      (∑ e ∈ Finset.univ.filter (H.src · = j), (π.slope e : ℤ)) =
      ∑ h ∈ G.halfEdgesAt v, π.halfEdgeSlope h := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun e _ ↦ π.edge_dst_sub_src_slope_eq order hcompat j e,
      halfEdgesAt_def, Finset.sum_filter, Fintype.sum_prod_type]
  change (∑ e ∈ Finset.univ.filter (H.src · = j), (π.slope e : ℤ)) -
    (∑ e ∈ Finset.univ.filter (H.dst · = j), (π.slope e : ℤ)) =
    (∑ a ∈ Finset.univ.filter (G.marking · = v), x a) - k * G.logCanonicalDegree v
  linarith

end LeakyCover

end AutAndFlowBridge

/-! ### 4. Concrete `[Nontrivial]` two-vertex four-marked witnesses -/

section Witnesses

/-- Concrete 2-vertex, 1-edge genus-`0` `DualGraph (Fin 4)` with markings `0, 1` on vertex `0` and
markings `2, 3` on vertex `1`. -/
abbrev twoVertexFourMarkedGraph : DualGraph.{0, 0} (Fin 4) where
  Vertex := Fin 2
  Edge := Fin 1
  genus := fun _ ↦ 0
  marking := ![0, 0, 1, 1]
  endpoint
    | 0, 0 => 0
    | 0, 1 => 1
  connected v w := by
    fin_cases v <;> fin_cases w
    exacts [.refl, .single ⟨0, .inl ⟨rfl, rfl⟩⟩, .single ⟨0, .inr ⟨rfl, rfl⟩⟩, .refl]

/-- `[Nontrivial]` instance on the vertex type of `twoVertexFourMarkedGraph`. -/
scoped instance instNontrivialVertexTwoVertexFourMarkedGraph :
    Nontrivial twoVertexFourMarkedGraph.Vertex :=
  inferInstanceAs (Nontrivial (Fin 2))

/-- `twoVertexFourMarkedGraph` has arithmetic genus `0`. -/
theorem arithmeticGenus_twoVertexFourMarkedGraph :
    twoVertexFourMarkedGraph.arithmeticGenus = 0 := by
  rw [arithmeticGenus_def, firstBetti_def]
  decide

/-- `twoVertexFourMarkedGraph` is a stable genus-`0` dual graph. -/
theorem isStable_twoVertexFourMarkedGraph : twoVertexFourMarkedGraph.IsStable := by
  rw [isStable_iff]
  intro v
  rw [logCanonicalDegree_def, valence_def, numMarkings_def]
  fin_cases v <;> decide

/-- Concrete `1`-leaky cover on `twoVertexFourMarkedGraph` with marking degrees `![2, 2, -1, -1]`
and bounded edge slope `3`: at vertex `0`, `(2 + 2) - 3 = 1 = 1 * (2*0 - 2 + 1 + 2)`, and at vertex
`1`, `(-1 + -1) + 3 = 1 = 1 * (2*0 - 2 + 1 + 2)`. -/
abbrev twoVertexFourMarkedLeakyCover :
    LeakyCover twoVertexFourMarkedGraph 1 ![2, 2, -1, -1] where
  numLevels := 1
  targetPos := id
  surjective_targetPos := Function.surjective_id
  slope := fun _ ↦ 3
  slope_pos _ := by decide
  nonHorizontal e := by fin_cases e; decide
  vertexLeakyBalance v := by
    rw [valence_def, numMarkings_def, halfEdgesAt_def]
    fin_cases v <;> decide

/-- Positive `[Nontrivial]` existence witness for `LeakyCover` on `twoVertexFourMarkedGraph` with
`k = 1` and `x = ![2, 2, -1, -1]`. -/
theorem nonempty_twoVertexFourMarkedLeakyCover :
    Nonempty (LeakyCover twoVertexFourMarkedGraph 1 ![2, 2, -1, -1]) :=
  ⟨twoVertexFourMarkedLeakyCover⟩

/-- Explicit edge-slope product `edgeSlopeProd = 3` on `twoVertexFourMarkedLeakyCover`. -/
theorem edgeSlopeProd_twoVertexFourMarkedLeakyCover :
    twoVertexFourMarkedLeakyCover.edgeSlopeProd = 3 := by
  rw [LeakyCover.edgeSlopeProd_def]
  decide

/-- Explicit automorphism count `Fintype.card Aut = 1` on `twoVertexFourMarkedLeakyCover`. -/
theorem card_aut_twoVertexFourMarkedLeakyCover :
    Fintype.card twoVertexFourMarkedLeakyCover.Aut = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨1, fun ⟨φ, hφ⟩ ↦ Subtype.ext ?_⟩
  have hV := twoVertexFourMarkedLeakyCover.vertexEquiv_eq_one_of_injective_targetPos
    Function.injective_id hφ
  have hE : φ.edgeEquiv = 1 := Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _
  exact twoVertexFourMarkedLeakyCover.toGraphAutHom_injective (by ext <;> simp [hV, hE])

/-- Explicit rational tropical weight `edgeWeight = 3` on `twoVertexFourMarkedLeakyCover`. -/
theorem edgeWeight_twoVertexFourMarkedLeakyCover :
    twoVertexFourMarkedLeakyCover.edgeWeight = 3 := by
  rw [LeakyCover.edgeWeight_def, edgeSlopeProd_twoVertexFourMarkedLeakyCover,
    card_aut_twoVertexFourMarkedLeakyCover]
  norm_num

/-- Negative non-tautology witness: `LeakyCover twoVertexFourMarkedGraph 1 ![2, 2, -1, 0]` is empty
because the marking degrees sum to `3 ≠ 1 * (2 * 0 - 2 + 4) = 2`. -/
theorem isEmpty_twoVertexFourMarkedLeakyCover_unbalanced :
    IsEmpty (LeakyCover twoVertexFourMarkedGraph 1 ![2, 2, -1, 0]) := by
  refine ⟨fun π ↦ ?_⟩
  have hsum := π.sum_degree_eq_k_mul_euler
  have hlhs : (∑ a : Fin 4, (![2, 2, -1, 0] : Fin 4 → ℤ) a) = 3 := by decide
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  rw [hlhs, arithmeticGenus_twoVertexFourMarkedGraph, hcard] at hsum
  omega

end Witnesses

end TauCeti.DualGraph
