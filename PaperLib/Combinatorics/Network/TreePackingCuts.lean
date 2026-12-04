/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.TreePacking
public import PaperLib.Combinatorics.Network.ApproxMinCut
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karger's Tree-Packing Bound for Approximate Minimum Cuts

This module establishes Karger's tree-packing polynomial bound on the number of `α`-approximate
global minimum cuts in a finite connected multigraph `G : Graph α β`:

1. **Multigraph Edge Doubling (`Graph.doubleEdges`)**: duplicating every edge of `G` into two
   parallel copies `(e, false)` and `(e, true)` preserves the vertex set and connectedness while
   multiplying every edge cut cardinality and cross-partition edge count by `2`.
2. **Global Minimum Cut Value & Nash–Williams–Tutte Partition Condition**: defining the
   unit-capacity global minimum cut value `G.minCutValue` (`λ`), showing `1 ≤ λ` whenever `G` is
   connected, and proving that for every `Fin r`-indexed vertex partition `P` of `G.doubleEdges`,
   `λ * (r - 1) ≤ ((G.doubleEdges).crossPartitionEdgeSet (Set.range P)).ncard`. By
   `Graph.exists_pairwiseDisjoint_isSpanningTree_iff_fin`, `G.doubleEdges` admits `λ` pairwise
   edge-disjoint spanning trees.
3. **Karger's Tree-Packing Cut-Counting Theorem**: proving that for any spanning tree `T` of a
   finite connected multigraph `H`, the cut map `A ↦ T.edgeCut A` on subsets `A ⊆ V(H)` is at most
   `2`-to-`1` (`A = B` or `A = V(H) \ B`) and `E(T).ncard = V(H).ncard - 1`, so at most
   `2 * k * V(H).ncard ^ k` global cuts cross `T` in at most `k ≥ 1` edges. Averaging over the `λ`
   edge-disjoint spanning trees in `G.doubleEdges` yields Karger's bound
   `|(G.approxMinCutFinset αr)| ≤ C(αr) * |V(G)| ^ ⌊2 * αr⌋` for all real `αr ≥ 1` with
   `C(αr) = 2 * ⌊2 * αr⌋ ^ 2 / (1 - (2 * αr - ⌊2 * αr⌋))`, together with the `Asymptotics.IsBigO`
   bound `maxApproxMinCutCount αr n = O(n ^ ⌊2 * αr⌋)` as `n → ∞`.
4. **Positive and Sharpness Witnesses**: on `K_3` (`Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`),
   `minCutValue = 2` and `|(K_3).approxMinCutFinset 1| = 6 ≤ 3 ^ 2`; on the edgeless graph on
   `Fin 4`, `minCutValue = 0` and `|approxMinCutFinset 1| = 14 > 0`, demonstrating that
   connectivity (`0 < minCutValue`) is essential.

## Main declarations

* `Graph.doubleEdges`, `Graph.doubleEdges_vertexSet`, `Graph.doubleEdges_edgeSet`,
  `Graph.doubleEdges_isLink`, `Graph.instFiniteVertexSetDoubleEdges`,
  `Graph.instFiniteEdgeSetDoubleEdges`, `Graph.doubleEdges_edgeCut`,
  `Graph.doubleEdges_ncard_edgeCut`, `Graph.doubleEdges_crossPartitionEdgeSet`,
  `Graph.doubleEdges_ncard_crossPartitionEdgeSet`, `Graph.doubleEdges_connected`:
  2-blowup edge duplication on multigraphs and its cut and connectivity API.
* `Graph.minCutValue`, `Graph.minCutValue_def`, `Graph.minCutValue_le`,
  `Graph.minCutValue_le_of_subset`, `Graph.exists_cut_eq_minCutValue`,
  `Graph.one_le_minCutValue_of_connected`,
  `Graph.two_mul_ncard_crossPartitionEdgeSet_eq_sum_ncard_edgeCut`,
  `Graph.minCutValue_mul_sub_one_le_doubleEdges_crossPartitionEdgeSet`,
  `Graph.exists_minCutValue_disjoint_isSpanningTree_doubleEdges`:
  unit-capacity global minimum cut value and packing `λ` spanning trees in `G.doubleEdges`.
* `Graph.approxMinCutFinset`, `Graph.approxMinCutFinset_def`, `Graph.mem_approxMinCutFinset_iff`,
  `Graph.IsSpanningTree.eq_or_eq_vertexSet_diff_of_edgeCut_eq`,
  `Graph.IsSpanningTree.ncard_edgeSet_eq_ncard_vertexSet_sub_one`,
  `Graph.IsSpanningTree.card_globalCut_edgeCut_ncard_le`,
  `Graph.card_approxMinCuts_le_mul_pow`, `Graph.exists_const_card_approxMinCutFinset_le`,
  `Graph.maxApproxMinCutCount`, `Graph.maxApproxMinCutCount_def`,
  `Graph.card_approxMinCutFinset_le_maxApproxMinCutCount`, `Graph.maxApproxMinCutCount_le`,
  `Graph.isBigO_maxApproxMinCutCount`:
  spanning-tree cut fibers and Karger's tree-packing polynomial cut-counting theorem.
* `Graph.minCutValue_complete_fin_three`, `Graph.card_approxMinCutFinset_complete_fin_three`,
  `Graph.complete_fin_three_approxMinCut_witness`, `Graph.not_connected_noEdge_fin_four`,
  `Graph.minCutValue_noEdge_fin_four`, `Graph.card_approxMinCutFinset_noEdge_fin_four`,
  `Graph.noEdge_fin_four_approxMinCut_sharpness`:
  positive witness on `K_3` and disconnected sharpness witness on `Fin 4`.
-/

@[expose] public section

open Finset Function Set Filter Asymptotics
open scoped Graph

universe u v

namespace Graph

/-! ### 1. Multigraph Edge Doubling -/

section DoubleEdges

variable {α : Type u} {β : Type v}

/-- The 2-blowup (edge-doubled multigraph) `G.doubleEdges` of `G : Graph α β`, obtained by
replacing every edge `e ∈ E(G)` with two parallel copies `(e, false)` and `(e, true)` having the
same endpoints. -/
def doubleEdges (G : Graph α β) : Graph α (β × Bool) where
  vertexSet := V(G)
  edgeSet := E(G) ×ˢ Set.univ
  IsLink := fun e x y ↦ G.IsLink e.1 x y
  isLink_symm := fun _ he ↦ G.isLink_symm he.1
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ G.eq_or_eq_of_isLink_of_isLink h1 h2
  edge_mem_iff_exists_isLink := fun e ↦ by simp [G.edge_mem_iff_exists_isLink]
  left_mem_of_isLink := fun _ _ _ h ↦ G.left_mem_of_isLink h

/-- The vertex set of `G.doubleEdges` coincides with `V(G)`. -/
@[simp]
theorem doubleEdges_vertexSet (G : Graph α β) : V(G.doubleEdges) = V(G) := rfl

/-- The edge set of `G.doubleEdges` is `E(G) ×ˢ Set.univ`. -/
@[simp]
theorem doubleEdges_edgeSet (G : Graph α β) : E(G.doubleEdges) = E(G) ×ˢ Set.univ := rfl

/-- Incidence link characterization for `G.doubleEdges`. -/
@[simp, grind =]
theorem doubleEdges_isLink (G : Graph α β) (e : β × Bool) (x y : α) :
    (G.doubleEdges).IsLink e x y ↔ G.IsLink e.1 x y := Iff.rfl

/-- Finiteness of `V(G)` transfers to `V(G.doubleEdges)`. -/
instance instFiniteVertexSetDoubleEdges (G : Graph α β) [Finite V(G)] :
    Finite V(G.doubleEdges) := by
  rw [doubleEdges_vertexSet]; infer_instance

/-- Finiteness of `E(G)` transfers to `E(G.doubleEdges)`. -/
instance instFiniteEdgeSetDoubleEdges (G : Graph α β) [Finite E(G)] :
    Finite E(G.doubleEdges) := by
  rw [doubleEdges_edgeSet]
  exact ((Set.toFinite E(G)).prod Set.finite_univ).to_subtype

/-- Every edge cut of `G.doubleEdges` is the product of the corresponding edge cut of `G` with
`Set.univ`. -/
@[simp]
theorem doubleEdges_edgeCut (G : Graph α β) (A : Set α) :
    (G.doubleEdges).edgeCut A = G.edgeCut A ×ˢ Set.univ := by
  ext e
  simp [mem_edgeCut_iff]

/-- Doubling every edge multiplies the cardinality of every edge cut by `2`. -/
theorem doubleEdges_ncard_edgeCut (G : Graph α β) (A : Set α) :
    ((G.doubleEdges).edgeCut A).ncard = 2 * (G.edgeCut A).ncard := by
  rw [doubleEdges_edgeCut, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

/-- Every cross-partition edge set of `G.doubleEdges` is the product of the corresponding
cross-partition edge set of `G` with `Set.univ`. -/
@[simp]
theorem doubleEdges_crossPartitionEdgeSet (G : Graph α β) (P : Set (Set α)) :
    (G.doubleEdges).crossPartitionEdgeSet P = G.crossPartitionEdgeSet P ×ˢ Set.univ := by
  ext e
  simp [mem_crossPartitionEdgeSet_iff]

/-- Doubling every edge multiplies the cardinality of every cross-partition edge set by `2`. -/
theorem doubleEdges_ncard_crossPartitionEdgeSet (G : Graph α β) (P : Set (Set α)) :
    ((G.doubleEdges).crossPartitionEdgeSet P).ncard = 2 * (G.crossPartitionEdgeSet P).ncard := by
  rw [doubleEdges_crossPartitionEdgeSet, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

private theorem doubleEdges_reachable_iff (G : Graph α β) {x y : α} :
    (G.doubleEdges).Reachable x y ↔ G.Reachable x y := by
  constructor
  · intro h
    obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
    clear h
    induction p with
    | nil => exact Reachable.refl hx
    | @cons _ _ _ e h p ih =>
      exact (show G.IsLink e.1 _ _ from h).reachable.trans (ih h.right_mem)
  · intro h
    obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
    clear h
    induction p with
    | nil => exact Reachable.refl hx
    | @cons _ _ _ e h p ih =>
      exact (show (G.doubleEdges).IsLink (e, true) _ _ from h).reachable.trans (ih h.right_mem)

/-- `G.doubleEdges` is connected if and only if `G` is connected. -/
@[simp]
theorem doubleEdges_connected (G : Graph α β) : (G.doubleEdges).Connected ↔ G.Connected := by
  simp only [connected_iff_forall_reachable, doubleEdges_vertexSet, doubleEdges_reachable_iff]

end DoubleEdges

/-! ### 2. Global Minimum Cut Value and Spanning-Tree Packing in `G.doubleEdges` -/

section MinCutAndPacking

variable {α : Type u} {β : Type v}

private theorem edgeCut_inter_vertexSet (G : Graph α β) (A : Set α) :
    G.edgeCut (A ∩ V(G)) = G.edgeCut A := by
  ext e
  simp only [mem_edgeCut_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨u, v, huv, ⟨hu, _⟩, hv⟩ ↦ ⟨u, v, huv, hu, fun hvA ↦ hv ⟨hvA, huv.right_mem⟩⟩,
    fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨u, v, huv, ⟨hu, huv.left_mem⟩, fun ⟨hvA, _⟩ ↦ hv hvA⟩⟩

/-- The unit-capacity global minimum cut value of a finite multigraph with at least two actual
vertices. -/
noncomputable def minCutValue (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [Nontrivial V(G)] : ℕ :=
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  TauCeti.globalMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ))

/-- Defining characterization of `Graph.minCutValue` in terms of `TauCeti.globalMinimumValue`. -/
theorem minCutValue_def (G : Graph α β) [Finite V(G)] [Fintype E(G)] [Nontrivial V(G)] :
    G.minCutValue = TauCeti.globalMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) := by
  dsimp only [minCutValue]
  rw [Subsingleton.elim (Fintype.ofFinite E(G)) ‹Fintype E(G)›]

/-- Every nontrivial vertex bipartition of `G` has at least `G.minCutValue` crossing edges. -/
theorem minCutValue_le (G : Graph α β) [Finite V(G)] [Finite E(G)] [Nontrivial V(G)]
    {A : Set α} (hA : (A ∩ V(G)).Nonempty) (hAc : (V(G) \ A).Nonempty) :
    G.minCutValue ≤ (G.edgeCut A).ncard := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [G.minCutValue_def]
  let S : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ v.1 ∈ A
  have hS : TauCeti.IsGlobalCut S := by
    obtain ⟨x, hxA, hxV⟩ := hA
    obtain ⟨y, hyV, hyA⟩ := hAc
    refine ⟨⟨⟨x, hxV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩⟩, ⟨y, hyV⟩, fun hyS ↦ ?_⟩
    exact hyA (Finset.mem_filter.mp hyS).2
  have himg : Subtype.val '' (S : Set V(G)) = A ∩ V(G) := by
    ext x
    constructor
    · rintro ⟨⟨v, hvV⟩, hvS, rfl⟩
      exact ⟨(Finset.mem_filter.mp hvS).2, hvV⟩
    · rintro ⟨hxA, hxV⟩
      exact ⟨⟨x, hxV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
  have hle := TauCeti.globalMinimumValue_le (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) hS
  rwa [G.edgeCutCapacity_one S, himg, G.edgeCut_inter_vertexSet A] at hle

/-- Every nonempty proper vertex subset `A ⊆ V(G)` has at least `G.minCutValue` crossing edges. -/
theorem minCutValue_le_of_subset (G : Graph α β) [Finite V(G)] [Finite E(G)] [Nontrivial V(G)]
    {A : Set α} (hsub : A ⊆ V(G)) (hA : A.Nonempty) (hAc : (V(G) \ A).Nonempty) :
    G.minCutValue ≤ (G.edgeCut A).ncard :=
  G.minCutValue_le (by rwa [Set.inter_eq_left.mpr hsub]) hAc

/-- Every finite multigraph with at least two actual vertices admits a nonempty proper vertex subset
attaining `G.minCutValue`. -/
theorem exists_cut_eq_minCutValue (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [Nontrivial V(G)] :
    ∃ A ⊆ V(G), A.Nonempty ∧ (V(G) \ A).Nonempty ∧ (G.edgeCut A).ncard = G.minCutValue := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [G.minCutValue_def]
  obtain ⟨S, hS⟩ := TauCeti.exists_isGlobalMinimum (G.edgeCutCapacity fun _ ↦ (1 : ℕ))
  refine ⟨Subtype.val '' (S : Set V(G)), Subtype.coe_image_subset V(G) S,
    (Finset.coe_nonempty.mpr hS.1.1).image Subtype.val, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hS.1.2
    exact ⟨v.1, v.2, fun ⟨w, hw, hwv⟩ ↦ hv (Subtype.ext hwv ▸ hw)⟩
  · rw [← G.edgeCutCapacity_one S]
    exact ((TauCeti.isGlobalMinimum_iff_value_eq _).mp hS).2

/-- A finite connected multigraph with at least two actual vertices has `1 ≤ G.minCutValue`. -/
theorem one_le_minCutValue_of_connected (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [Nontrivial V(G)] (hG : G.Connected) : 1 ≤ G.minCutValue := by
  obtain ⟨A, hsub, ⟨x, hxA⟩, ⟨y, hyV, hyA⟩, hcard⟩ := G.exists_cut_eq_minCutValue
  have hne : (G.edgeCut A).Nonempty := (hG.reachable (hsub hxA) hyV).edgeCut_nonempty hxA hyA
  have hfin : (G.edgeCut A).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  rw [← hcard]
  exact (Set.ncard_pos hfin).mpr hne

/-- Double-counting identity for vertex partitions: twice the number of edges crossing a `Fin r`
vertex partition `P` of `G` equals the sum of the cut sizes `|(G.edgeCut (P i))|` over all parts
`i : Fin r`. -/
theorem two_mul_ncard_crossPartitionEdgeSet_eq_sum_ncard_edgeCut (G : Graph α β) [Finite E(G)]
    {r : ℕ} (P : Fin r → Set α) (hdisj : Pairwise (Disjoint on P))
    (hcov : (⋃ i, P i) = V(G)) :
    2 * (G.crossPartitionEdgeSet (Set.range P)).ncard =
      ∑ i : Fin r, (G.edgeCut (P i)).ncard := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hcross_eq : (G.crossPartitionEdgeSet (Set.range P)).ncard =
      ∑ e : E(G), if e.1 ∈ G.crossPartitionEdgeSet (Set.range P) then 1 else 0 := by
    let C : Set E(G) := Subtype.val ⁻¹' G.crossPartitionEdgeSet (Set.range P)
    calc (G.crossPartitionEdgeSet (Set.range P)).ncard
        = C.ncard := (Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
            (by simpa using G.crossPartitionEdgeSet_subset_edgeSet (Set.range P))).symm
      _ = (Finset.univ.filter fun e : E(G) ↦
            e.1 ∈ G.crossPartitionEdgeSet (Set.range P)).card := by
          rw [Set.ncard_eq_toFinset_card C]
          congr 1; ext e; simp [C]
      _ = ∑ e : E(G), if e.1 ∈ G.crossPartitionEdgeSet (Set.range P) then 1 else 0 := by
          rw [Finset.card_filter]
  have hcut_eq : ∀ i : Fin r, (G.edgeCut (P i)).ncard =
      ∑ e : E(G), if e.1 ∈ G.edgeCut (P i) then 1 else 0 := fun i ↦ by
    let C : Set E(G) := Subtype.val ⁻¹' G.edgeCut (P i)
    calc (G.edgeCut (P i)).ncard
        = C.ncard := (Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
            (by simpa using G.edgeCut_subset_edgeSet)).symm
      _ = (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ G.edgeCut (P i)).card := by
          rw [Set.ncard_eq_toFinset_card C]
          congr 1; ext e; simp [C]
      _ = ∑ e : E(G), if e.1 ∈ G.edgeCut (P i) then 1 else 0 := by
          rw [Finset.card_filter]
  simp_rw [hcross_eq, hcut_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have hxV : x ∈ ⋃ i, P i := hcov ▸ hxy.left_mem
  have hyV : y ∈ ⋃ i, P i := hcov ▸ hxy.right_mem
  obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp hxV
  obtain ⟨iy, hiy⟩ := Set.mem_iUnion.mp hyV
  have huniq : ∀ {z : α} {i j : Fin r}, z ∈ P i → z ∈ P j → i = j := fun hi hj ↦
    by_contra fun hij ↦ Set.disjoint_left.mp (hdisj hij) hi hj
  by_cases hixy : ix = iy
  · subst hixy
    have hnc : e.1 ∉ G.crossPartitionEdgeSet (Set.range P) := by
      rw [G.mem_crossPartitionEdgeSet_iff_of_isLink hxy]
      push Not
      exact ⟨P ix, ⟨ix, rfl⟩, hix, hiy⟩
    have hnot_cut : ∀ i : Fin r, e.1 ∉ G.edgeCut (P i) := fun i hi ↦ by
      rw [hxy.mem_edgeCut_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (huniq hix h1 ▸ hiy)
      · exact h2 (huniq hiy h1 ▸ hix)
    simp [hnc, hnot_cut]
  · have hc : e.1 ∈ G.crossPartitionEdgeSet (Set.range P) := by
      rw [G.mem_crossPartitionEdgeSet_iff_of_isLink hxy]
      rintro _ ⟨k, rfl⟩ ⟨hxk, hyk⟩
      exact hixy ((huniq hix hxk).trans (huniq hyk hiy))
    have hcut_iff : ∀ i : Fin r, e.1 ∈ G.edgeCut (P i) ↔ i = ix ∨ i = iy := fun i ↦ by
      rw [hxy.mem_edgeCut_iff]
      refine ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ Or.inl (huniq h1 hix))
        (fun ⟨h1, _⟩ ↦ Or.inr (huniq h1 hiy)), fun h ↦ h.elim ?_ ?_⟩
      · rintro rfl
        exact Or.inl ⟨hix, fun hy' ↦ hixy (huniq hiy hy').symm⟩
      · rintro rfl
        exact Or.inr ⟨hiy, fun hx' ↦ hixy (huniq hix hx')⟩
    simp only [hc, ↓reduceIte, mul_one, hcut_iff]
    calc 2 = ({ix, iy} : Finset (Fin r)).card := (Finset.card_pair hixy).symm
      _ = (Finset.univ.filter fun i : Fin r ↦ i = ix ∨ i = iy).card := by
          congr 1; ext i; simp
      _ = ∑ i : Fin r, if i = ix ∨ i = iy then 1 else 0 := by rw [Finset.card_filter]

/-- For a finite connected multigraph `G` with at least two actual vertices, the edge-doubled
graph `G.doubleEdges` satisfies the Nash–Williams–Tutte partition condition for `d = G.minCutValue`:
every `Fin r`-indexed vertex partition `P` of `G.doubleEdges` has at least `G.minCutValue * (r - 1)`
cross-partition edges. -/
theorem minCutValue_mul_sub_one_le_doubleEdges_crossPartitionEdgeSet
    (G : Graph α β) [Finite V(G)] [Finite E(G)] [Nontrivial V(G)] (_hG : G.Connected)
    (r : ℕ) (P : Fin r → Set α) (hdisj : Pairwise (Disjoint on P))
    (hne : ∀ i, (P i).Nonempty) (hcov : (⋃ i, P i) = V(G.doubleEdges)) :
    G.minCutValue * (r - 1) ≤ ((G.doubleEdges).crossPartitionEdgeSet (Set.range P)).ncard := by
  by_cases hr : r ≤ 1
  · have hr0 : r - 1 = 0 := by omega
    simp [hr0]
  · have hr2 : 2 ≤ r := by omega
    have hcovG : (⋃ i, P i) = V(G) := hcov.trans G.doubleEdges_vertexSet
    have hpart_le : ∀ i : Fin r, G.minCutValue ≤ (G.edgeCut (P i)).ncard := fun i ↦ by
      have hsub : P i ⊆ V(G) := hcovG ▸ Set.subset_iUnion P i
      have hj : ∃ j : Fin r, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
      obtain ⟨j, hji⟩ := hj
      obtain ⟨y, hy⟩ := hne j
      have hyV : y ∈ V(G) := hcovG ▸ Set.subset_iUnion P j hy
      have hyi : y ∉ P i := Set.disjoint_left.mp (hdisj hji) hy
      exact G.minCutValue_le_of_subset hsub (hne i) ⟨y, hyV, hyi⟩
    have hsum : r * G.minCutValue ≤ ∑ i : Fin r, (G.edgeCut (P i)).ncard := by
      calc r * G.minCutValue
          = ∑ _i : Fin r, G.minCutValue := by simp
        _ ≤ ∑ i : Fin r, (G.edgeCut (P i)).ncard := Finset.sum_le_sum fun i _ ↦ hpart_le i
    rw [G.doubleEdges_ncard_crossPartitionEdgeSet,
      G.two_mul_ncard_crossPartitionEdgeSet_eq_sum_ncard_edgeCut P hdisj hcovG]
    exact (Nat.mul_le_mul_left G.minCutValue (Nat.sub_le r 1)).trans
      ((mul_comm G.minCutValue r).le.trans hsum)

/-- By the Nash–Williams–Tutte tree-packing theorem, the edge-doubled multigraph `G.doubleEdges`
of any finite connected multigraph `G` with `Nontrivial V(G)` admits `G.minCutValue` pairwise
edge-disjoint spanning trees. -/
theorem exists_minCutValue_disjoint_isSpanningTree_doubleEdges
    (G : Graph α β) [Finite V(G)] [Finite E(G)] [Nontrivial V(G)] (hG : G.Connected) :
    ∃ Ts : Fin G.minCutValue → Set (β × Bool),
      (∀ i, Ts i ⊆ E(G.doubleEdges) ∧
        ((G.doubleEdges).restrict (Ts i)).IsSpanningTree G.doubleEdges) ∧
      Pairwise (Disjoint on Ts) :=
  (G.doubleEdges.exists_pairwiseDisjoint_isSpanningTree_iff_fin
    (by simpa using hG.nonempty) G.minCutValue).mpr
    (G.minCutValue_mul_sub_one_le_doubleEdges_crossPartitionEdgeSet hG)

end MinCutAndPacking

/-! ### 3. Karger's Tree-Packing Cut-Counting Theorem -/

section TreePackingCutBound

variable {α : Type u} {β : Type v}

/-- The finset of `αr`-approximate global minimum cuts of a finite multigraph `G`, represented as
subsets `A ⊆ V(G)` with `A.Nonempty`, `(V(G) \ A).Nonempty`, and
`|(G.edgeCut A)| ≤ αr * G.minCutValue`. -/
noncomputable def approxMinCutFinset (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] [Nontrivial V(G)] (αr : ℝ) : Finset (Finset α) :=
  let _ := Classical.decPred fun A : Finset α ↦
    A.Nonempty ∧ (V(G).toFinset \ A).Nonempty ∧
      ((G.edgeCut (A : Set α)).ncard : ℝ) ≤ αr * (G.minCutValue : ℝ)
  V(G).toFinset.powerset.filter fun A ↦
    A.Nonempty ∧ (V(G).toFinset \ A).Nonempty ∧
      ((G.edgeCut (A : Set α)).ncard : ℝ) ≤ αr * (G.minCutValue : ℝ)

/-- Defining filter formula for `Graph.approxMinCutFinset`. -/
theorem approxMinCutFinset_def (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] [Nontrivial V(G)] (αr : ℝ)
    [DecidablePred fun A : Finset α ↦
      A.Nonempty ∧ (V(G).toFinset \ A).Nonempty ∧
        ((G.edgeCut (A : Set α)).ncard : ℝ) ≤ αr * (G.minCutValue : ℝ)] :
    G.approxMinCutFinset αr =
      V(G).toFinset.powerset.filter fun A ↦
        A.Nonempty ∧ (V(G).toFinset \ A).Nonempty ∧
          ((G.edgeCut (A : Set α)).ncard : ℝ) ≤ αr * (G.minCutValue : ℝ) := by
  ext A; simp [approxMinCutFinset]

/-- Membership characterization for `Graph.approxMinCutFinset`. -/
@[simp, grind =]
theorem mem_approxMinCutFinset_iff (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] [Nontrivial V(G)] {αr : ℝ} {A : Finset α} :
    A ∈ G.approxMinCutFinset αr ↔
      (A : Set α) ⊆ V(G) ∧ A.Nonempty ∧ (V(G) \ (A : Set α)).Nonempty ∧
        ((G.edgeCut (A : Set α)).ncard : ℝ) ≤ αr * (G.minCutValue : ℝ) := by
  classical
  rw [approxMinCutFinset_def, Finset.mem_filter, Finset.mem_powerset]
  have hsub : A ⊆ V(G).toFinset ↔ (A : Set α) ⊆ V(G) := by
    rw [← Finset.coe_subset, Set.coe_toFinset]
  have hsdiff : (V(G).toFinset \ A).Nonempty ↔ (V(G) \ (A : Set α)).Nonempty := by
    rw [← Finset.coe_nonempty, Finset.coe_sdiff, Set.coe_toFinset]
  rw [hsub, hsdiff]

/-- On any spanning tree `T` of a multigraph `H`, the edge-cut map `A ↦ T.edgeCut A` on subsets
`A ⊆ V(H)` is at most `2`-to-`1`: if `T.edgeCut A = T.edgeCut B`, then `A = B` or `A = V(H) \ B`. -/
theorem IsSpanningTree.eq_or_eq_vertexSet_diff_of_edgeCut_eq {H T : Graph α β}
    (hT : T.IsSpanningTree H) {A B : Set α} (hA : A ⊆ V(H)) (hB : B ⊆ V(H))
    (hcut : T.edgeCut A = T.edgeCut B) :
    A = B ∨ A = V(H) \ B := by
  have hsymm : T.edgeCut (symmDiff A B) = ∅ := by
    rw [edgeCut_symmDiff, hcut, symmDiff_self, Set.bot_eq_empty]
  have hreach : ∀ ⦃x y⦄, T.Reachable x y → x ∈ symmDiff A B → y ∈ symmDiff A B :=
    edgeCut_eq_empty_iff_forall_reachable.mp hsymm
  obtain ⟨x₀, hx₀⟩ := hT.isTree.nonempty
  by_cases h0 : x₀ ∈ symmDiff A B
  · right
    have hall : ∀ x ∈ V(H), x ∈ symmDiff A B := fun x hx ↦
      hreach (hT.isTree.connected.reachable hx₀ (hT.vertexSet_eq.symm ▸ hx)) h0
    ext x
    refine ⟨fun hxA ↦ ⟨hA hxA, fun hxB ↦ ?_⟩, fun ⟨hxV, hxB⟩ ↦ ?_⟩
    · exact (hall x (hA hxA)).elim (fun h ↦ h.2 hxB) (fun h ↦ h.2 hxA)
    · rcases hall x hxV with ⟨hxA, _⟩ | ⟨hxB', _⟩
      · exact hxA
      · exact absurd hxB' hxB
  · left
    have hnone : ∀ x ∈ V(H), x ∉ symmDiff A B := fun x hx hx_mem ↦
      h0 (hreach (hT.isTree.connected.reachable (hT.vertexSet_eq.symm ▸ hx) hx₀) hx_mem)
    ext x
    refine ⟨fun hxA ↦ by_contra fun hxB ↦ hnone x (hA hxA) (Or.inl ⟨hxA, hxB⟩),
      fun hxB ↦ by_contra fun hxA ↦ hnone x (hB hxB) (Or.inr ⟨hxB, hxA⟩)⟩

/-- Any spanning tree `T` of a finite-vertex multigraph `H` has `E(T).ncard = V(H).ncard - 1`. -/
theorem IsSpanningTree.ncard_edgeSet_eq_ncard_vertexSet_sub_one {H T : Graph α β}
    [Finite V(H)] (hT : T.IsSpanningTree H) :
    E(T).ncard = V(H).ncard - 1 := by
  let _ : Finite V(T) := hT.vertexSet_eq ▸ ‹Finite V(H)›
  have hforest := hT.isTree.isForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [hT.vertexSet_eq, componentCount_eq_one_iff.mpr hT.isTree.connected] at hforest
  omega

private theorem IsSpanningTree.card_subset_edgeCut_ncard_le {H T : Graph α β}
    [Finite V(H)] (hT : T.IsSpanningTree H) {k : ℕ} (_hk : 1 ≤ k)
    (C : Finset (Finset α)) (hC_sub : ∀ A ∈ C, (A : Set α) ⊆ V(H))
    (hC_ne : ∀ A ∈ C, A.Nonempty) (hC_compl : ∀ A ∈ C, (V(H) \ (A : Set α)).Nonempty)
    (hC_le : ∀ A ∈ C, (T.edgeCut (A : Set α)).ncard ≤ k) :
    C.card ≤ 2 * k * V(H).ncard ^ k := by
  classical
  have _ : Finite V(T) := by rw [hT.vertexSet_eq]; infer_instance
  have hVfinH : V(H).Finite := Set.toFinite V(H)
  have hEfinT : E(T).Finite := hT.isTree.finite_edgeSet
  let E_T : Finset β := hEfinT.toFinset
  have hET_card : E_T.card = V(H).ncard - 1 := by
    rw [← Set.ncard_eq_toFinset_card E(T) hEfinT,
      hT.ncard_edgeSet_eq_ncard_vertexSet_sub_one]
  have hVpos : 1 ≤ V(H).ncard :=
    (Set.ncard_pos hVfinH).mpr (hT.vertexSet_eq ▸ hT.isTree.nonempty)
  let cutEdges : Finset α → Finset β := fun A ↦
    (hEfinT.subset (T.edgeCut_subset_edgeSet (S := (A : Set α)))).toFinset
  have hcutEdges_coe : ∀ A, (cutEdges A : Set β) = T.edgeCut (A : Set α) := fun A ↦
    (hEfinT.subset (T.edgeCut_subset_edgeSet (S := (A : Set α)))).coe_toFinset
  have hcutEdges_card : ∀ A, (cutEdges A).card = (T.edgeCut (A : Set α)).ncard := fun A ↦
    (Set.ncard_eq_toFinset_card (T.edgeCut (A : Set α))
      (hEfinT.subset (T.edgeCut_subset_edgeSet (S := (A : Set α))))).symm
  let compCut : Finset α → Finset α := fun B ↦
    (hVfinH.subset (Set.sdiff_subset (t := (B : Set α)))).toFinset
  have hcompCut_coe : ∀ B, (compCut B : Set α) = V(H) \ (B : Set α) := fun B ↦
    (hVfinH.subset (Set.sdiff_subset (t := (B : Set α)))).coe_toFinset
  have hfiber : ∀ F ∈ C.image cutEdges,
      (C.filter fun A ↦ cutEdges A = F).card ≤ 2 := fun F hF ↦ by
    obtain ⟨B, hBC, rfl⟩ := mem_image.mp hF
    have hsub2 : C.filter (fun A ↦ cutEdges A = cutEdges B) ⊆ {B, compCut B} := by
      intro A hA
      rw [mem_filter] at hA
      have hcut : T.edgeCut (A : Set α) = T.edgeCut (B : Set α) := by
        rw [← hcutEdges_coe A, ← hcutEdges_coe B, hA.2]
      rcases hT.eq_or_eq_vertexSet_diff_of_edgeCut_eq (hC_sub A hA.1) (hC_sub B hBC) hcut with
        hEq | hDiff
      · simp [Finset.coe_injective hEq]
      · have hEq' : A = compCut B := Finset.coe_injective (hDiff.trans (hcompCut_coe B).symm)
        simp [hEq']
    exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
  have hC_le_img : C.card ≤ 2 * (C.image cutEdges).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cutEdges) (t := C.image cutEdges)
      fun A hA ↦ mem_image_of_mem cutEdges hA]
    calc (∑ F ∈ C.image cutEdges, (C.filter fun A ↦ cutEdges A = F).card)
        ≤ ∑ _F ∈ C.image cutEdges, 2 := Finset.sum_le_sum hfiber
      _ = 2 * (C.image cutEdges).card := by simp [mul_comm]
  let target : Finset (Finset β) := (Finset.Icc 1 k).biUnion fun j ↦ E_T.powersetCard j
  have himg_sub : C.image cutEdges ⊆ target := by
    intro F hF
    obtain ⟨A, hAC, rfl⟩ := mem_image.mp hF
    rw [Finset.mem_biUnion]
    refine ⟨(cutEdges A).card, mem_Icc.mpr ⟨?_, ?_⟩, mem_powersetCard.mpr ⟨?_, rfl⟩⟩
    · obtain ⟨x, hxA⟩ := hC_ne A hAC
      obtain ⟨y, hyV, hyA⟩ := hC_compl A hAC
      have hreach : T.Reachable x y :=
        hT.isTree.connected.reachable (hT.vertexSet_eq.symm ▸ hC_sub A hAC hxA)
          (hT.vertexSet_eq.symm ▸ hyV)
      have hne_cut : (T.edgeCut (A : Set α)).Nonempty :=
        hreach.edgeCut_nonempty hxA hyA
      have hne_fin : (cutEdges A).Nonempty := by
        rw [← Finset.coe_nonempty, hcutEdges_coe]; exact hne_cut
      exact Finset.card_pos.mpr hne_fin
    · rw [hcutEdges_card]; exact hC_le A hAC
    · intro e he
      rw [← mem_coe, hcutEdges_coe] at he
      exact (hEfinT.mem_toFinset).mpr (T.edgeCut_subset_edgeSet he)
  have htarget_card : target.card ≤ k * V(H).ncard ^ k := by
    calc target.card
        ≤ ∑ j ∈ Finset.Icc 1 k, (E_T.powersetCard j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.Icc 1 k, E_T.card.choose j := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.card_powersetCard j E_T
      _ ≤ ∑ _j ∈ Finset.Icc 1 k, V(H).ncard ^ k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [hET_card]
          calc (V(H).ncard - 1).choose j
              ≤ (V(H).ncard - 1) ^ j := Nat.choose_le_pow _ _
            _ ≤ V(H).ncard ^ j := Nat.pow_le_pow_left (Nat.sub_le _ _) j
            _ ≤ V(H).ncard ^ k := Nat.pow_le_pow_right hVpos (mem_Icc.mp hj).2
      _ = k * V(H).ncard ^ k := by simp [Nat.card_Icc]
  calc C.card
      ≤ 2 * (C.image cutEdges).card := hC_le_img
    _ ≤ 2 * target.card := Nat.mul_le_mul_left 2 (Finset.card_le_card himg_sub)
    _ ≤ 2 * (k * V(H).ncard ^ k) := Nat.mul_le_mul_left 2 htarget_card
    _ = 2 * k * V(H).ncard ^ k := by ring

/-- For any spanning tree `T` of a finite multigraph `H` and any `k ≥ 1`, at most
`2 * k * V(H).ncard ^ k` global cuts `A` of `H` satisfy `(T.edgeCut A).ncard ≤ k`. -/
theorem IsSpanningTree.card_globalCut_edgeCut_ncard_le {H T : Graph α β}
    [Fintype V(H)] [DecidableEq α] (hT : T.IsSpanningTree H) {k : ℕ} (hk : 1 ≤ k) :
    (V(H).toFinset.powerset.filter fun A : Finset α ↦
      A.Nonempty ∧ (V(H).toFinset \ A).Nonempty ∧
        (T.edgeCut (A : Set α)).ncard ≤ k).card ≤
      2 * k * V(H).ncard ^ k := by
  classical
  let C : Finset (Finset α) := V(H).toFinset.powerset.filter fun A : Finset α ↦
    A.Nonempty ∧ (V(H).toFinset \ A).Nonempty ∧ (T.edgeCut (A : Set α)).ncard ≤ k
  refine hT.card_subset_edgeCut_ncard_le hk C ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, Set.coe_toFinset] at hA
    exact hA.1
  · intro A hA
    exact (Finset.mem_filter.mp hA).2.1
  · intro A hA
    have hne := (Finset.mem_filter.mp hA).2.2.1
    rwa [← Finset.coe_nonempty, Finset.coe_sdiff, Set.coe_toFinset] at hne
  · intro A hA
    exact (Finset.mem_filter.mp hA).2.2.2

/-- **Karger's Tree-Packing Cut-Counting Theorem (explicit constant form)**: for every finite
connected multigraph `G` with `Nontrivial V(G)` and every real `αr ≥ 1`, the number of
`αr`-approximate global minimum cuts of `G` is at most
`(2 * ⌊2 * αr⌋ ^ 2 / (1 - (2 * αr - ⌊2 * αr⌋))) * |V(G)| ^ ⌊2 * αr⌋`. -/
theorem card_approxMinCuts_le_mul_pow (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] [Nontrivial V(G)] (hG : G.Connected) {αr : ℝ} (hα : 1 ≤ αr) :
    ((G.approxMinCutFinset αr).card : ℝ) ≤
      (2 * (Nat.floor (2 * αr) : ℝ) ^ 2 / (1 - (2 * αr - Nat.floor (2 * αr)))) *
        (Fintype.card V(G) : ℝ) ^ Nat.floor (2 * αr) := by
  classical
  let k : ℕ := Nat.floor (2 * αr)
  have hk2 : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let ε : ℝ := 2 * αr - (k : ℝ)
  have hε_lt : ε < 1 := by
    have hlt : 2 * αr < (k : ℝ) + 1 := Nat.lt_floor_add_one (2 * αr)
    dsimp only [ε]; linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  let lam : ℕ := G.minCutValue
  have hlam1 : 1 ≤ lam := G.one_le_minCutValue_of_connected hG
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
  obtain ⟨Ts, hTs, hdisj⟩ := G.exists_minCutValue_disjoint_isSpanningTree_doubleEdges hG
  let T : Fin lam → Graph α (β × Bool) := fun i ↦ (G.doubleEdges).restrict (Ts i)
  let S_cuts : Finset (Finset α) := G.approxMinCutFinset αr
  have hEfin2 : E(G.doubleEdges).Finite := Set.toFinite E(G.doubleEdges)
  have hsum_trees : ∀ A ∈ S_cuts,
      ∑ i : Fin lam, ((T i).edgeCut (A : Set α)).ncard ≤
        ((G.doubleEdges).edgeCut (A : Set α)).ncard := fun A _ ↦ by
    have hFfin : ((G.doubleEdges).edgeCut (A : Set α)).Finite :=
      hEfin2.subset ((G.doubleEdges).edgeCut_subset_edgeSet (S := (A : Set α)))
    let F : Finset (β × Bool) := hFfin.toFinset
    let F_i : Fin lam → Finset (β × Bool) := fun i ↦ F.filter (· ∈ Ts i)
    have hFi_coe : ∀ i : Fin lam, (F_i i : Set (β × Bool)) = (T i).edgeCut (A : Set α) := by
      intro i
      have hsub : T i ≤ G.doubleEdges := restrict_le
      rw [hsub.edgeCut_eq_inter, edgeSet_restrict, doubleEdges_edgeSet]
      ext e
      simp only [F_i, F, mem_coe, mem_filter, hFfin.mem_toFinset, Set.mem_inter_iff]
      exact ⟨fun ⟨hecut, heTs⟩ ↦ ⟨⟨(G.doubleEdges).edgeCut_subset_edgeSet hecut, heTs⟩, hecut⟩,
        fun ⟨⟨_, heTs⟩, hecut⟩ ↦ ⟨hecut, heTs⟩⟩
    have hFi_card : ∀ i : Fin lam, (F_i i).card = ((T i).edgeCut (A : Set α)).ncard := fun i ↦ by
      rw [← hFi_coe i, Set.ncard_coe_finset]
    have hFi_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin lam)) F_i := by
      intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hei hej
      exact Set.disjoint_left.mp (hdisj hij) (mem_filter.mp hei).2 (mem_filter.mp hej).2
    have hbi_sub : (Finset.univ : Finset (Fin lam)).biUnion F_i ⊆ F :=
      Finset.biUnion_subset.mpr fun i _ ↦ Finset.filter_subset _ F
    calc (∑ i : Fin lam, ((T i).edgeCut (A : Set α)).ncard)
        = ∑ i : Fin lam, (F_i i).card := Finset.sum_congr rfl fun i _ ↦ (hFi_card i).symm
      _ = ((Finset.univ : Finset (Fin lam)).biUnion F_i).card := (Finset.card_biUnion hFi_disj).symm
      _ ≤ F.card := Finset.card_le_card hbi_sub
      _ = ((G.doubleEdges).edgeCut (A : Set α)).ncard :=
          (Set.ncard_eq_toFinset_card ((G.doubleEdges).edgeCut (A : Set α)) hFfin).symm
  have htree_pos : ∀ A ∈ S_cuts, ∀ i : Fin lam,
      1 ≤ ((T i).edgeCut (A : Set α)).ncard := fun A hA i ↦ by
    obtain ⟨hAsub, ⟨x, hxA⟩, ⟨y, hyV, hyA⟩, _⟩ := (G.mem_approxMinCutFinset_iff).mp hA
    have hTi : (T i).IsSpanningTree G.doubleEdges := (hTs i).2
    have _ : Finite V(T i) := by
      rw [hTi.vertexSet_eq, G.doubleEdges_vertexSet]; infer_instance
    have hxT : x ∈ V(T i) := hTi.vertexSet_eq.symm ▸ (G.doubleEdges_vertexSet.symm ▸ hAsub hxA)
    have hyT : y ∈ V(T i) := hTi.vertexSet_eq.symm ▸ (G.doubleEdges_vertexSet.symm ▸ hyV)
    have hne : ((T i).edgeCut (A : Set α)).Nonempty :=
      (hTi.isTree.connected.reachable hxT hyT).edgeCut_nonempty hxA hyA
    have hfin : ((T i).edgeCut (A : Set α)).Finite := hTi.isTree.finite_edgeSet.subset
      ((T i).edgeCut_subset_edgeSet (S := (A : Set α)))
    exact (Set.ncard_pos hfin).mpr hne
  let goodTrees : Finset α → Finset (Fin lam) := fun A ↦
    Finset.univ.filter fun i : Fin lam ↦ ((T i).edgeCut (A : Set α)).ncard ≤ k
  have hA_good : ∀ A ∈ S_cuts,
      (1 - ε) * (lam : ℝ) ≤ (k : ℝ) * ((goodTrees A).card : ℝ) := fun A hA ↦ by
    let badTrees : Finset (Fin lam) := Finset.univ \ goodTrees A
    have hle_sum : (goodTrees A).card * 1 + (lam - (goodTrees A).card) * (k + 1) ≤
        ∑ i : Fin lam, ((T i).edgeCut (A : Set α)).ncard := by
      have hsplit : (∑ i ∈ badTrees, ((T i).edgeCut (A : Set α)).ncard) +
          (∑ i ∈ goodTrees A, ((T i).edgeCut (A : Set α)).ncard) =
          ∑ i : Fin lam, ((T i).edgeCut (A : Set α)).ncard :=
        Finset.sum_sdiff (Finset.subset_univ (goodTrees A))
      have h1 : (goodTrees A).card * 1 ≤
          ∑ i ∈ goodTrees A, ((T i).edgeCut (A : Set α)).ncard := by
        calc (goodTrees A).card * 1
            = ∑ _i ∈ goodTrees A, 1 := by simp
          _ ≤ ∑ i ∈ goodTrees A, ((T i).edgeCut (A : Set α)).ncard :=
              Finset.sum_le_sum fun i _ ↦ htree_pos A hA i
      have hbad_card : badTrees.card = lam - (goodTrees A).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ (goodTrees A)), Finset.card_univ,
          Fintype.card_fin]
      have h2 : badTrees.card * (k + 1) ≤
          ∑ i ∈ badTrees, ((T i).edgeCut (A : Set α)).ncard := by
        calc badTrees.card * (k + 1)
            = ∑ _i ∈ badTrees, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ badTrees, ((T i).edgeCut (A : Set α)).ncard := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnot : ¬ ((T i).edgeCut (A : Set α)).ncard ≤ k := by
                intro hle
                exact (Finset.mem_sdiff.mp hi).2
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
              omega
      rw [hbad_card] at h2
      omega
    have hle_card : (goodTrees A).card ≤ lam := by
      simpa [goodTrees] using (Finset.card_filter_le (Finset.univ : Finset (Fin lam))
        (fun i : Fin lam ↦ ((T i).edgeCut (A : Set α)).ncard ≤ k))
    have hle_sumR : ((goodTrees A).card : ℝ) * 1 +
        ((lam : ℝ) - ((goodTrees A).card : ℝ)) * ((k : ℝ) + 1) ≤
        (((G.doubleEdges).edgeCut (A : Set α)).ncard : ℝ) := by
      have h1 : ((goodTrees A).card * 1 + (lam - (goodTrees A).card) * (k + 1) : ℕ) ≤
          ((G.doubleEdges).edgeCut (A : Set α)).ncard :=
        hle_sum.trans (hsum_trees A hA)
      have h1R : (((goodTrees A).card * 1 + (lam - (goodTrees A).card) * (k + 1) : ℕ) : ℝ) ≤
          (((G.doubleEdges).edgeCut (A : Set α)).ncard : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_card, Nat.cast_one,
        Nat.cast_add, Nat.cast_one] at h1R
      exact h1R
    have hcut_up : (((G.doubleEdges).edgeCut (A : Set α)).ncard : ℝ) ≤
        ((k : ℝ) + ε) * (lam : ℝ) := by
      have hcutG := ((G.mem_approxMinCutFinset_iff).mp hA).2.2.2
      rw [G.doubleEdges_ncard_edgeCut, Nat.cast_mul, Nat.cast_ofNat]
      have h2α : (2 : ℝ) * αr = (k : ℝ) + ε := by dsimp only [ε]; ring
      nlinarith
    linarith
  have hsum_good_low : (S_cuts.card : ℝ) * ((1 - ε) * (lam : ℝ)) ≤
      (k : ℝ) * ((∑ A ∈ S_cuts, (goodTrees A).card : ℕ) : ℝ) := by
    calc (S_cuts.card : ℝ) * ((1 - ε) * (lam : ℝ))
        = ∑ _A ∈ S_cuts, (1 - ε) * (lam : ℝ) := by simp
      _ ≤ ∑ A ∈ S_cuts, (k : ℝ) * ((goodTrees A).card : ℝ) :=
          Finset.sum_le_sum fun A hA ↦ hA_good A hA
      _ = (k : ℝ) * ∑ A ∈ S_cuts, ((goodTrees A).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (k : ℝ) * ((∑ A ∈ S_cuts, (goodTrees A).card : ℕ) : ℝ) := by
          congr 1; exact (Nat.cast_sum S_cuts fun A ↦ (goodTrees A).card).symm
  have hsum_swap : ∑ A ∈ S_cuts, (goodTrees A).card =
      ∑ i : Fin lam,
        (S_cuts.filter fun A : Finset α ↦ ((T i).edgeCut (A : Set α)).ncard ≤ k).card := by
    simp_rw [goodTrees, Finset.card_filter]
    exact Finset.sum_comm
  have hper_tree : ∀ i : Fin lam,
      (S_cuts.filter fun A : Finset α ↦ ((T i).edgeCut (A : Set α)).ncard ≤ k).card ≤
        2 * k * (Fintype.card V(G)) ^ k := fun i ↦ by
    have hVncard : V(G.doubleEdges).ncard = Fintype.card V(G) := by
      rw [doubleEdges_vertexSet, Set.ncard_eq_toFinset_card' V(G), Set.toFinset_card]
    rw [← hVncard]
    refine (hTs i).2.card_subset_edgeCut_ncard_le hk1
      (S_cuts.filter fun A : Finset α ↦ ((T i).edgeCut (A : Set α)).ncard ≤ k)
      (fun A hA ↦ by
        rw [doubleEdges_vertexSet]
        exact ((G.mem_approxMinCutFinset_iff).mp (mem_filter.mp hA).1).1)
      (fun A hA ↦ ((G.mem_approxMinCutFinset_iff).mp (mem_filter.mp hA).1).2.1)
      (fun A hA ↦ by
        rw [doubleEdges_vertexSet]
        exact ((G.mem_approxMinCutFinset_iff).mp (mem_filter.mp hA).1).2.2.1)
      (fun A hA ↦ (mem_filter.mp hA).2)
  have hsum_good_high : ∑ A ∈ S_cuts, (goodTrees A).card ≤
      lam * (2 * k * (Fintype.card V(G)) ^ k) := by
    rw [hsum_swap]
    calc (∑ i : Fin lam,
            (S_cuts.filter fun A : Finset α ↦ ((T i).edgeCut (A : Set α)).ncard ≤ k).card)
        ≤ ∑ _i : Fin lam, (2 * k * (Fintype.card V(G)) ^ k) :=
          Finset.sum_le_sum fun i _ ↦ hper_tree i
      _ = lam * (2 * k * (Fintype.card V(G)) ^ k) := by simp
  have hsum_good_highR : ((∑ A ∈ S_cuts, (goodTrees A).card : ℕ) : ℝ) ≤
      (lam : ℝ) * (2 * (k : ℝ) * (Fintype.card V(G) : ℝ) ^ k) := by
    exact_mod_cast hsum_good_high
  have hchain : (S_cuts.card : ℝ) * (1 - ε) * (lam : ℝ) ≤
      (2 * (k : ℝ) ^ 2 * (Fintype.card V(G) : ℝ) ^ k) * (lam : ℝ) := by
    calc (S_cuts.card : ℝ) * (1 - ε) * (lam : ℝ)
        = (S_cuts.card : ℝ) * ((1 - ε) * (lam : ℝ)) := by ring
      _ ≤ (k : ℝ) * ((∑ A ∈ S_cuts, (goodTrees A).card : ℕ) : ℝ) := hsum_good_low
      _ ≤ (k : ℝ) * ((lam : ℝ) * (2 * (k : ℝ) * (Fintype.card V(G) : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hsum_good_highR hk_pos.le
      _ = (2 * (k : ℝ) ^ 2 * (Fintype.card V(G) : ℝ) ^ k) * (lam : ℝ) := by ring
  have hcancel : (S_cuts.card : ℝ) * (1 - ε) ≤
      2 * (k : ℝ) ^ 2 * (Fintype.card V(G) : ℝ) ^ k :=
    le_of_mul_le_mul_right hchain hlam_pos
  calc (S_cuts.card : ℝ)
      ≤ (2 * (k : ℝ) ^ 2 * (Fintype.card V(G) : ℝ) ^ k) / (1 - ε) :=
        (le_div_iff₀ h1mε_pos).mpr hcancel
    _ = (2 * (k : ℝ) ^ 2 / (1 - ε)) * (Fintype.card V(G) : ℝ) ^ k := by ring

/-- **Karger's Tree-Packing Cut-Counting Theorem (existential constant form)**: for every real
`αr ≥ 1`, there exists `C > 0` depending only on `αr` such that every finite connected multigraph
`G` with `Nontrivial V(G)` has at most `C * |V(G)| ^ ⌊2 * αr⌋` `αr`-approximate minimum cuts. -/
theorem exists_const_card_approxMinCutFinset_le (αr : ℝ) (hα : 1 ≤ αr) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β)
        [Fintype V(G)] [Fintype E(G)] [Nontrivial V(G)],
        G.Connected →
          ((G.approxMinCutFinset αr).card : ℝ) ≤
            C * (Fintype.card V(G) : ℝ) ^ Nat.floor (2 * αr) := by
  let k : ℕ := Nat.floor (2 * αr)
  have hk2 : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlt : 2 * αr < (k : ℝ) + 1 := Nat.lt_floor_add_one (2 * αr)
  have hden_pos : 0 < 1 - (2 * αr - (k : ℝ)) := by linarith
  refine ⟨2 * (k : ℝ) ^ 2 / (1 - (2 * αr - (k : ℝ))), by positivity,
    fun G _ _ _ hG ↦ G.card_approxMinCuts_le_mul_pow hG hα⟩

/-- The maximum number of `αr`-approximate global minimum cuts over all finite connected
multigraphs on `Fin n` with `ℕ`-labeled edges (and `0` when `n < 2`). -/
noncomputable def maxApproxMinCutCount (αr : ℝ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (G : Graph (Fin n) ℕ) (_ : Fintype V(G)) (_ : Fintype E(G))
    (_ : Nontrivial V(G)), G.Connected ∧ (G.approxMinCutFinset αr).card = m}

/-- Unfolding characterization of `Graph.maxApproxMinCutCount`. -/
theorem maxApproxMinCutCount_def (αr : ℝ) (n : ℕ) :
    maxApproxMinCutCount αr n =
      sSup {m : ℕ | ∃ (G : Graph (Fin n) ℕ) (_ : Fintype V(G)) (_ : Fintype E(G))
        (_ : Nontrivial V(G)), G.Connected ∧ (G.approxMinCutFinset αr).card = m} := rfl

private theorem bddAbove_approxMinCutCountSet (αr : ℝ) (n : ℕ) :
    BddAbove {m : ℕ | ∃ (G : Graph (Fin n) ℕ) (_ : Fintype V(G)) (_ : Fintype E(G))
      (_ : Nontrivial V(G)), G.Connected ∧ (G.approxMinCutFinset αr).card = m} := by
  refine ⟨2 ^ n, ?_⟩
  rintro m ⟨G, _, _, _, _, rfl⟩
  have hsub : G.approxMinCutFinset αr ⊆ V(G).toFinset.powerset := by
    intro A hA
    rw [Finset.mem_powerset, ← Finset.coe_subset, Set.coe_toFinset]
    exact ((G.mem_approxMinCutFinset_iff).mp hA).1
  calc (G.approxMinCutFinset αr).card
      ≤ V(G).toFinset.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ V(G).toFinset.card := Finset.card_powerset _
    _ = 2 ^ Fintype.card V(G) := by rw [Set.toFinset_card]
    _ ≤ 2 ^ Fintype.card (Fin n) := Nat.pow_le_pow_right (by decide) (Fintype.card_subtype_le _)
    _ = 2 ^ n := by rw [Fintype.card_fin]

private theorem exists_graph_fin_nat_card_approxMinCutFinset_eq {α : Type u} {β : Type v}
    [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Fintype E(G)] [Nontrivial V(G)]
    (hG : G.Connected) (αr : ℝ) :
    ∃ (G' : Graph (Fin (Fintype.card V(G))) ℕ) (_ : Fintype V(G')) (_ : Fintype E(G'))
      (_ : Nontrivial V(G')),
      G'.Connected ∧ (G'.approxMinCutFinset αr).card = (G.approxMinCutFinset αr).card := by
  classical
  let eV := Fintype.equivFin V(G)
  let eE := Fintype.equivFin E(G)
  let G' : Graph (Fin (Fintype.card V(G))) ℕ :=
    { vertexSet := Set.univ
      edgeSet := {k : ℕ | k < Fintype.card E(G)}
      IsLink := fun k i j ↦
        ∃ hk : k < Fintype.card E(G),
          G.IsLink (eE.symm ⟨k, hk⟩).1 (eV.symm i).1 (eV.symm j).1
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨hk, hl⟩ ↦ ⟨hk, hl.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, hl1⟩ ⟨_, hl2⟩ ↦ by
        rcases G.eq_or_eq_of_isLink_of_isLink hl1 hl2 with h | h
        · exact Or.inl (eV.symm.injective (Subtype.ext h))
        · exact Or.inr (eV.symm.injective (Subtype.ext h))
      edge_mem_iff_exists_isLink := fun k ↦
        ⟨fun hk ↦ by
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm ⟨k, hk⟩).2
          exact ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩, hk, by simpa using hxy⟩,
         fun ⟨_, _, hk, _⟩ ↦ hk⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hV' : Fintype V(G') := Set.fintypeUniv
  have hE' : Fintype E(G') := by
    refine Fintype.ofBijective (fun k : Fin (Fintype.card E(G)) ↦ ⟨k.1, k.2⟩)
      ⟨fun a b h ↦ Fin.ext (Subtype.mk.inj h), fun ⟨k, hk⟩ ↦ ⟨⟨k, hk⟩, rfl⟩⟩
  have hnt' : Nontrivial V(G') := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V(G)
    exact ⟨⟨⟨eV u, Set.mem_univ _⟩, ⟨eV v, Set.mem_univ _⟩, fun h ↦
      huv (eV.injective (Subtype.mk.inj h))⟩⟩
  have hwalk' : ∀ {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)),
      G'.Reachable (eV ⟨x, hx⟩) (eV ⟨y, hy⟩) := by
    intro x y p
    induction p with
    | nil =>
      intro hx hy
      have heq : (⟨_, hx⟩ : V(G)) = ⟨_, hy⟩ := rfl
      rw [heq]
      exact Reachable.refl (Set.mem_univ _)
    | @cons u v w e huv p ih =>
      intro hu hw
      have hv : v ∈ V(G) := huv.right_mem
      let ek := eE ⟨e, huv.edge_mem⟩
      have hlink' : G'.IsLink ek.1 (eV ⟨u, hu⟩) (eV ⟨v, hv⟩) :=
        ⟨ek.2, by simpa [ek] using huv⟩
      exact hlink'.reachable.trans (ih hv hw)
  have hconn' : G'.Connected := by
    rw [connected_iff_forall_reachable]
    obtain ⟨x₀, hx₀⟩ := hG.nonempty
    refine ⟨⟨eV ⟨x₀, hx₀⟩, Set.mem_univ _⟩, fun i j _ _ ↦ ?_⟩
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hG.reachable (eV.symm i).2 (eV.symm j).2)
    simpa using hwalk' p (eV.symm i).2 (eV.symm j).2
  let φ : Finset α → Finset (Fin (Fintype.card V(G))) := fun A ↦
    Finset.univ.filter fun i : Fin (Fintype.card V(G)) ↦ (eV.symm i).1 ∈ A
  let ψ : Finset (Fin (Fintype.card V(G))) → Finset α := fun B ↦
    B.image fun i : Fin (Fintype.card V(G)) ↦ (eV.symm i).1
  have hψφ : ∀ {A : Finset α}, (A : Set α) ⊆ V(G) → ψ (φ A) = A := fun {A} hA ↦ by
    ext x
    simp only [ψ, φ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨eV ⟨x, hA hx⟩, by simpa using hx, by simp⟩
  have hφψ : ∀ B : Finset (Fin (Fintype.card V(G))), φ (ψ B) = B := fun B ↦ by
    ext i
    simp only [φ, ψ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨j, hj, hij⟩ ↦ (eV.symm.injective (Subtype.ext hij) ▸ hj),
      fun hi ↦ ⟨i, hi, rfl⟩⟩
  have hcut_eq : ∀ A : Finset α,
      (G'.edgeCut (φ A : Set (Fin (Fintype.card V(G))))).ncard =
        (G.edgeCut (A : Set α)).ncard := fun A ↦ by
    refine Set.ncard_congr
      (fun k hk ↦ (eE.symm ⟨k, (G'.edgeCut_subset_edgeSet hk)⟩).1)
      (fun k hk ↦ ?_) (fun k₁ k₂ hk₁ hk₂ hEq ↦ ?_) (fun e he ↦ ?_)
    · obtain ⟨i, j, ⟨hk', hl⟩, hi, hj⟩ := mem_edgeCut_iff.mp hk
      simp only [φ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      exact mem_edgeCut_iff.mpr ⟨(eV.symm i).1, (eV.symm j).1, hl, hi, hj⟩
    · have h1 := G'.edgeCut_subset_edgeSet hk₁
      have h2 := G'.edgeCut_subset_edgeSet hk₂
      have hEq' : (⟨k₁, h1⟩ : Fin (Fintype.card E(G))) = ⟨k₂, h2⟩ :=
        eE.symm.injective (Subtype.ext hEq)
      exact Fin.mk.inj hEq'
    · obtain ⟨x, y, hxy, hx, hy⟩ := mem_edgeCut_iff.mp he
      let ek := eE ⟨e, hxy.edge_mem⟩
      refine ⟨ek.1, mem_edgeCut_iff.mpr ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩,
        ⟨ek.2, by simpa [ek] using hxy⟩, ?_, ?_⟩, by simp [ek]⟩
      · simpa [φ] using hx
      · simpa [φ] using hy
  have hmin_eq : G'.minCutValue = G.minCutValue := by
    apply le_antisymm
    · obtain ⟨A, hAsub, ⟨x, hxA⟩, ⟨y, hyV, hyA⟩, hcard⟩ := G.exists_cut_eq_minCutValue
      have hAfin : A.Finite := (Set.toFinite V(G)).subset hAsub
      let Af : Finset α := hAfin.toFinset
      have hAf_coe : (Af : Set α) = A := hAfin.coe_toFinset
      have hxAf : x ∈ Af := hAfin.mem_toFinset.mpr hxA
      have hyAf : y ∉ Af := fun h ↦ hyA (hAfin.mem_toFinset.mp h)
      have hle' := G'.minCutValue_le (A := (φ Af : Set (Fin (Fintype.card V(G)))))
        ⟨eV ⟨x, hAsub hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxAf⟩,
          Set.mem_univ _⟩
        ⟨eV ⟨y, hyV⟩, Set.mem_univ _, fun h ↦
          hyAf (by simpa using (Finset.mem_filter.mp h).2)⟩
      rwa [hcut_eq Af, hAf_coe, hcard] at hle'
    · obtain ⟨B, _, ⟨i, hiB⟩, ⟨j, _, hjB⟩, hcard'⟩ := G'.exists_cut_eq_minCutValue
      let Bf : Finset (Fin (Fintype.card V(G))) := (Set.toFinite B).toFinset
      have hBf_coe : (Bf : Set (Fin (Fintype.card V(G)))) = B := (Set.toFinite B).coe_toFinset
      have hφψB : (φ (ψ Bf) : Set (Fin (Fintype.card V(G)))) = B := by rw [hφψ Bf, hBf_coe]
      have hle := G.minCutValue_le_of_subset (A := (ψ Bf : Set α))
        (fun x hx ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
          exact (eV.symm u).2)
        ⟨(eV.symm i).1, Finset.mem_image_of_mem _ ((Set.toFinite B).mem_toFinset.mpr hiB)⟩
        ⟨(eV.symm j).1, (eV.symm j).2, fun hmem ↦ by
          obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hmem
          have hij : u = j := eV.symm.injective (Subtype.ext huEq)
          exact hjB ((Set.toFinite B).mem_toFinset.mp (hij ▸ hu))⟩
      rwa [← hcut_eq (ψ Bf), hφψB, hcard'] at hle
  refine ⟨G', hV', hE', hnt', hconn', ?_⟩
  refine (Finset.card_bij (fun A _ ↦ φ A) (fun A hA ↦ ?_)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_) (fun B hB ↦ ?_)).symm
  · obtain ⟨hAsub, ⟨x, hxA⟩, ⟨y, hyV, hyA⟩, hcut⟩ := (G.mem_approxMinCutFinset_iff).mp hA
    rw [G'.mem_approxMinCutFinset_iff]
    refine ⟨Set.subset_univ _, ⟨eV ⟨x, hAsub hxA⟩, by simpa [φ] using hxA⟩,
      ⟨eV ⟨y, hyV⟩, Set.mem_univ _, by simpa [φ] using hyA⟩, ?_⟩
    rw [hcut_eq A, hmin_eq]
    exact hcut
  · have h1 := ((G.mem_approxMinCutFinset_iff).mp hA₁).1
    have h2 := ((G.mem_approxMinCutFinset_iff).mp hA₂).1
    rw [← hψφ h1, ← hψφ h2, hEq]
  · obtain ⟨_, ⟨i, hiB⟩, ⟨j, _, hjB⟩, hcut'⟩ := (G'.mem_approxMinCutFinset_iff).mp hB
    refine ⟨ψ B, ?_, hφψ B⟩
    rw [G.mem_approxMinCutFinset_iff]
    have hψsub : (ψ B : Set α) ⊆ V(G) := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (eV.symm u).2
    refine ⟨hψsub, ⟨(eV.symm i).1, Finset.mem_image_of_mem _ hiB⟩,
      ⟨(eV.symm j).1, (eV.symm j).2, fun hmem ↦ by
        obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hmem
        exact hjB (eV.symm.injective (Subtype.ext huEq) ▸ hu)⟩, ?_⟩
    rw [← hcut_eq (ψ B), hφψ B, ← hmin_eq]
    exact hcut'

/-- Every finite connected multigraph `G` with `Nontrivial V(G)` has at most
`maxApproxMinCutCount αr (Fintype.card V(G))` `αr`-approximate global minimum cuts. -/
theorem card_approxMinCutFinset_le_maxApproxMinCutCount {α : Type u} {β : Type v}
    [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Fintype E(G)] [Nontrivial V(G)]
    (hG : G.Connected) (αr : ℝ) :
    (G.approxMinCutFinset αr).card ≤ maxApproxMinCutCount αr (Fintype.card V(G)) := by
  obtain ⟨G', hV', hE', hnt', hconn', hcard⟩ :=
    exists_graph_fin_nat_card_approxMinCutFinset_eq G hG αr
  rw [← hcard, maxApproxMinCutCount_def]
  exact le_csSup (bddAbove_approxMinCutCountSet αr (Fintype.card V(G)))
    ⟨G', hV', hE', hnt', hconn', rfl⟩

/-- Explicit upper bound on `Graph.maxApproxMinCutCount αr n` for all `αr ≥ 1` and `n : ℕ`. -/
theorem maxApproxMinCutCount_le (αr : ℝ) (hα : 1 ≤ αr) (n : ℕ) :
    (maxApproxMinCutCount αr n : ℝ) ≤
      (2 * (Nat.floor (2 * αr) : ℝ) ^ 2 / (1 - (2 * αr - Nat.floor (2 * αr)))) *
        (n : ℝ) ^ Nat.floor (2 * αr) := by
  let k : ℕ := Nat.floor (2 * αr)
  have hk2 : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlt : 2 * αr < (k : ℝ) + 1 := Nat.lt_floor_add_one (2 * αr)
  have hden_pos : 0 < 1 - (2 * αr - (k : ℝ)) := by linarith
  let C : ℝ := 2 * (k : ℝ) ^ 2 / (1 - (2 * αr - (k : ℝ)))
  have hC_nonneg : 0 ≤ C * (n : ℝ) ^ k := by positivity
  have hle_floor : maxApproxMinCutCount αr n ≤ Nat.floor (C * (n : ℝ) ^ k) := by
    rw [maxApproxMinCutCount_def]
    rcases Set.eq_empty_or_nonempty
      {m : ℕ | ∃ (G : Graph (Fin n) ℕ) (_ : Fintype V(G)) (_ : Fintype E(G))
        (_ : Nontrivial V(G)), G.Connected ∧ (G.approxMinCutFinset αr).card = m} with hS | hS
    · rw [hS, csSup_empty]
      exact Nat.zero_le _
    · refine csSup_le hS ?_
      rintro m ⟨G, _, _, _, hG, rfl⟩
      refine Nat.le_floor ?_
      have hbound := G.card_approxMinCuts_le_mul_pow hG hα
      have hcard_le : Fintype.card V(G) ≤ n := by
        simpa using Fintype.card_subtype_le (p := (· ∈ V(G)))
      have hpow_le : (Fintype.card V(G) : ℝ) ^ k ≤ (n : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le) k
      have hC_pos : 0 < C := by positivity
      exact hbound.trans (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
  calc (maxApproxMinCutCount αr n : ℝ)
      ≤ (Nat.floor (C * (n : ℝ) ^ k) : ℝ) := Nat.cast_le.mpr hle_floor
    _ ≤ C * (n : ℝ) ^ k := Nat.floor_le hC_nonneg

/-- Asymptotic Big-O form of Karger's tree-packing theorem: for any real `αr ≥ 1`,
`maxApproxMinCutCount αr n = O(n ^ ⌊2 * αr⌋)` as `n → ∞`. -/
theorem isBigO_maxApproxMinCutCount (αr : ℝ) (hα : 1 ≤ αr) :
    (fun n : ℕ ↦ (maxApproxMinCutCount αr n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Nat.floor (2 * αr)) := by
  let k : ℕ := Nat.floor (2 * αr)
  let C : ℝ := 2 * (k : ℝ) ^ 2 / (1 - (2 * αr - (k : ℝ)))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact maxApproxMinCutCount_le αr hα n

end TreePackingCutBound

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

private theorem edgeCut_complete_fin_three_singleton_eq (u : Fin 3) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCut ({u} : Set (Fin 3)) =
      {s(u, u + 1), s(u, u + 2)} := by
  ext e
  induction e using Sym2.inductionOn with | _ a b =>
    simp only [mem_edgeCut_iff, ofSimpleGraph_isLink, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases u <;> fin_cases a <;> fin_cases b <;> decide

private theorem edgeCut_complete_fin_three_singleton_ncard (u : Fin 3) :
    ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCut ({u} : Set (Fin 3))).ncard = 2 := by
  rw [edgeCut_complete_fin_three_singleton_eq u, Set.ncard_pair]
  fin_cases u <;> decide

private theorem edgeCut_complete_fin_three_eq_two {A : Set (Fin 3)}
    (hA : A.Nonempty) (hAc : (V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) \ A).Nonempty) :
    ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeCut A).ncard = 2 := by
  classical
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hV : V(G) = (Set.univ : Set (Fin 3)) := vertexSet_ofSimpleGraph ⊤
  let Af : Finset (Fin 3) := (Set.toFinite A).toFinset
  have hAf_coe : (Af : Set (Fin 3)) = A := (Set.toFinite A).coe_toFinset
  have hAf_pos : 0 < Af.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp (hAf_coe ▸ hA))
  have hAf_lt : Af.card < 3 := by
    obtain ⟨y, _, hyA⟩ := hAc
    have hss : Af ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦
      hyA (hAf_coe ▸ (hEq ▸ Finset.mem_univ y))
    simpa using Finset.card_lt_card hss
  have hcard : Af.card = 1 ∨ Af.card = 2 := by omega
  rcases hcard with h1 | h2
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hAu : A = {u} := by rw [← hAf_coe, hu, Finset.coe_singleton]
    rw [hAu]
    exact edgeCut_complete_fin_three_singleton_ncard u
  · have hc_card : (Finset.univ \ Af).card = 1 := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Af)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc_card
    have hdiff_eq : V(G) \ A = {u} := by
      rw [hV, ← hAf_coe, ← Finset.coe_univ, ← Finset.coe_sdiff, hu, Finset.coe_singleton]
    rw [← G.edgeCut_vertexSet_diff, hdiff_eq]
    exact edgeCut_complete_fin_three_singleton_ncard u

/-- Positive witness: the complete graph `K_3` has unit-capacity global minimum cut value `2`. -/
theorem minCutValue_complete_fin_three :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    let _ : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
    G.minCutValue = 2 := by
  intro G _
  obtain ⟨A, _, hA, hAc, hcard⟩ := G.exists_cut_eq_minCutValue
  rw [← hcard]
  exact edgeCut_complete_fin_three_eq_two hA hAc

/-- Positive witness: `K_3` has `6` `1`-approximate global minimum cuts (`6 ≤ 3 ^ 2`). -/
theorem card_approxMinCutFinset_complete_fin_three :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    let _ : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
    (G.approxMinCutFinset 1).card = 6 := by
  intro G hnt
  have hmin : G.minCutValue = 2 := minCutValue_complete_fin_three
  have hall : G.approxMinCutFinset 1 =
      (Finset.univ.erase (∅ : Finset (Fin 3))).erase Finset.univ := by
    ext A
    rw [G.mem_approxMinCutFinset_iff, mem_erase, mem_erase, hmin]
    have hV : V(G) = (Set.univ : Set (Fin 3)) := vertexSet_ofSimpleGraph ⊤
    constructor
    · rintro ⟨_, hAne, hAcne, _⟩
      have hnu : A ≠ Finset.univ := fun hEq ↦ by
        obtain ⟨y, _, hyA⟩ := hAcne
        exact hyA (hEq ▸ Finset.mem_univ y)
      exact ⟨hnu, hAne.ne_empty, mem_univ A⟩
    · rintro ⟨hnu, hne, _⟩
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hAcne : (V(G) \ (A : Set (Fin 3))).Nonempty := by
        obtain ⟨y, hy⟩ : ∃ y : Fin 3, y ∉ A := by
          by_contra! hall'; exact hnu (Finset.eq_univ_iff_forall.mpr hall')
        exact ⟨y, hV ▸ Set.mem_univ y, hy⟩
      refine ⟨hV ▸ Set.subset_univ _, hAne, hAcne, ?_⟩
      rw [edgeCut_complete_fin_three_eq_two hAne hAcne]
      norm_num
  rw [hall, Finset.card_erase_of_mem (mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, mem_univ _⟩),
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  decide

/-- Combined positive witness on `K_3` at `αr = 1`: `minCutValue = 2` and
`|(K_3).approxMinCutFinset 1| = 6 ≤ 3 ^ 2`. -/
theorem complete_fin_three_approxMinCut_witness :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (_ : Fintype V(G)) (_ : Fintype E(G))
      (_ : Nontrivial V(G)),
      G = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3)) ∧
        G.minCutValue = 2 ∧
        (G.approxMinCutFinset 1).card = 6 ∧
        (G.approxMinCutFinset 1).card ≤ 3 ^ 2 := by
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  let hnt : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
  refine ⟨G, inferInstance, inferInstance, hnt, rfl,
    minCutValue_complete_fin_three, card_approxMinCutFinset_complete_fin_three, ?_⟩
  rw [card_approxMinCutFinset_complete_fin_three]
  decide

/-- The edgeless multigraph on `Fin 4` is not connected. -/
theorem not_connected_noEdge_fin_four :
    ¬ (Graph.noEdge (Set.univ : Set (Fin 4)) Unit).Connected := by
  intro hconn
  have hr := hconn.reachable
    (by simp : (0 : Fin 4) ∈ V(Graph.noEdge (Set.univ : Set (Fin 4)) Unit))
    (by simp : (1 : Fin 4) ∈ V(Graph.noEdge (Set.univ : Set (Fin 4)) Unit))
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  cases p with
  | cons _ h _ => exact False.elim h

/-- The edgeless multigraph on `Fin 4` has unit-capacity global minimum cut value `0`. -/
theorem minCutValue_noEdge_fin_four :
    let G := Graph.noEdge (Set.univ : Set (Fin 4)) Unit
    let _ : Fintype V(G) := Set.fintypeUniv
    let _ : Fintype E(G) := by rw [edgeSet_noEdge]; exact Set.fintypeEmpty
    let _ : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
    G.minCutValue = 0 := by
  intro G _ _ _
  obtain ⟨A, _, _, _, hcard⟩ := G.exists_cut_eq_minCutValue
  have hcut : G.edgeCut A = ∅ := by
    ext e
    simp [G, mem_edgeCut_iff]
  rw [← hcard, hcut, Set.ncard_empty]

/-- Sharpness witness: on the disconnected edgeless graph on `Fin 4`, `minCutValue = 0` and
`approxMinCutFinset 1` has cardinality `14 > 0`. -/
theorem card_approxMinCutFinset_noEdge_fin_four :
    let G := Graph.noEdge (Set.univ : Set (Fin 4)) Unit
    let _ : Fintype V(G) := Set.fintypeUniv
    let _ : Fintype E(G) := by rw [edgeSet_noEdge]; exact Set.fintypeEmpty
    let _ : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
    (G.approxMinCutFinset 1).card = 14 := by
  intro G _ _ _
  have hmin : G.minCutValue = 0 := minCutValue_noEdge_fin_four
  have hall : G.approxMinCutFinset 1 =
      (Finset.univ.erase (∅ : Finset (Fin 4))).erase Finset.univ := by
    ext A
    rw [G.mem_approxMinCutFinset_iff, mem_erase, mem_erase, hmin]
    have hV : V(G) = (Set.univ : Set (Fin 4)) := vertexSet_noEdge _ _
    have hcut : G.edgeCut (A : Set (Fin 4)) = ∅ := by ext e; simp [G, mem_edgeCut_iff]
    rw [hcut, Set.ncard_empty]
    simp only [Nat.cast_zero, mul_zero, le_refl, and_true, hV, Set.subset_univ, true_and]
    constructor
    · rintro ⟨hAne, hAcne⟩
      have hnu : A ≠ Finset.univ := fun hEq ↦ by
        obtain ⟨y, _, hyA⟩ := hAcne
        exact hyA (hEq ▸ Finset.mem_univ y)
      exact ⟨hnu, hAne.ne_empty, mem_univ A⟩
    · rintro ⟨hnu, hne, _⟩
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hAcne : (Set.univ \ (A : Set (Fin 4))).Nonempty := by
        obtain ⟨y, hy⟩ : ∃ y : Fin 4, y ∉ A := by
          by_contra! hall'; exact hnu (Finset.eq_univ_iff_forall.mpr hall')
        exact ⟨y, Set.mem_univ y, hy⟩
      exact ⟨hAne, hAcne⟩
  rw [hall, Finset.card_erase_of_mem (mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, mem_univ _⟩),
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  decide

/-- Combined disconnected sharpness witness on `Fin 4`: `¬ G.Connected`, `G.minCutValue = 0`,
and `|(G.approxMinCutFinset 1)| = 14 > 0`, showing connectivity (`0 < G.minCutValue`) is essential.
-/
theorem noEdge_fin_four_approxMinCut_sharpness :
    ∃ (G : Graph (Fin 4) Unit) (_ : Fintype V(G)) (_ : Fintype E(G))
      (_ : Nontrivial V(G)),
      G = Graph.noEdge (Set.univ : Set (Fin 4)) Unit ∧
        ¬ G.Connected ∧
        G.minCutValue = 0 ∧
        (G.approxMinCutFinset 1).card = 14 ∧
        0 < (G.approxMinCutFinset 1).card := by
  let G := Graph.noEdge (Set.univ : Set (Fin 4)) Unit
  let hV : Fintype V(G) := Set.fintypeUniv
  let hE : Fintype E(G) := by rw [edgeSet_noEdge]; exact Set.fintypeEmpty
  let hnt : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
  refine ⟨G, hV, hE, hnt, rfl, not_connected_noEdge_fin_four, minCutValue_noEdge_fin_four,
    card_approxMinCutFinset_noEdge_fin_four, ?_⟩
  rw [card_approxMinCutFinset_noEdge_fin_four]
  decide

end Witnesses

end Graph
