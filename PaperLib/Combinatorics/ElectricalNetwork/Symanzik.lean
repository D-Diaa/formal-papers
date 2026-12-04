/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Kirchhoff--Symanzik Polynomials and Mass--Momentum Spanning Subgraphs

First Betti number (loop number) of multigraphs with submodular/supermodular restriction law,
spanning 2-forests and momentum-conservation cut squares, the first and second
Kirchhoff--Symanzik polynomials `Ψ_G` and `Φ_G` in `MvPolynomial E(G) ℝ`, their reduced-Laplacian
determinant and trace representations, and the equivalence between vanishing of `Φ_{G/γ}` and the
combinatorial mass--momentum spanning condition under non-exceptional Euclidean kinematics.

## Main declarations

- `Graph.firstBetti`, `Graph.firstBetti_eq_cyclomaticNumber`,
  `Graph.firstBetti_eq_card_sdiff_spanningTree`, `Graph.firstBetti_restrict`,
  `Graph.firstBetti_restrict_supermod`: first Betti number (loop number), co-tree cardinality
  formula, subgraph restriction formula, and supermodularity on `Finset E(G)`.
- `Graph.spanningTwoForestSets`, `Graph.mem_spanningTwoForestSets_iff_exists_spanningTree`,
  `Graph.twoForestMomentumSq`, `Graph.twoForestMomentumSq_eq_sum_of_mem_component`: spanning
  2-forests, spanning-tree edge-removal characterization, and component-independent squared
  momentum transfer.
- `Graph.coEdgeFinset`, `Graph.symanzikPsi`, `Graph.symanzikPhi`,
  `Graph.isHomogeneous_symanzikPsi`, `Graph.isHomogeneous_symanzikPhi`,
  `Graph.coeff_symanzikPsi_nonneg`, `Graph.symanzikPsi_eval_pos`, `Graph.symanzikPsi_ne_zero`,
  `Graph.coeff_symanzikPhi_nonneg`, `Graph.symanzikPhi_eval_nonneg`,
  `Graph.symanzikPhi_eval_pos`, `Graph.symanzikPhi_ne_zero`: first and second Kirchhoff--Symanzik
  polynomials, homogeneity, coefficient nonnegativity, and positivity/non-vanishing.
- `Graph.extendInv`, `Graph.eval_symanzikPsi_eq_mul_det_reducedLaplacian`,
  `Graph.det_reducedLaplacian_extendInv_pos`,
  `Graph.eval_symanzikPhi_eq_mul_inner_inv_reducedLaplacian`,
  `Graph.eval_symanzikPhi_eq_mul_trace_inv_reducedLaplacian`: reduced-Laplacian determinant and
  trace formulas for `Ψ_G` and `Φ_G`.
- `Graph.IsMassMomentumSpanning`, `Graph.IsNonExceptionalMomenta`, `Graph.contractMomenta`,
  `Graph.contractMasses`, `Graph.sum_contractMomenta`,
  `Graph.symanzikPhi_contractEdges_eq_zero_iff_isMassMomentumSpanning`: mass--momentum spanning
  subgraphs and contraction vanishing equivalence.
- `Graph.banana_symanzik_witness`: nontrivial witness on the 2-edge banana graph verifying `Ψ_G`,
  `Φ_G`, and the reduced-Laplacian determinant and trace identities.
-/

@[expose] public section

open Set Finset Matroid Matrix MvPolynomial
open scoped Graph Matroid RealInnerProductSpace

universe u v

namespace Graph

/-! ### 1. First Betti Number and Supermodularity -/

section FirstBetti

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The first Betti number (loop number) `ℓ(G)` of a multigraph `G`, defined as the rank of its
cographic bond matroid `G.bondMatroid`. -/
noncomputable def firstBetti (G : Graph α β) : ℕ := G.bondMatroid.rank

theorem firstBetti_def (G : Graph α β) : G.firstBetti = G.bondMatroid.rank := rfl

/-- On any finite multigraph, `G.firstBetti` equals `G.cyclomaticNumber`. -/
theorem firstBetti_eq_cyclomaticNumber [Finite V(G)] [Finite E(G)] :
    G.firstBetti = G.cyclomaticNumber :=
  G.bondMatroid_rank_eq

/-- On a finite multigraph `G`, `G.firstBetti = (E(G) \ T).ncard` for every spanning tree `T`. -/
theorem firstBetti_eq_card_sdiff_spanningTree [Finite V(G)] [Finite E(G)] {T : Set β}
    (hT : T ∈ G.spanningTreeSets) : G.firstBetti = (E(G) \ T).ncard := by
  rw [firstBetti_eq_cyclomaticNumber]
  have hEq : E(G.restrict T) = T := by rw [edgeSet_restrict, inter_eq_right.mpr hT.1]
  simpa [hEq] using hT.2.isSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber.symm

/-- For `γ ⊆ E(G)` on a finite multigraph,
`(G.restrict γ).firstBetti = γ.ncard - G.cycleMatroid.rk γ`. -/
theorem firstBetti_restrict [Finite V(G)] [Finite E(G)] {γ : Set β} (hγ : γ ⊆ E(G)) :
    (G.restrict γ).firstBetti = γ.ncard - G.cycleMatroid.rk γ := by
  have : Finite V(G.restrict γ) := by simpa using ‹Finite V(G)›
  have hEeq : E(G.restrict γ) = γ := by rw [edgeSet_restrict, inter_eq_right.mpr hγ]
  have : Finite E(G.restrict γ) := by rw [hEeq]; exact ((Set.toFinite E(G)).subset hγ).to_subtype
  have hsum := (G.restrict γ).cycleMatroid.rank_add_dual_rank
  rw [(G.restrict γ).bondMatroid_def.symm, cycleMatroid_ground, hEeq, ← firstBetti_def] at hsum
  have hrk : (G.restrict γ).cycleMatroid.rank = G.cycleMatroid.rk γ := by
    rw [cycleMatroid_restrict hγ, ← Matroid.rk_ground, Matroid.restrict_ground_eq,
      Matroid.restrict_rk_eq _ Set.Subset.rfl]
  rw [hrk] at hsum; omega

/-- Supermodularity of the loop number `γ ↦ (firstBetti (G.restrict γ) : ℝ)` on `Finset E(G)`. -/
theorem firstBetti_restrict_supermod [Finite V(G)] [Finite E(G)] [DecidableEq β]
    (A B : Finset E(G)) :
    ((G.restrict (Subtype.val '' (A : Set E(G)))).firstBetti : ℝ) +
        ((G.restrict (Subtype.val '' (B : Set E(G)))).firstBetti : ℝ) ≤
      ((G.restrict (Subtype.val '' ((A ∪ B : Finset E(G)) : Set E(G)))).firstBetti : ℝ) +
        ((G.restrict (Subtype.val '' ((A ∩ B : Finset E(G)) : Set E(G)))).firstBetti : ℝ) := by
  let S : Finset E(G) → Set β := fun X ↦ Subtype.val '' (X : Set E(G))
  have hsub : ∀ X : Finset E(G), S X ⊆ E(G) := fun _ _ ⟨e, _, he⟩ ↦ he ▸ e.2
  have hcard : ∀ X : Finset E(G), (S X).ncard = X.card := fun X ↦ by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hcast : ∀ X : Finset E(G),
      ((G.restrict (S X)).firstBetti : ℝ) = (X.card : ℝ) - (G.cycleMatroid.rk (S X) : ℝ) :=
    fun X ↦ by
      rw [firstBetti_restrict (hsub X), hcard X,
        Nat.cast_sub (hcard X ▸ Matroid.rk_le_ncard (X.finite_toSet.image _))]
  have hsubmod : (G.cycleMatroid.rk (S A ∩ S B) : ℝ) + (G.cycleMatroid.rk (S A ∪ S B) : ℝ) ≤
      (G.cycleMatroid.rk (S A) : ℝ) + (G.cycleMatroid.rk (S B) : ℝ) := by
    exact_mod_cast G.cycleMatroid.rk_submod (S A) (S B)
  have hcards : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  change ((G.restrict (S A)).firstBetti : ℝ) + ((G.restrict (S B)).firstBetti : ℝ) ≤
    ((G.restrict (S (A ∪ B))).firstBetti : ℝ) + ((G.restrict (S (A ∩ B))).firstBetti : ℝ)
  rw [hcast A, hcast B, hcast (A ∪ B), hcast (A ∩ B),
    show S (A ∪ B) = S A ∪ S B by simp [S, Set.image_union],
    show S (A ∩ B) = S A ∩ S B by simp [S, Set.image_inter Subtype.val_injective]]
  linarith

end FirstBetti

/-! ### 2. Spanning 2-Forests and Cut Momentum Transfer -/

section SpanningTwoForests

variable {α : Type u} {β : Type v} {G : Graph α β} {F T : Set β}

/-- The set of spanning 2-forest edge subsets of `G`: edge subsets `F ⊆ E(G)` whose restriction
`G.restrict F` is a forest with exactly `2` connected components. -/
def spanningTwoForestSets (G : Graph α β) : Set (Set β) :=
  {F : Set β | F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = 2}

@[simp, grind =]
theorem mem_spanningTwoForestSets_iff :
    F ∈ G.spanningTwoForestSets ↔
      F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = 2 := Iff.rfl

/-- When `E(G)` is finite, `G.spanningTwoForestSets` is finite. -/
theorem finite_spanningTwoForestSets (G : Graph α β) [Finite E(G)] :
    G.spanningTwoForestSets.Finite :=
  (Set.toFinite E(G)).powerset.subset fun _ hF ↦ hF.1

/-- On a finite multigraph, a spanning 2-forest `F ∈ G.spanningTwoForestSets` has
`F.ncard + 2 = V(G).ncard`. -/
theorem ncard_add_two_of_mem_spanningTwoForestSets [Finite V(G)]
    (hF : F ∈ G.spanningTwoForestSets) : F.ncard + 2 = V(G).ncard := by
  have : Finite V(G.restrict F) := by simpa using ‹Finite V(G)›
  have hEq : E(G.restrict F) = F := by rw [edgeSet_restrict, inter_eq_right.mpr hF.1]
  have h := hF.2.1.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [vertexSet_restrict, hEq, hF.2.2] at h; exact h.symm

/-- On a finite connected multigraph, `(E(G) \ F).ncard = G.firstBetti + 1` for every spanning
2-forest `F ∈ G.spanningTwoForestSets`. -/
theorem ncard_sdiff_of_mem_spanningTwoForestSets [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hF : F ∈ G.spanningTwoForestSets) : (E(G) \ F).ncard = G.firstBetti + 1 := by
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hF.1 (Set.toFinite E(G))
  have h2 := ncard_add_two_of_mem_spanningTwoForestSets hF
  have h3 := G.ncard_vertexSet_add_cyclomaticNumber
  have hc : G.componentCount = 1 := componentCount_eq_one_iff.mpr hG
  rw [firstBetti_eq_cyclomaticNumber]; omega

/-- On a finite connected multigraph `G`, an edge subset `F` is a spanning 2-forest if and only if
`F = T \ {e}` for some spanning tree `T ∈ G.spanningTreeSets` and some edge `e ∈ T`. -/
theorem mem_spanningTwoForestSets_iff_exists_spanningTree [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) :
    F ∈ G.spanningTwoForestSets ↔ ∃ T ∈ G.spanningTreeSets, ∃ e ∈ T, F = T \ {e} := by
  constructor
  · rintro ⟨hFE, hFfor, hFcc⟩
    obtain ⟨T, hTbase, hFT⟩ :=
      (cycleMatroid_indep_iff.mpr ⟨hFE, hFfor⟩).exists_isBase_superset
    have hT : T ∈ G.spanningTreeSets := hG.mem_spanningTreeSets_iff_isBase.mpr hTbase
    have hTcard := (G.mem_spanningTreeSets_iff_connected_and_ncard.mp hT).2.2
    have hFcard := ncard_add_two_of_mem_spanningTwoForestSets ⟨hFE, hFfor, hFcc⟩
    have hsd := Set.ncard_sdiff_add_ncard_of_subset hFT ((Set.toFinite E(G)).subset hT.1)
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (by omega : (T \ F).ncard = 1)
    have heTF : e ∈ T \ F := he ▸ Set.mem_singleton e
    refine ⟨T, hT, e, heTF.1, ?_⟩
    ext x; simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun hxF ↦ ⟨hFT hxF, fun hxe ↦ heTF.2 (hxe ▸ hxF)⟩,
      fun ⟨hxT, hxe⟩ ↦ by_contra fun hxF ↦ hxe (he ▸ ⟨hxT, hxF⟩ : x ∈ ({e} : Set β))⟩
  · rintro ⟨T, hT, e, heT, rfl⟩
    have hdel : (G.restrict T).deleteEdges {e} = G.restrict (T \ {e}) :=
      Graph.ext (by simp) fun f x y ↦ by
        simp only [deleteEdges_isLink, restrict_isLink, mem_sdiff, mem_singleton_iff]; tauto
    have heRT : e ∈ E(G.restrict T) := by rw [edgeSet_restrict, inter_eq_right.mpr hT.1]; exact heT
    have : Finite V(G.restrict T) := by simpa using ‹Finite V(G)›
    have : Finite (G.restrict T).ConnectedComponent :=
      Finite.of_equiv _ (G.restrict T).connectedComponentEquiv.symm
    exact ⟨sdiff_subset.trans hT.1, hdel ▸ hT.2.isTree.isForest.anti deleteEdges_le, by
      rw [← hdel, (hT.2.isTree.isForest.isBridge heRT).componentCount_deleteEdges,
        componentCount_eq_one_iff.mpr hT.2.isTree.connected]⟩

private lemma twoForest_partition_iff [Finite V(G)] (hF : F ∈ G.spanningTwoForestSets)
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (hnr : ¬ (G.restrict F).Reachable u v) :
    ∀ x ∈ V(G), (G.restrict F).Reachable u x ∨ (G.restrict F).Reachable v x := by
  intro x hx; by_contra h; push Not at h
  have : Finite V(G.restrict F) := by simpa using ‹Finite V(G)›
  let G' := G.restrict F
  have : Finite G'.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ G'.connectedComponentEquiv
  let cu := G'.toSimpleGraph.connectedComponentMk ⟨u, by simpa [G'] using hu⟩
  let cv := G'.toSimpleGraph.connectedComponentMk ⟨v, by simpa [G'] using hv⟩
  let cx := G'.toSimpleGraph.connectedComponentMk ⟨x, by simpa [G'] using hx⟩
  have huv : cu ≠ cv := fun heq ↦ hnr (toSimpleGraph_connectedComponentMk_eq_iff.mp heq)
  have hux : cu ≠ cx := fun heq ↦ h.1 (toSimpleGraph_connectedComponentMk_eq_iff.mp heq)
  have hvx : cv ≠ cx := fun heq ↦ h.2 (toSimpleGraph_connectedComponentMk_eq_iff.mp heq)
  have h3 : 3 ≤ Nat.card G'.toSimpleGraph.ConnectedComponent := by
    classical
    let _ : Fintype G'.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hc3 : ({cu, cv, cx} : Finset G'.toSimpleGraph.ConnectedComponent).card = 3 := by
      simp [Finset.card_insert_of_notMem, huv, hux, hvx]
    simpa [hc3] using Finset.card_le_card (Finset.subset_univ {cu, cv, cx})
  have hcc : Nat.card G'.toSimpleGraph.ConnectedComponent = 2 := by
    rw [← componentCount_eq_natCard_toSimpleGraph]; exact hF.2.2
  omega

/-- Every spanning 2-forest on a finite multigraph has two vertices in distinct components. -/
theorem exists_not_reachable_of_mem_spanningTwoForestSets [Finite V(G)]
    (hF : F ∈ G.spanningTwoForestSets) :
    ∃ u ∈ V(G), ∃ v ∈ V(G), ¬ (G.restrict F).Reachable u v := by
  have : Finite V(G.restrict F) := by simpa using ‹Finite V(G)›
  have : Finite (G.restrict F).ConnectedComponent :=
    Finite.of_equiv _ (G.restrict F).connectedComponentEquiv.symm
  have hnc : ¬ (G.restrict F).Connected := by rw [← componentCount_eq_one_iff, hF.2.2]; decide
  have hne : V(G.restrict F).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : (G.restrict F).componentCount = 0 := componentCount_eq_zero_iff.mpr hemp
    have h2 := hF.2.2; omega
  rw [connected_iff_forall_reachable] at hnc; push Not at hnc
  obtain ⟨u, v, hu, hv, hnr⟩ := hnc hne
  exact ⟨u, by simpa using hu, v, by simpa using hv, hnr⟩

/-- Given incoming momenta `p : V(G) → E` (into a normed abelian group `E`), the squared
momentum transfer `‖p(F)‖²` across a spanning 2-forest `F` is `‖∑_{v ∈ C} p v‖²` where `C` is the
connected component in `G.restrict F` of an arbitrary base vertex `v₀ ∈ V(G)` (and `0` if `V(G)`
is empty). Under momentum conservation `∑ v, p v = 0`, this is independent of component choice. -/
noncomputable def twoForestMomentumSq {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] (p : V(G) → E) (F : Set β) : ℝ :=
  @dite ℝ (Nonempty V(G)) (Classical.propDecidable _)
    (fun h ↦ ‖∑ v : V(G), @ite E ((G.restrict F).Reachable h.some.1 v.1)
      (Classical.propDecidable _) (p v) 0‖ ^ 2)
    (fun _ ↦ 0)

theorem twoForestMomentumSq_def {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] (p : V(G) → E) (F : Set β) :
    G.twoForestMomentumSq p F =
      @dite ℝ (Nonempty V(G)) (Classical.propDecidable _)
        (fun h ↦ ‖∑ v : V(G), @ite E ((G.restrict F).Reachable h.some.1 v.1)
          (Classical.propDecidable _) (p v) 0‖ ^ 2)
        (fun _ ↦ 0) := rfl

/-- `twoForestMomentumSq` is always nonnegative. -/
theorem twoForestMomentumSq_nonneg {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] (p : V(G) → E) (F : Set β) :
    0 ≤ G.twoForestMomentumSq p F := by
  classical
  rw [twoForestMomentumSq_def]; split_ifs <;> positivity

/-- Component-choice independence: for any spanning 2-forest `F ∈ G.spanningTwoForestSets` and any
conserved momentum assignment `∑ v : V(G), p v = 0`, `G.twoForestMomentumSq p F` equals
`‖∑_{v : V(G), (G.restrict F).Reachable w.1 v.1} p v‖²` for every vertex `w : V(G)`. -/
theorem twoForestMomentumSq_eq_sum_of_mem_component {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] {p : V(G) → E} (hp : ∑ v : V(G), p v = 0)
    {F : Set β} (hF : F ∈ G.spanningTwoForestSets) (w : V(G)) :
    G.twoForestMomentumSq p F =
      ‖∑ v : V(G), @ite E ((G.restrict F).Reachable w.1 v.1) (Classical.propDecidable _)
        (p v) 0‖ ^ 2 := by
  classical
  have hne : Nonempty V(G) := ⟨w⟩
  rw [twoForestMomentumSq_def, dite_eq_left_of_eq_true (eq_true hne)]
  let u := hne.some
  by_cases huw : (G.restrict F).Reachable u.1 w.1
  · congr 2; refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact if_congr ⟨fun h ↦ huw.symm.trans h, fun h ↦ huw.trans h⟩ rfl rfl
  · have hpart := twoForest_partition_iff hF u.2 w.2 huw
    have hadd :
        (∑ v : V(G), @ite E ((G.restrict F).Reachable u.1 v.1) (Classical.propDecidable _)
            (p v) 0) +
          (∑ v : V(G), @ite E ((G.restrict F).Reachable w.1 v.1) (Classical.propDecidable _)
            (p v) 0) = 0 := by
      rw [← hp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h1 : (G.restrict F).Reachable u.1 v.1
      · have h2 : ¬ (G.restrict F).Reachable w.1 v.1 := fun h2 ↦ huw (h1.trans h2.symm)
        simp [h1, h2, hp]
      · have h2 : (G.restrict F).Reachable w.1 v.1 := (hpart v.1 v.2).resolve_left h1
        simp [h1, h2, hp]
    rw [eq_neg_of_add_eq_zero_left hadd, norm_neg]

/-- Bilinear expansion of `twoForestMomentumSq` over vertex pairs separated by `F`. -/
theorem twoForestMomentumSq_eq_neg_half_sum_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Graph α β) [Fintype V(G)] {p : V(G) → E} (hp : ∑ v : V(G), p v = 0)
    {F : Set β} (hF : F ∈ G.spanningTwoForestSets) :
    G.twoForestMomentumSq p F =
      -(1 / 2 : ℝ) * ∑ u : V(G), ∑ v : V(G),
        @ite ℝ (¬ (G.restrict F).Reachable u.1 v.1) (Classical.propDecidable _)
          ⟪p u, p v⟫ 0 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := exists_not_reachable_of_mem_spanningTwoForestSets hF
  have hpart := twoForest_partition_iff hF ha hb hab
  let sA : E := ∑ u : V(G), if (G.restrict F).Reachable a u.1 then p u else 0
  let sB : E := ∑ u : V(G), if (G.restrict F).Reachable b u.1 then p u else 0
  have hsB : sB = -sA := eq_neg_of_add_eq_zero_right <| by
    rw [← hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : (G.restrict F).Reachable a v.1
    · simp [h1, show ¬ (G.restrict F).Reachable b v.1 from fun h2 ↦ hab (h1.trans h2.symm)]
    · simp [h1, (hpart v.1 v.2).resolve_left h1]
  have hinner : ∀ c d : α,
      ⟪∑ u : V(G), if (G.restrict F).Reachable c u.1 then p u else 0,
        ∑ v : V(G), if (G.restrict F).Reachable d v.1 then p v else 0⟫ =
      ∑ u : V(G), ∑ v : V(G),
        if (G.restrict F).Reachable c u.1 ∧ (G.restrict F).Reachable d v.1 then ⟪p u, p v⟫ else 0 :=
    fun c d ↦ by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hu : (G.restrict F).Reachable c u.1 <;>
        by_cases hv : (G.restrict F).Reachable d v.1 <;> simp [hu, hv]
  have hsum_eq :
      ∑ u : V(G), ∑ v : V(G), (if ¬ (G.restrict F).Reachable u.1 v.1 then ⟪p u, p v⟫ else 0) =
        ⟪sA, sB⟫ + ⟪sB, sA⟫ := by
    rw [hinner a b, hinner b a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hau : (G.restrict F).Reachable a u.1
    · have hbu : ¬ (G.restrict F).Reachable b u.1 := fun h ↦ hab (hau.trans h.symm)
      by_cases hav : (G.restrict F).Reachable a v.1
      · have hbv : ¬ (G.restrict F).Reachable b v.1 := fun h ↦ hab (hav.trans h.symm)
        have huv : (G.restrict F).Reachable u.1 v.1 := hau.symm.trans hav
        simp [hau, hbu, hav, hbv, huv]
      · have hbv : (G.restrict F).Reachable b v.1 := (hpart v.1 v.2).resolve_left hav
        have huv : ¬ (G.restrict F).Reachable u.1 v.1 := fun h ↦ hav (hau.trans h)
        simp [hau, hbu, hav, hbv, huv]
    · have hbu : (G.restrict F).Reachable b u.1 := (hpart u.1 u.2).resolve_left hau
      by_cases hav : (G.restrict F).Reachable a v.1
      · have hbv : ¬ (G.restrict F).Reachable b v.1 := fun h ↦ hab (hav.trans h.symm)
        have huv : ¬ (G.restrict F).Reachable u.1 v.1 := fun h ↦ hau (hav.trans h.symm)
        simp [hau, hbu, hav, hbv, huv]
      · have hbv : (G.restrict F).Reachable b v.1 := (hpart v.1 v.2).resolve_left hav
        have huv : (G.restrict F).Reachable u.1 v.1 := hbu.symm.trans hbv
        simp [hau, hbu, hav, hbv, huv]
  have hsq : G.twoForestMomentumSq p F = ‖sA‖ ^ 2 :=
    G.twoForestMomentumSq_eq_sum_of_mem_component hp hF ⟨a, ha⟩
  rw [hsq, show (∑ u : V(G), ∑ v : V(G),
      @ite ℝ (¬ (G.restrict F).Reachable u.1 v.1) (Classical.propDecidable _) ⟪p u, p v⟫ 0) =
      ⟪sA, sB⟫ + ⟪sB, sA⟫ from by convert hsum_eq,
    hsB, inner_neg_right, inner_neg_left, real_inner_self_eq_norm_sq]; ring

end SpanningTwoForests

/-! ### 3. First and Second Kirchhoff--Symanzik Polynomials -/

section SymanzikPolynomials

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The finset of edges of `G` outside `S : Set β`. -/
noncomputable def coEdgeFinset (G : Graph α β) [Fintype E(G)] (S : Set β) : Finset E(G) :=
  @Finset.filter E(G) (fun e : E(G) ↦ (e : β) ∉ S) (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp, grind =]
theorem mem_coEdgeFinset (G : Graph α β) [Fintype E(G)] (S : Set β) (e : E(G)) :
    e ∈ G.coEdgeFinset S ↔ (e : β) ∉ S := by
  simp [coEdgeFinset]

/-- The first Kirchhoff--Symanzik polynomial `Ψ_G(x) = ∑_{T ∈ 𝓣(G)} ∏_{e ∉ T} x_e` in
`MvPolynomial E(G) ℝ`. -/
noncomputable def symanzikPsi (G : Graph α β) [Fintype E(G)] : MvPolynomial E(G) ℝ :=
  ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∏ e ∈ G.coEdgeFinset T, MvPolynomial.X e

theorem symanzikPsi_def (G : Graph α β) [Fintype E(G)] :
    G.symanzikPsi =
      ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∏ e ∈ G.coEdgeFinset T, MvPolynomial.X e := rfl

/-- The second Kirchhoff--Symanzik polynomial
`Φ_G(x) = ∑_{F ∈ 𝓣₂(G)} ‖p(F)‖² ∏_{e ∉ F} x_e + Ψ_G(x) * ∑_{e ∈ E(G)} m_e² x_e`
in `MvPolynomial E(G) ℝ`. -/
noncomputable def symanzikPhi {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (p : V(G) → E) (m : E(G) → ℝ) :
    MvPolynomial E(G) ℝ :=
  (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
    MvPolynomial.C (G.twoForestMomentumSq p F) * ∏ e ∈ G.coEdgeFinset F, MvPolynomial.X e) +
    G.symanzikPsi * ∑ e : E(G), MvPolynomial.C (m e ^ 2) * MvPolynomial.X e

theorem symanzikPhi_def {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (p : V(G) → E) (m : E(G) → ℝ) :
    G.symanzikPhi p m =
      (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        MvPolynomial.C (G.twoForestMomentumSq p F) * ∏ e ∈ G.coEdgeFinset F, MvPolynomial.X e) +
        G.symanzikPsi * ∑ e : E(G), MvPolynomial.C (m e ^ 2) * MvPolynomial.X e := rfl

private lemma card_coEdgeFinset_eq_ncard_sdiff (G : Graph α β) [Fintype E(G)] (S : Set β) :
    (G.coEdgeFinset S).card = (E(G) \ S).ncard := by
  have himg : Subtype.val '' ((G.coEdgeFinset S : Finset E(G)) : Set E(G)) = E(G) \ S := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, mem_coEdgeFinset, mem_sdiff]
    exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ ⟨e.2, he⟩, fun ⟨hxE, hxS⟩ ↦ ⟨⟨x, hxE⟩, hxS, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma isHomogeneous_prod_X {σ : Type*} (s : Finset σ) :
    (∏ e ∈ s, (MvPolynomial.X e : MvPolynomial σ ℝ)).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (MvPolynomial.isHomogeneous_X (R := ℝ) a).mul ih

/-- `G.symanzikPsi` is homogeneous of degree `G.firstBetti`. -/
theorem isHomogeneous_symanzikPsi (G : Graph α β) [Finite V(G)] [Fintype E(G)] :
    G.symanzikPsi.IsHomogeneous G.firstBetti := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun T hT ↦ ?_
  have hTmem := G.finite_spanningTreeSets.mem_toFinset.mp hT
  have hcard : (G.coEdgeFinset T).card = G.firstBetti := by
    rw [card_coEdgeFinset_eq_ncard_sdiff G T, firstBetti_eq_card_sdiff_spanningTree hTmem]
  exact hcard ▸ isHomogeneous_prod_X (G.coEdgeFinset T)

/-- On a connected finite multigraph, `G.symanzikPhi p m` is homogeneous of degree
`G.firstBetti + 1`. -/
theorem isHomogeneous_symanzikPhi {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) (p : V(G) → E)
    (m : E(G) → ℝ) :
    (G.symanzikPhi p m).IsHomogeneous (G.firstBetti + 1) := by
  refine MvPolynomial.IsHomogeneous.add ?_ (G.isHomogeneous_symanzikPsi.mul ?_)
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun F hF ↦ ?_
    have hFmem := G.finite_spanningTwoForestSets.mem_toFinset.mp hF
    have hcard : (G.coEdgeFinset F).card = G.firstBetti + 1 := by
      rw [card_coEdgeFinset_eq_ncard_sdiff G F, ncard_sdiff_of_mem_spanningTwoForestSets hG hFmem]
    have hprod := hcard ▸ isHomogeneous_prod_X (G.coEdgeFinset F)
    have hmul := (MvPolynomial.isHomogeneous_C (σ := E(G)) (G.twoForestMomentumSq p F)).mul hprod
    rwa [zero_add] at hmul
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ ↦ ?_
    have hmul := (MvPolynomial.isHomogeneous_C (σ := E(G)) (m e ^ 2)).mul
      (MvPolynomial.isHomogeneous_X (R := ℝ) e)
    rwa [zero_add] at hmul

private lemma coeff_prod_X_nonneg {σ : Type*} (s : Finset σ) (d : σ →₀ ℕ) :
    0 ≤ (∏ e ∈ s, (MvPolynomial.X e : MvPolynomial σ ℝ)).coeff d := by
  classical
  rw [show (∏ e ∈ s, (MvPolynomial.X e : MvPolynomial σ ℝ)) =
    ∏ e ∈ s, (MvPolynomial.X e : MvPolynomial σ ℝ) ^ 1 by simp, MvPolynomial.coeff_prod_X_pow]
  split_ifs <;> norm_num

/-- Every monomial coefficient of `G.symanzikPsi` is nonnegative. -/
theorem coeff_symanzikPsi_nonneg (G : Graph α β) [Fintype E(G)] (d : E(G) →₀ ℕ) :
    0 ≤ G.symanzikPsi.coeff d := by
  rw [symanzikPsi, MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun _ _ ↦ coeff_prod_X_nonneg _ d

/-- Every monomial coefficient of `G.symanzikPhi p m` is nonnegative. -/
theorem coeff_symanzikPhi_nonneg {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (p : V(G) → E) (m : E(G) → ℝ)
    (d : E(G) →₀ ℕ) :
    0 ≤ (G.symanzikPhi p m).coeff d := by
  classical
  rw [symanzikPhi, AddMonoidAlgebra.coeff_add]
  refine add_nonneg ?_ ?_
  · rw [MvPolynomial.coeff_sum]
    refine Finset.sum_nonneg fun F _ ↦ by
      rw [MvPolynomial.coeff_C_mul]
      exact mul_nonneg (G.twoForestMomentumSq_nonneg p F) (coeff_prod_X_nonneg _ d)
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (G.coeff_symanzikPsi_nonneg x.1) ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_nonneg fun e _ ↦ by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      refine mul_nonneg (sq_nonneg _) ?_; split_ifs <;> norm_num

/-- Evaluation of `G.symanzikPsi` at edge variables `x : E(G) → ℝ`. -/
theorem eval_symanzikPsi (G : Graph α β) [Fintype E(G)] (x : E(G) → ℝ) :
    MvPolynomial.eval x G.symanzikPsi =
      ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∏ e ∈ G.coEdgeFinset T, x e := by
  rw [symanzikPsi_def, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ by
    rw [map_prod]; exact Finset.prod_congr rfl fun e _ ↦ MvPolynomial.eval_X e

/-- Evaluation of `G.symanzikPhi p m` at edge variables `x : E(G) → ℝ`. -/
theorem eval_symanzikPhi {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (p : V(G) → E) (m : E(G) → ℝ) (x : E(G) → ℝ) :
    MvPolynomial.eval x (G.symanzikPhi p m) =
      (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        G.twoForestMomentumSq p F * ∏ e ∈ G.coEdgeFinset F, x e) +
        MvPolynomial.eval x G.symanzikPsi * ∑ e : E(G), m e ^ 2 * x e := by
  rw [symanzikPhi_def, map_add, map_sum, map_mul, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun F _ ↦ by
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      congr 1; exact Finset.prod_congr rfl fun e _ ↦ MvPolynomial.eval_X e
  · congr 1; refine Finset.sum_congr rfl fun e _ ↦ by
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- On a connected finite multigraph, `G.symanzikPsi` is strictly positive on the positive orthant
`∀ e, 0 < x e`. -/
theorem symanzikPsi_eval_pos (G : Graph α β) [Fintype E(G)] (hG : G.Connected) {x : E(G) → ℝ}
    (hx : ∀ e, 0 < x e) : 0 < MvPolynomial.eval x G.symanzikPsi := by
  rw [eval_symanzikPsi]
  obtain ⟨T, hT⟩ := (Set.ncard_pos G.finite_spanningTreeSets).mp
    (spanningTreeCount_def G ▸ hG.spanningTreeCount_pos)
  exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun e _ ↦ hx e)
    ⟨T, G.finite_spanningTreeSets.mem_toFinset.mpr hT⟩

/-- On a connected finite multigraph, `G.symanzikPsi ≠ 0`. -/
theorem symanzikPsi_ne_zero (G : Graph α β) [Fintype E(G)] (hG : G.Connected) :
    G.symanzikPsi ≠ 0 := fun h0 ↦ by
  have hpos := G.symanzikPsi_eval_pos hG (x := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
  rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos

/-- For nonnegative edge parameters `∀ e, 0 ≤ x e`,
`MvPolynomial.eval x (G.symanzikPhi p m) ≥ 0`. -/
theorem symanzikPhi_eval_nonneg {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (p : V(G) → E) (m : E(G) → ℝ) {x : E(G) → ℝ}
    (hx : ∀ e, 0 ≤ x e) : 0 ≤ MvPolynomial.eval x (G.symanzikPhi p m) := by
  rw [eval_symanzikPhi]
  refine add_nonneg (Finset.sum_nonneg fun F _ ↦ mul_nonneg (G.twoForestMomentumSq_nonneg p F)
    (Finset.prod_nonneg fun e _ ↦ hx e)) (mul_nonneg ?_ ?_)
  · rw [eval_symanzikPsi]; exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun e _ ↦ hx e
  · exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (sq_nonneg _) (hx e)

/-- If a connected finite multigraph carries a nonzero conserved momentum assignment, then some
spanning 2-forest separates a nonzero total momentum. -/
private lemma exists_twoForestMomentumSq_pos {E : Type*} [NormedAddCommGroup E]
    [Fintype V(G)] [Finite E(G)] (hG : G.Connected)
    {p : V(G) → E} (hp : ∑ v : V(G), p v = 0) {v₀ : V(G)} (hv₀ : p v₀ ≠ 0) :
    ∃ F ∈ G.spanningTwoForestSets, 0 < G.twoForestMomentumSq p F := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite _
  obtain ⟨T, hT⟩ := (Set.ncard_pos G.finite_spanningTreeSets).mp
    (spanningTreeCount_def G ▸ hG.spanningTreeCount_pos)
  by_contra hall; push Not at hall
  have hcomp_zero : ∀ e ∈ T, ∀ w : V(G),
      (∑ v : V(G), if (G.restrict (T \ {e})).Reachable w.1 v.1 then p v else 0) = 0 := by
    intro e heT w
    have hF := (mem_spanningTwoForestSets_iff_exists_spanningTree hG).mpr ⟨T, hT, e, heT, rfl⟩
    have hsq0 : G.twoForestMomentumSq p (T \ {e}) = 0 :=
      le_antisymm (hall _ hF) (G.twoForestMomentumSq_nonneg p _)
    rwa [G.twoForestMomentumSq_eq_sum_of_mem_component hp hF w, sq_eq_zero_iff, norm_eq_zero]
      at hsq0
  have hKtree := hT.2.isTree
  have hdel_eq : ∀ e : β, (G.restrict T).deleteEdges {e} = G.restrict (T \ {e}) := fun e ↦
    Graph.ext (by simp) fun f a b ↦ by
      simp only [deleteEdges_isLink, restrict_isLink, mem_sdiff, mem_singleton_iff]; tauto
  let incW : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ (e : β) ∈ T ∧ G.Inc e.1 v₀.1
  have hother : ∀ e ∈ incW, ∃ u : V(G), (G.restrict T).IsLink e.1 v₀.1 u.1 := fun e he ↦ by
    obtain ⟨heT, u, hu⟩ := (Finset.mem_filter.mp he).2
    exact ⟨⟨u, hu.right_mem⟩, heT, hu⟩
  choose uOf huLink using hother
  have hbr : ∀ e ∈ incW, (G.restrict T).IsBridge e.1 := fun e he ↦
    hKtree.isForest.isBridge (by rw [edgeSet_restrict, inter_eq_right.mpr hT.1]
                                 exact (Finset.mem_filter.mp he).2.1)
  have huniq : ∀ v : V(G), v ≠ v₀ →
      ∃! e : E(G), ∃ he : e ∈ incW, (G.restrict (T \ {e.1})).Reachable (uOf e he).1 v.1 := by
    intro v hv
    have hv₀T : v₀.1 ∈ V(G.restrict T) := by rw [vertexSet_restrict]; exact v₀.2
    have hvT : v.1 ∈ V(G.restrict T) := by rw [vertexSet_restrict]; exact v.2
    obtain ⟨q, hq⟩ := (hKtree.connected.reachable hv₀T hvT).exists_isPath
    have hq_step : ∀ {a b : α} (q : (G.restrict T).Walk a b),
        q.IsPath → a = v₀.1 → b = v.1 →
          ∃! e : E(G), ∃ he : e ∈ incW, (G.restrict (T \ {e.1})).Reachable (uOf e he).1 v.1 := by
      intro a b q hq ha hb
      cases q with
      | nil => exact (hv (Subtype.ext (hb.symm.trans ha))).elim
      | @cons _ x₁ _ e₀ he₀ q' =>
        subst ha hb
        let e₀' : E(G) := ⟨e₀, hT.1 he₀.1⟩
        have he₀_inc : e₀' ∈ incW :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀.1, he₀.2.inc_left⟩
        have huEq : (uOf e₀' he₀_inc).1 = x₁ := (huLink e₀' he₀_inc).right_unique he₀
        have hv₀_not : v₀.1 ∉ q'.support := ((Walk.isPath_cons e₀ he₀ q').mp hq).2
        have he₀_not_q' : e₀ ∉ q'.edges := fun hm ↦
          hv₀_not (q'.mem_support_of_isLink_of_mem_edges he₀ hm)
        have hr_e₀ : (G.restrict (T \ {e₀})).Reachable (uOf e₀' he₀_inc).1 v.1 := by
          rw [huEq, ← hdel_eq e₀]
          refine (q'.transfer deleteEdges_le fun f hf ↦ ?_).reachable
            (by rw [vertexSet_deleteEdges]; exact he₀.right_mem)
          rw [edgeSet_deleteEdges]
          exact ⟨q'.edges_subset_edgeSet hf, fun hfe ↦ he₀_not_q' (hfe ▸ hf)⟩
        refine ⟨e₀', ⟨he₀_inc, hr_e₀⟩, ?_⟩
        rintro e₁ ⟨he₁_inc, hr₁⟩; by_contra hne
        have he₁_in_q : e₁.1 ∈ (Walk.cons e₀ he₀ q').edges := by
          by_contra hnot
          have hv₀v : (G.restrict (T \ {e₁.1})).Reachable v₀.1 v.1 := by
            rw [← hdel_eq e₁.1]
            refine ((Walk.cons e₀ he₀ q').transfer deleteEdges_le fun f hf ↦ ?_).reachable
              (by rw [vertexSet_deleteEdges]; exact hv₀T)
            rw [edgeSet_deleteEdges]
            exact ⟨(Walk.cons e₀ he₀ q').edges_subset_edgeSet hf, fun hfe ↦ hnot (hfe ▸ hf)⟩
          exact (hbr e₁ he₁_inc).not_reachable_deleteEdges (huLink e₁ he₁_inc)
            (by rw [hdel_eq]; exact hv₀v.trans hr₁.symm)
        rw [Walk.edges_cons, List.mem_cons] at he₁_in_q
        exact hv₀_not (q'.mem_support_of_isLink_of_mem_edges (huLink e₁ he₁_inc)
          (he₁_in_q.resolve_left fun h ↦ hne (Subtype.ext h)))
    exact hq_step q hq rfl rfl
  have hsum0 : ∑ e ∈ incW.attach,
      (∑ v : V(G), if (G.restrict (T \ {e.1.1})).Reachable (uOf e.1 e.2).1 v.1 then p v
        else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ hcomp_zero e.1.1 (Finset.mem_filter.mp e.2).2.1 (uOf e.1 e.2)
  rw [Finset.sum_comm] at hsum0
  have hinner : ∀ v : V(G),
      (∑ e ∈ incW.attach,
        if (G.restrict (T \ {e.1.1})).Reachable (uOf e.1 e.2).1 v.1 then p v else 0) =
        if v = v₀ then 0 else p v := fun v ↦ by
    by_cases hv : v = v₀
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnr : ¬ (G.restrict (T \ {e.1.1})).Reachable (uOf e.1 e.2).1 v₀.1 := fun hr ↦
        (hbr e.1 e.2).not_reachable_deleteEdges (huLink e.1 e.2) (by rw [hdel_eq]; exact hr.symm)
      simp [hnr]
    · simp only [hv, ↓reduceIte]
      obtain ⟨e₀, ⟨he₀_inc, hr₀⟩, he₀_uniq⟩ := huniq v hv
      rw [Finset.sum_eq_single ⟨e₀, he₀_inc⟩]
      · simp [hr₀]
      · intro e _ hne
        have hnr : ¬ (G.restrict (T \ {e.1.1})).Reachable (uOf e.1 e.2).1 v.1 := fun hr ↦
          hne (Subtype.ext (he₀_uniq e.1 ⟨e.2, hr⟩))
        simp [hnr]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  simp_rw [hinner] at hsum0
  have htot : (∑ v : V(G), if v = v₀ then (0 : E) else p v) + p v₀ = ∑ v : V(G), p v := by
    conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    simp only [↓reduceIte, zero_add]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  rw [hsum0, zero_add, hp] at htot; exact hv₀ htot

/-- On a finite connected multigraph with conserved momenta `∑ v, p v = 0`, if either some edge is
massive (`m e ≠ 0`) or some vertex carries nonzero incoming momentum (`p v ≠ 0`), then
`G.symanzikPhi p m` is strictly positive on the positive orthant `∀ e, 0 < x e`. -/
theorem symanzikPhi_eval_pos {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) {p : V(G) → E}
    (hp : ∑ v : V(G), p v = 0) (m : E(G) → ℝ)
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0))
    {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    0 < MvPolynomial.eval x (G.symanzikPhi p m) := by
  classical
  rw [eval_symanzikPhi]
  have hterm1_nn : 0 ≤ ∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
      G.twoForestMomentumSq p F * ∏ e ∈ G.coEdgeFinset F, x e :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (G.twoForestMomentumSq_nonneg p F)
      (Finset.prod_nonneg fun e _ ↦ (hx e).le)
  have hpsi_pos : 0 < MvPolynomial.eval x G.symanzikPsi := G.symanzikPsi_eval_pos hG hx
  have hmass_nn : 0 ≤ ∑ e : E(G), m e ^ 2 * x e :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (sq_nonneg _) (hx e).le
  rcases hact with ⟨e₀, he₀⟩ | ⟨v₀, hv₀⟩
  · have hmass_pos : 0 < ∑ e : E(G), m e ^ 2 * x e :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero he₀) (hx e₀))
        (Finset.single_le_sum (fun e _ ↦ mul_nonneg (sq_nonneg _) (hx e).le) (Finset.mem_univ e₀))
    linarith [mul_pos hpsi_pos hmass_pos]
  · obtain ⟨F, hF, hFpos⟩ := exists_twoForestMomentumSq_pos hG hp hv₀
    have hsum1_pos : 0 < ∑ F' ∈ G.finite_spanningTwoForestSets.toFinset,
        G.twoForestMomentumSq p F' * ∏ e ∈ G.coEdgeFinset F', x e :=
      lt_of_lt_of_le (mul_pos hFpos (Finset.prod_pos fun e _ ↦ hx e))
        (Finset.single_le_sum (fun F' _ ↦ mul_nonneg (G.twoForestMomentumSq_nonneg p F')
          (Finset.prod_nonneg fun e _ ↦ (hx e).le))
          (G.finite_spanningTwoForestSets.mem_toFinset.mpr hF))
    linarith [mul_nonneg hpsi_pos.le hmass_nn]

/-- On a finite connected multigraph with conserved momenta `∑ v, p v = 0`, if either some edge is
massive or some vertex carries nonzero incoming momentum, then `G.symanzikPhi p m ≠ 0`. -/
theorem symanzikPhi_ne_zero {E : Type*} [NormedAddCommGroup E]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) {p : V(G) → E}
    (hp : ∑ v : V(G), p v = 0) (m : E(G) → ℝ)
    (hact : (∃ e : E(G), m e ≠ 0) ∨ (∃ v : V(G), p v ≠ 0)) :
    G.symanzikPhi p m ≠ 0 := fun h0 ↦ by
  have hpos := G.symanzikPhi_eval_pos hG hp m hact (x := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
  rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos

end SymanzikPolynomials

/-! ### 4. Reduced-Laplacian Determinant and Trace Representations -/

section ReducedLaplacianRepresentations

variable {α : Type u} {β : Type v}

/-- Extend inverse edge variables `x : E(G) → ℝ` to all edge labels `β` by setting `(x e)⁻¹` on
`E(G)` and `0` outside `E(G)`. -/
noncomputable def extendInv (G : Graph α β) (x : E(G) → ℝ) (e : β) : ℝ :=
  @dite ℝ (e ∈ E(G)) (Classical.propDecidable _) (fun h ↦ (x ⟨e, h⟩)⁻¹) (fun _ ↦ 0)

theorem extendInv_def (G : Graph α β) (x : E(G) → ℝ) (e : β) :
    G.extendInv x e =
      @dite ℝ (e ∈ E(G)) (Classical.propDecidable _) (fun h ↦ (x ⟨e, h⟩)⁻¹) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem extendInv_apply_mem (G : Graph α β) (x : E(G) → ℝ) (e : E(G)) :
    G.extendInv x e.1 = (x e)⁻¹ := by simp [extendInv_def]

private lemma prod_coEdgeFinset_eq_prod_mul_finprod_inv (G : Graph α β) [Fintype E(G)]
    {x : E(G) → ℝ} (hx : ∀ e, x e ≠ 0) {S : Set β} (hS : S ⊆ E(G)) :
    (∏ e ∈ G.coEdgeFinset S, x e) = (∏ e : E(G), x e) * ∏ᶠ e ∈ S, G.extendInv x e := by
  classical
  have hSfin : S.Finite := (Set.toFinite E(G)).subset hS
  have hflt : G.coEdgeFinset S = Finset.univ.filter (fun e : E(G) ↦ (e : β) ∉ S) := by
    ext e; simp [mem_coEdgeFinset]
  have hsplit : (∏ e : E(G), x e) =
      (∏ e ∈ Finset.univ.filter (fun e : E(G) ↦ (e : β) ∈ S), x e) *
        (∏ e ∈ G.coEdgeFinset S, x e) := by
    rw [hflt]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : E(G) ↦ (e : β) ∈ S) x).symm
  have hfinprod : (∏ᶠ e ∈ S, G.extendInv x e) =
      ∏ e ∈ Finset.univ.filter (fun e : E(G) ↦ (e : β) ∈ S), (x e)⁻¹ := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hSfin]
    exact (Finset.prod_nbij (fun e : E(G) ↦ (e : β))
      (fun e he ↦ hSfin.mem_toFinset.mpr (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, hS (hSfin.mem_toFinset.mp hb)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSfin.mem_toFinset.mp hb⟩, rfl⟩)
      (fun e _ ↦ (G.extendInv_apply_mem x e).symm)).symm
  rw [hsplit, hfinprod, mul_assoc, mul_comm (∏ e ∈ G.coEdgeFinset S, x e),
    ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one (fun e _ ↦ mul_inv_cancel₀ (hx e)), one_mul]

/-- **Determinant identity for the first Symanzik polynomial (`eq:PsiPhi_fast`).**
On a finite multigraph `G` with positive edge parameters `x : E(G) → ℝ` (`∀ e, 0 < x e`) and any
basepoint `v₀ : V(G)`,
`MvPolynomial.eval x G.symanzikPsi =`
`  (∏ e : E(G), x e) * (G.reducedLaplacian (G.extendInv x) v₀).det`. -/
theorem eval_symanzikPsi_eq_mul_det_reducedLaplacian [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Fintype E(G)] (v₀ : V(G)) {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    MvPolynomial.eval x G.symanzikPsi =
      (∏ e : E(G), x e) * (G.reducedLaplacian (G.extendInv x) v₀).det := by
  classical
  rw [eval_symanzikPsi, G.det_reducedLaplacian_eq_finsum_finprod (G.extendInv x) v₀,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T hT ↦ prod_coEdgeFinset_eq_prod_mul_finprod_inv G
    (fun e ↦ (hx e).ne') (G.finite_spanningTreeSets.mem_toFinset.mp hT).1

/-- On a finite connected multigraph with positive edge parameters, the reduced Laplacian
`G.reducedLaplacian (G.extendInv x) v₀` has strictly positive determinant. -/
theorem det_reducedLaplacian_extendInv_pos [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hG : G.Connected) (v₀ : V(G)) {x : E(G) → ℝ}
    (hx : ∀ e, 0 < x e) :
    0 < (G.reducedLaplacian (G.extendInv x) v₀).det := by
  let _ : Fintype E(G) := Fintype.ofFinite _
  have hpsi := G.symanzikPsi_eval_pos hG hx
  rw [eval_symanzikPsi_eq_mul_det_reducedLaplacian G v₀ hx] at hpsi
  exact pos_of_mul_pos_right hpsi (Finset.prod_pos fun e _ ↦ hx e).le

private def addFreshEdge (G : Graph α β) {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    Graph α (Option β) where
  vertexSet := V(G)
  IsLink e a b := match e with
    | none => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    | some f => G.IsLink f a b
  isLink_symm := by
    rintro (_ | f) _
    · exact ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
    · exact ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (_ | f) x y a b h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact G.eq_or_eq_of_isLink_of_isLink h1 h2
  left_mem_of_isLink := by
    rintro (_ | f) a b h
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    · exact h.left_mem

private lemma addFreshEdge_edgeSet (G : Graph α β) {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    E(addFreshEdge G hu hv) = insert none (some '' E(G)) := by
  ext e; cases e with
  | none =>
    rw [edge_mem_iff_exists_isLink]
    exact ⟨fun _ ↦ mem_insert _ _, fun _ ↦ ⟨u, v, Or.inl ⟨rfl, rfl⟩⟩⟩
  | some f =>
    rw [edge_mem_iff_exists_isLink, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨a, b, hab⟩
      have habG : G.IsLink f a b := hab
      exact Or.inr ⟨f, habG.edge_mem, rfl⟩
    · rintro (h | ⟨g, hg, hgf⟩)
      · cases h
      · cases hgf; exact G.exists_isLink_of_mem_edgeSet hg

/-- Canonical graph isomorphism `G.restrict F ≃g (addFreshEdge G hu hv).restrict (some '' F)`
for any `F ⊆ E(G)`. -/
private def restrictAddFreshEdgeIso (G : Graph α β) {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G))
    {F : Set β} (hF : F ⊆ E(G)) :
    Iso (G.restrict F) ((addFreshEdge G hu hv).restrict (some '' F)) where
  vertexEquiv := Equiv.refl _
  edgeEquiv :=
    { toFun := fun e ↦ ⟨some e.1, by
        rw [edgeSet_restrict, addFreshEdge_edgeSet]
        exact ⟨mem_insert_of_mem none (mem_image_of_mem some e.2.1), mem_image_of_mem some e.2.2⟩⟩
      invFun := fun e ↦ ⟨e.1.get (by
          rcases e.2.2 with ⟨f, -, hf⟩; simp [← hf]), by
        rcases e.2.2 with ⟨f, hfF, hf⟩
        have hval : e.1.get (by simp [← hf]) = f := by simp [← hf]
        rw [edgeSet_restrict, hval]; exact ⟨hF hfF, hfF⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun e ↦ Subtype.ext (by rcases e.2.2 with ⟨f, -, hf⟩; simp [← hf]) }
  map_isLink_iff := fun e a b ↦ by
    simp only [Equiv.coe_fn_mk, restrict_isLink]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rcases h1 with ⟨f, hf, hfe⟩; exact Option.some_injective β hfe ▸ hf,
        h2⟩, fun ⟨h1, h2⟩ ↦ ⟨mem_image_of_mem some h1, h2⟩⟩

private lemma addFreshEdge_weightedLaplacian_eq (G : Graph α β) [Finite E(G)]
    (x : E(G) → ℝ) {u v : V(G)} (huv : u ≠ v) (p q : V(G)) :
    let G' := addFreshEdge G u.2 v.2
    let c' : Option β → ℝ := fun e ↦ match e with | none => 1 | some f => G.extendInv x f
    G'.weightedLaplacian c' ⟨p.1, p.2⟩ ⟨q.1, q.2⟩ =
      G.weightedLaplacian (G.extendInv x) p q +
        ((@ite ℝ (p = u) (Classical.propDecidable _) 1 0) -
          (@ite ℝ (p = v) (Classical.propDecidable _) 1 0)) *
        ((@ite ℝ (q = u) (Classical.propDecidable _) 1 0) -
          (@ite ℝ (q = v) (Classical.propDecidable _) 1 0)) := by
  classical
  intro G' c'
  have hnone_not : (none : Option β) ∉ some '' E(G) := by simp
  have himg_fin : (some '' E(G)).Finite := (Set.toFinite E(G)).image some
  by_cases hpq : p = q
  · subst hpq
    rw [weightedLaplacian_apply_self G' c' ⟨p.1, p.2⟩,
      weightedLaplacian_apply_self G (G.extendInv x) p, addFreshEdge_edgeSet,
      finsum_mem_insert _ hnone_not himg_fin,
      finsum_mem_image (fun _ _ _ _ h ↦ Option.some_injective _ h), add_comm]
    have hnone_nl : G'.IsNonloopAt none p.1 ↔ (p = u ∨ p = v) :=
      ⟨fun ⟨_, _, hlk⟩ ↦ hlk.elim (fun h ↦ Or.inl (Subtype.ext h.1))
        (fun h ↦ Or.inr (Subtype.ext h.1)),
       fun h ↦ h.elim (fun h ↦ h ▸ ⟨v.1, fun h' ↦ huv (Subtype.ext h'.symm), Or.inl ⟨rfl, rfl⟩⟩)
         (fun h ↦ h ▸ ⟨u.1, fun h' ↦ huv (Subtype.ext h'), Or.inr ⟨rfl, rfl⟩⟩)⟩
    congr 1; simp only [hnone_nl, c']
    by_cases hpu : p = u
    · subst hpu; simp [huv]
    · by_cases hpv : p = v
      · subst hpv; simp [huv.symm]
      · simp [hpu, hpv]
  · have hpq' : (⟨p.1, p.2⟩ : V(G')) ≠ ⟨q.1, q.2⟩ :=
      fun h ↦ hpq (Subtype.ext (congrArg Subtype.val h))
    rw [weightedLaplacian_apply_of_ne G' c' hpq',
      weightedLaplacian_apply_of_ne G (G.extendInv x) hpq, addFreshEdge_edgeSet,
      finsum_mem_insert _ hnone_not himg_fin,
      finsum_mem_image (fun _ _ _ _ h ↦ Option.some_injective _ h), neg_add, add_comm]
    have hnone_lk : G'.IsLink none p.1 q.1 ↔ (p = u ∧ q = v) ∨ (p = v ∧ q = u) :=
      ⟨fun h ↦ h.elim (fun h ↦ Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
        (fun h ↦ Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩),
       fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)⟩
    congr 1; simp only [hnone_lk, c']
    by_cases hpu : p = u
    · subst hpu
      by_cases hqv : q = v
      · subst hqv; simp [huv, huv.symm]
      · simp [huv, hqv, Ne.symm hpq]
    · by_cases hpv : p = v
      · subst hpv
        by_cases hqu : q = u
        · subst hqu; simp [huv, huv.symm]
        · simp [huv.symm, hqu, Ne.symm hpq]
      · simp [hpu, hpv]

private lemma addFreshEdge_spanningTreeSets_notMem (G : Graph α β) {u v : V(G)} :
    let G' := addFreshEdge G u.2 v.2
    (Set.image some) '' G.spanningTreeSets = {T' ∈ G'.spanningTreeSets | none ∉ T'} := by
  intro G'; ext T'; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, hT, rfl⟩
    let hiso := restrictAddFreshEdgeIso G u.2 v.2 hT.1
    refine ⟨⟨by rw [addFreshEdge_edgeSet]
                exact (Set.image_mono hT.1).trans (Set.subset_insert _ _),
      (isSpanningTree_def _ _).mpr
        ⟨G'.restrict_isSpanningSubgraph _, hiso.isTree_iff.mp hT.2.isTree⟩⟩, by simp⟩
  · rintro ⟨hT', hnone⟩
    let T : Set β := some ⁻¹' T'
    have hT'_eq : some '' T = T' := by
      ext e; cases e with | none => simp [hnone] | some f => simp [T]
    have hTE : T ⊆ E(G) := fun f hf ↦ by
      have := hT'.1 hf; rw [addFreshEdge_edgeSet] at this; simpa using this
    let hiso := restrictAddFreshEdgeIso G u.2 v.2 hTE
    rw [hT'_eq] at hiso
    exact ⟨T, ⟨hTE, (isSpanningTree_def _ _).mpr
      ⟨G.restrict_isSpanningSubgraph T, hiso.isTree_iff.mpr hT'.2.isTree⟩⟩, hT'_eq⟩

private lemma addFreshEdge_spanningTreeSets_mem (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {u v : V(G)} :
    let G' := addFreshEdge G u.2 v.2
    (fun F ↦ insert (none : Option β) (some '' F)) ''
        {F ∈ G.spanningTwoForestSets | ¬ (G.restrict F).Reachable u.1 v.1} =
      {T' ∈ G'.spanningTreeSets | none ∈ T'} := by
  intro G'
  have hV'fin : Finite V(G') := ‹Finite V(G)›
  have hE'fin : Finite E(G') := by
    rw [addFreshEdge_edgeSet]; exact (((Set.toFinite E(G)).image some).insert none).to_subtype
  ext T'; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F, ⟨hF, hnr⟩, rfl⟩
    refine ⟨?_, mem_insert _ _⟩
    rw [G'.mem_spanningTreeSets_iff_connected_and_ncard]
    have hFfin : F.Finite := (Set.toFinite E(G)).subset hF.1
    have hFcard := ncard_add_two_of_mem_spanningTwoForestSets hF
    refine ⟨by rw [addFreshEdge_edgeSet]; exact insert_subset_insert (Set.image_mono hF.1), ?_,
      by rw [Set.ncard_insert_of_notMem (by simp) (hFfin.image some),
        Set.ncard_image_of_injective F (Option.some_injective β)]
         change F.ncard + 1 + 1 = V(G).ncard; omega⟩
    have hpart := twoForest_partition_iff hF u.2 v.2 hnr
    let hiso := restrictAddFreshEdgeIso G u.2 v.2 hF.1
    have hlift : ∀ {a b : α}, (G.restrict F).Reachable a b →
        (G'.restrict (insert none (some '' F))).Reachable a b := fun {a b} hr ↦ by
      have hr' : (G'.restrict (some '' F)).Reachable a b := by
        have h1 := (hiso.reachable_iff ⟨a, hr.left_mem⟩ ⟨b, hr.right_mem⟩).mpr hr
        have hve : ∀ x : V(G.restrict F), (hiso.vertexEquiv x : α) = x.1 := fun _ ↦ rfl
        rwa [hve, hve] at h1
      exact hr'.mono (G'.restrict_mono_right (Set.subset_insert none _))
    have huv_r : (G'.restrict (insert none (some '' F))).Reachable u.1 v.1 :=
      IsLink.reachable (e := none) ⟨mem_insert _ _, Or.inl ⟨rfl, rfl⟩⟩
    rw [connected_iff_forall_reachable]
    refine ⟨⟨u.1, u.2⟩, fun a b ha hb ↦ ?_⟩
    exact ((hpart a ha).elim hlift fun hr ↦ huv_r.trans (hlift hr)).symm.trans
      ((hpart b hb).elim hlift fun hr ↦ huv_r.trans (hlift hr))
  · rintro ⟨hT', hnone⟩
    let F : Set β := some ⁻¹' T'
    have hT'_eq : insert (none : Option β) (some '' F) = T' := by
      ext e; cases e with | none => simp [hnone] | some f => simp [F]
    have hFE : F ⊆ E(G) := fun f hf ↦ by
      have := hT'.1 hf; rw [addFreshEdge_edgeSet] at this; simpa using this
    have hdel : (G'.restrict T').deleteEdges {none} = G'.restrict (some '' F) :=
      Graph.ext (by simp) fun e _ _ ↦ by cases e <;> simp [F]
    let hiso := restrictAddFreshEdgeIso G u.2 v.2 hFE
    have hbr : (G'.restrict T').IsBridge none := hT'.2.isTree.isForest.isBridge
      (by rw [edgeSet_restrict, inter_eq_right.mpr hT'.1]; exact hnone)
    have : Finite V(G'.restrict T') := hV'fin
    have : Finite (G'.restrict T').ConnectedComponent :=
      Finite.of_equiv _ (G'.restrict T').connectedComponentEquiv.symm
    have hcc2' : (G'.restrict (some '' F)).componentCount = 2 := by
      rw [← hdel, hbr.componentCount_deleteEdges,
        componentCount_eq_one_iff.mpr hT'.2.isTree.connected]
    refine ⟨F, ⟨⟨hFE, hiso.isForest_iff.mp (hdel ▸ hT'.2.isTree.isForest.anti deleteEdges_le),
      ?_⟩, fun hr ↦ ?_⟩, hT'_eq⟩
    · rw [componentCount_eq_natCard_toSimpleGraph, ← hcc2',
        componentCount_eq_natCard_toSimpleGraph]
      exact Nat.card_congr (Equiv.ofBijective
        (fun C ↦ C.lift (fun x ↦ (G'.restrict (some '' F)).toSimpleGraph.connectedComponentMk
          (hiso.vertexEquiv x))
          fun x y p _ ↦ toSimpleGraph_connectedComponentMk_eq_iff.mpr
            ((hiso.reachable_iff x y).mpr (toSimpleGraph_reachable_iff.mp p.reachable)))
        ⟨fun C D hCD ↦ by
          induction C using SimpleGraph.ConnectedComponent.ind with | h a =>
          induction D using SimpleGraph.ConnectedComponent.ind with | h b =>
          exact toSimpleGraph_connectedComponentMk_eq_iff.mpr
            ((hiso.reachable_iff a b).mp (toSimpleGraph_connectedComponentMk_eq_iff.mp hCD)),
         fun C ↦ by
          induction C using SimpleGraph.ConnectedComponent.ind with | h a =>
          exact ⟨(G.restrict F).toSimpleGraph.connectedComponentMk (hiso.vertexEquiv.symm a),
            by simp⟩⟩)
    · have hr' : (G'.restrict (some '' F)).Reachable u.1 v.1 := by
        have h1 := (hiso.reachable_iff ⟨u.1, u.2⟩ ⟨v.1, v.2⟩).mpr hr
        have hve : ∀ x : V(G.restrict F), (hiso.vertexEquiv x : α) = x.1 := fun _ ↦ rfl
        rwa [hve, hve] at h1
      exact hbr.not_reachable_deleteEdges ⟨hnone, Or.inl ⟨rfl, rfl⟩⟩ (hdel ▸ hr')

private lemma det_mul_inv_diff_eq_finsum_twoForests [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hG : G.Connected) (v₀ : V(G)) {x : E(G) → ℝ}
    (hx : ∀ e, 0 < x e) (u v : V(G)) :
    let L := G.reducedLaplacian (G.extendInv x) v₀
    let K : V(G) → V(G) → ℝ := fun a b ↦
      @dite ℝ (a = v₀) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun ha ↦ @dite ℝ (b = v₀) (Classical.propDecidable _) (fun _ ↦ 0)
          (fun hb ↦ L⁻¹ ⟨a, ha⟩ ⟨b, hb⟩))
    L.det * (K u u + K v v - 2 * K u v) =
      ∑ᶠ F ∈ {F ∈ G.spanningTwoForestSets | ¬ (G.restrict F).Reachable u.1 v.1},
        ∏ᶠ e ∈ F, G.extendInv x e := by
  classical
  intro L K
  by_cases huv : u = v
  · subst huv
    have hsub : {F ∈ G.spanningTwoForestSets | ¬ (G.restrict F).Reachable u.1 u.1} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨_, hnr⟩ ↦ hnr (Reachable.refl (by simp))
    rw [hsub, finsum_mem_empty]; ring
  · let G' := addFreshEdge G u.2 v.2
    let c' : Option β → ℝ := fun e ↦ match e with | none => 1 | some f => G.extendInv x f
    have : Finite E(G') := by
      rw [addFreshEdge_edgeSet]; exact (((Set.toFinite E(G)).image some).insert none).to_subtype
    have hV'fin : Fintype V(G') := ‹Fintype V(G)›
    let v₀' : V(G') := ⟨v₀.1, v₀.2⟩
    let eV : {z : V(G) // z ≠ v₀} ≃ {z : V(G') // z ≠ v₀'} :=
      { toFun := fun z ↦ ⟨⟨z.1.1, z.1.2⟩, fun h ↦ z.2 (Subtype.ext (congrArg Subtype.val h))⟩
        invFun := fun z ↦ ⟨⟨z.1.1, z.1.2⟩, fun h ↦ z.2 (Subtype.ext (congrArg Subtype.val h))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let w : {z : V(G) // z ≠ v₀} → ℝ := fun z ↦
      (if z.1 = u then (1 : ℝ) else 0) - (if z.1 = v then 1 else 0)
    have hL'_eq : (G'.reducedLaplacian c' v₀').submatrix eV eV = L + Matrix.vecMulVec w w := by
      ext a b
      have h := addFreshEdge_weightedLaplacian_eq G x huv a.1 b.1
      change G'.weightedLaplacian c' ⟨a.1.1, a.1.2⟩ ⟨b.1.1, b.1.2⟩ =
        G.weightedLaplacian (G.extendInv x) a.1 b.1 + w a * w b
      rw [h]; congr 1; dsimp only [w]
      have hite : ∀ (p q : V(G)),
          @ite ℝ (p = q) (Classical.propDecidable _) 1 0 = if p = q then (1 : ℝ) else 0 :=
        fun p q ↦ by by_cases hpq : p = q <;> simp [hpq]
      rw [hite a.1 u, hite a.1 v, hite b.1 u, hite b.1 v]
    have hdet_lemma : (G'.reducedLaplacian c' v₀').det = L.det + L.det * (w ⬝ᵥ (L⁻¹ *ᵥ w)) := by
      have hLunit : IsUnit L.det :=
        isUnit_iff_ne_zero.mpr (det_reducedLaplacian_extendInv_pos G hG v₀ hx).ne'
      have hvec : Matrix.vecMulVec w w =
          Matrix.replicateCol Unit w * Matrix.replicateRow Unit w := by
        ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
      rw [← Matrix.det_submatrix_equiv_self eV (G'.reducedLaplacian c' v₀'), hL'_eq, hvec,
        Matrix.det_add_replicateCol_mul_replicateRow hLunit w w]
      have h1x1 : (1 + Matrix.replicateRow Unit w * L⁻¹ * Matrix.replicateCol Unit w).det =
          1 + w ⬝ᵥ (L⁻¹ *ᵥ w) := by
        rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]; congr 1
        simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
          dotProduct, mulVec]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1x1]; ring
    have hLinv_symm : L⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]
      exact congrArg Inv.inv (Matrix.ext fun a b ↦ G.weightedLaplacian_symm (G.extendInv x) b.1 a.1)
    have hquad : w ⬝ᵥ (L⁻¹ *ᵥ w) = K u u + K v v - 2 * K u v := by
      simp only [dotProduct, mulVec, w, K]
      have hsum_s : ∀ (a : V(G)) (f : {z : V(G) // z ≠ v₀} → ℝ),
          (∑ z : {z : V(G) // z ≠ v₀}, (if z.1 = a then (1 : ℝ) else 0) * f z) =
            if ha : a = v₀ then 0 else f ⟨a, ha⟩ := fun a f ↦ by
        by_cases ha : a = v₀
        · subst ha; rw [dite_eq_left_of_eq_true (eq_true rfl)]
          exact Finset.sum_eq_zero fun z _ ↦ by simp [z.2]
        · rw [dite_eq_right_of_eq_false (eq_false ha), Finset.sum_eq_single ⟨a, ha⟩
            (fun z _ hza ↦ by simp [show z.1 ≠ a from fun h ↦ hza (Subtype.ext h)]) (by simp)]
          simp
      have hmul_w : ∀ z : {z : V(G) // z ≠ v₀},
          (∑ y : {z : V(G) // z ≠ v₀}, L⁻¹ z y *
            ((if y.1 = u then (1 : ℝ) else 0) - if y.1 = v then 1 else 0)) =
            (if hu : u = v₀ then 0 else L⁻¹ z ⟨u, hu⟩) -
              (if hv : v = v₀ then 0 else L⁻¹ z ⟨v, hv⟩) := fun z ↦ by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (L⁻¹ z _)]
        rw [hsum_s u (fun y ↦ L⁻¹ z y), hsum_s v (fun y ↦ L⁻¹ z y)]
      simp_rw [hmul_w, sub_mul, Finset.sum_sub_distrib]; rw [hsum_s u, hsum_s v]
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀ <;> simp [hu, hv]
      have hsym := congrFun (congrFun hLinv_symm.eq ⟨u, hu⟩) ⟨v, hv⟩
      simp only [Matrix.transpose_apply] at hsym; linarith
    have hkirchG' :=
      @Graph.det_reducedLaplacian_eq_finsum_finprod ℝ _ α (Option β) _ G' hV'fin _ c' v₀'
    have hdisj : Disjoint {T' ∈ G'.spanningTreeSets | none ∉ T'}
        {T' ∈ G'.spanningTreeSets | none ∈ T'} := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hunion : G'.spanningTreeSets = {T' ∈ G'.spanningTreeSets | none ∉ T'} ∪
        {T' ∈ G'.spanningTreeSets | none ∈ T'} := by
      ext T'; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [hunion, finsum_mem_union hdisj (G'.finite_spanningTreeSets.subset fun _ h ↦ h.1)
      (G'.finite_spanningTreeSets.subset fun _ h ↦ h.1),
      ← addFreshEdge_spanningTreeSets_notMem G, ← addFreshEdge_spanningTreeSets_mem G,
      finsum_mem_image (fun _ _ _ _ h ↦ Set.image_injective.mpr (Option.some_injective β) h),
      finsum_mem_image fun _ _ _ _ hAB ↦ by ext f; simpa using Set.ext_iff.mp hAB (some f)]
      at hkirchG'
    have hsum_no : (∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ some '' T, c' e) = L.det := by
      rw [G.det_reducedLaplacian_eq_finsum_finprod (G.extendInv x) v₀]
      exact finsum_congr fun _ ↦ finsum_congr fun _ ↦ by
        rw [finprod_mem_image (fun _ _ _ _ h ↦ Option.some_injective β h)]
    have hsum_yes : (∑ᶠ F ∈ {F ∈ G.spanningTwoForestSets | ¬ (G.restrict F).Reachable u.1 v.1},
        ∏ᶠ e ∈ insert (none : Option β) (some '' F), c' e) =
        ∑ᶠ F ∈ {F ∈ G.spanningTwoForestSets | ¬ (G.restrict F).Reachable u.1 v.1},
          ∏ᶠ e ∈ F, G.extendInv x e :=
      finsum_congr fun _ ↦ finsum_congr fun hF ↦ by
        rw [finprod_mem_insert c' (by simp) (((Set.toFinite E(G)).subset hF.1.1).image some),
          finprod_mem_image (fun _ _ _ _ h ↦ Option.some_injective β h)]; simp [c']
    rw [hsum_no, hsum_yes] at hkirchG'; rw [hkirchG', hquad] at hdet_lemma; linarith

/-- **Inner-product-space reduced-Laplacian identity for the second Symanzik polynomial.**
On a finite connected multigraph `G` with conserved momenta `∑ v : V(G), p v = 0`, positive edge
parameters `∀ e, 0 < x e`, and basepoint `v₀ : V(G)`, letting
`L̃ := G.reducedLaplacian (G.extendInv x) v₀`,
`MvPolynomial.eval x (G.symanzikPhi p m) =`
`  MvPolynomial.eval x G.symanzikPsi *`
`    ((∑ u, ∑ v, L̃⁻¹ u v * ⟪p u.1, p v.1⟫) + ∑ e : E(G), x e * m e ^ 2)`. -/
theorem eval_symanzikPhi_eq_mul_inner_inv_reducedLaplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (v₀ : V(G)) {p : V(G) → E} (hp : ∑ v : V(G), p v = 0)
    (m : E(G) → ℝ) {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    let L := G.reducedLaplacian (G.extendInv x) v₀
    MvPolynomial.eval x (G.symanzikPhi p m) =
      MvPolynomial.eval x G.symanzikPsi *
        ((∑ u : {v : V(G) // v ≠ v₀}, ∑ v : {v : V(G) // v ≠ v₀}, L⁻¹ u v * ⟪p u.1, p v.1⟫) +
          ∑ e : E(G), x e * m e ^ 2) := by
  classical
  intro L
  let K : V(G) → V(G) → ℝ := fun a b ↦
    @dite ℝ (a = v₀) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun ha ↦ @dite ℝ (b = v₀) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hb ↦ L⁻¹ ⟨a, ha⟩ ⟨b, hb⟩))
  have h1 : (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
      G.twoForestMomentumSq p F * ∏ e ∈ G.coEdgeFinset F, x e) =
      MvPolynomial.eval x G.symanzikPsi *
        ∑ u : {v : V(G) // v ≠ v₀}, ∑ v : {v : V(G) // v ≠ v₀}, L⁻¹ u v * ⟪p u.1, p v.1⟫ := by
    have hLHS : (∑ F ∈ G.finite_spanningTwoForestSets.toFinset,
        G.twoForestMomentumSq p F * ∏ e ∈ G.coEdgeFinset F, x e) =
        (∏ e : E(G), x e) * (-(1 / 2 : ℝ) * ∑ u : V(G), ∑ v : V(G),
          ⟪p u, p v⟫ * (L.det * (K u u + K v v - 2 * K u v))) := by
      have hterm : ∀ F ∈ G.finite_spanningTwoForestSets.toFinset,
          G.twoForestMomentumSq p F * (∏ e ∈ G.coEdgeFinset F, x e) =
            (∏ e : E(G), x e) * (-(1 / 2 : ℝ) * ∑ u : V(G), ∑ v : V(G),
              @ite ℝ (¬ (G.restrict F).Reachable u.1 v.1) (Classical.propDecidable _)
                (⟪p u, p v⟫ * ∏ᶠ e ∈ F, G.extendInv x e) 0) := fun F hF ↦ by
        have hFmem := G.finite_spanningTwoForestSets.mem_toFinset.mp hF
        rw [G.twoForestMomentumSq_eq_neg_half_sum_inner hp hFmem,
          prod_coEdgeFinset_eq_prod_mul_finprod_inv G (fun e ↦ (hx e).ne') hFmem.1]
        have hre : -(1 / 2 : ℝ) * (∑ u : V(G), ∑ v : V(G),
            @ite ℝ (¬ (G.restrict F).Reachable u.1 v.1) (Classical.propDecidable _)
              ⟪p u, p v⟫ 0) * ((∏ e : E(G), x e) * ∏ᶠ e ∈ F, G.extendInv x e) =
            (∏ e : E(G), x e) * (-(1 / 2 : ℝ) * ((∑ u : V(G), ∑ v : V(G),
              @ite ℝ (¬ (G.restrict F).Reachable u.1 v.1) (Classical.propDecidable _)
                ⟪p u, p v⟫ 0) * ∏ᶠ e ∈ F, G.extendInv x e)) := by ring
        rw [hre]; congr 2; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]; congr 2
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [det_mul_inv_diff_eq_finsum_twoForests G hG v₀ hx u v]
      have hsf : {F ∈ G.spanningTwoForestSets | ¬ (G.restrict F).Reachable u.1 v.1}.Finite :=
        G.finite_spanningTwoForestSets.subset fun _ h ↦ h.1
      rw [finsum_mem_eq_finite_toFinset_sum _ hsf, Finset.mul_sum,
        show hsf.toFinset = G.finite_spanningTwoForestSets.toFinset.filter
          (fun F ↦ ¬ (G.restrict F).Reachable u.1 v.1) by ext F; simp [Finset.mem_filter],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hsum_K : -(1 / 2 : ℝ) * ∑ u : V(G), ∑ v : V(G),
        ⟪p u, p v⟫ * (L.det * (K u u + K v v - 2 * K u v)) =
        L.det * ∑ u : V(G), ∑ v : V(G), K u v * ⟪p u, p v⟫ := by
      have hzR : ∀ u : V(G), ∑ v : V(G), ⟪p u, p v⟫ * K u u = 0 := fun u ↦ by
        rw [← Finset.sum_mul, ← inner_sum, hp, inner_zero_right, zero_mul]
      have hzL : ∀ v : V(G), ∑ u : V(G), ⟪p u, p v⟫ * K v v = 0 := fun v ↦ by
        rw [← Finset.sum_mul, ← sum_inner, hp, inner_zero_left, zero_mul]
      have hexp : ∑ u : V(G), ∑ v : V(G), ⟪p u, p v⟫ * (L.det * (K u u + K v v - 2 * K u v)) =
          L.det * (∑ u : V(G), ∑ v : V(G), ⟪p u, p v⟫ * K u u +
            ∑ u : V(G), ∑ v : V(G), ⟪p u, p v⟫ * K v v -
            2 * ∑ u : V(G), ∑ v : V(G), K u v * ⟪p u, p v⟫) := by
        simp_rw [mul_sub, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, Finset.sum_eq_zero (fun u _ ↦ hzR u),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
        Finset.sum_eq_zero (fun v _ ↦ hzL v)]; ring
    have hdrop : ∀ (f : V(G) → ℝ), f v₀ = 0 →
        ∑ u : V(G), f u = ∑ u : {v : V(G) // v ≠ v₀}, f u.1 := fun f hf0 ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hf0, zero_add]
      exact (Finset.sum_nbij (fun u : {v : V(G) // v ≠ v₀} ↦ u.1)
        (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hK_sub : ∑ u : V(G), ∑ v : V(G), K u v * ⟪p u, p v⟫ =
        ∑ u : {v : V(G) // v ≠ v₀}, ∑ v : {v : V(G) // v ≠ v₀}, L⁻¹ u v * ⟪p u.1, p v.1⟫ := by
      rw [hdrop (fun u ↦ ∑ v : V(G), K u v * ⟪p u, p v⟫) (by simp [K])]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hdrop (fun v ↦ K u.1 v * ⟪p u.1, p v⟫) (by simp [K])]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [K, u.2, v.2]
    rw [hLHS, eval_symanzikPsi_eq_mul_det_reducedLaplacian G v₀ hx, hsum_K, hK_sub]; ring
  rw [eval_symanzikPhi, h1, mul_add]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Trace identity for the second Symanzik polynomial (`eq:PsiPhi_fast`).**
For Euclidean spacetime `EuclideanSpace ℝ (Fin D)`, conserved incoming momenta
`∑ v : V(G), p v = 0`, positive edge parameters `∀ e, 0 < x e`, basepoint `v₀ : V(G)`, momentum
matrix `P := Matrix.of fun v μ ↦ p v.1 μ`, and reduced Laplacian
`L̃ := G.reducedLaplacian (G.extendInv x) v₀`,
`MvPolynomial.eval x (G.symanzikPhi p m) =`
`  MvPolynomial.eval x G.symanzikPsi *`
`    (Matrix.trace (Pᵀ * L̃⁻¹ * P) + ∑ e : E(G), x e * m e ^ 2)`. -/
theorem eval_symanzikPhi_eq_mul_trace_inv_reducedLaplacian {D : ℕ} [DecidableEq α]
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected) (v₀ : V(G))
    {p : V(G) → EuclideanSpace ℝ (Fin D)} (hp : ∑ v : V(G), p v = 0)
    (m : E(G) → ℝ) {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    let L := G.reducedLaplacian (G.extendInv x) v₀
    let P : Matrix {v : V(G) // v ≠ v₀} (Fin D) ℝ := Matrix.of fun v μ ↦ p v.1 μ
    MvPolynomial.eval x (G.symanzikPhi p m) =
      MvPolynomial.eval x G.symanzikPsi *
        (Matrix.trace (Pᵀ * L⁻¹ * P) + ∑ e : E(G), x e * m e ^ 2) := by
  intro L P
  rw [eval_symanzikPhi_eq_mul_inner_inv_reducedLaplacian G hG v₀ hp m hx]
  congr 2
  have hLinv_symm : L⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]
    exact congrArg Inv.inv (Matrix.ext fun a b ↦ G.weightedLaplacian_symm (G.extendInv x) b.1 a.1)
  have htr : Matrix.trace (Pᵀ * L⁻¹ * P) =
      ∑ u : {v : V(G) // v ≠ v₀}, ∑ v : {v : V(G) // v ≠ v₀}, L⁻¹ u v * ⟪p u.1, p v.1⟫ := by
    have hinner : ∀ u v : {v : V(G) // v ≠ v₀},
        ⟪p u.1, p v.1⟫ = ∑ μ : Fin D, p u.1 μ * p v.1 μ := fun u v ↦ by
      simp [PiLp.inner_apply, mul_comm]
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hinner, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hsym := congrFun (congrFun hLinv_symm.eq v) u
    simp only [Matrix.transpose_apply] at hsym
    simp only [P, Matrix.of_apply, hsym]; ring
  rw [htr]

end ReducedLaplacianRepresentations

/-! ### 5. Mass--Momentum Spanning Subgraphs and Contraction Vanishing -/

section MassMomentumSpanning

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A subgraph `γ ⊆ E(G)` is **mass--momentum spanning** in `G` with respect to incoming momenta
`p : V(G) → E` and edge masses `m : E(G) → ℝ` if `γ` contains every massive edge (`m e ≠ 0`) and
every pair of vertices with nonzero incoming momentum is mutually reachable in `G.restrict γ`. -/
def IsMassMomentumSpanning {E : Type*} [Zero E] (G : Graph α β) (p : V(G) → E)
    (m : E(G) → ℝ) (γ : Set β) : Prop :=
  γ ⊆ E(G) ∧ (∀ e : E(G), m e ≠ 0 → (e : β) ∈ γ) ∧
    ∀ u v : V(G), p u ≠ 0 → p v ≠ 0 → (G.restrict γ).Reachable u.1 v.1

@[simp, grind =]
theorem isMassMomentumSpanning_iff {E : Type*} [Zero E] (G : Graph α β) (p : V(G) → E)
    (m : E(G) → ℝ) (γ : Set β) :
    G.IsMassMomentumSpanning p m γ ↔
      γ ⊆ E(G) ∧ (∀ e : E(G), m e ≠ 0 → (e : β) ∈ γ) ∧
        ∀ u v : V(G), p u ≠ 0 → p v ≠ 0 → (G.restrict γ).Reachable u.1 v.1 := Iff.rfl

/-- Incoming momenta `p : V(G) → E` are **non-exceptional** (generic) if they are conserved
(`∑ v, p v = 0`) and no proper nonempty subset of the momentum-carrying vertices has zero total
momentum: for every `S : Finset V(G)` containing some `u` with `p u ≠ 0` and missing some `v` with
`p v ≠ 0`, `∑ w ∈ S, p w ≠ 0`. -/
def IsNonExceptionalMomenta {E : Type*} [AddCommMonoid E] (G : Graph α β) [Fintype V(G)]
    (p : V(G) → E) : Prop :=
  (∑ v : V(G), p v = 0) ∧
    ∀ S : Finset V(G), (∃ u ∈ S, p u ≠ 0) → (∃ v ∉ S, p v ≠ 0) → ∑ w ∈ S, p w ≠ 0

@[simp, grind =]
theorem isNonExceptionalMomenta_iff {E : Type*} [AddCommMonoid E] (G : Graph α β) [Fintype V(G)]
    (p : V(G) → E) :
    G.IsNonExceptionalMomenta p ↔
      (∑ v : V(G), p v = 0) ∧
        ∀ S : Finset V(G), (∃ u ∈ S, p u ≠ 0) → (∃ v ∉ S, p v ≠ 0) → ∑ w ∈ S, p w ≠ 0 := Iff.rfl

/-- Pushforward of incoming momenta `p : V(G) → E` to the contracted graph `G.contractEdges γ`:
each contracted vertex receives the sum of the momenta of all vertices in its fiber under
`G.contractProj γ`. -/
noncomputable def contractMomenta {E : Type*} [AddCommMonoid E] (G : Graph α β) [Fintype V(G)]
    (p : V(G) → E) (γ : Set β) (w : V(G.contractEdges γ)) : E :=
  ∑ v : V(G), @ite E (G.contractProj γ v.1 = w.1) (Classical.propDecidable _) (p v) 0

theorem contractMomenta_def {E : Type*} [AddCommMonoid E] (G : Graph α β) [Fintype V(G)]
    (p : V(G) → E) (γ : Set β) (w : V(G.contractEdges γ)) :
    G.contractMomenta p γ w =
      ∑ v : V(G), @ite E (G.contractProj γ v.1 = w.1) (Classical.propDecidable _) (p v) 0 := rfl

/-- Restriction of edge masses `m : E(G) → ℝ` to the surviving edges `E(G.contractEdges γ)`. -/
def contractMasses (G : Graph α β) (m : E(G) → ℝ) (γ : Set β)
    (e : E(G.contractEdges γ)) : ℝ :=
  m ⟨e.1, (by simpa [edgeSet_contractEdges] using e.2 : e.1 ∈ E(G) ∧ e.1 ∉ γ).1⟩

theorem contractMasses_def (G : Graph α β) (m : E(G) → ℝ) (γ : Set β)
    (e : E(G.contractEdges γ)) :
    G.contractMasses m γ e =
      m ⟨e.1, (by simpa [edgeSet_contractEdges] using e.2 : e.1 ∈ E(G) ∧ e.1 ∉ γ).1⟩ := rfl

/-- Pushing momenta forward along edge contraction preserves total momentum conservation. -/
theorem sum_contractMomenta {E : Type*} [AddCommMonoid E] (G : Graph α β) [Fintype V(G)]
    (γ : Set β) [Fintype V(G.contractEdges γ)] (p : V(G) → E) :
    ∑ w : V(G.contractEdges γ), G.contractMomenta p γ w = ∑ v : V(G), p v := by
  classical
  simp only [contractMomenta_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let wv : V(G.contractEdges γ) := ⟨G.contractProj γ v.1, contractProj_mem_vertexSet v.2⟩
  rw [Finset.sum_eq_single wv (fun w _ hne ↦ by
    simp [show G.contractProj γ v.1 ≠ w.1 from fun h ↦ hne (Subtype.ext h.symm)]) (by simp)]
  simp [wv]

/-- **Contraction vanishing characterization of mass--momentum spanning subgraphs.**
On a finite connected multigraph `G` with non-exceptional incoming momenta `p` and edge masses `m`,
the second Symanzik polynomial of the contracted graph `G / γ` vanishes identically if and only if
`γ` is mass--momentum spanning in `G` (for `γ ⊆ E(G)`). -/
theorem symanzikPhi_contractEdges_eq_zero_iff_isMassMomentumSpanning {E : Type*}
    [NormedAddCommGroup E] (G : Graph α β) [Fintype V(G)]
    (hG : G.Connected) {p : V(G) → E} (hnonex : G.IsNonExceptionalMomenta p) (m : E(G) → ℝ)
    {γ : Set β} (hγ : γ ⊆ E(G))
    [Fintype V(G.contractEdges γ)] [Fintype E(G.contractEdges γ)] :
    (G.contractEdges γ).symanzikPhi (G.contractMomenta p γ) (G.contractMasses m γ) = 0 ↔
      G.IsMassMomentumSpanning p m γ := by
  classical
  have hGc : (G.contractEdges γ).Connected := (G.contractEdges_connected_iff γ).mpr hG
  have hpc : ∑ w : V(G.contractEdges γ), G.contractMomenta p γ w = 0 := by
    rw [sum_contractMomenta G γ p, hnonex.1]
  constructor
  · intro hzero
    have hno_act : ¬ ((∃ e : E(G.contractEdges γ), G.contractMasses m γ e ≠ 0) ∨
        (∃ w : V(G.contractEdges γ), G.contractMomenta p γ w ≠ 0)) := fun hact ↦
      (G.contractEdges γ).symanzikPhi_ne_zero hGc hpc (G.contractMasses m γ) hact hzero
    push Not at hno_act; obtain ⟨hm0, hp0⟩ := hno_act
    refine ⟨hγ, fun e hme ↦ by_contra fun heγ ↦
      hme (hm0 ⟨e.1, by rw [edgeSet_contractEdges]; exact ⟨e.2, heγ⟩⟩), fun u v hu hv ↦ ?_⟩
    rw [← G.contractProj_eq_iff_reachable_restrict u.2]; by_contra hne
    let wu : V(G.contractEdges γ) := ⟨G.contractProj γ u.1, contractProj_mem_vertexSet u.2⟩
    let S : Finset V(G) := Finset.univ.filter fun z : V(G) ↦ G.contractProj γ z.1 = wu.1
    have hsumS : ∑ z ∈ S, p z = 0 := by
      rw [← hp0 wu, contractMomenta_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases hz : G.contractProj γ z.1 = wu.1 <;> simp [hz]
    exact hnonex.2 S ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩, hu⟩
      ⟨v, by simp [S, wu, Ne.symm hne], hv⟩ hsumS
  · rintro ⟨-, hmass, hmom⟩
    have hm0 : ∀ e : E(G.contractEdges γ), G.contractMasses m γ e = 0 := fun e ↦ by_contra fun hne ↦
      have he : e.1 ∈ E(G) ∧ e.1 ∉ γ := by simpa [edgeSet_contractEdges] using e.2
      he.2 (hmass ⟨e.1, he.1⟩ hne)
    have hp0 : ∀ w : V(G.contractEdges γ), G.contractMomenta p γ w = 0 := fun w ↦ by
      by_cases hex : ∃ u : V(G), p u ≠ 0
      · obtain ⟨u, hu⟩ := hex
        by_cases hwu : G.contractProj γ u.1 = w.1
        · rw [contractMomenta_def]
          have hall : ∀ v : V(G),
              @ite E (G.contractProj γ v.1 = w.1) (Classical.propDecidable _) (p v) 0 = p v :=
            fun v ↦ by
              by_cases hpv : p v = 0
              · split_ifs
                · rfl
                · exact hpv.symm
              · have heq : G.contractProj γ v.1 = w.1 :=
                  ((G.contractProj_eq_iff_reachable_restrict u.2).mpr
                    (hmom u v hu hpv)).symm.trans hwu
                simp [heq]
          simp_rw [hall]; exact hnonex.1
        · rw [contractMomenta_def]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          split_ifs with hvw
          · by_contra hpv
            exact hwu (((G.contractProj_eq_iff_reachable_restrict u.2).mpr
              (hmom u v hu hpv)).trans hvw)
          · rfl
      · push Not at hex; rw [contractMomenta_def]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [hex v]
    rw [symanzikPhi_def]
    have h1 : (∑ F ∈ (G.contractEdges γ).finite_spanningTwoForestSets.toFinset,
        MvPolynomial.C ((G.contractEdges γ).twoForestMomentumSq (G.contractMomenta p γ) F) *
          ∏ e ∈ (G.contractEdges γ).coEdgeFinset F, MvPolynomial.X e) = 0 :=
      Finset.sum_eq_zero fun F _ ↦ by
        have hsq : (G.contractEdges γ).twoForestMomentumSq (G.contractMomenta p γ) F = 0 := by
          rw [twoForestMomentumSq_def]; split_ifs <;> simp [hp0]
        simp [hsq]
    have h2 : (∑ e : E(G.contractEdges γ),
        MvPolynomial.C (G.contractMasses m γ e ^ 2) * MvPolynomial.X e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by simp [hm0 e]
    rw [h1, h2, mul_zero, add_zero]

end MassMomentumSpanning

/-! ### 6. Nontrivial Witness on the 2-Edge Banana Graph -/

section BananaWitness

/-- Nontrivial witness on the 2-edge banana graph `G = Graph.banana a b Set.univ` (`a ≠ b`):
for positive edge parameters `x`, opposite Euclidean momenta `p(a) = q`, `p(b) = -q`, and
edge masses `m`,
- `G.firstBetti = 1`,
- `eval x G.symanzikPsi = x false + x true = (x false * x true) * det(L̃)`,
- `eval x (G.symanzikPhi p m) =`
  `‖q‖² * (x false * x true) + (x false + x true) * (m false² * x false + m true² * x true)`,
- and the reduced-Laplacian trace identity holds with basepoint `v₀ = b`. -/
theorem banana_symanzik_witness {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {D : ℕ}
    (q : EuclideanSpace ℝ (Fin D))
    (m : E(Graph.banana a b (Set.univ : Set Bool)) → ℝ)
    {x : E(Graph.banana a b (Set.univ : Set Bool)) → ℝ} (hx : ∀ e, 0 < x e) :
    let G : Graph α Bool := Graph.banana a b Set.univ
    let _ : Fintype V(G) :=
      @Fintype.ofFinite _ (show V(G).Finite from by
        rw [show V(G) = {a, b} by ext z; simp [G]]
        exact (Set.finite_singleton b).insert a).to_subtype
    let _ : Fintype E(G) := Fintype.ofFinite _
    let vA : V(G) := ⟨a, by simp [G]⟩
    let vB : V(G) := ⟨b, by simp [G]⟩
    let eF : E(G) := ⟨false, by simp [G]⟩
    let eT : E(G) := ⟨true, by simp [G]⟩
    let p : V(G) → EuclideanSpace ℝ (Fin D) := fun v ↦ if v = vA then q else -q
    let L := G.reducedLaplacian (G.extendInv x) vB
    let P : Matrix {v : V(G) // v ≠ vB} (Fin D) ℝ := Matrix.of fun v μ ↦ p v.1 μ
    G.firstBetti = 1 ∧
      MvPolynomial.eval x G.symanzikPsi = x eF + x eT ∧
      MvPolynomial.eval x G.symanzikPsi = (∏ e : E(G), x e) * L.det ∧
      MvPolynomial.eval x (G.symanzikPhi p m) =
        ‖q‖ ^ 2 * (x eF * x eT) + (x eF + x eT) * (m eF ^ 2 * x eF + m eT ^ 2 * x eT) ∧
      MvPolynomial.eval x (G.symanzikPhi p m) =
        MvPolynomial.eval x G.symanzikPsi *
          (Matrix.trace (Pᵀ * L⁻¹ * P) + ∑ e : E(G), x e * m e ^ 2) := by
  classical
  intro G _ _ vA vB eF eT p L P
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  have hvAB : vA ≠ vB := fun h ↦ hab (congrArg Subtype.val h)
  have heFT : eF ≠ eT := fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)
  have hVuniv : (Finset.univ : Finset V(G)) = {vA, vB} := by
    ext v
    have hv : v.1 = a ∨ v.1 = b := by simpa [G] using v.2
    rcases hv with h | h <;> simp [vA, vB, Subtype.ext_iff, h]
  have hEuniv : (Finset.univ : Finset E(G)) = {eF, eT} := by
    ext e; cases he : e.1 <;> simp [eF, eT, Subtype.ext_iff, he]
  have hp_sum : ∑ v : V(G), p v = 0 := by rw [hVuniv, Finset.sum_pair hvAB]; simp [p, hvAB.symm]
  have hST : G.spanningTreeSets = {{false}, {true}} := by
    have hVcard : V(G).ncard = 2 := by
      rw [show V(G) = {a, b} by ext z; simp [G], Set.ncard_pair hab]
    ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
      cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
    · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana a b {c} := fun c ↦ by ext <;> simp [G]
      rcases h with rfl | rfl <;> exact ⟨by simp [G],
        by rw [htr]; exact (isTree_banana_singleton hab _).connected,
        by rw [Set.ncard_singleton, hVcard]⟩
  have hbetti : G.firstBetti = 1 := by
    rw [firstBetti_eq_card_sdiff_spanningTree (T := {false}) (by rw [hST]; simp),
      show E(G) \ {false} = {true} by ext b; cases b <;> simp [G], Set.ncard_singleton]
  have h2F : G.spanningTwoForestSets = {∅} := by
    ext F; rw [mem_spanningTwoForestSets_iff_exists_spanningTree hconn, hST]
    simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨T, hT, e, heT, hF⟩ ↦ by rcases hT with rfl | rfl <;> simp_all,
      fun hF ↦ ⟨{false}, Or.inl rfl, false, rfl, by simp [hF]⟩⟩
  have hpsi : MvPolynomial.eval x G.symanzikPsi = x eF + x eT := by
    rw [eval_symanzikPsi, show G.finite_spanningTreeSets.toFinset = {{false}, {true}} by
        ext T; simp [hST],
      Finset.sum_pair (fun h ↦ by have := Set.ext_iff.mp h false; simp at this),
      show G.coEdgeFinset {false} = {eT} by
        ext e; rw [mem_coEdgeFinset]; cases he : e.1 <;> simp [eT, Subtype.ext_iff, he],
      show G.coEdgeFinset {true} = {eF} by
        ext e; rw [mem_coEdgeFinset]; cases he : e.1 <;> simp [eF, Subtype.ext_iff, he],
      Finset.prod_singleton, Finset.prod_singleton, add_comm]
  have hphi : MvPolynomial.eval x (G.symanzikPhi p m) =
      ‖q‖ ^ 2 * (x eF * x eT) + (x eF + x eT) * (m eF ^ 2 * x eF + m eT ^ 2 * x eT) := by
    rw [eval_symanzikPhi, hpsi, show G.finite_spanningTwoForestSets.toFinset = {∅} by
        ext F; simp [h2F], Finset.sum_singleton,
      show G.coEdgeFinset ∅ = {eF, eT} by
        rw [← hEuniv]; ext e; simp [mem_coEdgeFinset],
      Finset.prod_pair heFT, hEuniv, Finset.sum_pair heFT]
    have hsq : G.twoForestMomentumSq p ∅ = ‖q‖ ^ 2 := by
      rw [G.twoForestMomentumSq_eq_sum_of_mem_component hp_sum (by rw [h2F]; rfl) vA, hVuniv,
        Finset.sum_pair hvAB]
      have hnr : ¬ (G.restrict (∅ : Set Bool)).Reachable a b := fun hr ↦ by
        obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hr
        cases w with
        | nil => exact hab rfl
        | cons _ he _ => exact he.1
      change ‖(@ite (EuclideanSpace ℝ (Fin D)) ((G.restrict ∅).Reachable a a)
          (Classical.propDecidable _) (p vA) 0) +
        (@ite (EuclideanSpace ℝ (Fin D)) ((G.restrict ∅).Reachable a b)
          (Classical.propDecidable _) (p vB) 0)‖ ^ 2 = ‖q‖ ^ 2
      have ha : a ∈ V(G) := vA.2
      simp [hnr, p, ha]
    rw [hsq]
  exact ⟨hbetti, hpsi, eval_symanzikPsi_eq_mul_det_reducedLaplacian G vB hx, hphi,
    eval_symanzikPhi_eq_mul_trace_inv_reducedLaplacian G hconn vB hp_sum m hx⟩

end BananaWitness

end Graph
