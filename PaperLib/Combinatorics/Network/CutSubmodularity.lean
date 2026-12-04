/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.ApproxMinCut
public import PaperLib.Combinatorics.NowhereZeroFlow.Reduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut Counts, Posimodularity, Submodularity, and Single-Step Splitting Off

This module defines multigraph cut counts (`Graph.cutCount`) and between-set edge counts
(`Graph.betweenCount`), proves parity of cut counts in finite even multigraphs, establishes the
posimodularity identity, posimodularity inequality, and submodularity inequality for `cutCount`,
and introduces single-step loopless splitting off (`Graph.looplessSplitOff`) together with its
vertex-set, looplessness, evenness, cut-count, induced-subgraph, and between-count invariants.

## Main declarations

* `Graph.cutCount`, `Graph.cutCount_def`, `Graph.cutCount_empty`, `Graph.cutCount_vertexSet`,
  `Graph.cutCount_inter_vertexSet`, `Graph.cutCount_compl`,
  `Graph.cutCount_eq_edgeCutCapacity_one`, `Graph.even_cutCount_of_isEven`:
  cardinalities of multigraph edge cuts and their parity in finite even multigraphs.
* `Graph.betweenCount`, `Graph.betweenCount_def`, `Graph.betweenCount_comm`,
  `Graph.betweenCount_empty_left`, `Graph.betweenCount_empty_right`,
  `Graph.betweenCount_mono_left`, `Graph.betweenCount_mono_right`,
  `Graph.betweenCount_union_left`, `Graph.cutCount_eq_betweenCount`:
  between-set edge counts and their relation to cut counts.
* `Graph.cutCount_add_cutCount_eq_sdiff`, `Graph.cutCount_sdiff_add_cutCount_sdiff_le`,
  `Graph.cutCount_inter_add_cutCount_union_le`:
  posimodularity identity, posimodularity inequality, and submodularity of `cutCount`.
* `Graph.looplessSplitOff`, `Graph.looplessSplitOff_vertexSet`,
  `Graph.looplessSplitOff_loopless`, `Graph.looplessSplitOff_isEven`,
  `Graph.looplessSplitOff_cutCount_of_subset`, `Graph.looplessSplitOff_cutCount_le`,
  `Graph.looplessSplitOff_induce_eq`, `Graph.looplessSplitOff_betweenCount_ge`:
  single-step loopless splitting off and its structural and cut-counting properties.
-/

@[expose] public section

open Finset Set
open scoped Graph Sym2

universe u v

namespace Graph

/-! ### 1. Cut Counts and Parity in Even Multigraphs -/

section CutCount

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The number of edges of `G` crossing a vertex subset `A : Set α`. -/
noncomputable def cutCount (G : Graph α β) (A : Set α) : ℕ :=
  (G.edgeCut A).ncard

/-- Definitional unfolding of `Graph.cutCount`. -/
theorem cutCount_def (G : Graph α β) (A : Set α) :
    G.cutCount A = (G.edgeCut A).ncard := rfl

/-- The empty vertex set has cut count `0`. -/
@[simp]
theorem cutCount_empty (G : Graph α β) : G.cutCount ∅ = 0 := by
  have hemp : G.edgeCut ∅ = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦
      let ⟨_, _, _, hu, _⟩ := mem_edgeCut_iff.mp h
      hu
  rw [cutCount_def, hemp, Set.ncard_empty]

/-- The full vertex set `V(G)` has cut count `0`. -/
@[simp]
theorem cutCount_vertexSet (G : Graph α β) : G.cutCount V(G) = 0 := by
  have hemp : G.edgeCut V(G) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦
      let ⟨_, _, huv, _, hv⟩ := mem_edgeCut_iff.mp h
      hv huv.right_mem
  rw [cutCount_def, hemp, Set.ncard_empty]

/-- Restricting a vertex subset to `V(G)` preserves its cut count. -/
theorem cutCount_inter_vertexSet (G : Graph α β) (A : Set α) :
    G.cutCount (A ∩ V(G)) = G.cutCount A := by
  rw [cutCount_def, cutCount_def]
  congr 1
  ext e
  simp only [mem_edgeCut_iff]
  refine ⟨fun ⟨u, v, huv, ⟨huA, _⟩, hv⟩ ↦
      ⟨u, v, huv, huA, fun hvA ↦ hv ⟨hvA, huv.right_mem⟩⟩,
    fun ⟨u, v, huv, huA, hvA⟩ ↦
      ⟨u, v, huv, ⟨huA, huv.left_mem⟩, fun ⟨hvA', _⟩ ↦ hvA hvA'⟩⟩

/-- Complementing a vertex subset within `V(G)` preserves its cut count. -/
theorem cutCount_compl (G : Graph α β) (A : Set α) :
    G.cutCount (V(G) \ A) = G.cutCount A := by
  rw [cutCount_def, cutCount_def, G.edgeCut_vertexSet_diff]

/-- On a finite-edge multigraph, `cutCount` on `S : Finset V(G)` equals the unit-capacity
`edgeCutCapacity`. -/
theorem cutCount_eq_edgeCutCapacity_one [Fintype E(G)] (S : Finset V(G)) :
    G.cutCount (Subtype.val '' (S : Set V(G))) = G.edgeCutCapacity (fun _ ↦ (1 : ℕ)) S :=
  (G.edgeCutCapacity_one S).symm

/-- Every cut count in a finite even multigraph is even. -/
theorem even_cutCount_of_isEven [Finite V(G)] [Finite E(G)] (heven : G.IsEven) (A : Set α) :
    Even (G.cutCount A) := by
  classical
  have hfin : (A ∩ V(G)).Finite := (Set.toFinite V(G)).inter_of_right A
  have hsub : (hfin.toFinset : Set α) ⊆ V(G) := by
    rw [hfin.coe_toFinset]
    exact Set.inter_subset_right
  have hdeg := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hsub
  rw [hfin.coe_toFinset, ← cutCount_def, G.cutCount_inter_vertexSet A] at hdeg
  have hsum : Even (∑ x ∈ hfin.toFinset, G.degree x) :=
    Finset.sum_induction _ (fun n ↦ Even n) (fun _ _ ha hb ↦ ha.add hb) Even.zero
      fun x hx ↦ (G.isEven_iff_forall_even_degree.mp heven) x (hfin.mem_toFinset.mp hx).2
  rw [hdeg] at hsum
  exact (Nat.even_add.mp hsum).1 (even_two_mul _)

end CutCount

/-! ### 2. Between-Set Edge Counts, Posimodularity, and Submodularity -/

section BetweenAndSubmodularity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The number of edges of `G` with one endpoint in `A` and the other in `B`. -/
noncomputable def betweenCount (G : Graph α β) (A B : Set α) : ℕ :=
  {e ∈ E(G) | ∃ x ∈ A, ∃ y ∈ B, G.IsLink e x y}.ncard

/-- Definitional unfolding of `Graph.betweenCount`. -/
theorem betweenCount_def (G : Graph α β) (A B : Set α) :
    G.betweenCount A B = {e ∈ E(G) | ∃ x ∈ A, ∃ y ∈ B, G.IsLink e x y}.ncard := rfl

/-- Symmetry of `Graph.betweenCount` in its two vertex-subset arguments. -/
theorem betweenCount_comm (G : Graph α β) (A B : Set α) :
    G.betweenCount A B = G.betweenCount B A := by
  rw [betweenCount_def, betweenCount_def]
  congr 1
  ext e
  simp only [Set.mem_sep_iff, and_congr_right_iff]
  intro _
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h.symm⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩

/-- There are no edges between `∅` and any vertex subset `B`. -/
@[simp]
theorem betweenCount_empty_left (G : Graph α β) (B : Set α) :
    G.betweenCount ∅ B = 0 := by
  have hemp : {e ∈ E(G) | ∃ x ∈ (∅ : Set α), ∃ y ∈ B, G.IsLink e x y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, x, hx, _⟩ ↦ hx
  rw [betweenCount_def, hemp, Set.ncard_empty]

/-- There are no edges between any vertex subset `A` and `∅`. -/
@[simp]
theorem betweenCount_empty_right (G : Graph α β) (A : Set α) :
    G.betweenCount A ∅ = 0 := by
  rw [G.betweenCount_comm A ∅, G.betweenCount_empty_left]

/-- Monotonicity of `Graph.betweenCount` in its first argument on finite-edge multigraphs. -/
theorem betweenCount_mono_left [Finite E(G)] {A₁ A₂ : Set α} (hA : A₁ ⊆ A₂) (B : Set α) :
    G.betweenCount A₁ B ≤ G.betweenCount A₂ B := by
  rw [betweenCount_def, betweenCount_def]
  exact Set.ncard_le_ncard (fun e ⟨he, x, hx, y, hy, h⟩ ↦ ⟨he, x, hA hx, y, hy, h⟩)
    ((Set.toFinite E(G)).subset fun _ h ↦ h.1)

/-- Monotonicity of `Graph.betweenCount` in its second argument on finite-edge multigraphs. -/
theorem betweenCount_mono_right [Finite E(G)] (A : Set α) {B₁ B₂ : Set α} (hB : B₁ ⊆ B₂) :
    G.betweenCount A B₁ ≤ G.betweenCount A B₂ := by
  rw [G.betweenCount_comm A B₁, G.betweenCount_comm A B₂]
  exact G.betweenCount_mono_left hB A

/-- Additivity of `Graph.betweenCount` over disjoint unions on the left when disjoint from `C`. -/
theorem betweenCount_union_left [Finite E(G)] {A B C : Set α}
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C) :
    G.betweenCount (A ∪ B) C = G.betweenCount A C + G.betweenCount B C := by
  rw [betweenCount_def, betweenCount_def, betweenCount_def]
  have hunion : {e ∈ E(G) | ∃ x ∈ A ∪ B, ∃ y ∈ C, G.IsLink e x y} =
      {e ∈ E(G) | ∃ x ∈ A, ∃ y ∈ C, G.IsLink e x y} ∪
        {e ∈ E(G) | ∃ x ∈ B, ∃ y ∈ C, G.IsLink e x y} := by
    ext e
    simp only [Set.mem_sep_iff, Set.mem_union]
    refine ⟨fun ⟨he, x, hx, y, hy, h⟩ ↦
        hx.elim (fun hxA ↦ .inl ⟨he, x, hxA, y, hy, h⟩)
          (fun hxB ↦ .inr ⟨he, x, hxB, y, hy, h⟩),
      fun h ↦ h.elim (fun ⟨he, x, hx, y, hy, h⟩ ↦ ⟨he, x, .inl hx, y, hy, h⟩)
        (fun ⟨he, x, hx, y, hy, h⟩ ↦ ⟨he, x, .inr hx, y, hy, h⟩)⟩
  have hdisj : Disjoint {e ∈ E(G) | ∃ x ∈ A, ∃ y ∈ C, G.IsLink e x y}
      {e ∈ E(G) | ∃ x ∈ B, ∃ y ∈ C, G.IsLink e x y} := by
    rw [Set.disjoint_left]
    rintro e ⟨_, x₁, hx₁, y₁, _, h₁⟩ ⟨_, x₂, hx₂, y₂, hy₂, h₂⟩
    rcases h₁.left_eq_or_eq h₂ with rfl | rfl
    · exact hAB.notMem_of_mem_left hx₁ hx₂
    · exact hABC.notMem_of_mem_left (.inl hx₁) hy₂
  rw [hunion]
  exact Set.ncard_union_eq hdisj
    ((Set.toFinite E(G)).subset fun _ h ↦ h.1) ((Set.toFinite E(G)).subset fun _ h ↦ h.1)

/-- Additivity of `Graph.betweenCount` over disjoint unions on the right when disjoint from `A`. -/
theorem betweenCount_union_right [Finite E(G)] {A B C : Set α}
    (hBC : Disjoint B C) (hABC : Disjoint A (B ∪ C)) :
    G.betweenCount A (B ∪ C) = G.betweenCount A B + G.betweenCount A C := by
  rw [G.betweenCount_comm A (B ∪ C), G.betweenCount_comm A B, G.betweenCount_comm A C]
  exact G.betweenCount_union_left hBC hABC.symm

/-- On a finite-edge multigraph, the cut count of `A` equals `G.betweenCount A (V(G) \ A)`. -/
theorem cutCount_eq_betweenCount [Finite E(G)] (A : Set α) :
    G.cutCount A = G.betweenCount A (V(G) \ A) := by
  let _ := ‹Finite E(G)›
  rw [cutCount_def, betweenCount_def]
  congr 1
  ext e
  simp only [mem_edgeCut_iff, Set.mem_sep_iff, Set.mem_sdiff]
  refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨huv.edge_mem, u, hu, v, ⟨huv.right_mem, hv⟩, huv⟩,
    fun ⟨_, x, hx, y, ⟨_, hy⟩, hxy⟩ ↦ ⟨x, y, hxy, hx, hy⟩⟩

/-- Exact posimodularity identity for `Graph.cutCount` on subsets of `V(G)`:
`G.cutCount A + G.cutCount B =
  G.cutCount (A \ B) + G.cutCount (B \ A) + 2 * G.betweenCount (A ∩ B) (V(G) \ (A ∪ B))`. -/
theorem cutCount_add_cutCount_eq_sdiff [Finite E(G)] {A B : Set α}
    (hA : A ⊆ V(G)) (hB : B ⊆ V(G)) :
    G.cutCount A + G.cutCount B =
      G.cutCount (A \ B) + G.cutCount (B \ A) + 2 * G.betweenCount (A ∩ B) (V(G) \ (A ∪ B)) := by
  let X₁ : Set α := A \ B
  let X₂ : Set α := B \ A
  let X₃ : Set α := A ∩ B
  let X₄ : Set α := V(G) \ (A ∪ B)
  have hA_eq : A = X₁ ∪ X₃ := by
    ext x; simp only [X₁, X₃, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hB_eq : B = X₂ ∪ X₃ := by
    ext x; simp only [X₂, X₃, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hcA_eq : V(G) \ A = X₂ ∪ X₄ := by
    ext x; simp only [X₂, X₄, Set.mem_sdiff, Set.mem_union]
    refine ⟨fun ⟨hxV, hxA⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxB : x ∈ B
      · exact .inl ⟨hxB, hxA⟩
      · exact .inr ⟨hxV, fun h ↦ h.elim hxA hxB⟩
    · exact h.elim (fun ⟨hxB, hxA⟩ ↦ ⟨hB hxB, hxA⟩)
        (fun ⟨hxV, hxAB⟩ ↦ ⟨hxV, fun hxA ↦ hxAB (.inl hxA)⟩)
  have hcB_eq : V(G) \ B = X₁ ∪ X₄ := by
    ext x; simp only [X₁, X₄, Set.mem_sdiff, Set.mem_union]
    refine ⟨fun ⟨hxV, hxB⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxA : x ∈ A
      · exact .inl ⟨hxA, hxB⟩
      · exact .inr ⟨hxV, fun h ↦ h.elim hxA hxB⟩
    · exact h.elim (fun ⟨hxA, hxB⟩ ↦ ⟨hA hxA, hxB⟩)
        (fun ⟨hxV, hxAB⟩ ↦ ⟨hxV, fun hxB ↦ hxAB (.inr hxB)⟩)
  have hc1_eq : V(G) \ X₁ = X₂ ∪ (X₃ ∪ X₄) := by
    ext x; simp only [X₁, X₂, X₃, X₄, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun ⟨hxV, hx1⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxB : x ∈ B
      · by_cases hxA : x ∈ A
        exacts [.inr (.inl ⟨hxA, hxB⟩), .inl ⟨hxB, hxA⟩]
      · exact .inr (.inr ⟨hxV, fun h ↦ h.elim (fun hxA ↦ hx1 ⟨hxA, hxB⟩) hxB⟩)
    · rcases h with ⟨hxB, hxA⟩ | ⟨hxA, hxB⟩ | ⟨hxV, hxAB⟩
      · exact ⟨hB hxB, fun ⟨hxA', _⟩ ↦ hxA hxA'⟩
      · exact ⟨hA hxA, fun ⟨_, hxB'⟩ ↦ hxB' hxB⟩
      · exact ⟨hxV, fun ⟨hxA, _⟩ ↦ hxAB (.inl hxA)⟩
  have hc2_eq : V(G) \ X₂ = X₁ ∪ (X₃ ∪ X₄) := by
    ext x; simp only [X₁, X₂, X₃, X₄, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun ⟨hxV, hx2⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxA : x ∈ A
      · by_cases hxB : x ∈ B
        exacts [.inr (.inl ⟨hxA, hxB⟩), .inl ⟨hxA, hxB⟩]
      · exact .inr (.inr ⟨hxV, fun h ↦ h.elim hxA (fun hxB ↦ hx2 ⟨hxB, hxA⟩)⟩)
    · rcases h with ⟨hxA, hxB⟩ | ⟨hxA, hxB⟩ | ⟨hxV, hxAB⟩
      · exact ⟨hA hxA, fun ⟨hxB', _⟩ ↦ hxB hxB'⟩
      · exact ⟨hA hxA, fun ⟨_, hxA'⟩ ↦ hxA' hxA⟩
      · exact ⟨hxV, fun ⟨hxB, _⟩ ↦ hxAB (.inr hxB)⟩
  have hd : ∀ S T : Set α, (∀ x, ¬(x ∈ S ∧ x ∈ T)) → Disjoint S T :=
    fun S T hST ↦ Set.disjoint_left.mpr fun x hxS hxT ↦ hST x ⟨hxS, hxT⟩
  have hcA : G.cutCount A =
      G.betweenCount X₁ X₂ + G.betweenCount X₁ X₄ +
        (G.betweenCount X₃ X₂ + G.betweenCount X₃ X₄) := by
    rw [G.cutCount_eq_betweenCount A, hcA_eq, hA_eq,
      G.betweenCount_union_left (hd _ _ fun x ↦ by simp [X₁, X₃]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₂, X₃, X₄]; tauto),
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₂, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₂, X₄]; tauto),
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₂, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₂, X₃, X₄]; tauto)]
  have hcB : G.cutCount B =
      G.betweenCount X₂ X₁ + G.betweenCount X₂ X₄ +
        (G.betweenCount X₃ X₁ + G.betweenCount X₃ X₄) := by
    rw [G.cutCount_eq_betweenCount B, hcB_eq, hB_eq,
      G.betweenCount_union_left (hd _ _ fun x ↦ by simp [X₂, X₃]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₂, X₃, X₄]; tauto),
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₁, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₂, X₄]; tauto),
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₁, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₃, X₄]; tauto)]
  have hc1 : G.cutCount (A \ B) =
      G.betweenCount X₁ X₂ + (G.betweenCount X₁ X₃ + G.betweenCount X₁ X₄) := by
    change G.cutCount X₁ = _
    rw [G.cutCount_eq_betweenCount X₁, hc1_eq,
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₂, X₃, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₂, X₃, X₄]; tauto),
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₃, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₃, X₄]; tauto)]
  have hc2 : G.cutCount (B \ A) =
      G.betweenCount X₂ X₁ + (G.betweenCount X₂ X₃ + G.betweenCount X₂ X₄) := by
    change G.cutCount X₂ = _
    rw [G.cutCount_eq_betweenCount X₂, hc2_eq,
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₁, X₃, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₁, X₂, X₃, X₄]; tauto),
      G.betweenCount_union_right (hd _ _ fun x ↦ by simp [X₃, X₄]; tauto)
        (hd _ _ fun x ↦ by simp [X₂, X₃, X₄]; tauto)]
  rw [hcA, hcB, hc1, hc2, G.betweenCount_comm X₃ X₂, G.betweenCount_comm X₃ X₁]
  change _ = _ + _ + 2 * G.betweenCount X₃ X₄
  ring

/-- Posimodularity of `Graph.cutCount` on finite-edge multigraphs:
`G.cutCount (A \ B) + G.cutCount (B \ A) ≤ G.cutCount A + G.cutCount B`. -/
theorem cutCount_sdiff_add_cutCount_sdiff_le [Finite E(G)] (A B : Set α) :
    G.cutCount (A \ B) + G.cutCount (B \ A) ≤ G.cutCount A + G.cutCount B := by
  have h1 : (A \ B) ∩ V(G) = (A ∩ V(G)) \ (B ∩ V(G)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have h2 : (B \ A) ∩ V(G) = (B ∩ V(G)) \ (A ∩ V(G)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [← G.cutCount_inter_vertexSet (A \ B), ← G.cutCount_inter_vertexSet (B \ A),
    ← G.cutCount_inter_vertexSet A, ← G.cutCount_inter_vertexSet B, h1, h2,
    G.cutCount_add_cutCount_eq_sdiff Set.inter_subset_right Set.inter_subset_right]
  exact Nat.le_add_right _ _

/-- Submodularity of `Graph.cutCount` on finite-edge multigraphs:
`G.cutCount (A ∩ B) + G.cutCount (A ∪ B) ≤ G.cutCount A + G.cutCount B`. -/
theorem cutCount_inter_add_cutCount_union_le [Finite E(G)] (A B : Set α) :
    G.cutCount (A ∩ B) + G.cutCount (A ∪ B) ≤ G.cutCount A + G.cutCount B := by
  have h1 : (A ∩ B) ∩ V(G) = (A ∩ V(G)) \ (V(G) \ (B ∩ V(G))) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have h2 : V(G) \ ((A ∪ B) ∩ V(G)) = (V(G) \ (B ∩ V(G))) \ (A ∩ V(G)) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]; tauto
  rw [← G.cutCount_inter_vertexSet (A ∩ B), ← G.cutCount_inter_vertexSet (A ∪ B),
    ← G.cutCount_compl ((A ∪ B) ∩ V(G)), h1, h2]
  refine (G.cutCount_sdiff_add_cutCount_sdiff_le (A ∩ V(G)) (V(G) \ (B ∩ V(G)))).trans_eq ?_
  rw [G.cutCount_compl, G.cutCount_inter_vertexSet A, G.cutCount_inter_vertexSet B]

end BetweenAndSubmodularity

/-! ### 3. Single-Step Loopless Splitting Off -/

section LooplessSplitOff

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Single-step loopless splitting off of two distinct edges `e₁` (linking `u` and `x`) and `e₂`
(linking `x` and `v`) at `x`: if `u = v`, both edges are deleted so no loop is created;
otherwise `e₁` is replaced by an edge linking `u` and `v` and `e₂` is removed. -/
noncomputable def looplessSplitOff (G : Graph α β) (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) : Graph α β :=
  let _ := Classical.propDecidable (u = v)
  if u = v then G.deleteEdges {e₁, e₂} else G.splitOff x u v e₁ e₂ h₁ h₂ hne

/-- Definitional unfolding of `Graph.looplessSplitOff`. -/
theorem looplessSplitOff_def (G : Graph α β) (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) [Decidable (u = v)] :
    G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne =
      if u = v then G.deleteEdges {e₁, e₂} else G.splitOff x u v e₁ e₂ h₁ h₂ hne := by
  dsimp only [looplessSplitOff]
  by_cases huv : u = v <;> simp [huv]

/-- Single-step loopless splitting off preserves the vertex set `V(G)`. -/
@[simp]
theorem looplessSplitOff_vertexSet (G : Graph α β) (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) :
    V(G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne) = V(G) := by
  classical
  rw [looplessSplitOff_def]
  split_ifs <;> simp

/-- Edge set of `G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne`. -/
theorem looplessSplitOff_edgeSet (G : Graph α β) (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) [Decidable (u = v)] :
    E(G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne) =
      if u = v then E(G) \ {e₁, e₂} else E(G) \ {e₂} := by
  rw [looplessSplitOff_def]
  split_ifs <;> simp

/-- Incidence-link characterization for `Graph.looplessSplitOff`. -/
@[simp, grind =]
theorem looplessSplitOff_isLink_iff (G : Graph α β) (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) (e : β) (a b : α) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).IsLink e a b ↔
      (u ≠ v ∧ e = e₁ ∧ s(a, b) = s(u, v)) ∨ (e ≠ e₁ ∧ e ≠ e₂ ∧ G.IsLink e a b) := by
  classical
  rw [looplessSplitOff_def]
  split_ifs with huv
  · rw [G.deleteEdges_isLink]
    simp only [huv, ne_eq, not_true_eq_false, false_and, false_or,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  · rw [G.splitOff_isLink_iff]
    simp [huv]

/-- Single-step loopless splitting off preserves looplessness. -/
theorem looplessSplitOff_loopless [G.Loopless] (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).Loopless := by
  rw [loopless_iff_forall_ne_of_adj]
  rintro a b ⟨e, hab⟩
  rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e a b).mp hab with
    ⟨huv, _, hs⟩ | ⟨_, _, hl⟩
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [huv, huv.symm]
  · exact hl.adj.ne

/-- Single-step loopless splitting off in a finite loopless even multigraph yields an even
multigraph. -/
theorem looplessSplitOff_isEven [G.Loopless] [Finite E(G)] (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) (heven : G.IsEven) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).IsEven := by
  classical
  rw [looplessSplitOff_def]
  split_ifs with huv
  · subst huv
    let G' := G.deleteEdges {e₁, e₂}
    have _ : Finite E(G') :=
      ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono).to_subtype
    rw [G'.isEven_iff_forall_even_degree]
    intro z hz
    have hdeg := G.degree_deleteEdges_add_ncard_inter {e₁, e₂} (G.finite_incidenceSet z)
    have hloop : G.loopSet z ∩ {e₁, e₂} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e ⟨he, _⟩ ↦ G.not_isLoopAt e z he
    rw [hloop, Set.ncard_empty, add_zero] at hdeg
    have hz_even : Even (G.degree z) :=
      (G.isEven_iff_forall_even_degree.mp heven) z hz
    rcases hz_even with ⟨k, hk⟩
    have hle2 : (G.incidenceSet z ∩ {e₁, e₂}).ncard = 2 ∨
        (G.incidenceSet z ∩ {e₁, e₂}).ncard = 0 := by
      by_cases hzx : z = x
      · subst hzx
        have hinter : G.incidenceSet z ∩ {e₁, e₂} = {e₁, e₂} :=
          Set.inter_eq_right.mpr fun e he ↦
            he.elim (fun h ↦ h ▸ h₁.inc_right) (fun h ↦ h ▸ h₂.inc_left)
        rw [hinter, Set.ncard_pair hne]
        exact .inl rfl
      · by_cases hzu : z = u
        · subst hzu
          have hinter : G.incidenceSet z ∩ {e₁, e₂} = {e₁, e₂} :=
            Set.inter_eq_right.mpr fun e he ↦
              he.elim (fun h ↦ h ▸ h₁.inc_left) (fun h ↦ h ▸ h₂.inc_right)
          rw [hinter, Set.ncard_pair hne]
          exact .inl rfl
        · have hinter : G.incidenceSet z ∩ {e₁, e₂} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun e ⟨hinc, he⟩ ↦ ?_
            rcases he with rfl | rfl
            · exact (hinc.eq_or_eq_of_isLink h₁).elim hzu hzx
            · exact (hinc.eq_or_eq_of_isLink h₂).elim hzx hzu
          rw [hinter, Set.ncard_empty]
          exact .inr rfl
    rcases hle2 with h2 | h0
    · exact ⟨k - 1, by dsimp only [G']; omega⟩
    · exact ⟨k, by dsimp only [G']; omega⟩
  · exact G.splitOff_isEven x u v e₁ e₂ h₁ h₂ hne heven

/-- Effect of single-step loopless splitting off at `x` on the cut count of a vertex subset `A`
with `x ∉ A`: if `u ∈ A ∧ v ∈ A`, the cut count decreases by `2`; otherwise it is unchanged. -/
theorem looplessSplitOff_cutCount_of_subset [G.Loopless] [Finite E(G)] (x u v : α)
    (e₁ e₂ : β) (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂)
    {A : Set α} (hx : x ∉ A) :
    (u ∈ A ∧ v ∈ A →
      (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).cutCount A + 2 = G.cutCount A) ∧
    (¬(u ∈ A ∧ v ∈ A) →
      (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).cutCount A = G.cutCount A) := by
  let _ := ‹G.Loopless›
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  have hother : ∀ e, e ≠ e₁ → e ≠ e₂ → (e ∈ G'.edgeCut A ↔ e ∈ G.edgeCut A) := by
    intro e he1 he2
    simp only [mem_edgeCut_iff, G']
    simp_rw [G.looplessSplitOff_isLink_iff]
    simp [he1, he2]
  have he2_notMem : e₂ ∉ G'.edgeCut A := by
    intro h
    obtain ⟨a, b, hab, _⟩ := mem_edgeCut_iff.mp h
    rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e₂ a b).mp hab with
      ⟨_, he21, _⟩ | ⟨_, he22, _⟩
    exacts [hne he21.symm, he22 rfl]
  have he1_G_iff : e₁ ∈ G.edgeCut A ↔ u ∈ A := by
    rw [h₁.mem_edgeCut_iff]
    tauto
  have he2_G_iff : e₂ ∈ G.edgeCut A ↔ v ∈ A := by
    rw [h₂.mem_edgeCut_iff]
    tauto
  have he1_G'_iff : e₁ ∈ G'.edgeCut A ↔ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
    by_cases huv : u = v
    · subst huv
      refine iff_of_false (fun h ↦ ?_) (by tauto)
      obtain ⟨a, b, hab, _⟩ := mem_edgeCut_iff.mp h
      rcases (G.looplessSplitOff_isLink_iff x u u e₁ e₂ h₁ h₂ hne e₁ a b).mp hab with
        ⟨hnu, _⟩ | ⟨he11, _⟩
      exacts [hnu rfl, he11 rfl]
    · have hlink : G'.IsLink e₁ u v :=
        (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e₁ u v).mpr (.inl ⟨huv, rfl, rfl⟩)
      exact hlink.mem_edgeCut_iff
  have hfin : (G.edgeCut A).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hcut_eq : G'.edgeCut A = G.edgeCut A \ {e₁, e₂} := by
      ext e
      by_cases he1 : e = e₁
      · subst he1
        simp only [Set.mem_sdiff, Set.mem_insert_iff, true_or, not_true_eq_false, and_false,
          iff_false]
        rw [he1_G'_iff]
        tauto
      · by_cases he2 : e = e₂
        · subst he2
          simp [he2_notMem]
        · simp [hother e he1 he2, he1, he2]
    have hsub : ({e₁, e₂} : Set β) ⊆ G.edgeCut A := fun e he ↦
      he.elim (fun h ↦ h ▸ he1_G_iff.mpr hu) (fun h ↦ h ▸ he2_G_iff.mpr hv)
    rw [cutCount_def, cutCount_def, hcut_eq, ← Set.ncard_pair hne]
    exact Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  · by_cases hv : v ∈ A
    · have hu : u ∉ A := fun hu ↦ hnot ⟨hu, hv⟩
      have hcut_eq : G'.edgeCut A = insert e₁ (G.edgeCut A \ {e₂}) := by
        ext e
        by_cases he1 : e = e₁
        · subst he1
          simp only [Set.mem_insert_iff, true_or, iff_true]
          exact he1_G'_iff.mpr (.inr ⟨hv, hu⟩)
        · by_cases he2 : e = e₂
          · subst he2
            simp [he2_notMem, he2_G_iff, hne.symm]
          · simp [he1, he2, hother e he1 he2]
      have he1_notMem : e₁ ∉ G.edgeCut A \ {e₂} := fun h ↦ hu (he1_G_iff.mp h.1)
      rw [cutCount_def, cutCount_def, hcut_eq,
        Set.ncard_insert_of_notMem he1_notMem hfin.sdiff]
      exact Set.ncard_sdiff_singleton_add_one (he2_G_iff.mpr hv) hfin
    · have hcut_eq : G'.edgeCut A = G.edgeCut A := by
        ext e
        by_cases he1 : e = e₁
        · subst he1
          rw [he1_G'_iff, he1_G_iff]
          tauto
        · by_cases he2 : e = e₂
          · subst he2
            simp [he2_notMem, he2_G_iff, hv]
          · exact hother e he1 he2
      rw [cutCount_def, cutCount_def, hcut_eq]

/-- Splitting off two edges at `x` in a finite loopless multigraph does not increase the cut
count of any vertex subset `A : Set α`. -/
theorem looplessSplitOff_cutCount_le [G.Loopless] [Finite E(G)] (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂) (A : Set α) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).cutCount A ≤ G.cutCount A := by
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  have hle_of_notMem : ∀ B : Set α, x ∉ B → G'.cutCount B ≤ G.cutCount B := by
    intro B hxB
    obtain ⟨h1, h2⟩ := G.looplessSplitOff_cutCount_of_subset x u v e₁ e₂ h₁ h₂ hne hxB
    by_cases huv : u ∈ B ∧ v ∈ B
    · exact Nat.le.intro (h1 huv)
    · exact (h2 huv).le
  by_cases hx : x ∈ A
  · rw [← G'.cutCount_compl A, ← G.cutCount_compl A,
      G.looplessSplitOff_vertexSet x u v e₁ e₂ h₁ h₂ hne]
    exact hle_of_notMem (V(G) \ A) fun h ↦ h.2 hx
  · exact hle_of_notMem A hx

/-- Single-step loopless splitting off at `x` preserves the induced subgraph on any vertex set `S`
avoiding `x` and at least one of `u, v`. -/
theorem looplessSplitOff_induce_eq (G : Graph α β) (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂)
    {S : Set α} (hx : x ∉ S) (huv : u ∉ S ∨ v ∉ S) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).induce S = G.induce S := by
  refine Graph.ext rfl fun e a b ↦ ?_
  simp only [induce_isLink, G.looplessSplitOff_isLink_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨_, _, hs⟩ | ⟨_, _, hl⟩), ha, hb⟩
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exact ⟨hl, ha, hb⟩
  · rintro ⟨hl, ha, hb⟩
    refine ⟨.inr ⟨?_, ?_, hl⟩, ha, hb⟩
    · rintro rfl
      rcases h₁.right_eq_or_eq hl with rfl | rfl <;> exact hx ‹_›
    · rintro rfl
      rcases h₂.left_eq_or_eq hl with rfl | rfl <;> exact hx ‹_›

/-- Single-step loopless splitting off at `x` does not decrease `betweenCount A B` whenever
`x ∉ A` and `x ∉ B`. -/
theorem looplessSplitOff_betweenCount_ge [Finite E(G)] (x u v : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v) (hne : e₁ ≠ e₂)
    {A B : Set α} (hxA : x ∉ A) (hxB : x ∉ B) :
    G.betweenCount A B ≤ (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).betweenCount A B := by
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  have hsubE : E(G') ⊆ E(G) := by
    classical
    rw [G.looplessSplitOff_edgeSet x u v e₁ e₂ h₁ h₂ hne]
    split_ifs <;> exact Set.sdiff_subset
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset hsubE).to_subtype
  rw [betweenCount_def, betweenCount_def]
  refine Set.ncard_le_ncard ?_ ((Set.toFinite E(G')).subset fun _ h ↦ h.1)
  rintro e ⟨_, a, ha, b, hb, hab⟩
  have he1 : e ≠ e₁ := by
    rintro rfl
    rcases h₁.right_eq_or_eq hab with rfl | rfl
    exacts [hxA ha, hxB hb]
  have he2 : e ≠ e₂ := by
    rintro rfl
    rcases h₂.left_eq_or_eq hab with rfl | rfl
    exacts [hxA ha, hxB hb]
  have hab' : G'.IsLink e a b :=
    (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e a b).mpr (.inr ⟨he1, he2, hab⟩)
  exact ⟨hab'.edge_mem, a, ha, b, hb, hab'⟩

end LooplessSplitOff

end Graph
