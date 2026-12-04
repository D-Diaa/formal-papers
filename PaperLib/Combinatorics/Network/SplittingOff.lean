/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.CutSubmodularity
public import PaperLib.Combinatorics.Network.TreePackingCuts
public import Mathlib.Combinatorics.Graph.Delete

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász's Splitting-Off Theorem and Refined Splitting Off in Even Multigraphs

This module develops local minimum cut values (`Graph.localMinCut`) for finite multigraphs,
proves Lovász's admissible splitting-off pair theorem via submodularity and strict posimodularity
of `x`-tight vertex subsets (`Graph.IsXTight`), and establishes the refined splitting-off theorem
(`Graph.exists_refinedSplitOff` and `Graph.exists_refinedSplitOff_connected`) eliminating a vertex
`x` in a finite loopless even multigraph while preserving all pairwise local minimum cuts,
pairwise local edge reachabilities, global connectivity, global minimum cut value, and the induced
subgraph on a vertex subset `S ⊆ V(G) \ {x}` satisfying `2 * G.betweenCount {x} S < G.cutCount {x}`.

## Main declarations

* `Graph.localMinCut`, `Graph.localMinCut_def`, `Graph.localMinCut_self`, `Graph.localMinCut_comm`,
  `Graph.localMinCut_le_cutCount`, `Graph.exists_cut_eq_localMinCut`,
  `Graph.even_localMinCut_of_isEven`, `Graph.localMinCut_eq_edgeReachability`,
  `Graph.minCutValue_le_localMinCut`, `Graph.connected_iff_forall_one_le_localMinCut`:
  unit-capacity local minimum cut values and their bridge to `Graph.edgeReachability` and
  `Graph.minCutValue`.
* `Graph.IsXTight`, `Graph.isXTight_def`, `Graph.IsXTight.two_mul_betweenCount_le`,
  `Graph.IsXTight.union_of_mem`, `Graph.looplessSplitOff_localMinCut_le`,
  `Graph.looplessSplitOff_cutCount_singleton_self`,
  `Graph.looplessSplitOff_betweenCount_singleton_self`,
  `Graph.looplessSplitOff_betweenCount_singleton_zero`,
  `Graph.exists_looplessSplitOff_localMinCut_eq`,
  `Graph.exists_looplessSplitOff_outside_localMinCut_eq`:
  `x`-tight sets, uncrossing, single-step cut invariants, and Lovász's admissible pair theorem.
* `Graph.exists_refinedSplitOff`, `Graph.exists_completeSplitOff_empty`,
  `Graph.exists_refinedSplitOff_connected`:
  complete vertex elimination by iterated loopless splitting off preserving pairwise local minimum
  cuts, pairwise edge reachability, global minimum cut lower bounds, and `G.induce S`.
* `Graph.complete_fin_five_refinedSplitOff_witness`, `Graph.banana_fin_two_sharpness`,
  `Graph.complete_fin_four_not_isEven_sharpness`,
  `Graph.complete_fin_five_betweenCount_sharpness`:
  positive witness on `K_5` and sharpness witnesses on a 2-vertex banana, `K_4`, and `K_5`.
-/

open Finset Set
open scoped Graph Sym2

universe u v

namespace Graph

/-! ### 1. Local Minimum Cut Value -/

section LocalMinCut

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The unit-capacity local minimum cut value `λ_G(a, b)` between distinct actual vertices
`a, b ∈ V(G)` of a finite multigraph `G`, and `0` when `G` is infinite or `a = b` or either
vertex lies outside `V(G)`. -/
@[expose] public noncomputable def localMinCut (G : Graph α β) (a b : α) : ℕ :=
  let _ := Classical.propDecidable
  if h : Finite V(G) ∧ Finite E(G) ∧ a ∈ V(G) ∧ b ∈ V(G) ∧ a ≠ b then
    have _ : Finite V(G) := h.1
    have _ : Finite E(G) := h.2.1
    let _ : Fintype E(G) := Fintype.ofFinite E(G)
    TauCeti.TerminalCut.pairMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ))
      ⟨a, h.2.2.1⟩ ⟨b, h.2.2.2.1⟩
  else 0

/-- Defining characterization of `Graph.localMinCut` on distinct actual vertices of a finite
multigraph. -/
public theorem localMinCut_def [Finite V(G)] [Fintype E(G)] {a b : α}
    (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hab : a ≠ b) :
    G.localMinCut a b =
      TauCeti.TerminalCut.pairMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ))
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  have _ : Finite E(G) := Finite.of_fintype E(G)
  have h : Finite V(G) ∧ Finite E(G) ∧ a ∈ V(G) ∧ b ∈ V(G) ∧ a ≠ b :=
    ⟨‹_›, ‹_›, ha, hb, hab⟩
  have hcap : ∀ instF : Fintype E(G),
      @Graph.edgeCutCapacity α β ℕ G instF _ (fun _ ↦ (1 : ℕ)) =
        G.edgeCutCapacity (fun _ ↦ (1 : ℕ)) := fun instF ↦ by
    ext S; simp only [edgeCutCapacity_one]
  rw [localMinCut, dite_eq_left h]
  dsimp only
  rw [hcap]
  congr!

/-- The local minimum cut value between a vertex and itself is `0`. -/
@[simp]
public theorem localMinCut_self (G : Graph α β) (a : α) : G.localMinCut a a = 0 := by
  classical
  rw [localMinCut]; split_ifs with h
  · exact absurd rfl h.2.2.2.2
  · rfl

/-- Every cut separating `a` from `b` has cut count at least `G.localMinCut a b`. -/
public theorem localMinCut_le_cutCount [Finite V(G)] [Finite E(G)] {a b : α} {A : Set α}
    (ha : a ∈ A) (hb : b ∉ A) : G.localMinCut a b ≤ G.cutCount A := by
  classical
  by_cases haV : a ∈ V(G)
  · by_cases hbV : b ∈ V(G)
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      let _ : Fintype V(G) := Fintype.ofFinite V(G)
      let _ : Fintype E(G) := Fintype.ofFinite E(G)
      rw [G.localMinCut_def haV hbV hab]
      let S : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ v.1 ∈ A
      have haS : (⟨a, haV⟩ : V(G)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hbS : (⟨b, hbV⟩ : V(G)) ∉ S := fun hmem ↦ hb (Finset.mem_filter.mp hmem).2
      have hle := TauCeti.TerminalCut.pairMinimumValue_le
        (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) haS hbS
      have himg : Subtype.val '' (S : Set V(G)) = A ∩ V(G) := by
        ext x
        constructor
        · rintro ⟨⟨v, hvV⟩, hvS, rfl⟩
          exact ⟨(Finset.mem_filter.mp hvS).2, hvV⟩
        · rintro ⟨hxA, hxV⟩
          exact ⟨⟨x, hxV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
      rwa [← G.cutCount_eq_edgeCutCapacity_one S, himg, G.cutCount_inter_vertexSet A] at hle
    · rw [localMinCut]; split_ifs with h
      · exact absurd h.2.2.2.1 hbV
      · exact Nat.zero_le _
  · rw [localMinCut]; split_ifs with h
    · exact absurd h.2.2.1 haV
    · exact Nat.zero_le _

/-- Distinct actual vertices `a, b ∈ V(G)` of a finite multigraph admit a vertex subset
`A ⊆ V(G)` separating `a` from `b` with `G.cutCount A = G.localMinCut a b`. -/
public theorem exists_cut_eq_localMinCut [Finite V(G)] [Finite E(G)] {a b : α}
    (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hab : a ≠ b) :
    ∃ A ⊆ V(G), a ∈ A ∧ b ∉ A ∧ G.cutCount A = G.localMinCut a b := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hab' : (⟨a, ha⟩ : V(G)) ≠ ⟨b, hb⟩ := fun h ↦ hab (Subtype.ext_iff.mp h)
  obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum (G.edgeCutCapacity fun _ ↦ (1 : ℕ))
    (Finset.disjoint_singleton.mpr hab')
  obtain ⟨haS, hbS⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
  refine ⟨Subtype.val '' (S : Set V(G)), Subtype.coe_image_subset V(G) S,
    ⟨⟨a, ha⟩, haS, rfl⟩, fun ⟨w, hwS, hwb⟩ ↦ hbS ((Subtype.ext hwb : w = ⟨b, hb⟩) ▸ hwS), ?_⟩
  rw [G.cutCount_eq_edgeCutCapacity_one S, ← hS.pairMinimumValue_eq, G.localMinCut_def ha hb hab]

/-- Symmetry of `Graph.localMinCut`. -/
public theorem localMinCut_comm (G : Graph α β) (a b : α) :
    G.localMinCut a b = G.localMinCut b a := by
  classical
  by_cases h : Finite V(G) ∧ Finite E(G) ∧ a ∈ V(G) ∧ b ∈ V(G) ∧ a ≠ b
  · rcases h with ⟨hV, hE, ha, hb, hab⟩
    have hle1 : G.localMinCut b a ≤ G.localMinCut a b := by
      obtain ⟨A, _, haA, hbA, hcard⟩ := G.exists_cut_eq_localMinCut ha hb hab
      calc G.localMinCut b a
          ≤ G.cutCount (V(G) \ A) := G.localMinCut_le_cutCount ⟨hb, hbA⟩ fun hmem ↦ hmem.2 haA
        _ = G.cutCount A := G.cutCount_compl A
        _ = G.localMinCut a b := hcard
    have hle2 : G.localMinCut a b ≤ G.localMinCut b a := by
      obtain ⟨B, _, hbB, haB, hcard⟩ := G.exists_cut_eq_localMinCut hb ha hab.symm
      calc G.localMinCut a b
          ≤ G.cutCount (V(G) \ B) := G.localMinCut_le_cutCount ⟨ha, haB⟩ fun hmem ↦ hmem.2 hbB
        _ = G.cutCount B := G.cutCount_compl B
        _ = G.localMinCut b a := hcard
    exact le_antisymm hle2 hle1
  · have h2 : ¬ (Finite V(G) ∧ Finite E(G) ∧ b ∈ V(G) ∧ a ∈ V(G) ∧ b ≠ a) :=
      fun h2 ↦ h ⟨h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.1, h2.2.2.2.2.symm⟩
    rw [localMinCut, dite_eq_right h, localMinCut, dite_eq_right h2]

/-- Every local minimum cut value in a finite even multigraph is even. -/
public theorem even_localMinCut_of_isEven [Finite V(G)] [Finite E(G)] (heven : G.IsEven)
    (a b : α) : Even (G.localMinCut a b) := by
  classical
  by_cases h : a ∈ V(G) ∧ b ∈ V(G) ∧ a ≠ b
  · obtain ⟨A, _, _, _, hcard⟩ := G.exists_cut_eq_localMinCut h.1 h.2.1 h.2.2
    rw [← hcard]
    exact G.even_cutCount_of_isEven heven A
  · rw [localMinCut]; split_ifs with h1
    · exact absurd ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩ h
    · exact Even.zero

/-- For distinct actual vertices of a finite multigraph, `G.localMinCut a b` viewed in `ℕ∞`
equals `G.edgeReachability a b`. -/
public theorem localMinCut_eq_edgeReachability [Finite V(G)] [Finite E(G)] {a b : α}
    (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hab : a ≠ b) :
    ((G.localMinCut a b : ℕ) : ℕ∞) = G.edgeReachability a b := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hab' : (⟨a, ha⟩ : V(G)) ≠ ⟨b, hb⟩ := fun h ↦ hab (Subtype.ext_iff.mp h)
  rw [G.localMinCut_def ha hb hab]
  exact (G.edgeReachability_eq_pairMinimumValue hab').symm

/-- The global minimum cut value is at most the local minimum cut value between any two distinct
actual vertices. -/
public theorem minCutValue_le_localMinCut [Finite V(G)] [Finite E(G)] [Nontrivial V(G)] {a b : α}
    (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hab : a ≠ b) :
    G.minCutValue ≤ G.localMinCut a b := by
  obtain ⟨A, hsub, haA, hbA, hcard⟩ := G.exists_cut_eq_localMinCut ha hb hab
  rw [← hcard, cutCount_def]
  exact G.minCutValue_le_of_subset hsub ⟨a, haA⟩ ⟨b, hb, hbA⟩

/-- A finite multigraph with at least two actual vertices is connected if and only if every pair
of distinct actual vertices has `1 ≤ G.localMinCut a b`. -/
public theorem connected_iff_forall_one_le_localMinCut [Finite V(G)] [Finite E(G)]
    (hV : 2 ≤ V(G).ncard) :
    G.Connected ↔ ∀ a ∈ V(G), ∀ b ∈ V(G), a ≠ b → 1 ≤ G.localMinCut a b := by
  have _ : Nontrivial V(G) := by
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite V(G))).mp (by omega)
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.ext_iff.mp h)⟩⟩
  refine ⟨fun hG a ha b hb hab ↦ ?_, fun h ↦ ?_⟩
  · exact (G.one_le_minCutValue_of_connected hG).trans (G.minCutValue_le_localMinCut ha hb hab)
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : V(G).ncard ≠ 0)
    rw [connected_iff_forall_reachable]
    refine ⟨⟨x₀, hx₀⟩, fun u v hu hv ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl hu
    · have h1 : ((1 : ℕ) : ℕ∞) ≤ G.edgeReachability u v := by
        rw [← G.localMinCut_eq_edgeReachability hu hv huv, Nat.cast_le]
        exact h u hu v hv huv
      exact isEdgeReachable_one.mp ((G.isEdgeReachable_iff_le_edgeReachability 1).mpr h1)

end LocalMinCut

/-! ### 2. `x`-Tight Sets and Uncrossing -/

section XTightUncrossing

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem betweenCount_union_add_betweenCount_inter [Finite E(G)]
    {X A B : Set α} (hXA : Disjoint X A) (hXB : Disjoint X B) :
    G.betweenCount X (A ∪ B) + G.betweenCount X (A ∩ B) =
      G.betweenCount X A + G.betweenCount X B := by
  have h1 : A ∪ B = (A \ B) ∪ B := by ext y; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  have h2 : A = (A \ B) ∪ (A ∩ B) := by
    ext y; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hd1 : Disjoint (A \ B) B := Set.disjoint_sdiff_left
  have hd2 : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2 h2'.2
  have hx1 : Disjoint X ((A \ B) ∪ B) := h1 ▸ hXA.union_right hXB
  have hx2 : Disjoint X ((A \ B) ∪ (A ∩ B)) := h2 ▸ hXA
  rw [h1, G.betweenCount_union_right hd1 hx1]
  conv_rhs => rw [h2, G.betweenCount_union_right hd2 hx2]
  ring

private theorem cutCount_singleton_eq_betweenCount_add [Finite E(G)]
    {x : α} {A : Set α} (hA : A ⊆ V(G) \ {x}) :
    G.cutCount {x} = G.betweenCount {x} A + G.betweenCount {x} ((V(G) \ {x}) \ A) := by
  have hunion : V(G) \ {x} = A ∪ ((V(G) \ {x}) \ A) := by
    ext y; simp only [Set.mem_union, Set.mem_sdiff]
    exact ⟨fun hy ↦ by by_cases hyA : y ∈ A; exacts [.inl hyA, .inr ⟨hy, hyA⟩],
      fun h ↦ h.elim (fun hyA ↦ hA hyA) And.left⟩
  have hdisj : Disjoint A ((V(G) \ {x}) \ A) := Set.disjoint_sdiff_right
  have hxdisj : Disjoint ({x} : Set α) (A ∪ ((V(G) \ {x}) \ A)) :=
    hunion ▸ Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
  rw [G.cutCount_eq_betweenCount {x}]
  conv_lhs => rw [hunion, G.betweenCount_union_right hdisj hxdisj]

private theorem cutCount_union_singleton_add_two_mul_betweenCount [Finite E(G)]
    {x : α} (hx : x ∈ V(G)) {A : Set α} (hA : A ⊆ V(G) \ {x}) :
    G.cutCount (A ∪ {x}) + 2 * G.betweenCount {x} A = G.cutCount A + G.cutCount {x} := by
  let R : Set α := (V(G) \ {x}) \ A
  have hxA : x ∉ A := fun hxA ↦ (hA hxA).2 rfl
  have hcA_eq : V(G) \ A = {x} ∪ R := by
    ext y; simp only [R, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨hyV, hyA⟩ ↦ by by_cases hyx : y = x; exacts [.inl hyx, .inr ⟨⟨hyV, hyx⟩, hyA⟩],
      fun h ↦ h.elim (fun hyx ↦ ⟨hyx ▸ hx, hyx ▸ hxA⟩) fun ⟨⟨hyV, _⟩, hyA⟩ ↦ ⟨hyV, hyA⟩⟩
  have hcAx_eq : V(G) \ (A ∪ {x}) = R := by
    ext y; simp only [R, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]; tauto
  have hd_xR : Disjoint ({x} : Set α) R := Set.disjoint_singleton_left.mpr fun h ↦ h.1.2 rfl
  have hd_AxR : Disjoint (A ∪ {x}) R := Set.disjoint_left.mpr fun _ hy hR ↦ hy.elim hR.2 hR.1.2
  have hd_Ax : Disjoint A ({x} : Set α) := Set.disjoint_singleton_right.mpr hxA
  have hc1 : G.cutCount A = G.betweenCount {x} A + G.betweenCount A R := by
    rw [G.cutCount_eq_betweenCount A, hcA_eq,
      G.betweenCount_union_right hd_xR (hcA_eq ▸ Set.disjoint_sdiff_right),
      G.betweenCount_comm A {x}]
  have hc2 : G.cutCount {x} = G.betweenCount {x} A + G.betweenCount {x} R :=
    G.cutCount_singleton_eq_betweenCount_add hA
  have hc3 : G.cutCount (A ∪ {x}) = G.betweenCount A R + G.betweenCount {x} R := by
    rw [G.cutCount_eq_betweenCount (A ∪ {x}), hcAx_eq, G.betweenCount_union_left hd_Ax hd_AxR]
  rw [hc1, hc2, hc3]; ring

private theorem one_le_betweenCount_singleton_of_isLink [Finite E(G)]
    {x u : α} {e : β} (h : G.IsLink e u x) {A : Set α} (hu : u ∈ A) :
    1 ≤ G.betweenCount {x} A := by
  rw [betweenCount_def]
  have hfin : {e' ∈ E(G) | ∃ y ∈ ({x} : Set α), ∃ z ∈ A, G.IsLink e' y z}.Finite :=
    (Set.toFinite E(G)).subset fun _ h' ↦ h'.1
  exact (Set.ncard_pos hfin).mpr ⟨e, h.edge_mem, x, rfl, u, hu, h.symm⟩

private theorem exists_isLink_of_one_le_betweenCount_singleton
    {x : α} {A : Set α} (h : 1 ≤ G.betweenCount {x} A) :
    ∃ v ∈ A, ∃ e : β, G.IsLink e x v := by
  rw [betweenCount_def] at h
  have hne : {e ∈ E(G) | ∃ y ∈ ({x} : Set α), ∃ v ∈ A, G.IsLink e y v}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at h; omega
  obtain ⟨e, _, y, rfl, v, hv, hlink⟩ := hne
  exact ⟨v, hv, e, hlink⟩

private theorem exists_ne_isLink_of_two_le_betweenCount_singleton [Finite E(G)]
    {x u : α} {e₁ : β} (h₁ : G.IsLink e₁ x u) {A : Set α} (hu : u ∈ A)
    (h : 2 ≤ G.betweenCount {x} A) :
    ∃ v ∈ A, ∃ e₂ : β, G.IsLink e₂ x v ∧ e₁ ≠ e₂ := by
  let S_e : Set β := {e ∈ E(G) | ∃ y ∈ ({x} : Set α), ∃ v ∈ A, G.IsLink e y v}
  have he₁ : e₁ ∈ S_e := ⟨h₁.edge_mem, x, rfl, u, hu, h₁⟩
  have hfin : S_e.Finite := (Set.toFinite E(G)).subset fun _ h' ↦ h'.1
  have hcard : (S_e \ {e₁}).ncard + 1 = S_e.ncard := Set.ncard_sdiff_singleton_add_one he₁ hfin
  have hpos : 1 ≤ (S_e \ {e₁}).ncard := by change 2 ≤ S_e.ncard at h; omega
  have hne : (S_e \ {e₁}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hpos; omega
  obtain ⟨e₂, ⟨_, y, rfl, v, hv, hlink⟩, he21⟩ := hne
  exact ⟨v, hv, e₂, hlink, fun hEq ↦ he21 hEq.symm⟩

/-- A vertex subset `A ⊆ V(G) \ {x}` is `x`-tight if both `A` and `(V(G) \ {x}) \ A` are
nonempty and `G.cutCount A ≤ G.localMinCut a b` for some `a ∈ A` and `b ∈ (V(G) \ {x}) \ A`. -/
@[expose] public def IsXTight (G : Graph α β) (x : α) (A : Set α) : Prop :=
  A ⊆ V(G) \ {x} ∧ A.Nonempty ∧ ((V(G) \ {x}) \ A).Nonempty ∧
    ∃ a ∈ A, ∃ b ∈ (V(G) \ {x}) \ A, G.cutCount A ≤ G.localMinCut a b

/-- Unfolding characterization of `Graph.IsXTight`. -/
public theorem isXTight_def (G : Graph α β) (x : α) (A : Set α) :
    G.IsXTight x A ↔
      A ⊆ V(G) \ {x} ∧ A.Nonempty ∧ ((V(G) \ {x}) \ A).Nonempty ∧
        ∃ a ∈ A, ∃ b ∈ (V(G) \ {x}) \ A, G.cutCount A ≤ G.localMinCut a b := Iff.rfl

/-- Every `x`-tight set `A` satisfies `2 * G.betweenCount {x} A ≤ G.cutCount {x}`. -/
public theorem IsXTight.two_mul_betweenCount_le [Finite V(G)] [Finite E(G)] {x : α}
    (hx : x ∈ V(G)) {A : Set α} (hA : G.IsXTight x A) :
    2 * G.betweenCount {x} A ≤ G.cutCount {x} := by
  obtain ⟨hAsub, _, _, a, haA, b, hbA, hcut⟩ := hA
  have hid := G.cutCount_union_singleton_add_two_mul_betweenCount hx hAsub
  have haU : a ∈ A ∪ {x} := .inl haA
  have hbU : b ∉ A ∪ {x} := fun hmem ↦ hmem.elim hbA.2 hbA.1.2
  have hle : G.localMinCut a b ≤ G.cutCount (A ∪ {x}) := G.localMinCut_le_cutCount haU hbU
  omega

private theorem IsXTight.union_of_mem_aux [Finite V(G)] [Finite E(G)] {x : α} (hx : x ∈ V(G))
    {A₁ A₂ : Set α} (hA₁ : G.IsXTight x A₁) (hA₂ : G.IsXTight x A₂)
    {u : α} {e₁ : β} (hu₁ : u ∈ A₁) (hu₂ : u ∈ A₂) (hlink : G.IsLink e₁ u x)
    {a₁ b₁ a₂ b₂ : α} (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ (V(G) \ {x}) \ A₁)
    (hcut₁ : G.cutCount A₁ ≤ G.localMinCut a₁ b₁)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ (V(G) \ {x}) \ A₂)
    (hcut₂ : G.cutCount A₂ ≤ G.localMinCut a₂ b₂)
    (hb₁₂ : b₁ ∉ A₂) :
    ∃ a ∈ A₁ ∪ A₂, ∃ b ∈ (V(G) \ {x}) \ (A₁ ∪ A₂),
      G.cutCount (A₁ ∪ A₂) ≤ G.localMinCut a b := by
  have hb₁U : b₁ ∈ (V(G) \ {x}) \ (A₁ ∪ A₂) := ⟨hb₁.1, fun hmem ↦ hmem.elim hb₁.2 hb₁₂⟩
  have hsubmod := G.cutCount_inter_add_cutCount_union_le A₁ A₂
  by_cases ha₂₁ : a₂ ∈ A₁
  · have ha₂_inter : a₂ ∈ A₁ ∩ A₂ := ⟨ha₂₁, ha₂⟩
    have hb₂_inter : b₂ ∉ A₁ ∩ A₂ := fun hmem ↦ hb₂.2 hmem.2
    have hle_inter : G.cutCount A₂ ≤ G.cutCount (A₁ ∩ A₂) :=
      hcut₂.trans (G.localMinCut_le_cutCount ha₂_inter hb₂_inter)
    exact ⟨a₁, .inl ha₁, b₁, hb₁U, (by omega : G.cutCount (A₁ ∪ A₂) ≤ G.cutCount A₁).trans hcut₁⟩
  · have ha₂_sdiff : a₂ ∈ A₂ \ A₁ := ⟨ha₂, ha₂₁⟩
    have hb₂_sdiff : b₂ ∉ A₂ \ A₁ := fun hmem ↦ hb₂.2 hmem.1
    have hle_sdiff2 : G.cutCount A₂ ≤ G.cutCount (A₂ \ A₁) :=
      hcut₂.trans (G.localMinCut_le_cutCount ha₂_sdiff hb₂_sdiff)
    have hposim := G.cutCount_add_cutCount_eq_sdiff
      (hA₁.1.trans Set.sdiff_subset) (hA₂.1.trans Set.sdiff_subset)
    have hbet_pos : 1 ≤ G.betweenCount (A₁ ∩ A₂) (V(G) \ (A₁ ∪ A₂)) := by
      rw [G.betweenCount_comm]
      have hx_out : ({x} : Set α) ⊆ V(G) \ (A₁ ∪ A₂) :=
        Set.singleton_subset_iff.mpr
          ⟨hx, fun hmem ↦ hmem.elim (fun h ↦ (hA₁.1 h).2 rfl) (fun h ↦ (hA₂.1 h).2 rfl)⟩
      have h1 : 1 ≤ G.betweenCount {x} (A₁ ∩ A₂) :=
        G.one_le_betweenCount_singleton_of_isLink hlink ⟨hu₁, hu₂⟩
      exact h1.trans (G.betweenCount_mono_left hx_out (A₁ ∩ A₂))
    have hstrict1 : G.cutCount (A₁ \ A₂) + 2 ≤ G.cutCount A₁ := by omega
    have ha₁₂ : a₁ ∈ A₂ := by
      by_contra ha₁_not
      have ha₁_sdiff : a₁ ∈ A₁ \ A₂ := ⟨ha₁, ha₁_not⟩
      have hb₁_sdiff : b₁ ∉ A₁ \ A₂ := fun hmem ↦ hb₁.2 hmem.1
      have hle_sdiff1 : G.cutCount A₁ ≤ G.cutCount (A₁ \ A₂) :=
        hcut₁.trans (G.localMinCut_le_cutCount ha₁_sdiff hb₁_sdiff)
      omega
    have ha₁_inter : a₁ ∈ A₁ ∩ A₂ := ⟨ha₁, ha₁₂⟩
    have hb₁_inter : b₁ ∉ A₁ ∩ A₂ := fun hmem ↦ hb₁.2 hmem.1
    have hle_inter : G.cutCount A₁ ≤ G.cutCount (A₁ ∩ A₂) :=
      hcut₁.trans (G.localMinCut_le_cutCount ha₁_inter hb₁_inter)
    have hU_le_A₂ : G.cutCount (A₁ ∪ A₂) ≤ G.cutCount A₂ := by omega
    by_cases hb₂₁ : b₂ ∈ A₁
    · have hb₂_sdiff1 : b₂ ∈ A₁ \ A₂ := ⟨hb₂₁, hb₂.2⟩
      have ha₂_not_sdiff1 : a₂ ∉ A₁ \ A₂ := fun hmem ↦ ha₂₁ hmem.1
      have hA₂_le_sdiff1 : G.cutCount A₂ ≤ G.cutCount (A₁ \ A₂) := by
        rw [G.localMinCut_comm] at hcut₂
        exact hcut₂.trans (G.localMinCut_le_cutCount hb₂_sdiff1 ha₂_not_sdiff1)
      exact ⟨a₁, .inl ha₁, b₁, hb₁U,
        (by omega : G.cutCount (A₁ ∪ A₂) ≤ G.cutCount A₁).trans hcut₁⟩
    · have hb₂U : b₂ ∈ (V(G) \ {x}) \ (A₁ ∪ A₂) :=
        ⟨hb₂.1, fun hmem ↦ hmem.elim hb₂₁ hb₂.2⟩
      exact ⟨a₂, .inr ha₂, b₂, hb₂U, hU_le_A₂.trans hcut₂⟩

/-- Uncrossing of `x`-tight sets: if `A₁` and `A₂` are `x`-tight and `A₁ ∩ A₂` contains a
neighbor `u` of `x`, then `A₁ ∪ A₂` is `x`-tight. -/
public theorem IsXTight.union_of_mem [Finite V(G)] [Finite E(G)] {x : α} (hx : x ∈ V(G))
    {A₁ A₂ : Set α} (hA₁ : G.IsXTight x A₁) (hA₂ : G.IsXTight x A₂)
    {u : α} {e₁ : β} (hu₁ : u ∈ A₁) (hu₂ : u ∈ A₂) (hlink : G.IsLink e₁ u x) :
    G.IsXTight x (A₁ ∪ A₂) := by
  have hsub : A₁ ∪ A₂ ⊆ V(G) \ {x} := Set.union_subset hA₁.1 hA₂.1
  have hne : (A₁ ∪ A₂).Nonempty := ⟨u, .inl hu₁⟩
  have hcompl_ne : ((V(G) \ {x}) \ (A₁ ∪ A₂)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hunion_eq : A₁ ∪ A₂ = V(G) \ {x} := by
      ext y
      refine ⟨fun hy ↦ hsub hy, fun hy ↦ ?_⟩
      by_contra hyU
      have hmem : y ∈ (V(G) \ {x}) \ (A₁ ∪ A₂) := ⟨hy, hyU⟩
      rw [hemp] at hmem; exact hmem
    have hdisj1 : Disjoint ({x} : Set α) A₁ :=
      Set.disjoint_singleton_left.mpr fun h ↦ (hA₁.1 h).2 rfl
    have hdisj2 : Disjoint ({x} : Set α) A₂ :=
      Set.disjoint_singleton_left.mpr fun h ↦ (hA₂.1 h).2 rfl
    have hie := G.betweenCount_union_add_betweenCount_inter hdisj1 hdisj2
    rw [hunion_eq, ← G.cutCount_eq_betweenCount {x}] at hie
    have hb1 := hA₁.two_mul_betweenCount_le hx
    have hb2 := hA₂.two_mul_betweenCount_le hx
    have hinter_pos : 1 ≤ G.betweenCount {x} (A₁ ∩ A₂) :=
      G.one_le_betweenCount_singleton_of_isLink hlink ⟨hu₁, hu₂⟩
    omega
  refine ⟨hsub, hne, hcompl_ne, ?_⟩
  obtain ⟨hA₁_sub, _, _, a₁, ha₁, b₁, hb₁, hcut₁⟩ := hA₁
  obtain ⟨hA₂_sub, _, _, a₂, ha₂, b₂, hb₂, hcut₂⟩ := hA₂
  have hA₁' : G.IsXTight x A₁ := ⟨hA₁_sub, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, a₁, ha₁, b₁, hb₁, hcut₁⟩
  have hA₂' : G.IsXTight x A₂ := ⟨hA₂_sub, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, a₂, ha₂, b₂, hb₂, hcut₂⟩
  by_cases hb₁₂ : b₁ ∈ A₂
  · by_cases hb₂₁ : b₂ ∈ A₁
    · have hb₁_sdiff : b₁ ∈ A₂ \ A₁ := ⟨hb₁₂, hb₁.2⟩
      have hb₂_sdiff : b₂ ∈ A₁ \ A₂ := ⟨hb₂₁, hb₂.2⟩
      have ha₁_not : a₁ ∉ A₂ \ A₁ := fun hmem ↦ hmem.2 ha₁
      have ha₂_not : a₂ ∉ A₁ \ A₂ := fun hmem ↦ hmem.2 ha₂
      have hle1 : G.cutCount A₁ ≤ G.cutCount (A₂ \ A₁) := by
        rw [G.localMinCut_comm] at hcut₁
        exact hcut₁.trans (G.localMinCut_le_cutCount hb₁_sdiff ha₁_not)
      have hle2 : G.cutCount A₂ ≤ G.cutCount (A₁ \ A₂) := by
        rw [G.localMinCut_comm] at hcut₂
        exact hcut₂.trans (G.localMinCut_le_cutCount hb₂_sdiff ha₂_not)
      have hposim := G.cutCount_add_cutCount_eq_sdiff
        (hA₁_sub.trans Set.sdiff_subset) (hA₂_sub.trans Set.sdiff_subset)
      have hbet_pos : 1 ≤ G.betweenCount (A₁ ∩ A₂) (V(G) \ (A₁ ∪ A₂)) := by
        rw [G.betweenCount_comm]
        have hx_out : ({x} : Set α) ⊆ V(G) \ (A₁ ∪ A₂) :=
          Set.singleton_subset_iff.mpr
            ⟨hx, fun hmem ↦ hmem.elim (fun h ↦ (hA₁_sub h).2 rfl) (fun h ↦ (hA₂_sub h).2 rfl)⟩
        have h1 : 1 ≤ G.betweenCount {x} (A₁ ∩ A₂) :=
          G.one_le_betweenCount_singleton_of_isLink hlink ⟨hu₁, hu₂⟩
        exact h1.trans (G.betweenCount_mono_left hx_out (A₁ ∩ A₂))
      omega
    · obtain ⟨a, ha, b, hb, hcut⟩ := IsXTight.union_of_mem_aux hx hA₂' hA₁' hu₂ hu₁ hlink
        ha₂ hb₂ hcut₂ ha₁ hb₁ hcut₁ hb₂₁
      rw [Set.union_comm] at ha hb hcut
      exact ⟨a, ha, b, hb, hcut⟩
  · exact IsXTight.union_of_mem_aux hx hA₁' hA₂' hu₁ hu₂ hlink ha₁ hb₁ hcut₁ ha₂ hb₂ hcut₂ hb₁₂

private theorem IsXTight.biUnion_finset [Finite V(G)] [Finite E(G)] {x : α} (hx : x ∈ V(G))
    {u : α} {e₁ : β} (hlink : G.IsLink e₁ u x) (ℱ : Finset (Finset α)) (hℱ : ℱ.Nonempty)
    (hmem : ∀ A ∈ ℱ, u ∈ (A : Set α) ∧ G.IsXTight x (A : Set α)) :
    u ∈ (⋃ A ∈ ℱ, (A : Set α)) ∧ G.IsXTight x (⋃ A ∈ ℱ, (A : Set α)) := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => exact absurd rfl hℱ.ne_empty
  | @insert A ℱ' hA ih =>
    by_cases hℱ' : ℱ' = ∅
    · subst hℱ'
      simpa using hmem A (Finset.mem_insert_self A ∅)
    · have hA_prop := hmem A (Finset.mem_insert_self A ℱ')
      obtain ⟨hu_ih, htight_ih⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hℱ')
        fun B hB ↦ hmem B (Finset.mem_insert_of_mem hB)
      have hunion : (⋃ B ∈ insert A ℱ', (B : Set α)) = (A : Set α) ∪ ⋃ B ∈ ℱ', (B : Set α) := by
        ext y
        simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
        exact ⟨fun ⟨B, hB, hyB⟩ ↦ hB.elim (fun h ↦ .inl (h ▸ hyB)) (fun h ↦ .inr ⟨B, h, hyB⟩),
          fun h ↦ h.elim (fun hyA ↦ ⟨A, .inl rfl, hyA⟩) fun ⟨B, hB, hyB⟩ ↦ ⟨B, .inr hB, hyB⟩⟩
      rw [hunion]
      exact ⟨.inl hA_prop.1, hA_prop.2.union_of_mem hx htight_ih hA_prop.1 hu_ih hlink⟩

/-- Single-step loopless splitting off does not increase any local minimum cut value. -/
public theorem looplessSplitOff_localMinCut_le [Finite V(G)] [G.Loopless] [Finite E(G)]
    (x u v : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v)
    (hne : e₁ ≠ e₂) (a b : α) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).localMinCut a b ≤ G.localMinCut a b := by
  classical
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  have _ : Finite V(G') := by rw [G.looplessSplitOff_vertexSet]; infer_instance
  have hsubE : E(G') ⊆ E(G) := by
    rw [G.looplessSplitOff_edgeSet]; split_ifs <;> exact Set.sdiff_subset
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset hsubE).to_subtype
  by_cases h : a ∈ V(G) ∧ b ∈ V(G) ∧ a ≠ b
  · obtain ⟨A, _, haA, hbA, hcard⟩ := G.exists_cut_eq_localMinCut h.1 h.2.1 h.2.2
    calc G'.localMinCut a b
        ≤ G'.cutCount A := G'.localMinCut_le_cutCount haA hbA
      _ ≤ G.cutCount A := G.looplessSplitOff_cutCount_le x u v e₁ e₂ h₁ h₂ hne A
      _ = G.localMinCut a b := hcard
  · rw [localMinCut]; split_ifs with h1
    · rw [G.looplessSplitOff_vertexSet] at h1
      exact absurd ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩ h
    · exact Nat.zero_le _

/-- Single-step loopless splitting off at `x` in a finite loopless multigraph decreases
`G.cutCount {x}` by `2`. -/
public theorem looplessSplitOff_cutCount_singleton_self [G.Loopless] [Finite E(G)]
    {x u v : α} {e₁ e₂ : β} (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v)
    (hne : e₁ ≠ e₂) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).cutCount {x} + 2 = G.cutCount {x} := by
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  have he1 : e₁ ∈ G.edgeCut {x} := h₁.symm.mem_edgeCut_iff.mpr (.inl ⟨rfl, h₁.ne⟩)
  have he2 : e₂ ∈ G.edgeCut {x} := h₂.mem_edgeCut_iff.mpr (.inl ⟨rfl, h₂.ne.symm⟩)
  have hcut_eq : G'.edgeCut {x} = G.edgeCut {x} \ {e₁, e₂} := by
    ext e
    by_cases h1e : e = e₁
    · rw [h1e]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, true_or, not_true_eq_false, and_false,
        iff_false]
      intro hmem
      obtain ⟨a, b, hab, ha, _⟩ := mem_edgeCut_iff.mp hmem
      rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e₁ a b).mp hab with
        ⟨_, _, hs⟩ | ⟨h11, _⟩
      · obtain rfl : a = x := ha
        rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [h₁.ne rfl, h₂.ne rfl]
      · exact h11 rfl
    · by_cases h2e : e = e₂
      · rw [h2e]
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, or_true,
          not_true_eq_false, and_false, iff_false]
        intro hmem
        obtain ⟨a, b, hab, _⟩ := mem_edgeCut_iff.mp hmem
        rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e₂ a b).mp hab with
          ⟨_, h21, _⟩ | ⟨_, h22, _⟩
        exacts [hne h21.symm, h22 rfl]
      · simp only [mem_edgeCut_iff, G', G.looplessSplitOff_isLink_iff, h1e, h2e, false_and,
          and_false, false_or, ne_eq, not_false_eq_true, true_and, Set.mem_sdiff,
          Set.mem_insert_iff, Set.mem_singleton_iff, or_self, and_true]
  have hsub : ({e₁, e₂} : Set β) ⊆ G.edgeCut {x} := fun e he ↦
    he.elim (fun h ↦ h ▸ he1) (fun h ↦ h ▸ he2)
  have hfin : (G.edgeCut {x}).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  rw [cutCount_def, cutCount_def, hcut_eq, ← Set.ncard_pair hne]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hfin

/-- When `u ∈ S` and `v ∉ S` (with `x ∉ S`), splitting off `(e₁, e₂)` at `x` decreases
`G.betweenCount {x} S` by `1`. -/
public theorem looplessSplitOff_betweenCount_singleton_self [G.Loopless] [Finite E(G)]
    {x u v : α} {e₁ e₂ : β} (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v)
    (hne : e₁ ≠ e₂) {S : Set α} (huS : u ∈ S) (hvS : v ∉ S) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).betweenCount {x} S + 1 =
      G.betweenCount {x} S := by
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  let B : Graph α β → Set β := fun H ↦
    {e ∈ E(H) | ∃ a ∈ ({x} : Set α), ∃ b ∈ S, H.IsLink e a b}
  have he1_B : e₁ ∈ B G := ⟨h₁.edge_mem, x, rfl, u, huS, h₁.symm⟩
  have he1_notB' : e₁ ∉ B G' := by
    rintro ⟨_, a, ha, b, _, hab⟩
    rw [Set.mem_singleton_iff.mp ha] at hab
    rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e₁ x b).mp hab with
      ⟨_, _, hs⟩ | ⟨h11, _⟩
    · rcases Sym2.eq_iff.mp hs with ⟨hxu, _⟩ | ⟨hxv, _⟩
      exacts [h₁.ne hxu.symm, h₂.ne hxv]
    · exact h11 rfl
  have he2_notB : e₂ ∉ B G := by
    rintro ⟨_, a, ha, b, hbS, hab⟩
    rw [Set.mem_singleton_iff.mp ha] at hab
    exact hvS ((h₂.right_unique hab) ▸ hbS)
  have he2_notB' : e₂ ∉ B G' := by
    rintro ⟨_, a, ha, b, _, hab⟩
    rw [Set.mem_singleton_iff.mp ha] at hab
    rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e₂ x b).mp hab with
      ⟨_, h21, _⟩ | ⟨_, h22, _⟩
    exacts [hne h21.symm, h22 rfl]
  have hB_eq : B G' = B G \ {e₁} := by
    ext e
    by_cases h1e : e = e₁
    · rw [h1e]; simp [he1_notB']
    · by_cases h2e : e = e₂
      · rw [h2e]; simp [he2_notB, he2_notB']
      · simp only [B, Set.mem_sep_iff, Set.mem_sdiff, Set.mem_singleton_iff, h1e, not_false_eq_true,
          and_true]
        refine ⟨fun ⟨_, a, ha, b, hb, hab⟩ ↦ ?_, fun ⟨_, a, ha, b, hb, hab⟩ ↦ ?_⟩
        · have hab0 :=
            ((G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e a b).mp hab).resolve_left
              (fun h ↦ h1e h.2.1)
          exact ⟨hab0.2.2.edge_mem, a, ha, b, hb, hab0.2.2⟩
        · have hab' : G'.IsLink e a b :=
            (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e a b).mpr (.inr ⟨h1e, h2e, hab⟩)
          exact ⟨hab'.edge_mem, a, ha, b, hb, hab'⟩
  have hfin : (B G).Finite := (Set.toFinite E(G)).subset fun _ h ↦ h.1
  rw [betweenCount_def, betweenCount_def]
  change (B G').ncard + 1 = (B G).ncard
  rw [hB_eq]
  exact Set.ncard_sdiff_singleton_add_one he1_B hfin

/-- If `G.betweenCount {x} S = 0`, then single-step loopless splitting off at `x` preserves
`betweenCount {x} S = 0`. -/
public theorem looplessSplitOff_betweenCount_singleton_zero [G.Loopless] [Finite E(G)]
    {x u v : α} {e₁ e₂ : β} (h₁ : G.IsLink e₁ u x) (h₂ : G.IsLink e₂ x v)
    (hne : e₁ ≠ e₂) {S : Set α} (hzero : G.betweenCount {x} S = 0) :
    (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).betweenCount {x} S = 0 := by
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  change G'.betweenCount {x} S = 0
  have hsubE : E(G') ⊆ E(G) := by
    classical
    rw [G.looplessSplitOff_edgeSet]
    split_ifs <;> exact Set.sdiff_subset
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset hsubE).to_subtype
  by_contra hne0
  obtain ⟨w, hwS, e, he⟩ :=
    exists_isLink_of_one_le_betweenCount_singleton (Nat.pos_of_ne_zero hne0)
  rcases (G.looplessSplitOff_isLink_iff x u v e₁ e₂ h₁ h₂ hne e x w).mp he with
    ⟨_, _, hs⟩ | ⟨_, _, hl⟩
  · rcases Sym2.eq_iff.mp hs with ⟨hxu, _⟩ | ⟨hxv, _⟩
    exacts [h₁.ne hxu.symm, h₂.ne hxv]
  · have hpos := G.one_le_betweenCount_singleton_of_isLink hl.symm hwS
    omega

private theorem exists_looplessSplitOff_avoiding_localMinCut_eq
    [Finite V(G)] [G.Loopless] [Finite E(G)] (heven : G.IsEven) {x : α} (hx : x ∈ V(G))
    {u : α} (hu : u ∈ V(G) \ {x}) {e₁ : β} (h₁ : G.IsLink e₁ u x)
    {S : Set α} (hSsub : S ⊆ V(G) \ {x})
    (hS_bound : 2 * G.betweenCount {x} S + 2 ≤ G.cutCount {x})
    (hS_or : S = ∅ ∨ u ∈ S) :
    ∃ v ∈ V(G) \ {x}, ∃ e₂ : β, ∃ h₂ : G.IsLink e₂ x v, ∃ hne : e₁ ≠ e₂,
      v ∉ S ∧ ∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).localMinCut a b = G.localMinCut a b := by
  classical
  have hV'fin : (V(G) \ {x}).Finite := (Set.toFinite V(G)).subset Set.sdiff_subset
  let V'f : Finset α := hV'fin.toFinset
  have hV'f_coe : (V'f : Set α) = V(G) \ {x} := hV'fin.coe_toFinset
  let ℱ : Finset (Finset α) :=
    V'f.powerset.filter fun A : Finset α ↦ u ∈ (A : Set α) ∧ G.IsXTight x (A : Set α)
  let M : Set α := ⋃ A ∈ ℱ, (A : Set α)
  have hM_sub : M ⊆ V(G) \ {x} := by
    intro y hy; simp only [M, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨A, hAℱ, hyA⟩ := hy
    have hAsub := (Finset.mem_filter.mp hAℱ).1
    rw [Finset.mem_powerset, ← Finset.coe_subset, hV'f_coe] at hAsub
    exact hAsub hyA
  have hMS_sub : M ∪ S ⊆ V(G) \ {x} := Set.union_subset hM_sub hSsub
  have hex_edge : ∃ v ∈ (V(G) \ {x}) \ (M ∪ S), ∃ e₂ : β, G.IsLink e₂ x v ∧ e₁ ≠ e₂ := by
    by_cases hℱ : ℱ = ∅
    · have hM_empty : M = ∅ := by simp [M, hℱ]
      rw [hM_empty, Set.empty_union]
      rcases hS_or with rfl | huS
      · rw [Set.sdiff_empty]
        have h1 : 1 ≤ G.betweenCount {x} (V(G) \ {x}) :=
          G.one_le_betweenCount_singleton_of_isLink h₁ hu
        obtain ⟨k, hk⟩ := G.even_cutCount_of_isEven heven {x}
        rw [G.cutCount_eq_betweenCount {x}] at hk
        exact exists_ne_isLink_of_two_le_betweenCount_singleton h₁.symm hu (by omega)
      · have hsplit := G.cutCount_singleton_eq_betweenCount_add hSsub
        have hpos : 1 ≤ G.betweenCount {x} ((V(G) \ {x}) \ S) := by omega
        obtain ⟨v, hv, e₂, h₂⟩ := exists_isLink_of_one_le_betweenCount_singleton hpos
        exact ⟨v, hv, e₂, h₂, fun hEq ↦ hv.2 ((h₁.symm.right_unique (hEq ▸ h₂)) ▸ huS)⟩
    · obtain ⟨huM, hMtight⟩ := IsXTight.biUnion_finset hx h₁ ℱ
        (Finset.nonempty_iff_ne_empty.mpr hℱ) fun A hA ↦ (Finset.mem_filter.mp hA).2
      have hM_bound : 2 * G.betweenCount {x} M ≤ G.cutCount {x} :=
        hMtight.two_mul_betweenCount_le hx
      have hMS_lt : G.betweenCount {x} (M ∪ S) < G.cutCount {x} := by
        rcases hS_or with rfl | huS
        · rw [Set.union_empty]
          have h1 : 1 ≤ G.betweenCount {x} M := G.one_le_betweenCount_singleton_of_isLink h₁ huM
          omega
        · have hie := G.betweenCount_union_add_betweenCount_inter
            (Set.disjoint_singleton_left.mpr fun h ↦ (hM_sub h).2 rfl)
            (Set.disjoint_singleton_left.mpr fun h ↦ (hSsub h).2 rfl)
          have hinter : 1 ≤ G.betweenCount {x} (M ∩ S) :=
            G.one_le_betweenCount_singleton_of_isLink h₁ ⟨huM, huS⟩
          omega
      have hsplit := G.cutCount_singleton_eq_betweenCount_add hMS_sub
      have hpos : 1 ≤ G.betweenCount {x} ((V(G) \ {x}) \ (M ∪ S)) := by omega
      obtain ⟨v, hv, e₂, h₂⟩ := exists_isLink_of_one_le_betweenCount_singleton hpos
      exact ⟨v, hv, e₂, h₂, fun hEq ↦ hv.2 (.inl ((h₁.symm.right_unique (hEq ▸ h₂)) ▸ huM))⟩
  obtain ⟨v, ⟨hvV', hvMS⟩, e₂, h₂, hne⟩ := hex_edge
  have hvM : v ∉ M := fun h ↦ hvMS (.inl h)
  have hvS : v ∉ S := fun h ↦ hvMS (.inr h)
  refine ⟨v, hvV', e₂, h₂, hne, hvS, fun a b ha hb hab ↦ ?_⟩
  let G' := G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne
  have _ : Finite V(G') := by rw [G.looplessSplitOff_vertexSet]; infer_instance
  have hsubE : E(G') ⊆ E(G) := by
    rw [G.looplessSplitOff_edgeSet]; split_ifs <;> exact Set.sdiff_subset
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset hsubE).to_subtype
  refine le_antisymm (G.looplessSplitOff_localMinCut_le x u v e₁ e₂ h₁ h₂ hne a b) ?_
  by_contra! hlt
  have haV' : a ∈ V(G') := by rw [G.looplessSplitOff_vertexSet]; exact ha.1
  have hbV' : b ∈ V(G') := by rw [G.looplessSplitOff_vertexSet]; exact hb.1
  obtain ⟨A₀, hA₀sub, haA₀, hbA₀, hcard₀⟩ := G'.exists_cut_eq_localMinCut haV' hbV' hab
  let A : Set α := if x ∈ A₀ then V(G) \ A₀ else A₀
  have hAsub : A ⊆ V(G) \ {x} := by
    dsimp only [A]; split_ifs with hxA₀
    · exact fun y ⟨hyV, hyA₀⟩ ↦ ⟨hyV, fun hyx ↦ hyA₀ (hyx ▸ hxA₀)⟩
    · refine fun y hyA₀ ↦ ⟨?_, fun hyx ↦ hxA₀ (hyx ▸ hyA₀)⟩
      rw [← G.looplessSplitOff_vertexSet x u v e₁ e₂ h₁ h₂ hne]; exact hA₀sub hyA₀
  have hAcut' : G'.cutCount A = G'.localMinCut a b := by
    dsimp only [A]; split_ifs with hxA₀
    · rw [← G.looplessSplitOff_vertexSet x u v e₁ e₂ h₁ h₂ hne, G'.cutCount_compl A₀, hcard₀]
    · exact hcard₀
  obtain ⟨a', b', ha'A, hb'A, hlocal_eq⟩ :
      ∃ a' b', a' ∈ A ∧ b' ∈ (V(G) \ {x}) \ A ∧ G.localMinCut a' b' = G.localMinCut a b := by
    dsimp only [A]; split_ifs with hxA₀
    · exact ⟨b, a, ⟨hb.1, hbA₀⟩, ⟨ha, fun hmem ↦ hmem.2 haA₀⟩, G.localMinCut_comm b a⟩
    · exact ⟨a, b, haA₀, ⟨hb, hbA₀⟩, rfl⟩
  have hxA : x ∉ A := fun hxA ↦ (hAsub hxA).2 rfl
  have hle_G : G.localMinCut a' b' ≤ G.cutCount A := G.localMinCut_le_cutCount ha'A hb'A.2
  have hcut_lt_loc : G'.cutCount A < G.localMinCut a' b' := by rw [hAcut', hlocal_eq]; exact hlt
  have hcut_lt : G'.cutCount A < G.cutCount A := hcut_lt_loc.trans_le hle_G
  obtain ⟨h1, h2⟩ := G.looplessSplitOff_cutCount_of_subset x u v e₁ e₂ h₁ h₂ hne hxA
  have huv : u ∈ A ∧ v ∈ A := by
    by_contra hnot; have heq := h2 hnot; dsimp only [G'] at hcut_lt; omega
  obtain ⟨huA, hvA⟩ := huv
  have hstrict : G'.cutCount A + 2 = G.cutCount A := h1 ⟨huA, hvA⟩
  have htight_le : G.cutCount A ≤ G.localMinCut a' b' := by
    obtain ⟨k₁, _⟩ := G.even_cutCount_of_isEven heven A
    obtain ⟨k₂, _⟩ := G.even_localMinCut_of_isEven heven a' b'
    dsimp only [G'] at hcut_lt_loc hstrict; omega
  have hAfin : A.Finite := hV'fin.subset hAsub
  have hAf_mem : hAfin.toFinset ∈ ℱ := by
    rw [Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, hV'f_coe, hAfin.coe_toFinset]
    exact ⟨hAsub, huA, ⟨hAsub, ⟨u, huA⟩, ⟨b', hb'A⟩, a', ha'A, b', hb'A, htight_le⟩⟩
  exact hvM (by simp only [M, Set.mem_iUnion, exists_prop]; exact ⟨hAfin.toFinset, hAf_mem,
    (hAfin.mem_toFinset).mpr hvA⟩)

/-- **Lovász's Admissible Splitting-Off Pair Theorem**: in a finite loopless even multigraph `G`,
for any `x ∈ V(G)` and any edge `e₁` linking `u ∈ V(G) \ {x}` to `x`, there exist `v ∈ V(G) \ {x}`
and an edge `e₂ ≠ e₁` linking `x` to `v` such that splitting off `(e₁, e₂)` at `x` preserves
`G.localMinCut a b` for all distinct `a, b ∈ V(G) \ {x}`. -/
public theorem exists_looplessSplitOff_localMinCut_eq [Finite V(G)] [G.Loopless] [Finite E(G)]
    (heven : G.IsEven) {x : α} (hx : x ∈ V(G)) {u : α} (hu : u ∈ V(G) \ {x})
    {e₁ : β} (h₁ : G.IsLink e₁ u x) :
    ∃ v ∈ V(G) \ {x}, ∃ e₂ : β, ∃ h₂ : G.IsLink e₂ x v, ∃ hne : e₁ ≠ e₂,
      ∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).localMinCut a b = G.localMinCut a b := by
  have hpos : 1 ≤ G.cutCount {x} := by
    rw [G.cutCount_eq_betweenCount {x}]; exact G.one_le_betweenCount_singleton_of_isLink h₁ hu
  obtain ⟨k, hk⟩ := G.even_cutCount_of_isEven heven {x}
  have hbound : 2 * G.betweenCount {x} ∅ + 2 ≤ G.cutCount {x} := by
    rw [G.betweenCount_empty_right]; omega
  obtain ⟨v, hv, e₂, h₂, hne, _, hloc⟩ := G.exists_looplessSplitOff_avoiding_localMinCut_eq
    heven hx hu h₁ (Set.empty_subset _) hbound (.inl rfl)
  exact ⟨v, hv, e₂, h₂, hne, hloc⟩

/-- **Refined Admissible Splitting-Off Pair Theorem (avoiding a sparse terminal set `S`)**:
if in addition `S ⊆ V(G) \ {x}`, `u ∈ S`, and `2 * G.betweenCount {x} S < G.cutCount {x}`, then
the admissible partner `v` can be chosen outside `S` (`v ∉ S`), preserving `G.induce S`, reducing
`G.betweenCount {x} S` by `1`, and reducing `G.cutCount {x}` by `2`. -/
theorem exists_looplessSplitOff_outside_localMinCut_eq
    [Finite V(G)] [G.Loopless] [Finite E(G)] (heven : G.IsEven) {x : α} (hx : x ∈ V(G))
    {S : Set α} (hSsub : S ⊆ V(G) \ {x}) {u : α} (huS : u ∈ S) {e₁ : β} (h₁ : G.IsLink e₁ u x)
    (hS_lt : 2 * G.betweenCount {x} S < G.cutCount {x}) :
    ∃ v ∈ V(G) \ {x}, ∃ e₂ : β, ∃ h₂ : G.IsLink e₂ x v, ∃ hne : e₁ ≠ e₂,
      v ∉ S ∧
      (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).induce S = G.induce S ∧
      (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).betweenCount {x} S + 1 =
        G.betweenCount {x} S ∧
      (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).cutCount {x} + 2 = G.cutCount {x} ∧
      ∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        (G.looplessSplitOff x u v e₁ e₂ h₁ h₂ hne).localMinCut a b = G.localMinCut a b := by
  obtain ⟨k, hk⟩ := G.even_cutCount_of_isEven heven {x}
  have hbound : 2 * G.betweenCount {x} S + 2 ≤ G.cutCount {x} := by omega
  obtain ⟨v, hv, e₂, h₂, hne, hvS, hloc⟩ := G.exists_looplessSplitOff_avoiding_localMinCut_eq
    heven hx (hSsub huS) h₁ hSsub hbound (.inr huS)
  exact ⟨v, hv, e₂, h₂, hne, hvS,
    G.looplessSplitOff_induce_eq x u v e₁ e₂ h₁ h₂ hne (fun hxS ↦ (hSsub hxS).2 rfl) (.inr hvS),
    G.looplessSplitOff_betweenCount_singleton_self h₁ h₂ hne huS hvS,
    G.looplessSplitOff_cutCount_singleton_self h₁ h₂ hne, hloc⟩

end XTightUncrossing

/-! ### 3. Complete Splitting Off and Refined Splitting-Off Theorem -/

section RefinedSplitOff

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem deleteVerts_singleton_no_incident [G.Loopless] [Finite E(G)] {x : α}
    (hzero : G.cutCount {x} = 0) {e : β} {a b : α} (hab : G.IsLink e a b) :
    a ≠ x ∧ b ≠ x := by
  have hfin : (G.edgeCut {x}).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hpos : 1 ≤ G.cutCount {a} :=
      (Set.ncard_pos hfin).mpr ⟨e, hab.mem_edgeCut_iff.mpr (.inl ⟨rfl, hab.ne.symm⟩)⟩
    omega
  · rintro rfl
    have hpos : 1 ≤ G.cutCount {b} :=
      (Set.ncard_pos hfin).mpr ⟨e, hab.symm.mem_edgeCut_iff.mpr (.inl ⟨rfl, hab.ne⟩)⟩
    omega

private theorem deleteVerts_singleton_isEven_of_cutCount_zero
    [G.Loopless] [Finite E(G)] (heven : G.IsEven) {x : α} (hzero : G.cutCount {x} = 0) :
    (G.deleteVerts {x}).IsEven := by
  let G' := G.deleteVerts {x}
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset deleteVerts_le.edgeSet_mono).to_subtype
  rw [G'.isEven_iff_forall_even_degree]
  intro z hz
  have hlink_iff : ∀ e a b, G'.IsLink e a b ↔ G.IsLink e a b := fun e a b ↦ by
    rw [deleteVerts_isLink]
    exact ⟨And.left, fun hab ↦ ⟨hab, deleteVerts_singleton_no_incident hzero hab⟩⟩
  have hinc_eq : G'.incidenceSet z = G.incidenceSet z := by
    ext e; simp only [mem_incidenceSet, Inc, hlink_iff]
  have hloop_eq : G'.loopSet z = G.loopSet z := by
    ext e; simp only [mem_loopSet, ← isLink_self_iff, hlink_iff]
  rw [G'.degree_eq_ncard_add_ncard_of_finite z, hinc_eq, hloop_eq,
    ← G.degree_eq_ncard_add_ncard_of_finite z]
  exact (G.isEven_iff_forall_even_degree.mp heven) z (vertexSet_deleteVerts G {x} ▸ hz).1

private theorem deleteVerts_singleton_cutCount_sdiff_le [Finite E(G)] (x : α) (A : Set α) :
    (G.deleteVerts {x}).cutCount (A \ {x}) ≤ G.cutCount A := by
  rw [cutCount_def, cutCount_def]
  have hsub : (G.deleteVerts {x}).edgeCut (A \ {x}) ⊆ G.edgeCut A := by
    intro e he; obtain ⟨a, b, hab, ha, hb⟩ := mem_edgeCut_iff.mp he
    rw [deleteVerts_isLink] at hab
    exact mem_edgeCut_iff.mpr ⟨a, b, hab.1, ha.1, fun hbA ↦ hb ⟨hbA, hab.2.2⟩⟩
  exact Set.ncard_le_ncard hsub ((Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet)

private theorem deleteVerts_singleton_induce_eq (G : Graph α β) {x : α} {S : Set α}
    (hxS : x ∉ S) : (G.deleteVerts {x}).induce S = G.induce S := by
  refine Graph.ext rfl fun e a b ↦ ?_
  simp only [induce_isLink, deleteVerts_isLink, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨hab, _⟩, ha, hb⟩ ↦ ⟨hab, ha, hb⟩,
    fun ⟨hab, ha, hb⟩ ↦ ⟨⟨hab, fun h ↦ hxS (h ▸ ha), fun h ↦ hxS (h ▸ hb)⟩, ha, hb⟩⟩

private theorem deleteVerts_singleton_betweenCount_ge [Finite E(G)]
    {x : α} {A B : Set α} (hxA : x ∉ A) (hxB : x ∉ B) :
    G.betweenCount A B ≤ (G.deleteVerts {x}).betweenCount A B := by
  let G' := G.deleteVerts {x}
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset deleteVerts_le.edgeSet_mono).to_subtype
  rw [betweenCount_def, betweenCount_def]
  refine Set.ncard_le_ncard ?_ ((Set.toFinite E(G')).subset fun _ h ↦ h.1)
  rintro e ⟨_, a, ha, b, hb, hab⟩
  have hab' : G'.IsLink e a b := (deleteVerts_isLink G {x}).mpr
    ⟨hab, fun h ↦ hxA (h ▸ ha), fun h ↦ hxB (h ▸ hb)⟩
  exact ⟨hab'.edge_mem, a, ha, b, hb, hab'⟩

private theorem deleteVerts_singleton_localMinCut_eq
    [Finite V(G)] [G.Loopless] [Finite E(G)] {x : α} (hzero : G.cutCount {x} = 0)
    {a b : α} (ha : a ∈ V(G) \ {x}) (hb : b ∈ V(G) \ {x}) (hab : a ≠ b) :
    (G.deleteVerts {x}).localMinCut a b = G.localMinCut a b := by
  let G' := G.deleteVerts {x}
  have _ : Finite V(G') := by
    rw [vertexSet_deleteVerts]; exact ((Set.toFinite V(G)).subset Set.sdiff_subset).to_subtype
  have _ : Finite E(G') := ((Set.toFinite E(G)).subset deleteVerts_le.edgeSet_mono).to_subtype
  have haV' : a ∈ V(G') := by rw [vertexSet_deleteVerts]; exact ha
  have hbV' : b ∈ V(G') := by rw [vertexSet_deleteVerts]; exact hb
  have hle1 : G'.localMinCut a b ≤ G.localMinCut a b := by
    obtain ⟨A, _, haA, hbA, hcard⟩ := G.exists_cut_eq_localMinCut ha.1 hb.1 hab
    calc G'.localMinCut a b
        ≤ G'.cutCount (A \ {x}) := G'.localMinCut_le_cutCount ⟨haA, ha.2⟩ fun h ↦ hbA h.1
      _ ≤ G.cutCount A := G.deleteVerts_singleton_cutCount_sdiff_le x A
      _ = G.localMinCut a b := hcard
  have hle2 : G.localMinCut a b ≤ G'.localMinCut a b := by
    obtain ⟨B, _, haB, hbB, hcard⟩ := G'.exists_cut_eq_localMinCut haV' hbV' hab
    have hsub_cut : G.edgeCut B ⊆ G'.edgeCut B := by
      intro e he; obtain ⟨u, w, huw, huB, hwB⟩ := mem_edgeCut_iff.mp he
      obtain ⟨hux, hwx⟩ := deleteVerts_singleton_no_incident hzero huw
      exact mem_edgeCut_iff.mpr ⟨u, w, (deleteVerts_isLink G {x}).mpr ⟨huw, hux, hwx⟩, huB, hwB⟩
    have hcut_le : G.cutCount B ≤ G'.cutCount B :=
      Set.ncard_le_ncard hsub_cut ((Set.toFinite E(G')).subset G'.edgeCut_subset_edgeSet)
    exact (G.localMinCut_le_cutCount haB hbB).trans (hcut_le.trans_eq hcard)
  exact le_antisymm hle1 hle2

private theorem exists_refinedSplitOff_aux :
    ∀ (n : ℕ) {α : Type u} {β : Type v} (G : Graph α β)
      [Finite V(G)] [G.Loopless] [Finite E(G)],
      G.IsEven → 3 ≤ V(G).ncard → ∀ {x : α}, x ∈ V(G) → G.cutCount {x} = n →
      ∀ {S : Set α}, S ⊆ V(G) \ {x} →
      (G.cutCount {x} = 0 ∨ 2 * G.betweenCount {x} S < G.cutCount {x}) →
      ∃ G' : Graph α β,
        V(G') = V(G) \ {x} ∧ Finite V(G') ∧ Finite E(G') ∧ G'.Loopless ∧ G'.IsEven ∧
        (∀ A : Set α, G'.cutCount (A \ {x}) ≤ G.cutCount A) ∧
        G'.induce S = G.induce S ∧
        (∀ A B : Set α, x ∉ A → x ∉ B → G.betweenCount A B ≤ G'.betweenCount A B) ∧
        (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
          G'.localMinCut a b = G.localMinCut a b) ∧
        (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
          G'.edgeReachability a b = G.edgeReachability a b) ∧
        (G.Connected →
          G'.Connected ∧
          ∀ [Nontrivial V(G)] [Finite V(G')] [Finite E(G')] [Nontrivial V(G')],
            G.minCutValue ≤ G'.minCutValue) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β G hV hL hE heven hV3 x hx hcut S hSsub hS
    have hfinish_conn :
        ∀ (G' : Graph α β),
          V(G') = V(G) \ {x} → Finite V(G') → Finite E(G') →
          (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
            G'.localMinCut a b = G.localMinCut a b) →
          (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
            G'.edgeReachability a b = G.edgeReachability a b) ∧
          (G.Connected →
            G'.Connected ∧
            ∀ [Nontrivial V(G)] [Finite V(G')] [Finite E(G')] [Nontrivial V(G')],
              G.minCutValue ≤ G'.minCutValue) := by
      intro G' hV' hV'fin hE'fin hloc
      have hreach : ∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
          G'.edgeReachability a b = G.edgeReachability a b := by
        intro a b ha hb hab
        rw [← G'.localMinCut_eq_edgeReachability (hV' ▸ ha) (hV' ▸ hb) hab,
          ← G.localMinCut_eq_edgeReachability ha.1 hb.1 hab, hloc a b ha hb hab]
      refine ⟨hreach, fun hconn ↦ ?_⟩
      have hV'card : V(G').ncard + 1 = V(G).ncard := by
        rw [hV', ← Set.ncard_singleton x]
        exact Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hx) (Set.toFinite V(G))
      have hconn' : G'.Connected := by
        rw [G'.connected_iff_forall_one_le_localMinCut (by omega)]
        intro a ha b hb hab
        rw [hV'] at ha hb; rw [hloc a b ha hb hab]
        exact (G.connected_iff_forall_one_le_localMinCut (by omega)).mp hconn a ha.1 b hb.1 hab
      refine ⟨hconn', ?_⟩
      intro _ _ _ _
      obtain ⟨B, hBsub, ⟨a, haB⟩, ⟨b, hbV', hbB⟩, hcardB⟩ := G'.exists_cut_eq_minCutValue
      have haV' : a ∈ V(G) \ {x} := hV' ▸ (hBsub haB)
      have hbV'' : b ∈ V(G) \ {x} := hV' ▸ hbV'
      have hab : a ≠ b := fun h ↦ hbB (h ▸ haB)
      calc G.minCutValue
          ≤ G.localMinCut a b := G.minCutValue_le_localMinCut haV'.1 hbV''.1 hab
        _ = G'.localMinCut a b := (hloc a b haV' hbV'' hab).symm
        _ ≤ G'.cutCount B := G'.localMinCut_le_cutCount haB hbB
        _ = G'.minCutValue := hcardB
    cases n with
    | zero =>
      let G' := G.deleteVerts {x}
      have hV' : V(G') = V(G) \ {x} := vertexSet_deleteVerts G {x}
      have hV'fin : Finite V(G') := by
        rw [hV']; exact ((Set.toFinite V(G)).subset Set.sdiff_subset).to_subtype
      have hE'fin : Finite E(G') :=
        ((Set.toFinite E(G)).subset deleteVerts_le.edgeSet_mono).to_subtype
      have hloc' : ∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
          G'.localMinCut a b = G.localMinCut a b :=
        fun a b ha hb hab ↦ deleteVerts_singleton_localMinCut_eq hcut ha hb hab
      obtain ⟨hreach', hconn'⟩ := hfinish_conn G' hV' hV'fin hE'fin hloc'
      exact ⟨G', hV', hV'fin, hE'fin,
        ⟨fun e z hz ↦ hL.not_isLoopAt e z ((deleteVerts_isLink G {x}).mp hz).1⟩,
        deleteVerts_singleton_isEven_of_cutCount_zero heven hcut,
        fun A ↦ deleteVerts_singleton_cutCount_sdiff_le x A,
        deleteVerts_singleton_induce_eq G fun hxS ↦ (hSsub hxS).2 rfl,
        fun A B hxA hxB ↦ deleteVerts_singleton_betweenCount_ge hxA hxB,
        hloc', hreach', hconn'⟩
    | succ m =>
      have hS_lt : 2 * G.betweenCount {x} S < G.cutCount {x} :=
        hS.resolve_left (fun h0 ↦ by omega)
      have hstep : ∃ G₁ : Graph α β,
          V(G₁) = V(G) ∧ Finite V(G₁) ∧ Finite E(G₁) ∧ G₁.Loopless ∧ G₁.IsEven ∧
          G₁.cutCount {x} < m + 1 ∧
          (G₁.cutCount {x} = 0 ∨ 2 * G₁.betweenCount {x} S < G₁.cutCount {x}) ∧
          (∀ A : Set α, G₁.cutCount A ≤ G.cutCount A) ∧
          G₁.induce S = G.induce S ∧
          (∀ A B : Set α, x ∉ A → x ∉ B → G.betweenCount A B ≤ G₁.betweenCount A B) ∧
          (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
            G₁.localMinCut a b = G.localMinCut a b) := by
        by_cases hbet_pos : 1 ≤ G.betweenCount {x} S
        · obtain ⟨u, huS, e₁, h₁⟩ := exists_isLink_of_one_le_betweenCount_singleton hbet_pos
          obtain ⟨v, _, e₂, h₂, hne, _, hind1, hbet1, hcut1, hloc1⟩ :=
            G.exists_looplessSplitOff_outside_localMinCut_eq heven hx hSsub huS h₁.symm hS_lt
          let G₁ := G.looplessSplitOff x u v e₁ e₂ h₁.symm h₂ hne
          have hsubE1 : E(G₁) ⊆ E(G) := by
            classical
            change E(G.looplessSplitOff x u v e₁ e₂ h₁.symm h₂ hne) ⊆ E(G)
            rw [G.looplessSplitOff_edgeSet]; split_ifs <;> exact Set.sdiff_subset
          exact ⟨G₁, G.looplessSplitOff_vertexSet x u v e₁ e₂ h₁.symm h₂ hne,
            by rw [G.looplessSplitOff_vertexSet]; exact hV,
            ((Set.toFinite E(G)).subset hsubE1).to_subtype,
            G.looplessSplitOff_loopless x u v e₁ e₂ h₁.symm h₂ hne,
            G.looplessSplitOff_isEven x u v e₁ e₂ h₁.symm h₂ hne heven,
            by dsimp only [G₁]; omega, .inr (by dsimp only [G₁]; omega),
            G.looplessSplitOff_cutCount_le x u v e₁ e₂ h₁.symm h₂ hne, hind1,
            (fun A B hxA hxB ↦
              G.looplessSplitOff_betweenCount_ge x u v e₁ e₂ h₁.symm h₂ hne hxA hxB),
            hloc1⟩
        · have hbet0 : G.betweenCount {x} S = 0 := by omega
          have hcut_pos : 1 ≤ G.betweenCount {x} (V(G) \ {x}) := by
            rw [← G.cutCount_eq_betweenCount {x}]; omega
          obtain ⟨u, huV', e₁, h₁⟩ := exists_isLink_of_one_le_betweenCount_singleton hcut_pos
          have hu_notS : u ∉ S := fun huS ↦ by
            have h1 := G.one_le_betweenCount_singleton_of_isLink h₁.symm huS; omega
          obtain ⟨v, _, e₂, h₂, hne, hloc1⟩ :=
            G.exists_looplessSplitOff_localMinCut_eq heven hx huV' h₁.symm
          let G₁ := G.looplessSplitOff x u v e₁ e₂ h₁.symm h₂ hne
          have hsubE1 : E(G₁) ⊆ E(G) := by
            classical
            change E(G.looplessSplitOff x u v e₁ e₂ h₁.symm h₂ hne) ⊆ E(G)
            rw [G.looplessSplitOff_edgeSet]; split_ifs <;> exact Set.sdiff_subset
          have hxS : x ∉ S := fun hxS ↦ (hSsub hxS).2 rfl
          have hbet1 : G₁.betweenCount {x} S = 0 :=
            G.looplessSplitOff_betweenCount_singleton_zero h₁.symm h₂ hne hbet0
          have hcut1 : G₁.cutCount {x} + 2 = G.cutCount {x} :=
            G.looplessSplitOff_cutCount_singleton_self h₁.symm h₂ hne
          exact ⟨G₁, G.looplessSplitOff_vertexSet x u v e₁ e₂ h₁.symm h₂ hne,
            by rw [G.looplessSplitOff_vertexSet]; exact hV,
            ((Set.toFinite E(G)).subset hsubE1).to_subtype,
            G.looplessSplitOff_loopless x u v e₁ e₂ h₁.symm h₂ hne,
            G.looplessSplitOff_isEven x u v e₁ e₂ h₁.symm h₂ hne heven,
            by omega,
            (if h0 : G₁.cutCount {x} = 0 then .inl h0 else .inr (by rw [hbet1]; omega)),
            G.looplessSplitOff_cutCount_le x u v e₁ e₂ h₁.symm h₂ hne,
            G.looplessSplitOff_induce_eq x u v e₁ e₂ h₁.symm h₂ hne hxS (.inl hu_notS),
            (fun A B hxA hxB ↦
              G.looplessSplitOff_betweenCount_ge x u v e₁ e₂ h₁.symm h₂ hne hxA hxB),
            hloc1⟩
      obtain ⟨G₁, hV1, hV1fin, hE1fin, hL1, heven1, hlt1, hS1, hcut1_le, hind1, hbet1_ge, hloc1⟩ :=
        hstep
      obtain ⟨G', hV', hV'fin, hE'fin, hL', heven', hcut', hind', hbet', hloc', _, _⟩ :=
        ih (G₁.cutCount {x}) hlt1 G₁ heven1 (by rw [hV1]; exact hV3) (by rw [hV1]; exact hx)
          rfl (by rw [hV1]; exact hSsub) hS1
      rw [hV1] at hV' hloc'
      have hloc_chain : ∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
          G'.localMinCut a b = G.localMinCut a b :=
        fun a b ha hb hab ↦ (hloc' a b ha hb hab).trans (hloc1 a b ha hb hab)
      obtain ⟨hreach', hconn'⟩ := hfinish_conn G' hV' hV'fin hE'fin hloc_chain
      exact ⟨G', hV', hV'fin, hE'fin, hL', heven',
        fun A ↦ (hcut' A).trans (hcut1_le A), hind'.trans hind1,
        fun A B hxA hxB ↦ (hbet1_ge A B hxA hxB).trans (hbet' A B hxA hxB),
        hloc_chain, hreach', hconn'⟩

/-- **Refined Splitting-Off Theorem**: given a finite loopless even multigraph `G` with
`3 ≤ V(G).ncard`, a vertex `x ∈ V(G)`, and a subset `S ⊆ V(G) \ {x}` such that
`G.cutCount {x} = 0` or `2 * G.betweenCount {x} S < G.cutCount {x}`, there exists a finite
loopless even multigraph `G'` on `V(G) \ {x}` such that:
1. `V(G') = V(G) \ {x}`;
2. `G'` is loopless and even;
3. `G'.cutCount (A \ {x}) ≤ G.cutCount A` for every `A : Set α`;
4. `G'.induce S = G.induce S` and `G.betweenCount A B ≤ G'.betweenCount A B` for `x ∉ A, x ∉ B`;
5. `G'.localMinCut a b = G.localMinCut a b` for all distinct `a, b ∈ V(G) \ {x}`;
6. `G'.edgeReachability a b = G.edgeReachability a b` for all distinct `a, b ∈ V(G) \ {x}`;
7. if `G` is connected, then `G'` is connected and `G.minCutValue ≤ G'.minCutValue`. -/
theorem exists_refinedSplitOff [Finite V(G)] [G.Loopless] [Finite E(G)]
    (heven : G.IsEven) (hV3 : 3 ≤ V(G).ncard) {x : α} (hx : x ∈ V(G))
    {S : Set α} (hSsub : S ⊆ V(G) \ {x})
    (hS : G.cutCount {x} = 0 ∨ 2 * G.betweenCount {x} S < G.cutCount {x}) :
    ∃ G' : Graph α β,
      V(G') = V(G) \ {x} ∧ Finite V(G') ∧ Finite E(G') ∧ G'.Loopless ∧ G'.IsEven ∧
      (∀ A : Set α, G'.cutCount (A \ {x}) ≤ G.cutCount A) ∧
      G'.induce S = G.induce S ∧
      (∀ A B : Set α, x ∉ A → x ∉ B → G.betweenCount A B ≤ G'.betweenCount A B) ∧
      (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        G'.localMinCut a b = G.localMinCut a b) ∧
      (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        G'.edgeReachability a b = G.edgeReachability a b) ∧
      (G.Connected →
        G'.Connected ∧
        ∀ [Nontrivial V(G)] [Finite V(G')] [Finite E(G')] [Nontrivial V(G')],
          G.minCutValue ≤ G'.minCutValue) :=
  exists_refinedSplitOff_aux (G.cutCount {x}) G heven hV3 hx rfl hSsub hS

/-- **Complete Splitting Off (`S = ∅`)**: any vertex `x` in a finite loopless even multigraph `G`
with `3 ≤ V(G).ncard` can be completely split off and removed, preserving looplessness, evenness,
all pairwise local minimum cuts, all pairwise edge reachabilities, connectivity, and global
minimum cut lower bounds. -/
theorem exists_completeSplitOff_empty [Finite V(G)] [G.Loopless] [Finite E(G)]
    (heven : G.IsEven) (hV3 : 3 ≤ V(G).ncard) {x : α} (hx : x ∈ V(G)) :
    ∃ G' : Graph α β,
      V(G') = V(G) \ {x} ∧ Finite V(G') ∧ Finite E(G') ∧ G'.Loopless ∧ G'.IsEven ∧
      (∀ A : Set α, G'.cutCount (A \ {x}) ≤ G.cutCount A) ∧
      (∀ A B : Set α, x ∉ A → x ∉ B → G.betweenCount A B ≤ G'.betweenCount A B) ∧
      (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        G'.localMinCut a b = G.localMinCut a b) ∧
      (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        G'.edgeReachability a b = G.edgeReachability a b) ∧
      (G.Connected →
        G'.Connected ∧
        ∀ [Nontrivial V(G)] [Finite V(G')] [Finite E(G')] [Nontrivial V(G')],
          G.minCutValue ≤ G'.minCutValue) := by
  have hS : G.cutCount {x} = 0 ∨ 2 * G.betweenCount {x} ∅ < G.cutCount {x} := by
    rw [G.betweenCount_empty_right, mul_zero]; omega
  obtain ⟨G', hV', hV'fin, hE'fin, hL', heven', hcut', _, hbet', hloc', hreach', hconn'⟩ :=
    G.exists_refinedSplitOff heven hV3 hx (Set.empty_subset _) hS
  exact ⟨G', hV', hV'fin, hE'fin, hL', heven', hcut', hbet', hloc', hreach', hconn'⟩

/-- **Connected Refined Splitting-Off Theorem**: when `G` is connected, `2 * G.betweenCount {x} S <
G.cutCount {x}` suffices directly for complete splitting off at `x` preserving `G.induce S`,
connectivity, `G.minCutValue ≤ G'.minCutValue`, all pairwise local minimum cuts, and all
pairwise edge reachabilities. -/
theorem exists_refinedSplitOff_connected [Finite V(G)] [G.Loopless] [Finite E(G)]
    (heven : G.IsEven) (hconn : G.Connected) (hV3 : 3 ≤ V(G).ncard) {x : α} (hx : x ∈ V(G))
    {S : Set α} (hSsub : S ⊆ V(G) \ {x}) (hS : 2 * G.betweenCount {x} S < G.cutCount {x}) :
    ∃ G' : Graph α β,
      V(G') = V(G) \ {x} ∧ Finite V(G') ∧ Finite E(G') ∧ G'.Loopless ∧ G'.IsEven ∧
      G'.Connected ∧ (∀ A : Set α, G'.cutCount (A \ {x}) ≤ G.cutCount A) ∧
      G'.induce S = G.induce S ∧
      (∀ A B : Set α, x ∉ A → x ∉ B → G.betweenCount A B ≤ G'.betweenCount A B) ∧
      (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        G'.localMinCut a b = G.localMinCut a b) ∧
      (∀ a b : α, a ∈ V(G) \ {x} → b ∈ V(G) \ {x} → a ≠ b →
        G'.edgeReachability a b = G.edgeReachability a b) ∧
      ∀ [Nontrivial V(G)] [Finite V(G')] [Finite E(G')] [Nontrivial V(G')],
        G.minCutValue ≤ G'.minCutValue := by
  obtain ⟨G', hV', hV'fin, hE'fin, hL', heven', hcut', hind', hbet', hloc', hreach', hconn'⟩ :=
    G.exists_refinedSplitOff heven hV3 hx hSsub (.inr hS)
  obtain ⟨hG'conn, hmin⟩ := hconn' hconn
  exact ⟨G', hV', hV'fin, hE'fin, hL', heven', hG'conn, hcut', hind', hbet', hloc', hreach', hmin⟩

end RefinedSplitOff

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

private theorem degree_eq_cutCount_singleton {α : Type u} {β : Type v} (G : Graph α β)
    [G.Loopless] [Finite E(G)] (u : α) :
    G.degree u = G.cutCount {u} := by
  have hloop : G.loopSet u = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he ↦ G.not_isLoopAt e u he
  have hinc : G.incidenceSet u = G.edgeCut {u} := by
    ext e
    simp only [mem_incidenceSet, Inc, mem_edgeCut_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, huv⟩ ↦ ⟨u, v, huv, rfl, huv.ne.symm⟩, fun ⟨a, b, hab, h1, _⟩ ↦ ⟨b, h1 ▸ hab⟩⟩
  rw [G.degree_eq_ncard_add_ncard_of_finite u, hloop, Set.ncard_empty, add_zero, hinc, cutCount_def]

private theorem isLink_complete_fin_iff (n : ℕ) (e : Sym2 (Fin n)) (x y : Fin n) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).IsLink e x y ↔ x ≠ y ∧ e = s(x, y) := by
  rw [ofSimpleGraph_isLink]
  refine ⟨?_, fun ⟨hxy, he⟩ ↦
    ⟨he, by rw [he, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hxy⟩⟩
  rintro ⟨rfl, he⟩; rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he; exact ⟨he, rfl⟩

private theorem loopless_complete_fin (n : ℕ) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).Loopless :=
  ⟨fun e x h ↦ ((isLink_complete_fin_iff n e x x).mp h).1 rfl⟩

private theorem connected_complete_fin (n : ℕ) [NeZero n] :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [vertexSet_ofSimpleGraph]⟩, fun u v _ _ ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl (by simp [vertexSet_ofSimpleGraph])
  · exact IsLink.reachable (e := s(u, v)) ((isLink_complete_fin_iff n s(u, v) u v).mpr ⟨huv, rfl⟩)

private theorem cutCount_complete_fin (n : ℕ) (Af : Finset (Fin n)) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cutCount (Af : Set (Fin n)) =
      Af.card * (n - Af.card) := by
  classical
  let Bf : Finset (Fin n) := Finset.univ \ Af
  have hBf : ∀ x, x ∈ Bf ↔ x ∉ Af := fun x ↦ by simp [Bf]
  let P : Finset (Fin n × Fin n) := Af ×ˢ Bf
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2)) (P : Set (Fin n × Fin n)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
    have h1' : a₁ ∈ Af ∧ b₁ ∉ Af := by simpa [P, hBf] using h1
    have h2' : a₂ ∈ Af ∧ b₂ ∉ Af := by simpa [P, hBf] using h2
    rcases Sym2.eq_iff.mp hEq with ⟨h1a, h1b⟩ | ⟨h1a, _⟩
    · dsimp only at h1a h1b; exact Prod.ext h1a h1b
    · dsimp only at h1a; exact absurd (h1a ▸ h1'.1) h2'.2
  have himg : (fun p : Fin n × Fin n ↦ s(p.1, p.2)) '' (P : Set (Fin n × Fin n)) =
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).edgeCut (Af : Set (Fin n)) := by
    ext e
    induction e using Sym2.inductionOn with | _ x y =>
      simp only [Set.mem_image, Finset.mem_coe, P, Finset.mem_product, hBf,
        mem_edgeCut_iff, isLink_complete_fin_iff]
      exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩ ↦ ⟨a, b, ⟨fun h ↦ hb (h ▸ ha), hEq.symm⟩, ha, hb⟩,
        fun ⟨a, b, ⟨_, hxy⟩, ha, hb⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hxy.symm⟩⟩
  rw [cutCount_def, ← himg, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ Af),
    Finset.card_univ, Fintype.card_fin]

private theorem cutCount_complete_fin_singleton (n : ℕ) (u : Fin n) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cutCount {u} = n - 1 := by
  have h := cutCount_complete_fin n {u}; simpa using h

private theorem sub_one_le_cutCount_complete_fin (n : ℕ) (A : Set (Fin n))
    (hA : A.Nonempty) (hAc : (V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) \ A).Nonempty) :
    n - 1 ≤ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cutCount A := by
  classical
  let Af : Finset (Fin n) := (Set.toFinite A).toFinset
  have hAf_coe : (Af : Set (Fin n)) = A := (Set.toFinite A).coe_toFinset
  have hpos : 0 < Af.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp (hAf_coe ▸ hA))
  have hlt : Af.card < n := by
    obtain ⟨y, _, hyA⟩ := hAc
    have hss : Af ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦
      hyA (hAf_coe ▸ (Finset.mem_coe.mpr (hEq ▸ Finset.mem_univ y)))
    simpa using Finset.card_lt_card hss
  rw [← hAf_coe, cutCount_complete_fin n Af]
  zify [show 1 ≤ n by omega, show Af.card ≤ n by omega]; nlinarith

private theorem sum_degree_finset_eq_two_mul_edgeSet {α : Type*} (G : Graph α (Sym2 α))
    [Finite E(G)] (Vf : Finset α) (hVf : (Vf : Set α) = V(G)) :
    ∑ v ∈ Vf, G.degree v = 2 * E(G).ncard := by
  have hsum := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (by rw [hVf] : (Vf : Set α) ⊆ V(G))
  have hcut : G.edgeCut V(G) = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
    obtain ⟨_, _, huv, _, hv⟩ := mem_edgeCut_iff.mp he; exact hv huv.right_mem
  rwa [hVf, G.induce_vertexSet, hcut, Set.ncard_empty, add_zero] at hsum

private theorem ncard_sym2_three {α : Type*} {e₁ e₂ e₃ : Sym2 α}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    ({e₁, e₂, e₃} : Set (Sym2 α)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]

private theorem localMinCut_complete_fin (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).localMinCut a b = n - 1 := by
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))
  refine le_antisymm ?_ ?_
  · have hle := G.localMinCut_le_cutCount (a := a) (b := b) (A := {a}) rfl hab.symm
    rwa [cutCount_complete_fin_singleton n a] at hle
  · obtain ⟨A, _, haA, hbA, hcard⟩ := G.exists_cut_eq_localMinCut
      (by simp [G] : a ∈ V(G)) (by simp [G] : b ∈ V(G)) hab
    rw [← hcard]
    exact sub_one_le_cutCount_complete_fin n A ⟨a, haA⟩ ⟨b, by simp [vertexSet_ofSimpleGraph], hbA⟩

/-- Positive witness: `K_5` is a finite loopless even connected graph on `5 ≥ 3` vertices with
`minCutValue = 4`, `{1}` is `0`-tight, and refined splitting off at `x = 0` with `S = {1}`
produces a finite loopless even connected graph `G'` on `V(K_5) \ {0}` preserving `induce {1}`,
all pairwise local minimum cuts (`= 4`), and `4 = K_5.minCutValue ≤ G'.minCutValue`. -/
theorem complete_fin_five_refinedSplitOff_witness :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))
    let _ : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
    G.Loopless ∧ G.IsEven ∧ G.Connected ∧ G.minCutValue = 4 ∧ G.IsXTight (0 : Fin 5) {1} ∧
    ∃ G' : Graph (Fin 5) (Sym2 (Fin 5)),
      V(G') = V(G) \ {0} ∧ G'.Loopless ∧ G'.IsEven ∧ G'.Connected ∧
      G'.induce {1} = G.induce {1} ∧
      (∀ a b : Fin 5, a ∈ V(G) \ {0} → b ∈ V(G) \ {0} → a ≠ b → G'.localMinCut a b = 4) ∧
      ∀ [Finite V(G')] [Finite E(G')] [Nontrivial V(G')], 4 ≤ G'.minCutValue := by
  intro G hnt
  have hL : G.Loopless := loopless_complete_fin 5
  have heven : G.IsEven := (G.isEven_iff_forall_even_degree).mpr fun u _ ↦ by
    rw [G.degree_eq_cutCount_singleton u, cutCount_complete_fin_singleton 5 u]; exact ⟨2, rfl⟩
  have hconn : G.Connected := connected_complete_fin 5
  have hmin : G.minCutValue = 4 := by
    refine le_antisymm ?_ ?_
    · have hle := G.minCutValue_le_of_subset (Set.singleton_subset_iff.mpr (by simp [G]))
        ⟨0, rfl⟩ ⟨1, by simp [G], by decide⟩
      rwa [← cutCount_def, cutCount_complete_fin_singleton 5 0] at hle
    · obtain ⟨A, _, hA, hAc, hcard⟩ := G.exists_cut_eq_minCutValue
      rw [← hcard, ← cutCount_def]; exact sub_one_le_cutCount_complete_fin 5 A hA hAc
  have htight : G.IsXTight (0 : Fin 5) {1} := by
    refine ⟨fun y hy ↦ ⟨by simp [G], by simp_all⟩, ⟨(1 : Fin 5), rfl⟩,
      ⟨2, ⟨by simp [G], by decide⟩, by decide⟩, (1 : Fin 5), rfl,
      (2 : Fin 5), ⟨⟨by simp [G], by decide⟩, by decide⟩, ?_⟩
    rw [cutCount_complete_fin_singleton 5 1, localMinCut_complete_fin 5 1 2 (by decide)]
  have hV3 : 3 ≤ V(G).ncard := by
    rw [vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hSsub : ({1} : Set (Fin 5)) ⊆ V(G) \ {0} := fun y hy ↦ ⟨by simp [G], by simp_all⟩
  have hbet : G.betweenCount {0} {1} = 1 := by
    have hset : {e ∈ E(G) | ∃ x ∈ ({0} : Set (Fin 5)), ∃ y ∈ ({1} : Set (Fin 5)),
        G.IsLink e x y} = {s((0 : Fin 5), (1 : Fin 5))} := by
      ext e; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, x, hx0, y, hy1, h⟩ ↦ by
          rw [hx0, hy1] at h; exact ((isLink_complete_fin_iff 5 e 0 1).mp h).2, ?_⟩
      rintro rfl
      have h01 : G.IsLink s(0, 1) (0 : Fin 5) (1 : Fin 5) :=
        (isLink_complete_fin_iff 5 s(0, 1) 0 1).mpr ⟨by decide, rfl⟩
      exact ⟨h01.edge_mem, 0, rfl, 1, rfl, h01⟩
    rw [betweenCount_def, hset, Set.ncard_singleton]
  have hS_lt : 2 * G.betweenCount {0} {1} < G.cutCount {0} := by
    rw [hbet, cutCount_complete_fin_singleton 5 0]; omega
  obtain ⟨G', hV', _, _, hL', heven', hG'conn, _, hind', _, hloc', _, hmin'⟩ :=
    G.exists_refinedSplitOff_connected heven hconn hV3 (by simp [G]) hSsub hS_lt
  refine ⟨hL, heven, hconn, hmin, htight, G', hV', hL', heven', hG'conn, hind', ?_, ?_⟩
  · intro a b ha hb hab; rw [hloc' a b ha hb hab, localMinCut_complete_fin 5 a b hab]
  · intro _ _ _; have h4 : G.minCutValue ≤ G'.minCutValue := hmin'; omega

/-- Sharpness witness for `3 ≤ V(G).ncard`: the `2`-vertex even banana graph
`banana (0 : Fin 2) 1 ({false, true} : Set Bool)` is finite, loopless, even, connected, and
has `minCutValue = 2`, yet any graph `G'` on `V(G) \ {0}` has only one vertex (`V(G').Subsingleton`)
and if loopless has `E(G') = ∅`. -/
theorem banana_fin_two_sharpness :
    let G := banana (0 : Fin 2) 1 ({false, true} : Set Bool)
    let _ : Fintype V(G) := by rw [vertexSet_banana]; infer_instance
    let _ : Fintype E(G) := by rw [edgeSet_banana]; infer_instance
    let _ : Nontrivial V(G) := ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, by simp⟩⟩
    G.Loopless ∧ G.IsEven ∧ G.Connected ∧ V(G).ncard = 2 ∧ G.minCutValue = 2 ∧
    ∀ G' : Graph (Fin 2) Bool, V(G') = V(G) \ {0} →
      V(G').Subsingleton ∧ (G'.Loopless → E(G') = ∅) := by
  intro G _ _ _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hL : G.Loopless := ⟨fun e x h ↦ by simp [G] at h⟩
  have hcut0 : G.cutCount {0} = 2 := by
    rw [cutCount_def, edgeCut_banana_singleton h01 _]
    exact Set.ncard_pair (by decide : (false : Bool) ≠ true)
  have hcut1 : G.cutCount {1} = 2 := by
    have hV : V(G) = {0, 1} := vertexSet_banana 0 1 _
    have hcompl : V(G) \ {0} = {1} := by rw [hV]; ext x; fin_cases x <;> decide
    have hcc : G.cutCount (V(G) \ {0}) = G.cutCount {0} := G.cutCount_compl {0}
    rw [hcompl, hcut0] at hcc; exact hcc
  have heven : G.IsEven := by
    rw [G.isEven_iff_forall_even_degree]
    intro u hu; rw [G.degree_eq_cutCount_singleton u]
    rcases hu with rfl | rfl <;> [rw [hcut0]; rw [hcut1]] <;> exact ⟨1, rfl⟩
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana ⟨false, by simp⟩)
  have hVcard : V(G).ncard = 2 := by rw [vertexSet_banana, Set.ncard_pair h01]
  have hmin : G.minCutValue = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := G.minCutValue_le_of_subset (Set.singleton_subset_iff.mpr (by simp [G]))
        ⟨0, rfl⟩ ⟨1, by simp [G], h01.symm⟩
      rwa [← cutCount_def, hcut0] at hle
    · obtain ⟨A, hAsub, ⟨a, haA⟩, ⟨b, hbV, hbA⟩, hcard⟩ := G.exists_cut_eq_minCutValue
      have hA01 : A = {0} ∨ A = {1} := by
        have hab : a ≠ b := fun h ↦ hbA (h ▸ haA)
        have hV : V(G) = {0, 1} := vertexSet_banana 0 1 _
        rcases hV ▸ (hAsub haA) with rfl | rfl <;> rcases hV ▸ hbV with rfl | rfl
        · exact absurd rfl hab
        · exact .inl (Set.eq_singleton_iff_unique_mem.mpr ⟨haA, fun y hy ↦
            (hV ▸ hAsub hy).resolve_right (fun hy1 ↦ hbA (hy1 ▸ hy))⟩)
        · exact .inr (Set.eq_singleton_iff_unique_mem.mpr ⟨haA, fun y hy ↦
            (hV ▸ hAsub hy).resolve_left (fun hy0 ↦ hbA (hy0 ▸ hy))⟩)
        · exact absurd rfl hab
      rw [← hcard, ← cutCount_def]
      rcases hA01 with rfl | rfl <;> [rw [hcut0]; rw [hcut1]]
  refine ⟨hL, heven, hconn, hVcard, hmin, fun G' hV' ↦ ?_⟩
  have hV'1 : V(G') = {1} := by rw [hV', vertexSet_banana]; ext x; fin_cases x <;> decide
  refine ⟨fun x hx y hy ↦ ?_, fun hL' ↦ ?_⟩
  · rw [hV'1] at hx hy; exact hx.trans hy.symm
  · refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    obtain ⟨x, y, hxy⟩ := G'.exists_isLink_of_mem_edgeSet he
    have hx1 : x = 1 := by simpa [hV'1] using hxy.left_mem
    have hy1 : y = 1 := by simpa [hV'1] using hxy.right_mem
    rw [hx1, hy1] at hxy; exact hL'.not_isLoopAt e 1 hxy

/-- Sharpness witness for `G.IsEven`: `K_4` is finite, loopless, connected, has
`V(K_4).ncard = 4 ≥ 3` and `K_4.localMinCut a b = 3` for all distinct `a, b ∈ V(K_4) \ {0}`,
yet `¬ K_4.IsEven` and no loopless finite-edge graph `G'` on `V(K_4) \ {0}` with `E(G').ncard ≤ 4`
preserves all pairwise local minimum cuts (`= 3`). -/
theorem complete_fin_four_not_isEven_sharpness :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    G.Loopless ∧ ¬ G.IsEven ∧ G.Connected ∧ V(G).ncard = 4 ∧
    (∀ a b : Fin 4, a ∈ V(G) \ {0} → b ∈ V(G) \ {0} → a ≠ b → G.localMinCut a b = 3) ∧
    ∀ G' : Graph (Fin 4) (Sym2 (Fin 4)),
      V(G') = V(G) \ {0} → G'.Loopless → ∀ [Finite E(G')], E(G').ncard ≤ 4 →
      ¬ (∀ a b : Fin 4, a ∈ V(G) \ {0} → b ∈ V(G) \ {0} → a ≠ b →
        G'.localMinCut a b = 3) := by
  intro G
  have hL : G.Loopless := loopless_complete_fin 4
  have hnot_even : ¬ G.IsEven := by
    intro heven
    have h0 := (G.isEven_iff_forall_even_degree.mp heven) 0 (by simp [G])
    rw [G.degree_eq_cutCount_singleton 0, cutCount_complete_fin_singleton 4 0] at h0
    rcases h0 with ⟨k, hk⟩; omega
  have hconn : G.Connected := connected_complete_fin 4
  have hVcard : V(G).ncard = 4 := by
    rw [vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hloc3 : ∀ a b : Fin 4, a ∈ V(G) \ {0} → b ∈ V(G) \ {0} → a ≠ b →
      G.localMinCut a b = 3 := fun a b _ _ hab ↦ localMinCut_complete_fin 4 a b hab
  refine ⟨hL, hnot_even, hconn, hVcard, hloc3, fun G' hV' hL' _ hE' hpres ↦ ?_⟩
  classical
  have _ : Finite V(G') := ((Set.toFinite V(G)).subset (hV' ▸ Set.sdiff_subset)).to_subtype
  let Vf : Finset (Fin 4) := {1, 2, 3}
  have hVf_coe : (Vf : Set (Fin 4)) = V(G') := by
    rw [hV', vertexSet_ofSimpleGraph]; ext x; fin_cases x <;> decide
  have hsum := sum_degree_finset_eq_two_mul_edgeSet G' Vf hVf_coe
  have hge3 : ∀ v ∈ Vf, 3 ≤ G'.degree v := by
    intro v hv
    have hv' : v ∈ V(G) \ {0} := by rw [← hV', ← hVf_coe]; exact hv
    obtain ⟨w, hw', hvw⟩ : ∃ w ∈ V(G) \ {0}, v ≠ w := by
      fin_cases v
      · exact absurd hv (by decide)
      · exact ⟨2, ⟨by simp [G], by decide⟩, by decide⟩
      all_goals exact ⟨1, ⟨by simp [G], by decide⟩, by decide⟩
    rw [G'.degree_eq_cutCount_singleton v, ← hpres v w hv' hw' hvw]
    exact G'.localMinCut_le_cutCount rfl hvw.symm
  have hsum_ge : 9 ≤ ∑ v ∈ Vf, G'.degree v := by
    have h9 : ∑ _v ∈ Vf, 3 ≤ ∑ v ∈ Vf, G'.degree v := Finset.sum_le_sum hge3
    have hc3 : (∑ _v ∈ Vf, 3) = 9 := by decide
    omega
  omega

/-- Sharpness witness for `2 * G.betweenCount {x} S < G.cutCount {x}`: in `K_5` at `x = 0` with
`S = {1, 2, 3} ⊆ V(K_5) \ {0}`, we have `2 * K_5.betweenCount {0} S = 6 > 4 = K_5.cutCount {0}`,
and no loopless finite-edge graph `G'` on `V(K_5) \ {0}` with `E(G').ncard ≤ 8` can satisfy both
`G'.induce S = K_5.induce S` and `∀ a b ∈ V(K_5) \ {0}, a ≠ b → G'.localMinCut a b = 4`. -/
theorem complete_fin_five_betweenCount_sharpness :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))
    let S : Set (Fin 5) := {1, 2, 3}
    S ⊆ V(G) \ {0} ∧ 2 * G.betweenCount {0} S = 6 ∧ G.cutCount {0} = 4 ∧
    ∀ G' : Graph (Fin 5) (Sym2 (Fin 5)),
      V(G') = V(G) \ {0} → G'.Loopless → ∀ [Finite E(G')], E(G').ncard ≤ 8 →
      G'.induce S = G.induce S →
      ¬ (∀ a b : Fin 5, a ∈ V(G) \ {0} → b ∈ V(G) \ {0} → a ≠ b →
        G'.localMinCut a b = 4) := by
  intro G S
  have hSsub : S ⊆ V(G) \ {0} := fun y hy ↦
    ⟨by simp [G], by rcases hy with rfl | rfl | rfl <;> decide⟩
  have hbet : G.betweenCount {0} S = 3 := by
    have hset : {e ∈ E(G) | ∃ x ∈ ({0} : Set (Fin 5)), ∃ y ∈ S, G.IsLink e x y} =
        {s((0 : Fin 5), (1 : Fin 5)), s((0 : Fin 5), (2 : Fin 5)),
          s((0 : Fin 5), (3 : Fin 5))} := by
      ext e; simp only [Set.mem_sep_iff, Set.mem_singleton_iff, Set.mem_insert_iff, S]
      constructor
      · rintro ⟨_, x, rfl, y, rfl | rfl | rfl, h⟩
        · exact .inl ((isLink_complete_fin_iff 5 e 0 1).mp h).2
        · exact .inr (.inl ((isLink_complete_fin_iff 5 e 0 2).mp h).2)
        · exact .inr (.inr ((isLink_complete_fin_iff 5 e 0 3).mp h).2)
      · rintro (rfl | rfl | rfl)
        · have h := (isLink_complete_fin_iff 5 s(0, 1) (0 : Fin 5) (1 : Fin 5)).mpr ⟨by decide, rfl⟩
          exact ⟨h.edge_mem, 0, rfl, 1, .inl rfl, h⟩
        · have h := (isLink_complete_fin_iff 5 s(0, 2) (0 : Fin 5) (2 : Fin 5)).mpr ⟨by decide, rfl⟩
          exact ⟨h.edge_mem, 0, rfl, 2, .inr (.inl rfl), h⟩
        · have h := (isLink_complete_fin_iff 5 s(0, 3) (0 : Fin 5) (3 : Fin 5)).mpr ⟨by decide, rfl⟩
          exact ⟨h.edge_mem, 0, rfl, 3, .inr (.inr rfl), h⟩
    rw [betweenCount_def, hset]
    exact ncard_sym2_three (by decide) (by decide) (by decide)
  refine ⟨hSsub, by omega, cutCount_complete_fin_singleton 5 0,
    fun G' hV' hL' _ hE' hind' hpres ↦ ?_⟩
  classical
  have _ : Finite V(G') := ((Set.toFinite V(G)).subset (hV' ▸ Set.sdiff_subset)).to_subtype
  let Sf : Finset (Fin 5) := {1, 2, 3}
  have hSf_coe : (Sf : Set (Fin 5)) = S := by ext x; simp [Sf, S]
  have hsumS := G'.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut
    (hV' ▸ (hSf_coe ▸ hSsub) : (Sf : Set (Fin 5)) ⊆ V(G'))
  rw [hSf_coe, hind'] at hsumS
  have hGS_card : E(G.induce S).ncard = 3 := by
    have hset : E(G.induce S) =
        {s((1 : Fin 5), (2 : Fin 5)), s((1 : Fin 5), (3 : Fin 5)),
          s((2 : Fin 5), (3 : Fin 5))} := by
      ext e
      simp only [edgeSet_induce, Set.mem_ofPred_eq, S, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, b, h, ha, hb⟩
        have heq := ((isLink_complete_fin_iff 5 e a b).mp h).2
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp_all [Sym2.eq_swap]
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, 2, (isLink_complete_fin_iff 5 s(1, 2) (1 : Fin 5) (2 : Fin 5)).mpr
            ⟨by decide, rfl⟩, .inl rfl, .inr (.inl rfl)⟩
        · exact ⟨1, 3, (isLink_complete_fin_iff 5 s(1, 3) (1 : Fin 5) (3 : Fin 5)).mpr
            ⟨by decide, rfl⟩, .inl rfl, .inr (.inr rfl)⟩
        · exact ⟨2, 3, (isLink_complete_fin_iff 5 s(2, 3) (2 : Fin 5) (3 : Fin 5)).mpr
            ⟨by decide, rfl⟩, .inr (.inl rfl), .inr (.inr rfl)⟩
    rw [hset]
    exact ncard_sym2_three (by decide) (by decide) (by decide)
  have hcutS_eq : (G'.edgeCut S).ncard = G'.degree 4 := by
    have hcompl : V(G') \ S = {4} := by
      rw [hV', vertexSet_ofSimpleGraph]; ext x; fin_cases x <;> simp [S]
    rw [← cutCount_def, ← G'.cutCount_compl S, hcompl, G'.degree_eq_cutCount_singleton 4]
  rw [hGS_card, hcutS_eq] at hsumS
  have hge4 : ∀ v ∈ ({1, 2, 3, 4} : Finset (Fin 5)), 4 ≤ G'.degree v := by
    intro v hv
    have hv' : v ∈ V(G) \ {0} := by rw [vertexSet_ofSimpleGraph]; fin_cases v <;> simp_all
    obtain ⟨w, hw', hvw⟩ : ∃ w ∈ V(G) \ {0}, v ≠ w := by
      fin_cases v
      · exact absurd hv (by decide)
      · exact ⟨2, ⟨by simp [G], by decide⟩, by decide⟩
      all_goals exact ⟨1, ⟨by simp [G], by decide⟩, by decide⟩
    rw [G'.degree_eq_cutCount_singleton v, ← hpres v w hv' hw' hvw]
    exact G'.localMinCut_le_cutCount rfl hvw.symm
  have hsumS_ge : 12 ≤ ∑ v ∈ Sf, G'.degree v :=
    (by decide : (∑ _v ∈ Sf, 4) = 12) ▸
      Finset.sum_le_sum fun v hv ↦ hge4 v (by fin_cases v <;> simp_all [Sf])
  let Vf : Finset (Fin 5) := {1, 2, 3, 4}
  have hVf_coe : (Vf : Set (Fin 5)) = V(G') := by
    rw [hV', vertexSet_ofSimpleGraph]; ext x; fin_cases x <;> decide
  have hsumV := sum_degree_finset_eq_two_mul_edgeSet G' Vf hVf_coe
  have hsumV_eq : ∑ v ∈ Vf, G'.degree v = (∑ v ∈ Sf, G'.degree v) + G'.degree 4 := by
    rw [(by decide : Vf = insert 4 Sf), Finset.sum_insert (by decide), add_comm]
  omega

end Witnesses

end Graph
