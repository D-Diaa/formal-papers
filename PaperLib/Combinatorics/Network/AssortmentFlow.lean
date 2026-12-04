/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.ChoiceDominance
public import PaperLib.Optimization.Robust.AssortmentOptimization
public import PaperLib.Combinatorics.Network.MinCostFlow

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Compact

/-!
# Two-Assortment Robust Evaluation via Minimum-Cost Network Flows

Exact combinatorial and network-flow reduction for worst-case revenue evaluation over ranking-based
discrete choice models with two historical assortments `S₁, S₂`:

1. **Consistent choice pairs (`Optimization.twoAssortmentPairs`)**: acyclicity characterization,
   exact cardinality, and quadratic upper bounds.
2. **Dominance-closed assortments (`Optimization.twoAssortmentClosedAssortment`,
   `Optimization.twoAssortmentClosedFamily`)**: quadratic parametrization of all dominance-closed
   assortments containing the least alternative `a₀`.
3. **Twelve-case minimum consistent revenue (`Optimization.finsetMinOr`,
   `Optimization.twoAssortmentMinRev`)**: closed-form reachability evaluation of
   `ProbabilityTheory.minConsistentRevenue` for `M = 2` and range bounds.
4. **Canonical bipartite minimum-cost flow and tripartite comparison
   (`Optimization.TwoAssortmentVertex`, `Optimization.TwoAssortmentArc`,
   `Optimization.twoAssortmentTupleDistEquivExcessFlow`,
   `Optimization.exists_isMinCost_twoAssortmentFlow`,
   `Optimization.sInf_twoAssortmentRepairedTripartite_eq_sInf_excessFlow`,
   `Optimization.twoAssortmentLiteralTripartite_strictly_less_witness`)**: exact bijection with
   `TauCeti.ExcessFlow`, attainment and complementary-slack strong duality, equivalence with the
   repaired tripartite formulation, and a `Fin 4` strict-relaxation witness for the literal one.
-/

public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory TauCeti

/-! ### 1. Two-Assortment Consistent Choice Pairs -/

section TwoAssortmentPairs

variable {α : Type*}

/-- Finite set of consistent selection pairs `(i₁, i₂)` across `S₁, S₂`. -/
@[expose] def twoAssortmentPairs [DecidableEq α] (S₁ S₂ : Finset α) : Finset (α × α) :=
  ((S₁ \ S₂) ×ˢ S₂) ∪ (S₁ ×ˢ (S₂ \ S₁)) ∪ (S₁ ∩ S₂).image (fun i ↦ (i, i))
/-- Definitional unfolding of `Optimization.twoAssortmentPairs`. -/
theorem twoAssortmentPairs_def [DecidableEq α] (S₁ S₂ : Finset α) :
    twoAssortmentPairs S₁ S₂ =
      ((S₁ \ S₂) ×ˢ S₂) ∪ (S₁ ×ˢ (S₂ \ S₁)) ∪ (S₁ ∩ S₂).image (fun i ↦ (i, i)) := rfl
/-- Membership characterization for `Optimization.twoAssortmentPairs`. -/
@[simp, grind =] theorem mem_twoAssortmentPairs [DecidableEq α] {S₁ S₂ : Finset α} {p : α × α} :
    p ∈ twoAssortmentPairs S₁ S₂ ↔
      p.1 ∈ S₁ ∧ p.2 ∈ S₂ ∧ (p.1 ∉ S₂ ∨ p.2 ∉ S₁ ∨ p.1 = p.2) := by
  rcases p with ⟨i₁, i₂⟩
  simp only [twoAssortmentPairs_def, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_inter, Prod.mk.injEq]
  constructor
  · rintro ((⟨⟨_, _⟩, _⟩ | ⟨_, _, _⟩) | ⟨_, ⟨_, _⟩, rfl, rfl⟩) <;> tauto
  · rintro ⟨h1, h2, h1n2 | h2n1 | rfl⟩
    · exact Or.inl (Or.inl ⟨⟨h1, h1n2⟩, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2, h2n1⟩)
    · by_cases h12 : i₁ ∈ S₂ <;>
        [exact Or.inr ⟨i₁, ⟨h1, h12⟩, rfl, rfl⟩; exact Or.inl (Or.inl ⟨⟨h1, h12⟩, h2⟩)]
/-- Explicit membership equivalence for `Optimization.twoAssortmentPairs` using set differences. -/
theorem mem_twoAssortmentPairs_iff [DecidableEq α] {S₁ S₂ : Finset α} {i₁ i₂ : α} :
    (i₁, i₂) ∈ twoAssortmentPairs S₁ S₂ ↔
      i₁ ∈ S₁ ∧ i₂ ∈ S₂ ∧ (i₁ ∈ S₁ \ S₂ ∨ i₂ ∈ S₂ \ S₁ ∨ i₁ = i₂) := by
  rw [mem_twoAssortmentPairs]; simp only [Finset.mem_sdiff]; tauto

private lemma twoAssortment_adj_iff (S₁ S₂ : Finset α) (sel : Fin 2 → α) (u v : α) :
    (choiceDominanceDigraph ![S₁, S₂] sel).Adj u v ↔
      (u ∈ S₁ ∧ u ≠ sel 0 ∧ v = sel 0) ∨ (u ∈ S₂ ∧ u ≠ sel 1 ∧ v = sel 1) := by
  rw [choiceDominanceDigraph_adj]; constructor
  · rintro ⟨m, hm, hne, hv⟩; fin_cases m
    · exact Or.inl ⟨hm, hne, hv⟩
    · exact Or.inr ⟨hm, hne, hv⟩
  · rintro (⟨h1, hne, hv⟩ | ⟨h2, hne, hv⟩)
    · exact ⟨0, h1, hne, hv⟩
    · exact ⟨1, h2, hne, hv⟩

private lemma isAcyclic_choiceDominanceDigraph_two_iff (S₁ S₂ : Finset α) (sel : Fin 2 → α) :
    (choiceDominanceDigraph ![S₁, S₂] sel).IsAcyclic ↔
      (sel 0 ∉ S₂ ∨ sel 1 ∉ S₁ ∨ sel 0 = sel 1) := by
  constructor
  · intro hacyc; by_contra h; push Not at h; rcases h with ⟨h02, h11, hne⟩
    exact hacyc (sel 0) (Relation.TransGen.tail
      (.single ((twoAssortment_adj_iff S₁ S₂ sel _ _).mpr (Or.inr ⟨h02, hne, rfl⟩)))
      ((twoAssortment_adj_iff S₁ S₂ sel _ _).mpr (Or.inl ⟨h11, hne.symm, rfl⟩)))
  · intro hor v hvv
    obtain ⟨m, rfl⟩ := exists_eq_sel_of_transGen_choiceDominanceDigraph hvv
    have h0 : ∀ y, (choiceDominanceDigraph ![S₁, S₂] sel).Adj (sel 0) y →
        sel 0 ∈ S₂ ∧ sel 0 ≠ sel 1 ∧ y = sel 1 := fun y h ↦ by
      rcases (twoAssortment_adj_iff S₁ S₂ sel _ _).mp h with ⟨_, hn, _⟩ | h
      · exact absurd rfl hn
      · exact h
    have h1 : ∀ y, (choiceDominanceDigraph ![S₁, S₂] sel).Adj (sel 1) y →
        sel 1 ∈ S₁ ∧ sel 1 ≠ sel 0 ∧ y = sel 0 := fun y h ↦ by
      rcases (twoAssortment_adj_iff S₁ S₂ sel _ _).mp h with h | ⟨_, hn, _⟩
      · exact h
      · exact absurd rfl hn
    obtain ⟨w, hmw, hwm⟩ := Relation.TransGen.head'_iff.mp hvv
    fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hmw hwm
    · obtain ⟨h02, hne, rfl⟩ := h0 w hmw
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwm with heq | htr
      · exact hne heq
      · obtain ⟨u, h1u, _⟩ := Relation.TransGen.head'_iff.mp htr
        have ⟨h11, _, _⟩ := h1 u h1u; tauto
    · obtain ⟨h11, hne, rfl⟩ := h1 w hmw
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwm with heq | htr
      · exact hne heq
      · obtain ⟨u, h0u, _⟩ := Relation.TransGen.head'_iff.mp htr
        have ⟨h02, _, _⟩ := h0 u h0u; tauto

/-- A two-assortment selection tuple `sel : Fin 2 → α` is consistent if and only if
`(sel 0, sel 1) ∈ twoAssortmentPairs S₁ S₂`. -/
theorem mem_consistentChoiceTuples_two_iff [Fintype α] [LinearOrder α]
    {S₁ S₂ : Finset α} {sel : Fin 2 → α} :
    sel ∈ consistentChoiceTuples ![S₁, S₂] ↔ (sel 0, sel 1) ∈ twoAssortmentPairs S₁ S₂ := by
  rw [mem_consistentChoiceTuples_iff_isAcyclic, isAcyclic_choiceDominanceDigraph_two_iff,
    mem_twoAssortmentPairs]
  have hmem : (∀ m : Fin 2, sel m ∈ ![S₁, S₂] m) ↔ sel 0 ∈ S₁ ∧ sel 1 ∈ S₂ :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ m ↦ by fin_cases m <;> assumption⟩
  rw [hmem, and_assoc]

/-- Exact cardinality formula for `Optimization.twoAssortmentPairs`. -/
theorem card_twoAssortmentPairs [DecidableEq α] (S₁ S₂ : Finset α) :
    (twoAssortmentPairs S₁ S₂).card =
      (S₁ \ S₂).card * S₂.card + (S₂ \ S₁).card * (S₁ ∩ S₂).card + (S₁ ∩ S₂).card := by
  have heq : twoAssortmentPairs S₁ S₂ =
      ((S₁ \ S₂) ×ˢ S₂) ∪ ((S₁ ∩ S₂) ×ˢ (S₂ \ S₁)) ∪ (S₁ ∩ S₂).image (fun i ↦ (i, i)) := by
    ext ⟨i₁, i₂⟩
    simp only [mem_twoAssortmentPairs, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_inter, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h1n2 | h2n1 | rfl⟩
      · exact Or.inl (Or.inl ⟨⟨h1, h1n2⟩, h2⟩)
      · by_cases h12 : i₁ ∈ S₂ <;> [exact Or.inl (Or.inr ⟨⟨h1, h12⟩, h2, h2n1⟩);
          exact Or.inl (Or.inl ⟨⟨h1, h12⟩, h2⟩)]
      · by_cases h12 : i₁ ∈ S₂ <;> [exact Or.inr ⟨i₁, ⟨h1, h12⟩, rfl, rfl⟩;
          exact Or.inl (Or.inl ⟨⟨h1, h12⟩, h2⟩)]
    · rintro ((⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _, _⟩) | ⟨_, ⟨_, _⟩, rfl, rfl⟩) <;> tauto
  have hd12 : Disjoint ((S₁ \ S₂) ×ˢ S₂) ((S₁ ∩ S₂) ×ˢ (S₂ \ S₁)) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ hA hB ↦ by
      simp only [Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_inter] at hA hB; exact hA.1.2 hB.1.2
  have hd123 : Disjoint (((S₁ \ S₂) ×ˢ S₂) ∪ ((S₁ ∩ S₂) ×ˢ (S₂ \ S₁)))
      ((S₁ ∩ S₂).image (fun i ↦ (i, i))) :=
    Finset.disjoint_left.mpr fun ⟨_, _⟩ hAB hC ↦ by
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_sdiff, Finset.mem_inter,
        Finset.mem_image, Prod.mk.injEq] at hAB hC
      rcases hC with ⟨i, ⟨hi1, hi2⟩, rfl, rfl⟩
      rcases hAB with ⟨⟨_, h⟩, _⟩ | ⟨_, _, h⟩ <;> [exact h hi2; exact h hi1]
  rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_product, Finset.card_product,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using congrArg Prod.fst h),
    mul_comm (S₁ ∩ S₂).card]

/-- Cardinality of `Optimization.twoAssortmentPairs` is at most `S₁.card * S₂.card`. -/
theorem card_twoAssortmentPairs_le [DecidableEq α] (S₁ S₂ : Finset α) :
    (twoAssortmentPairs S₁ S₂).card ≤ S₁.card * S₂.card :=
  (Finset.card_le_card fun _ hp ↦ Finset.mem_product.mpr
    ⟨(mem_twoAssortmentPairs.mp hp).1, (mem_twoAssortmentPairs.mp hp).2.1⟩).trans_eq
    (Finset.card_product S₁ S₂)

/-- Quadratic cardinality bound for `Optimization.twoAssortmentPairs`. -/
theorem card_twoAssortmentPairs_le_sq [Fintype α] [DecidableEq α] (S₁ S₂ : Finset α) :
    (twoAssortmentPairs S₁ S₂).card ≤ (Fintype.card α) ^ 2 := by
  rw [sq]; exact (card_twoAssortmentPairs_le S₁ S₂).trans
    (Nat.mul_le_mul (Finset.card_le_univ S₁) (Finset.card_le_univ S₂))

end TwoAssortmentPairs

/-! ### 2. Two-Assortment Dominance-Closed Assortment Family -/

section DominanceClosedFamily

variable {α : Type*}

/-- Canonical two-assortment dominance-closed assortment determined by thresholds `i₁, i₂`. -/
@[expose] def twoAssortmentClosedAssortment [LinearOrder α] (S₁ S₂ : Finset α)
    (i₁ i₂ : α) : Finset α :=
  (S₁ ∩ S₂) ∪ (S₁ \ S₂).filter (fun j ↦ i₁ ≤ j) ∪ (S₂ \ S₁).filter (fun j ↦ i₂ ≤ j)
/-- Definitional unfolding of `Optimization.twoAssortmentClosedAssortment`. -/
theorem twoAssortmentClosedAssortment_def [LinearOrder α] (S₁ S₂ : Finset α) (i₁ i₂ : α) :
    twoAssortmentClosedAssortment S₁ S₂ i₁ i₂ =
      (S₁ ∩ S₂) ∪ (S₁ \ S₂).filter (fun j ↦ i₁ ≤ j) ∪ (S₂ \ S₁).filter (fun j ↦ i₂ ≤ j) := rfl
/-- Membership characterization for `Optimization.twoAssortmentClosedAssortment`. -/
@[simp, grind =] theorem mem_twoAssortmentClosedAssortment [LinearOrder α] {S₁ S₂ : Finset α}
    {i₁ i₂ j : α} :
    j ∈ twoAssortmentClosedAssortment S₁ S₂ i₁ i₂ ↔
      (j ∈ S₁ ∧ j ∈ S₂) ∨ (j ∈ S₁ ∧ j ∉ S₂ ∧ i₁ ≤ j) ∨ (j ∈ S₂ ∧ j ∉ S₁ ∧ i₂ ≤ j) := by
  simp only [twoAssortmentClosedAssortment_def, Finset.mem_union, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_sdiff]; tauto

/-- Quadratic family of two-assortment dominance-closed assortments. -/
@[expose] def twoAssortmentClosedFamily [LinearOrder α] (S₁ S₂ : Finset α) (a_top : α) :
    Finset (Finset α) :=
  (insert a_top (S₁ \ S₂) ×ˢ insert a_top (S₂ \ S₁)).image
    fun p ↦ twoAssortmentClosedAssortment S₁ S₂ p.1 p.2
/-- Definitional unfolding of `Optimization.twoAssortmentClosedFamily`. -/
theorem twoAssortmentClosedFamily_def [LinearOrder α] (S₁ S₂ : Finset α) (a_top : α) :
    twoAssortmentClosedFamily S₁ S₂ a_top =
      (insert a_top (S₁ \ S₂) ×ˢ insert a_top (S₂ \ S₁)).image
        fun p ↦ twoAssortmentClosedAssortment S₁ S₂ p.1 p.2 := rfl
/-- Membership characterization for `Optimization.twoAssortmentClosedFamily`. -/
@[simp, grind =] theorem mem_twoAssortmentClosedFamily [LinearOrder α] {S₁ S₂ : Finset α}
    {a_top : α} {S : Finset α} :
    S ∈ twoAssortmentClosedFamily S₁ S₂ a_top ↔
      ∃ i₁ ∈ insert a_top (S₁ \ S₂), ∃ i₂ ∈ insert a_top (S₂ \ S₁),
        twoAssortmentClosedAssortment S₁ S₂ i₁ i₂ = S := by
  simp only [twoAssortmentClosedFamily_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma assortmentCover_two_subset_iff [DecidableEq α] {S₁ S₂ : Finset α} {j' j : α} :
    assortmentCover ![S₁, S₂] j' ⊆ assortmentCover ![S₁, S₂] j ↔
      (j' ∈ S₁ → j ∈ S₁) ∧ (j' ∈ S₂ → j ∈ S₂) := by
  constructor
  · intro hsub
    exact ⟨fun h1 ↦ mem_assortmentCover.mp (hsub ((mem_assortmentCover (m := (0 : Fin 2))).mpr h1)),
      fun h2 ↦ mem_assortmentCover.mp (hsub ((mem_assortmentCover (m := (1 : Fin 2))).mpr h2))⟩
  · rintro ⟨h1, h2⟩ m hm; rw [mem_assortmentCover] at hm ⊢
    fin_cases m <;> [exact h1 hm; exact h2 hm]

/-- Exact characterization of dominance-closed assortments containing the least alternative `a₀`. -/
theorem mem_twoAssortmentClosedFamily_iff_isDominanceClosed [Fintype α] [LinearOrder α]
    {r : α → ℝ} (hr : StrictMono r) {S₁ S₂ : Finset α} {a₀ a_top : α}
    (ha₀ : a₀ ∈ S₁ ∩ S₂) (ha₀_le : ∀ j : α, a₀ ≤ j)
    (hatop : a_top ∈ S₁ ∩ S₂) (hle_atop : ∀ j : α, j ≤ a_top)
    (hcov : S₁ ∪ S₂ = Finset.univ) (S : Finset α) :
    (a₀ ∈ S ∧ IsDominanceClosedAssortment r ![S₁, S₂] S) ↔
      S ∈ twoAssortmentClosedFamily S₁ S₂ a_top := by
  have huniv : ∀ j : α, j ∈ S₁ ∨ j ∈ S₂ := fun j ↦
    Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ j)
  constructor
  · rintro ⟨ha₀S, hdc⟩
    have hinter : ∀ j ∈ S₁ ∩ S₂, j ∈ S := fun j hj ↦ by
      rcases eq_or_lt_of_le (ha₀_le j) with rfl | hlt
      · exact ha₀S
      · exact hdc ha₀S (hr hlt) (assortmentCover_two_subset_iff.mpr
          ⟨fun _ ↦ (Finset.mem_inter.mp hj).1, fun _ ↦ (Finset.mem_inter.mp hj).2⟩)
    have hpart : ∀ (B : Finset α),
        (∀ x ∈ B, ∀ y ∈ B, assortmentCover ![S₁, S₂] x ⊆ assortmentCover ![S₁, S₂] y) →
        (∀ x ∈ B, x ∉ S₁ ∩ S₂) →
        ∃ i ∈ insert a_top B, B.filter (fun j ↦ i ≤ j) = S ∩ B := by
      intro B hcovB hdisjB
      by_cases hne : (S ∩ B).Nonempty
      · refine ⟨(S ∩ B).min' hne,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2, ?_⟩
        ext j; simp only [Finset.mem_filter, Finset.mem_inter]
        refine ⟨fun ⟨hjB, hle⟩ ↦ ⟨?_, hjB⟩,
          fun ⟨hjS, hjB⟩ ↦ ⟨hjB, Finset.min'_le _ _ (Finset.mem_inter.mpr ⟨hjS, hjB⟩)⟩⟩
        have hmin := Finset.mem_inter.mp (Finset.min'_mem _ hne)
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hmin.1
        · exact hdc hmin.1 (hr hlt) (hcovB _ hmin.2 j hjB)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨a_top, Finset.mem_insert_self _ _, ?_⟩
        rw [hne]; ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hjB hle ↦ hdisjB j hjB ((le_antisymm (hle_atop j) hle) ▸ hatop)
    obtain ⟨i₁, hi₁, hF₁⟩ := hpart (S₁ \ S₂)
      (fun x hx y hy ↦ assortmentCover_two_subset_iff.mpr
        ⟨fun _ ↦ (Finset.mem_sdiff.mp hy).1, fun h2 ↦ absurd h2 (Finset.mem_sdiff.mp hx).2⟩)
      (fun x hx h12 ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h12).2)
    obtain ⟨i₂, hi₂, hF₂⟩ := hpart (S₂ \ S₁)
      (fun x hx y hy ↦ assortmentCover_two_subset_iff.mpr
        ⟨fun h1 ↦ absurd h1 (Finset.mem_sdiff.mp hx).2, fun _ ↦ (Finset.mem_sdiff.mp hy).1⟩)
      (fun x hx h12 ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h12).1)
    rw [mem_twoAssortmentClosedFamily]; refine ⟨i₁, hi₁, i₂, hi₂, ?_⟩
    rw [twoAssortmentClosedAssortment_def, hF₁, hF₂]; ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; constructor
    · rintro ((⟨h1, h2⟩ | ⟨hS, _⟩) | ⟨hS, _⟩)
      · exact hinter j (Finset.mem_inter.mpr ⟨h1, h2⟩)
      · exact hS
      · exact hS
    · intro hjS
      rcases huniv j with h1 | h2 <;> [by_cases h2 : j ∈ S₂; by_cases h1 : j ∈ S₁] <;> tauto
  · intro hS; rw [mem_twoAssortmentClosedFamily] at hS; rcases hS with ⟨i₁, _, i₂, _, rfl⟩
    refine ⟨mem_twoAssortmentClosedAssortment.mpr (Or.inl (Finset.mem_inter.mp ha₀)), ?_⟩
    intro j' j hj' hlt hsub
    have hlt' : j' < j := hr.lt_iff_lt.mp hlt
    obtain ⟨h1imp, h2imp⟩ := assortmentCover_two_subset_iff.mp hsub
    rw [mem_twoAssortmentClosedAssortment] at hj' ⊢
    rcases huniv j with hj1 | hj2
    · by_cases hj2 : j ∈ S₂
      · exact Or.inl ⟨hj1, hj2⟩
      · rcases hj' with ⟨_, h2'⟩ | ⟨_, _, hle1⟩ | ⟨h2', _, _⟩
        · exact absurd (h2imp h2') hj2
        · exact Or.inr (Or.inl ⟨hj1, hj2, hle1.trans hlt'.le⟩)
        · exact absurd (h2imp h2') hj2
    · by_cases hj1 : j ∈ S₁
      · exact Or.inl ⟨hj1, hj2⟩
      · rcases hj' with ⟨h1', _⟩ | ⟨h1', _, _⟩ | ⟨_, _, hle2⟩
        · exact absurd (h1imp h1') hj1
        · exact absurd (h1imp h1') hj1
        · exact Or.inr (Or.inr ⟨hj2, hj1, hle2.trans hlt'.le⟩)

/-- Upper bound on the size of `Optimization.twoAssortmentClosedFamily`. -/
theorem card_twoAssortmentClosedFamily_le [LinearOrder α] (S₁ S₂ : Finset α) (a_top : α) :
    (twoAssortmentClosedFamily S₁ S₂ a_top).card ≤
      ((S₁ \ S₂).card + 1) * ((S₂ \ S₁).card + 1) := by
  rw [twoAssortmentClosedFamily_def]
  exact Finset.card_image_le.trans <| (Finset.card_product _ _).le.trans <|
    Nat.mul_le_mul (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)

/-- Quadratic cardinality bound for `Optimization.twoAssortmentClosedFamily` when `S₁ ∩ S₂ ≠ ∅`. -/
theorem card_twoAssortmentClosedFamily_le_sq [Fintype α] [LinearOrder α]
    {S₁ S₂ : Finset α} (hinter : (S₁ ∩ S₂).Nonempty) (a_top : α) :
    (twoAssortmentClosedFamily S₁ S₂ a_top).card ≤ (Fintype.card α) ^ 2 := by
  obtain ⟨x, hx⟩ := hinter; rw [Finset.mem_inter] at hx
  have h1 : (S₁ \ S₂).card + 1 ≤ Fintype.card α := by
    rw [← Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 hx.2)]
    exact Finset.card_le_univ _
  have h2 : (S₂ \ S₁).card + 1 ≤ Fintype.card α := by
    rw [← Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 hx.1)]
    exact Finset.card_le_univ _
  rw [sq]; exact (card_twoAssortmentClosedFamily_le S₁ S₂ a_top).trans (Nat.mul_le_mul h1 h2)

end DominanceClosedFamily

/-! ### 3. Twelve-Case Closed-Form Formula for Minimum Consistent Revenue (`M = 2`) -/

section TwelveCaseFormula

variable {α : Type*}

/-- Minimum of `b` and `r` over a finite set `A`, defaulting to `b` when `A` is empty. -/
@[expose] def finsetMinOr (r : α → ℝ) (A : Finset α) (b : ℝ) : ℝ :=
  if h : A.Nonempty then min b (A.inf' h r) else b
/-- Definitional unfolding of `Optimization.finsetMinOr`. -/
theorem finsetMinOr_def (r : α → ℝ) (A : Finset α) (b : ℝ) :
    finsetMinOr r A b = if h : A.Nonempty then min b (A.inf' h r) else b := rfl
/-- Evaluation of `Optimization.finsetMinOr` on a nonempty finite set. -/
@[simp] theorem finsetMinOr_eq_min_of_nonempty (r : α → ℝ) {A : Finset α} (h : A.Nonempty)
    (b : ℝ) : finsetMinOr r A b = min b (A.inf' h r) := by
  simp only [finsetMinOr_def, h, ↓reduceDIte]
/-- Evaluation of `Optimization.finsetMinOr` on the empty finite set. -/
@[simp] theorem finsetMinOr_empty (r : α → ℝ) (b : ℝ) : finsetMinOr r ∅ b = b := by
  simp [finsetMinOr_def]
/-- Evaluation of `Optimization.finsetMinOr` when `A = ∅`. -/
theorem finsetMinOr_eq_of_empty (r : α → ℝ) {A : Finset α} (h : A = ∅) (b : ℝ) :
    finsetMinOr r A b = b := h ▸ finsetMinOr_empty r b
private lemma finsetMinOr_eq_inf'_insert [DecidableEq α] (r : α → ℝ) (A : Finset α) (x : α) :
    finsetMinOr r A (r x) = (insert x A).inf' (Finset.insert_nonempty x A) r := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [finsetMinOr_eq_min_of_nonempty r hA, Finset.inf'_insert]
private lemma finsetMinOr_nonneg {r : α → ℝ} {A : Finset α} {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ j ∈ A, 0 ≤ r j) : 0 ≤ finsetMinOr r A b := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using hb
  · rw [finsetMinOr_eq_min_of_nonempty r hA]; exact le_min hb ((Finset.le_inf'_iff hA r).mpr hr)
private lemma finsetMinOr_le (r : α → ℝ) (A : Finset α) (b : ℝ) : finsetMinOr r A b ≤ b := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [finsetMinOr_eq_min_of_nonempty r hA]; exact min_le_left _ _

/-- Explicit twelve-case closed-form minimum consistent revenue for two historical assortments. -/
@[expose] def twoAssortmentMinRev [DecidableEq α] (r : α → ℝ) (S₁ S₂ S : Finset α)
    (i₁ i₂ : α) : ℝ :=
  if i₁ ∈ S₁ ∩ S₂ ∧ i₂ ∈ S₁ ∩ S₂ then if i₁ ∈ S then r i₁ else 0
  else if i₁ ∈ S₁ ∩ S₂ ∧ i₂ ∈ S₂ \ S₁ then
    if i₂ ∈ S then r i₂ else if i₁ ∈ S then finsetMinOr r (S ∩ (S₂ \ S₁)) (r i₁) else 0
  else if i₁ ∈ S₁ \ S₂ ∧ i₂ ∈ S₁ ∩ S₂ then
    if i₁ ∈ S then r i₁ else if i₂ ∈ S then finsetMinOr r (S ∩ (S₁ \ S₂)) (r i₂) else 0
  else
    if i₁ ∈ S ∧ i₂ ∈ S then min (r i₁) (r i₂)
    else if i₁ ∈ S then finsetMinOr r (S ∩ (S₂ \ S₁)) (r i₁)
    else if i₂ ∈ S then finsetMinOr r (S ∩ (S₁ \ S₂)) (r i₂) else 0

/-- Definitional unfolding of `Optimization.twoAssortmentMinRev`. -/
theorem twoAssortmentMinRev_def [DecidableEq α] (r : α → ℝ) (S₁ S₂ S : Finset α) (i₁ i₂ : α) :
    twoAssortmentMinRev r S₁ S₂ S i₁ i₂ =
      if i₁ ∈ S₁ ∩ S₂ ∧ i₂ ∈ S₁ ∩ S₂ then if i₁ ∈ S then r i₁ else 0
      else if i₁ ∈ S₁ ∩ S₂ ∧ i₂ ∈ S₂ \ S₁ then
        if i₂ ∈ S then r i₂ else if i₁ ∈ S then finsetMinOr r (S ∩ (S₂ \ S₁)) (r i₁) else 0
      else if i₁ ∈ S₁ \ S₂ ∧ i₂ ∈ S₁ ∩ S₂ then
        if i₁ ∈ S then r i₁ else if i₂ ∈ S then finsetMinOr r (S ∩ (S₁ \ S₂)) (r i₂) else 0
      else
        if i₁ ∈ S ∧ i₂ ∈ S then min (r i₁) (r i₂)
        else if i₁ ∈ S then finsetMinOr r (S ∩ (S₂ \ S₁)) (r i₁)
        else if i₂ ∈ S then finsetMinOr r (S ∩ (S₁ \ S₂)) (r i₂) else 0 := rfl

private lemma transGen_two_left_iff {S₁ S₂ : Finset α} {i₁ i₂ : α}
    (h1 : i₁ ∈ S₁) (h2not1 : i₂ ∉ S₁) (j : α) :
    Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj j i₁ ↔
      j ∈ S₁ ∧ j ≠ i₁ := by
  have hne12 : i₁ ≠ i₂ := fun h ↦ h2not1 (h ▸ h1)
  refine ⟨fun h ↦ ?_, fun ⟨hj1, hne⟩ ↦
    .single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] j i₁).mpr (Or.inl ⟨hj1, hne, rfl⟩))⟩
  obtain ⟨u, hju, hu1⟩ := Relation.TransGen.tail'_iff.mp h
  rcases (twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] u i₁).mp hu1 with ⟨huS1, hune, _⟩ | ⟨_, _, heq⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hju with rfl | htr
    · exact ⟨huS1, hune⟩
    · obtain ⟨m, hm⟩ := exists_eq_sel_of_transGen_choiceDominanceDigraph htr
      fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
      · exact absurd hm hune
      · exact absurd (hm ▸ huS1) h2not1
  · exact absurd heq hne12

private lemma transGen_two_right_iff {S₁ S₂ : Finset α} {i₁ i₂ : α}
    (h2 : i₂ ∈ S₂) (h1not2 : i₁ ∉ S₂) (j : α) :
    Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj j i₂ ↔
      j ∈ S₂ ∧ j ≠ i₂ := by
  have hne21 : i₂ ≠ i₁ := fun h ↦ h1not2 (h ▸ h2)
  refine ⟨fun h ↦ ?_, fun ⟨hj2, hne⟩ ↦
    .single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] j i₂).mpr (Or.inr ⟨hj2, hne, rfl⟩))⟩
  obtain ⟨u, hju, hu2⟩ := Relation.TransGen.tail'_iff.mp h
  rcases (twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] u i₂).mp hu2 with ⟨_, _, heq⟩ | ⟨huS2, hune, _⟩
  · exact absurd heq hne21
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hju with rfl | htr
    · exact ⟨huS2, hune⟩
    · obtain ⟨m, hm⟩ := exists_eq_sel_of_transGen_choiceDominanceDigraph htr
      fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
      · exact absurd (hm ▸ huS2) h1not2
      · exact absurd hm hune

private lemma mem_inter_nonReachableSet_two_iff [Fintype α] [DecidableEq α] {S₁ S₂ S : Finset α}
    {i₁ i₂ j : α} :
    j ∈ S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S ↔
      j ∈ S ∧
        (i₁ ∈ S → ¬ Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj j i₁) ∧
        (i₂ ∈ S → ¬ Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj j i₂) := by
  rw [Finset.mem_inter, mem_nonReachableSet]
  exact ⟨fun ⟨hjS, hnr⟩ ↦ ⟨hjS, fun h1 ↦ hnr 0 h1, fun h2 ↦ hnr 1 h2⟩,
    fun ⟨hjS, h1, h2⟩ ↦ ⟨hjS, fun m hm ↦ by fin_cases m <;> [exact h1 hm; exact h2 hm]⟩⟩

/-- Exact twelve-case evaluation of `ProbabilityTheory.minConsistentRevenue` for two historical
assortments covering `Finset.univ`. -/
theorem minConsistentRevenue_two_eq_twoAssortmentMinRev [Fintype α] [LinearOrder α]
    {r : α → ℝ} (hr : StrictMono r) {a₀ : α} (ha₀ : r a₀ = 0) (ha₀_le : ∀ j : α, a₀ ≤ j)
    {S₁ S₂ S : Finset α} (ha₀S : a₀ ∈ S) (hcov : S₁ ∪ S₂ = Finset.univ)
    {i₁ i₂ : α} (hpair : (i₁, i₂) ∈ twoAssortmentPairs S₁ S₂) :
    minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S = twoAssortmentMinRev r S₁ S₂ S i₁ i₂ := by
  have huniv : ∀ j : α, j ∈ S₁ ∨ j ∈ S₂ := fun j ↦
    Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ j)
  have hsel : (tupleRankings ![S₁, S₂] ![i₁, i₂]).Nonempty :=
    (mem_consistentChoiceTuples.mp (mem_consistentChoiceTuples_two_iff.mpr hpair)).2
  have hacyc := isAcyclic_choiceDominanceDigraph_of_nonempty_tupleRankings hsel
  have hS : S.Nonempty := ⟨a₀, ha₀S⟩; have hp := mem_twoAssortmentPairs.mp hpair
  rw [minConsistentRevenue_eq_inf'_nonReachableSet r hsel hS, twoAssortmentMinRev_def]
  have hboth : i₁ ∉ S → i₂ ∉ S → (S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S).inf'
      (inter_nonReachableSet_nonempty hsel hS) r = 0 := fun h1S h2S ↦ by
    have heq : S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S = S := by
      ext j; rw [mem_inter_nonReachableSet_two_iff]; simp [h1S, h2S]
    have hinf : S.inf' hS r = 0 := le_antisymm ((Finset.inf'_le r ha₀S).trans_eq ha₀)
      ((Finset.le_inf'_iff hS r).mpr fun j _ ↦ ha₀ ▸ hr.monotone (ha₀_le j))
    simpa [heq] using hinf
  have hs1 : i₁ ∈ S → (∀ j, j ≠ i₁ →
      Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj j i₁) →
      (i₂ ∈ S → ¬ Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj i₁ i₂) →
      (S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S).inf'
        (inter_nonReachableSet_nonempty hsel hS) r = r i₁ := fun h1S hall hno2 ↦ by
    have hset : S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S = {i₁} := by
      ext j; rw [mem_inter_nonReachableSet_two_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, hnr, _⟩ ↦ by_contra fun hne ↦ hnr h1S (hall j hne),
        fun hj ↦ by subst j; exact ⟨h1S, fun _ ↦ hacyc i₁, hno2⟩⟩
    simp [hset]
  have hs2 : i₂ ∈ S → (∀ j, j ≠ i₂ →
      Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj j i₂) →
      (i₁ ∈ S → ¬ Relation.TransGen (choiceDominanceDigraph ![S₁, S₂] ![i₁, i₂]).Adj i₂ i₁) →
      (S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S).inf'
        (inter_nonReachableSet_nonempty hsel hS) r = r i₂ := fun h2S hall hno1 ↦ by
    have hset : S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S = {i₂} := by
      ext j; rw [mem_inter_nonReachableSet_two_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, hnr⟩ ↦ by_contra fun hne ↦ hnr h2S (hall j hne),
        fun hj ↦ by subst j; exact ⟨h2S, hno1, fun _ ↦ hacyc i₂⟩⟩
    simp [hset]
  have hL : i₂ ∉ S₁ → i₁ ∈ S → i₂ ∉ S → (S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S).inf'
      (inter_nonReachableSet_nonempty hsel hS) r = finsetMinOr r (S ∩ (S₂ \ S₁)) (r i₁) :=
    fun h2n1 h1S h2S ↦ by
      rw [finsetMinOr_eq_inf'_insert]
      have hset : S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S = insert i₁ (S ∩ (S₂ \ S₁)) := by
        ext j; rw [mem_inter_nonReachableSet_two_iff, Finset.mem_insert, Finset.mem_inter,
          Finset.mem_sdiff]
        simp only [h1S, h2S, true_implies, false_implies, and_true,
          transGen_two_left_iff hp.1 h2n1, not_and_or, not_not]
        exact ⟨fun ⟨hS, h⟩ ↦ h.elim (fun hj ↦ Or.inr ⟨hS, (huniv j).resolve_left hj, hj⟩) Or.inl,
          fun h ↦ h.elim (fun hj ↦ by subst hj; exact ⟨h1S, Or.inr rfl⟩)
            fun ⟨hS, _, hj⟩ ↦ ⟨hS, Or.inl hj⟩⟩
      simp [hset]
  have hR : i₁ ∉ S₂ → i₁ ∉ S → i₂ ∈ S → (S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S).inf'
      (inter_nonReachableSet_nonempty hsel hS) r = finsetMinOr r (S ∩ (S₁ \ S₂)) (r i₂) :=
    fun h1n2 h1S h2S ↦ by
      rw [finsetMinOr_eq_inf'_insert]
      have hset : S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S = insert i₂ (S ∩ (S₁ \ S₂)) := by
        ext j; rw [mem_inter_nonReachableSet_two_iff, Finset.mem_insert, Finset.mem_inter,
          Finset.mem_sdiff]
        simp only [h1S, h2S, true_implies, false_implies, true_and,
          transGen_two_right_iff hp.2.1 h1n2, not_and_or, not_not]
        exact ⟨fun ⟨hS, h⟩ ↦ h.elim (fun hj ↦ Or.inr ⟨hS, (huniv j).resolve_right hj, hj⟩) Or.inl,
          fun h ↦ h.elim (fun hj ↦ by subst hj; exact ⟨h2S, Or.inr rfl⟩)
            fun ⟨hS, _, hj⟩ ↦ ⟨hS, Or.inl hj⟩⟩
      simp [hset]
  have hc4 : ¬ (i₁ ∈ S₁ ∩ S₂ ∧ i₂ ∈ S₁ ∩ S₂) → ¬ (i₁ ∈ S₁ ∩ S₂ ∧ i₂ ∈ S₂ \ S₁) →
      ¬ (i₁ ∈ S₁ \ S₂ ∧ i₂ ∈ S₁ ∩ S₂) → i₁ ∉ S₂ ∧ i₂ ∉ S₁ := fun c1 c2 c3 ↦ by
    have h1n2 : i₁ ∉ S₂ := fun h12 ↦ by
      by_cases h21 : i₂ ∈ S₁
      · exact c1 ⟨Finset.mem_inter.mpr ⟨hp.1, h12⟩, Finset.mem_inter.mpr ⟨h21, hp.2.1⟩⟩
      · exact c2 ⟨Finset.mem_inter.mpr ⟨hp.1, h12⟩, Finset.mem_sdiff.mpr ⟨hp.2.1, h21⟩⟩
    exact ⟨h1n2, fun h21 ↦ c3 ⟨Finset.mem_sdiff.mpr ⟨hp.1, h1n2⟩, Finset.mem_inter.mpr ⟨h21,
      hp.2.1⟩⟩⟩
  split_ifs with c1 h1S c2 h2S h1S' c3 h1S'' h2S' h12S h1S''' h2S''
  · have heq : i₁ = i₂ := hp.2.2.elim (fun h ↦ absurd (Finset.mem_inter.mp c1.1).2 h)
      (fun h ↦ h.elim (fun h ↦ absurd (Finset.mem_inter.mp c1.2).1 h) id)
    subst heq
    exact hs1 h1S (fun j hne ↦ .single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₁] j i₁).mpr
      ((huniv j).elim (fun h ↦ Or.inl ⟨h, hne, rfl⟩) (fun h ↦ Or.inr ⟨h, hne, rfl⟩))))
      (fun _ ↦ hacyc i₁)
  · have heq : i₁ = i₂ := hp.2.2.elim (fun h ↦ absurd (Finset.mem_inter.mp c1.1).2 h)
      (fun h ↦ h.elim (fun h ↦ absurd (Finset.mem_inter.mp c1.2).1 h) id)
    exact hboth h1S (heq ▸ h1S)
  · have h12 := Finset.mem_inter.mp c2.1; have h2s := Finset.mem_sdiff.mp c2.2
    have hne12 : i₁ ≠ i₂ := fun h ↦ h2s.2 (h ▸ h12.1)
    exact hs2 h2S (fun j hne ↦ by
      by_cases hj2 : j ∈ S₂
      · exact .single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] j i₂).mpr (Or.inr ⟨hj2, hne, rfl⟩))
      · exact Relation.TransGen.tail (.single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] j i₁).mpr
            (Or.inl ⟨(huniv j).resolve_right hj2, fun h ↦ hj2 (h ▸ h12.2), rfl⟩)))
          ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] i₁ i₂).mpr (Or.inr ⟨h12.2, hne12, rfl⟩)))
      (fun _ h ↦ h2s.2 ((transGen_two_left_iff h12.1 h2s.2 i₂).mp h).1)
  · exact hL (Finset.mem_sdiff.mp c2.2).2 h1S' h2S
  · exact hboth h1S' h2S
  · have h1s := Finset.mem_sdiff.mp c3.1; have h21 := Finset.mem_inter.mp c3.2
    have hne21 : i₂ ≠ i₁ := fun h ↦ h1s.2 (h ▸ h21.2)
    exact hs1 h1S'' (fun j hne ↦ by
      by_cases hj1 : j ∈ S₁
      · exact .single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] j i₁).mpr (Or.inl ⟨hj1, hne, rfl⟩))
      · exact Relation.TransGen.tail (.single ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] j i₂).mpr
            (Or.inr ⟨(huniv j).resolve_left hj1, fun h ↦ hj1 (h ▸ h21.1), rfl⟩)))
          ((twoAssortment_adj_iff S₁ S₂ ![i₁, i₂] i₂ i₁).mpr (Or.inl ⟨h21.1, hne21, rfl⟩)))
      (fun _ h ↦ h1s.2 ((transGen_two_right_iff h21.2 h1s.2 i₁).mp h).1)
  · exact hR (Finset.mem_sdiff.mp c3.1).2 h1S'' h2S'
  · exact hboth h1S'' h2S'
  · obtain ⟨h1n2, h2n1⟩ := hc4 c1 c2 c3
    have hset : S ∩ nonReachableSet ![S₁, S₂] ![i₁, i₂] S = {i₁, i₂} := by
      ext j; rw [mem_inter_nonReachableSet_two_iff, Finset.mem_insert, Finset.mem_singleton]
      simp only [h12S.1, h12S.2, true_implies, transGen_two_left_iff hp.1 h2n1,
        transGen_two_right_iff hp.2.1 h1n2, not_and_or, not_not]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun h ↦ h.elim
        (fun hj ↦ by subst hj; exact ⟨h12S.1, Or.inr rfl, Or.inl h1n2⟩)
        (fun hj ↦ by subst hj; exact ⟨h12S.2, Or.inl h2n1, Or.inr rfl⟩)⟩
      rcases h1 with hj1 | rfl <;> rcases h2 with hj2 | rfl
      · exact absurd (huniv j) (not_or.mpr ⟨hj1, hj2⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    simp [hset]
  · exact hL (hc4 c1 c2 c3).2 h1S''' (fun h2S ↦ h12S ⟨h1S''', h2S⟩)
  · exact hR (hc4 c1 c2 c3).1 h1S''' h2S''
  · exact hboth h1S''' h2S''

/-- Nonnegativity of `Optimization.twoAssortmentMinRev` for nonnegative revenues. -/
theorem twoAssortmentMinRev_nonneg [DecidableEq α] {r : α → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (S₁ S₂ S : Finset α) (i₁ i₂ : α) : 0 ≤ twoAssortmentMinRev r S₁ S₂ S i₁ i₂ := by
  rw [twoAssortmentMinRev_def]; split_ifs
  all_goals first
    | exact le_rfl | exact hr0 _ | exact finsetMinOr_nonneg (hr0 _) (fun j _ ↦ hr0 j)
    | exact le_min (hr0 _) (hr0 _)

/-- Upper bound for `Optimization.twoAssortmentMinRev` by `r a_top`. -/
theorem twoAssortmentMinRev_le_top [DecidableEq α] {r : α → ℝ} {a_top : α}
    (hr0 : 0 ≤ r a_top) (hr_top : ∀ j, r j ≤ r a_top) (S₁ S₂ S : Finset α) (i₁ i₂ : α) :
    twoAssortmentMinRev r S₁ S₂ S i₁ i₂ ≤ r a_top := by
  rw [twoAssortmentMinRev_def]; split_ifs
  all_goals first
    | exact hr0 | exact hr_top _ | exact (finsetMinOr_le _ _ _).trans (hr_top _)
    | exact (min_le_left _ _).trans (hr_top _)

end TwelveCaseFormula

/-! ### 4. Canonical Bipartite DAG Minimum-Cost Flow & Tripartite Flow Comparison -/

section BipartiteMinCostFlow

variable {α : Type*}

/-- Vertex type of the canonical two-assortment bipartite DAG. -/
abbrev TwoAssortmentVertex (S₁ S₂ : Finset α) : Type _ :=
  {i : α // i ∈ S₁} ⊕ {j : α // j ∈ S₂}

/-- Vertex count of `Optimization.TwoAssortmentVertex`. -/
theorem card_twoAssortmentVertex (S₁ S₂ : Finset α) :
    Fintype.card (TwoAssortmentVertex S₁ S₂) = S₁.card + S₂.card := by simp [TwoAssortmentVertex]
/-- Linear vertex-count bound `≤ 2 * Fintype.card α` for `Optimization.TwoAssortmentVertex`. -/
theorem card_twoAssortmentVertex_le [Fintype α] (S₁ S₂ : Finset α) :
    Fintype.card (TwoAssortmentVertex S₁ S₂) ≤ 2 * Fintype.card α := by
  rw [card_twoAssortmentVertex, two_mul]
  exact Nat.add_le_add (Finset.card_le_univ S₁) (Finset.card_le_univ S₂)
/-- Directed arc family of the canonical two-assortment bipartite DAG. -/
@[expose] def TwoAssortmentArc [DecidableEq α] (S₁ S₂ : Finset α) :
    TwoAssortmentVertex S₁ S₂ → TwoAssortmentVertex S₁ S₂ → Type
  | Sum.inl i, Sum.inr j => PLift ((i.1, j.1) ∈ twoAssortmentPairs S₁ S₂)
  | _, _ => PEmpty
/-- Definitional unfolding of `Optimization.TwoAssortmentArc` on left-to-right pairs. -/
@[simp] theorem TwoAssortmentArc_inl_inr [DecidableEq α] (S₁ S₂ : Finset α)
    (i : {i : α // i ∈ S₁}) (j : {j : α // j ∈ S₂}) :
    TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j) =
      PLift ((i.1, j.1) ∈ twoAssortmentPairs S₁ S₂) := rfl
/-- Canonical `Fintype` instance on `Optimization.TwoAssortmentArc`. -/
instance instFintypeTwoAssortmentArc [DecidableEq α] (S₁ S₂ : Finset α)
    (u v : TwoAssortmentVertex S₁ S₂) : Fintype (TwoAssortmentArc S₁ S₂ u v) := by
  cases u with
  | inl i =>
    cases v with
    | inl _ => exact inferInstanceAs (Fintype PEmpty)
    | inr j =>
      exact if h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂ then
        ⟨{⟨h⟩}, fun ⟨_⟩ ↦ Finset.mem_singleton_self _⟩
      else ⟨∅, fun ⟨hp⟩ ↦ absurd hp h⟩
  | inr _ => exact inferInstanceAs (Fintype PEmpty)
private lemma isEmpty_arc_inl_inl [DecidableEq α] (S₁ S₂ : Finset α)
    (i i' : {i : α // i ∈ S₁}) : IsEmpty (TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inl i')) :=
  ⟨fun e ↦ nomatch e⟩
private lemma isEmpty_arc_inr_inl [DecidableEq α] (S₁ S₂ : Finset α)
    (j : {j : α // j ∈ S₂}) (i : {i : α // i ∈ S₁}) :
    IsEmpty (TwoAssortmentArc S₁ S₂ (Sum.inr j) (Sum.inl i)) := ⟨fun e ↦ nomatch e⟩
private lemma isEmpty_arc_inr_inr [DecidableEq α] (S₁ S₂ : Finset α)
    (j j' : {j : α // j ∈ S₂}) : IsEmpty (TwoAssortmentArc S₁ S₂ (Sum.inr j) (Sum.inr j')) :=
  ⟨fun e ↦ nomatch e⟩
private lemma sum_twoAssortmentArc_inl_inr [DecidableEq α] {S₁ S₂ : Finset α}
    (i : {i : α // i ∈ S₁}) (j : {j : α // j ∈ S₂})
    (g : TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j) → ℝ) :
    ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j), g e =
      if h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂ then g ⟨h⟩ else 0 := by
  by_cases h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂
  · simp only [h, ↓reduceDIte]
    have : Unique (TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
    exact Fintype.sum_unique g
  · simp only [h, ↓reduceDIte]
    have : IsEmpty (TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) := ⟨fun ⟨hp⟩ ↦ h hp⟩
    exact Fintype.sum_empty g

/-- Total number of arcs in `Optimization.TwoAssortmentArc` equals
`(twoAssortmentPairs S₁ S₂).card`. -/
theorem card_twoAssortmentArc_total [DecidableEq α] (S₁ S₂ : Finset α) :
    ∑ u : TwoAssortmentVertex S₁ S₂, ∑ v : TwoAssortmentVertex S₁ S₂,
      Fintype.card (TwoAssortmentArc S₁ S₂ u v) = (twoAssortmentPairs S₁ S₂).card := by
  have hc0 : ∀ a b : {i : α // i ∈ S₁},
      Fintype.card (TwoAssortmentArc S₁ S₂ (Sum.inl a) (Sum.inl b)) = 0 := fun a b ↦ by
    have := isEmpty_arc_inl_inl S₁ S₂ a b; exact Fintype.card_eq_zero
  have hc1 : ∀ (b : {j : α // j ∈ S₂}) (a : {i : α // i ∈ S₁}),
      Fintype.card (TwoAssortmentArc S₁ S₂ (Sum.inr b) (Sum.inl a)) = 0 := fun b a ↦ by
    have := isEmpty_arc_inr_inl S₁ S₂ b a; exact Fintype.card_eq_zero
  have hc2 : ∀ b b' : {j : α // j ∈ S₂},
      Fintype.card (TwoAssortmentArc S₁ S₂ (Sum.inr b) (Sum.inr b')) = 0 := fun b b' ↦ by
    have := isEmpty_arc_inr_inr S₁ S₂ b b'; exact Fintype.card_eq_zero
  have hcir : ∀ (i : {i : α // i ∈ S₁}) (j : {j : α // j ∈ S₂}),
      Fintype.card (TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) =
        if (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂ then 1 else 0 := fun i j ↦ by
    by_cases h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂
    · simp only [h, ↓reduceIte]
      have : Unique (TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
      exact Fintype.card_unique
    · simp only [h, ↓reduceIte]
      have : IsEmpty (TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) := ⟨fun ⟨hp⟩ ↦ h hp⟩
      exact Fintype.card_eq_zero
  simp only [Fintype.sum_sum_type, hc0, hc1, hc2, hcir, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_coe_sort S₁ (fun i ↦ ∑ j : {j : α // j ∈ S₂},
    if (i, j.1) ∈ twoAssortmentPairs S₁ S₂ then 1 else 0)]
  have hrew : (∑ i ∈ S₁, ∑ j : {j : α // j ∈ S₂},
      if (i, j.1) ∈ twoAssortmentPairs S₁ S₂ then 1 else 0) =
      ∑ i ∈ S₁, ∑ j ∈ S₂, if (i, j) ∈ twoAssortmentPairs S₁ S₂ then 1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      Finset.sum_coe_sort S₂ (fun j ↦ if (i, j) ∈ twoAssortmentPairs S₁ S₂ then 1 else 0)
  rw [hrew, ← Finset.sum_product']; simp only [Finset.sum_boole, Nat.cast_id]
  congr 1; ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, mem_twoAssortmentPairs]
  tauto

/-- Zero lower-bound assignment on `Optimization.TwoAssortmentArc`. -/
@[expose] def twoAssortmentFlowLower [DecidableEq α] (S₁ S₂ : Finset α) :
    Assignment (TwoAssortmentArc S₁ S₂) ℝ := 0
/-- Definitional unfolding of `Optimization.twoAssortmentFlowLower`. -/
theorem twoAssortmentFlowLower_def [DecidableEq α] (S₁ S₂ : Finset α) :
    twoAssortmentFlowLower S₁ S₂ = 0 := rfl
/-- Evaluation of `Optimization.twoAssortmentFlowLower`. -/
@[simp] theorem twoAssortmentFlowLower_apply [DecidableEq α] (S₁ S₂ : Finset α)
    {u v : TwoAssortmentVertex S₁ S₂} (e : TwoAssortmentArc S₁ S₂ u v) :
    twoAssortmentFlowLower S₁ S₂ e = 0 := rfl

/-- Unit upper-bound assignment on `Optimization.TwoAssortmentArc`. -/
@[expose] def twoAssortmentFlowUpper [DecidableEq α] (S₁ S₂ : Finset α) :
    Assignment (TwoAssortmentArc S₁ S₂) ℝ := fun _ _ _ ↦ 1
/-- Definitional unfolding of `Optimization.twoAssortmentFlowUpper`. -/
theorem twoAssortmentFlowUpper_def [DecidableEq α] (S₁ S₂ : Finset α) :
    twoAssortmentFlowUpper S₁ S₂ = fun _ _ _ ↦ 1 := rfl
/-- Evaluation of `Optimization.twoAssortmentFlowUpper`. -/
@[simp] theorem twoAssortmentFlowUpper_apply [DecidableEq α] (S₁ S₂ : Finset α)
    {u v : TwoAssortmentVertex S₁ S₂} (e : TwoAssortmentArc S₁ S₂ u v) :
    twoAssortmentFlowUpper S₁ S₂ e = 1 := rfl

/-- Prescribed vertex excess on `Optimization.TwoAssortmentVertex`: supply `-v₁ i` at `Sum.inl i`
and demand `v₂ j` at `Sum.inr j`. -/
@[expose] def twoAssortmentFlowDemand (S₁ S₂ : Finset α) (v₁ v₂ : α → ℝ) :
    TwoAssortmentVertex S₁ S₂ → ℝ
  | Sum.inl i => -v₁ i.1
  | Sum.inr j => v₂ j.1
/-- Definitional unfolding of `Optimization.twoAssortmentFlowDemand`. -/
theorem twoAssortmentFlowDemand_def (S₁ S₂ : Finset α) (v₁ v₂ : α → ℝ) :
    twoAssortmentFlowDemand S₁ S₂ v₁ v₂ = fun u ↦
      match u with | Sum.inl i => -v₁ i.1 | Sum.inr j => v₂ j.1 := rfl
/-- Evaluation of `Optimization.twoAssortmentFlowDemand` on left vertices. -/
@[simp] theorem twoAssortmentFlowDemand_inl (S₁ S₂ : Finset α) (v₁ v₂ : α → ℝ)
    (i : {i : α // i ∈ S₁}) : twoAssortmentFlowDemand S₁ S₂ v₁ v₂ (Sum.inl i) = -v₁ i.1 := rfl
/-- Evaluation of `Optimization.twoAssortmentFlowDemand` on right vertices. -/
@[simp] theorem twoAssortmentFlowDemand_inr (S₁ S₂ : Finset α) (v₁ v₂ : α → ℝ)
    (j : {j : α // j ∈ S₂}) : twoAssortmentFlowDemand S₁ S₂ v₁ v₂ (Sum.inr j) = v₂ j.1 := rfl

/-- Arc-cost assignment attaching `minConsistentRevenue r ![S₁, S₂] ![i.1, j.1] S` to each
left-to-right arc `(Sum.inl i, Sum.inr j)`. -/
@[expose] noncomputable def twoAssortmentFlowCost [Fintype α] [LinearOrder α] (r : α → ℝ)
    (S₁ S₂ S : Finset α) : Assignment (TwoAssortmentArc S₁ S₂) ℝ :=
  fun u v e ↦ match u, v, e with
    | Sum.inl i, Sum.inr j, _ => minConsistentRevenue r ![S₁, S₂] ![i.1, j.1] S
/-- Definitional unfolding of `Optimization.twoAssortmentFlowCost`. -/
theorem twoAssortmentFlowCost_def [Fintype α] [LinearOrder α] (r : α → ℝ)
    (S₁ S₂ S : Finset α) :
    twoAssortmentFlowCost r S₁ S₂ S = fun u v e ↦ match u, v, e with
      | Sum.inl i, Sum.inr j, _ => minConsistentRevenue r ![S₁, S₂] ![i.1, j.1] S := rfl
/-- Evaluation of `Optimization.twoAssortmentFlowCost` on left-to-right arcs. -/
@[simp] theorem twoAssortmentFlowCost_apply [Fintype α] [LinearOrder α] (r : α → ℝ)
    (S₁ S₂ S : Finset α) (i : {i : α // i ∈ S₁}) (j : {j : α // j ∈ S₂})
    (e : TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) :
    twoAssortmentFlowCost r S₁ S₂ S e = minConsistentRevenue r ![S₁, S₂] ![i.1, j.1] S := rfl

private def flowVal [DecidableEq α] {S₁ S₂ : Finset α}
    (f : Assignment (TwoAssortmentArc S₁ S₂) ℝ) (i j : α) : ℝ :=
  if h : (i, j) ∈ twoAssortmentPairs S₁ S₂ then
    @f (Sum.inl ⟨i, (mem_twoAssortmentPairs.mp h).1⟩)
       (Sum.inr ⟨j, (mem_twoAssortmentPairs.mp h).2.1⟩) ⟨h⟩
  else 0

private lemma excessAt_inl_eq_sum_flowVal [DecidableEq α] {S₁ S₂ : Finset α}
    (f : Assignment (TwoAssortmentArc S₁ S₂) ℝ) (i : {i : α // i ∈ S₁}) :
    excessAt f (Sum.inl i) = -∑ j ∈ S₂, flowVal f i.1 j := by
  rw [excessAt_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ a : {i : α // i ∈ S₁}, ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inl a) (Sum.inl i), f e =
    0 := fun a ↦ by have := isEmpty_arc_inl_inl S₁ S₂ a i; exact Fintype.sum_empty _
  have h2 : ∀ b : {j : α // j ∈ S₂}, ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inr b) (Sum.inl i), f e =
    0 := fun b ↦ by have := isEmpty_arc_inr_inl S₁ S₂ b i; exact Fintype.sum_empty _
  have h3 : ∀ a : {i : α // i ∈ S₁}, ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inl a), f e =
    0 := fun a ↦ by have := isEmpty_arc_inl_inl S₁ S₂ i a; exact Fintype.sum_empty _
  simp only [h1, h2, h3, Finset.sum_const_zero, zero_add, zero_sub]
  congr 1; simp_rw [sum_twoAssortmentArc_inl_inr]
  rw [← Finset.sum_coe_sort S₂ (fun j ↦ flowVal f i.1 j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, h]

private lemma excessAt_inr_eq_sum_flowVal [DecidableEq α] {S₁ S₂ : Finset α}
    (f : Assignment (TwoAssortmentArc S₁ S₂) ℝ) (j : {j : α // j ∈ S₂}) :
    excessAt f (Sum.inr j) = ∑ i ∈ S₁, flowVal f i j.1 := by
  rw [excessAt_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ b : {j : α // j ∈ S₂}, ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inr b) (Sum.inr j), f e =
    0 := fun b ↦ by have := isEmpty_arc_inr_inr S₁ S₂ b j; exact Fintype.sum_empty _
  have h2 : ∀ a : {i : α // i ∈ S₁}, ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inr j) (Sum.inl a), f e =
    0 := fun a ↦ by have := isEmpty_arc_inr_inl S₁ S₂ j a; exact Fintype.sum_empty _
  have h3 : ∀ b : {j : α // j ∈ S₂}, ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inr j) (Sum.inr b), f e =
    0 := fun b ↦ by have := isEmpty_arc_inr_inr S₁ S₂ j b; exact Fintype.sum_empty _
  simp only [h1, h2, h3, Finset.sum_const_zero, add_zero, sub_zero]
  simp_rw [sum_twoAssortmentArc_inl_inr]
  rw [← Finset.sum_coe_sort S₁ (fun i ↦ flowVal f i j.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, h]

private lemma assignmentCost_eq_sum_flowVal [Fintype α] [LinearOrder α]
    (r : α → ℝ) (S₁ S₂ S : Finset α) (f : Assignment (TwoAssortmentArc S₁ S₂) ℝ) :
    assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f =
      ∑ i ∈ S₁, ∑ j ∈ S₂, minConsistentRevenue r ![S₁, S₂] ![i, j] S * flowVal f i j := by
  rw [assignmentCost_def]
  have h0 : ∀ a a' : {i : α // i ∈ S₁},
      ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inl a) (Sum.inl a'),
        f e • twoAssortmentFlowCost r S₁ S₂ S e = 0 := fun a a' ↦ by
    have := isEmpty_arc_inl_inl S₁ S₂ a a'; exact Fintype.sum_empty _
  have h1 : ∀ (b : {j : α // j ∈ S₂}) (a : {i : α // i ∈ S₁}),
      ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inr b) (Sum.inl a),
        f e • twoAssortmentFlowCost r S₁ S₂ S e = 0 := fun b a ↦ by
    have := isEmpty_arc_inr_inl S₁ S₂ b a; exact Fintype.sum_empty _
  have h2 : ∀ b b' : {j : α // j ∈ S₂},
      ∑ e : TwoAssortmentArc S₁ S₂ (Sum.inr b) (Sum.inr b'),
        f e • twoAssortmentFlowCost r S₁ S₂ S e = 0 := fun b b' ↦ by
    have := isEmpty_arc_inr_inr S₁ S₂ b b'; exact Fintype.sum_empty _
  simp only [Fintype.sum_sum_type, h0, h1, h2, Finset.sum_const_zero, zero_add, add_zero]
  simp only [smul_eq_mul, twoAssortmentFlowCost_apply]
  simp_rw [sum_twoAssortmentArc_inl_inr]
  rw [← Finset.sum_coe_sort S₁ (fun i ↦ ∑ j ∈ S₂,
    minConsistentRevenue r ![S₁, S₂] ![i, j] S * flowVal f i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort S₂ (fun j ↦
    minConsistentRevenue r ![S₁, S₂] ![i.1, j] S * flowVal f i.1 j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i.1, j.1) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, h, mul_comm]

/-- Feasible set of zero-tolerance two-assortment tuple probability distributions matching
historical marginals `v₁` on `S₁` and `v₂` on `S₂`. -/
@[expose] def twoAssortmentTupleDistSet [Fintype α] [LinearOrder α] (S₁ S₂ : Finset α)
    (v₁ v₂ : α → ℝ) : Set ((Fin 2 → α) → ℝ) :=
  {μ | (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples ![S₁, S₂] → μ sel = 0) ∧
    (∑ sel ∈ consistentChoiceTuples ![S₁, S₂], μ sel = 1) ∧
    (∀ i ∈ S₁, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun s ↦ s 0 = i), μ sel = v₁ i) ∧
    (∀ j ∈ S₂, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun s ↦ s 1 = j), μ sel = v₂ j)}

/-- Definitional unfolding of `Optimization.twoAssortmentTupleDistSet`. -/
theorem twoAssortmentTupleDistSet_def [Fintype α] [LinearOrder α] (S₁ S₂ : Finset α)
    (v₁ v₂ : α → ℝ) :
    twoAssortmentTupleDistSet S₁ S₂ v₁ v₂ =
      {μ | (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples ![S₁, S₂] → μ sel = 0) ∧
        (∑ sel ∈ consistentChoiceTuples ![S₁, S₂], μ sel = 1) ∧
        (∀ i ∈ S₁, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun s ↦ s 0 = i),
          μ sel = v₁ i) ∧
        (∀ j ∈ S₂, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun s ↦ s 1 = j),
          μ sel = v₂ j)} := rfl
/-- Membership characterization for `Optimization.twoAssortmentTupleDistSet`. -/
@[simp, grind =] theorem mem_twoAssortmentTupleDistSet [Fintype α] [LinearOrder α]
    {S₁ S₂ : Finset α} {v₁ v₂ : α → ℝ} {μ : (Fin 2 → α) → ℝ} :
    μ ∈ twoAssortmentTupleDistSet S₁ S₂ v₁ v₂ ↔
      (∀ sel, 0 ≤ μ sel) ∧ (∀ sel, sel ∉ consistentChoiceTuples ![S₁, S₂] → μ sel = 0) ∧
      (∑ sel ∈ consistentChoiceTuples ![S₁, S₂], μ sel = 1) ∧
      (∀ i ∈ S₁, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun s ↦ s 0 = i),
        μ sel = v₁ i) ∧
      (∀ j ∈ S₂, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun s ↦ s 1 = j),
        μ sel = v₂ j) := Iff.rfl

private lemma finTwo_eta (sel : Fin 2 → α) : ![sel 0, sel 1] = sel :=
  funext fun m ↦ by fin_cases m <;> rfl

private lemma sum_consistentChoiceTuples_two_eq [Fintype α] [LinearOrder α]
    (S₁ S₂ : Finset α) (g : (Fin 2 → α) → ℝ) :
    ∑ sel ∈ consistentChoiceTuples ![S₁, S₂], g sel =
      ∑ i ∈ S₁, ∑ j ∈ S₂, if (i, j) ∈ twoAssortmentPairs S₁ S₂ then g ![i, j] else 0 := by
  have h1 : ∑ sel ∈ consistentChoiceTuples ![S₁, S₂], g sel =
      ∑ p ∈ twoAssortmentPairs S₁ S₂, g ![p.1, p.2] :=
    Finset.sum_nbij (fun sel ↦ (sel 0, sel 1)) (fun _ h ↦ mem_consistentChoiceTuples_two_iff.mp h)
      (fun a _ b _ hab ↦ by
        rw [← finTwo_eta a, ← finTwo_eta b]; rw [Prod.mk.injEq] at hab; rw [hab.1, hab.2])
      (fun p hp ↦ ⟨![p.1, p.2], mem_consistentChoiceTuples_two_iff.mpr hp, rfl⟩)
      (fun sel _ ↦ by rw [finTwo_eta])
  rw [h1, ← Finset.sum_product', ← Finset.sum_filter]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun hp ↦ ⟨⟨(mem_twoAssortmentPairs.mp hp).1, (mem_twoAssortmentPairs.mp hp).2.1⟩, hp⟩,
    fun h ↦ h.2⟩

private lemma sum_consistentChoiceTuples_two_filter_zero [Fintype α] [LinearOrder α]
    {S₁ S₂ : Finset α} {i : α} (g : (Fin 2 → α) → ℝ) :
    ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun sel ↦ sel 0 = i), g sel =
      ∑ j ∈ S₂, if (i, j) ∈ twoAssortmentPairs S₁ S₂ then g ![i, j] else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun sel ↦ sel 1) (fun sel h ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun j hj ↦ ?_) (fun sel h ↦ ?_)
  · rw [Finset.mem_filter] at h ⊢
    have hp := mem_consistentChoiceTuples_two_iff.mp h.1; rw [h.2] at hp
    exact ⟨(mem_twoAssortmentPairs.mp hp).2.1, hp⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab; rw [← finTwo_eta a, ← finTwo_eta b, ha.2, hb.2, hab]
  · simp only [Finset.mem_coe, Finset.mem_filter] at hj
    exact ⟨![i, j], Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_consistentChoiceTuples_two_iff.mpr hj.2, rfl⟩), rfl⟩
  · rw [Finset.mem_filter] at h; rw [← h.2, finTwo_eta]

private lemma sum_consistentChoiceTuples_two_filter_one [Fintype α] [LinearOrder α]
    {S₁ S₂ : Finset α} {j : α} (g : (Fin 2 → α) → ℝ) :
    ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun sel ↦ sel 1 = j), g sel =
      ∑ i ∈ S₁, if (i, j) ∈ twoAssortmentPairs S₁ S₂ then g ![i, j] else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun sel ↦ sel 0) (fun sel h ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun i hi ↦ ?_) (fun sel h ↦ ?_)
  · rw [Finset.mem_filter] at h ⊢
    have hp := mem_consistentChoiceTuples_two_iff.mp h.1; rw [h.2] at hp
    exact ⟨(mem_twoAssortmentPairs.mp hp).1, hp⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab; rw [← finTwo_eta a, ← finTwo_eta b, ha.2, hb.2, hab]
  · simp only [Finset.mem_coe, Finset.mem_filter] at hi
    exact ⟨![i, j], Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_consistentChoiceTuples_two_iff.mpr hi.2, rfl⟩), rfl⟩
  · rw [Finset.mem_filter] at h; rw [← h.2, finTwo_eta]

/-- Exact bijection between feasible two-assortment tuple probability distributions and
`TauCeti.ExcessFlow` on the canonical bipartite DAG. -/
def twoAssortmentTupleDistEquivExcessFlow [Fintype α] [LinearOrder α]
    (S₁ S₂ : Finset α) {v₁ v₂ : α → ℝ}
    (hv₁ : IsProbDist v₁) (hv₁_supp : ∀ i ∉ S₁, v₁ i = 0)
    (_hv₂ : IsProbDist v₂) (_hv₂_supp : ∀ j ∉ S₂, v₂ j = 0) :
    twoAssortmentTupleDistSet S₁ S₂ v₁ v₂ ≃
      ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
        (twoAssortmentFlowDemand S₁ S₂ v₁ v₂) where
  toFun μ := by
    let f : Assignment (TwoAssortmentArc S₁ S₂) ℝ := fun u v e ↦
      match u, v, e with | Sum.inl i, Sum.inr j, _ => μ.1 ![i.1, j.1]
    refine ⟨f, ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩, ?_⟩
    · cases u with
      | inl i => cases v with | inl _ => exact nomatch e | inr j => exact μ.2.1 ![i.1, j.1]
      | inr _ => exact nomatch e
    · cases u with
      | inl i => cases v with
        | inl _ => exact nomatch e
        | inr j => exact (Finset.single_le_sum (fun sel _ ↦ μ.2.1 sel)
            (mem_consistentChoiceTuples_two_iff.mpr e.down)).trans_eq μ.2.2.2.1
      | inr _ => exact nomatch e
    · ext u; cases u with
      | inl i =>
        rw [excessAt_inl_eq_sum_flowVal, twoAssortmentFlowDemand_inl]; congr 1
        rw [← μ.2.2.2.2.1 i.1 i.2, sum_consistentChoiceTuples_two_filter_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (i.1, j) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, f, h]
      | inr j =>
        rw [excessAt_inr_eq_sum_flowVal, twoAssortmentFlowDemand_inr]
        rw [← μ.2.2.2.2.2 j.1 j.2, sum_consistentChoiceTuples_two_filter_one]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : (i, j.1) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, f, h]
  invFun f := by
    refine ⟨fun sel ↦ flowVal f.val (sel 0) (sel 1), ?_⟩
    have hnn : ∀ sel : Fin 2 → α, 0 ≤ flowVal f.val (sel 0) (sel 1) := fun sel ↦ by
      by_cases h : (sel 0, sel 1) ∈ twoAssortmentPairs S₁ S₂
      · simp only [flowVal, h, ↓reduceDIte]; exact f.mem_Icc.1 _ _ _
      · simp [flowVal, h]
    have hzero : ∀ sel : Fin 2 → α, sel ∉ consistentChoiceTuples ![S₁, S₂] →
        flowVal f.val (sel 0) (sel 1) = 0 := fun sel hs ↦ by
      rw [mem_consistentChoiceTuples_two_iff] at hs; simp [flowVal, hs]
    have hm1 : ∀ i ∈ S₁, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun sel ↦ sel 0 = i),
        flowVal f.val (sel 0) (sel 1) = v₁ i := fun i hi ↦ by
      rw [sum_consistentChoiceTuples_two_filter_zero]
      have hex := f.excessAt_eq (Sum.inl ⟨i, hi⟩)
      rw [excessAt_inl_eq_sum_flowVal, twoAssortmentFlowDemand_inl, neg_inj] at hex
      rw [← hex]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : (i, j) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, h]
    have hm2 : ∀ j ∈ S₂, ∑ sel ∈ (consistentChoiceTuples ![S₁, S₂]).filter (fun sel ↦ sel 1 = j),
        flowVal f.val (sel 0) (sel 1) = v₂ j := fun j hj ↦ by
      rw [sum_consistentChoiceTuples_two_filter_one]
      have hex := f.excessAt_eq (Sum.inr ⟨j, hj⟩)
      rw [excessAt_inr_eq_sum_flowVal, twoAssortmentFlowDemand_inr] at hex
      rw [← hex]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : (i, j) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, h]
    refine ⟨hnn, hzero, ?_, hm1, hm2⟩
    rw [sum_consistentChoiceTuples_two_eq]
    have hsum1 : ∑ i ∈ S₁, v₁ i = 1 :=
      (Finset.sum_subset (Finset.subset_univ S₁) (fun i _ hi ↦ hv₁_supp i hi)).trans hv₁.sum_eq_one
    rw [← hsum1]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← hm1 i hi, sum_consistentChoiceTuples_two_filter_zero]
  left_inv μ := by
    apply Subtype.ext; ext sel
    by_cases h : (sel 0, sel 1) ∈ twoAssortmentPairs S₁ S₂
    · simp [flowVal, h, finTwo_eta]
    · simp only [flowVal, h, ↓reduceDIte]
      exact (μ.2.2.1 sel (by rwa [mem_consistentChoiceTuples_two_iff])).symm
  right_inv f := by
    apply Subtype.ext; funext u v e
    cases u with
    | inl i => cases v with
      | inl _ => exact nomatch e
      | inr j => rcases e with ⟨hij⟩; simp [flowVal, hij]
    | inr _ => exact nomatch e

/-- Arc evaluation of `Optimization.twoAssortmentTupleDistEquivExcessFlow`. -/
@[simp] theorem twoAssortmentTupleDistEquivExcessFlow_apply_val [Fintype α] [LinearOrder α]
    (S₁ S₂ : Finset α) {v₁ v₂ : α → ℝ} (hv₁ : IsProbDist v₁) (hv₁_supp : ∀ i ∉ S₁, v₁ i = 0)
    (hv₂ : IsProbDist v₂) (hv₂_supp : ∀ j ∉ S₂, v₂ j = 0)
    (μ : twoAssortmentTupleDistSet S₁ S₂ v₁ v₂)
    (i : {i : α // i ∈ S₁}) (j : {j : α // j ∈ S₂})
    (e : TwoAssortmentArc S₁ S₂ (Sum.inl i) (Sum.inr j)) :
    (twoAssortmentTupleDistEquivExcessFlow S₁ S₂ hv₁ hv₁_supp hv₂ hv₂_supp μ).val e =
      μ.val ![i.1, j.1] := by rfl

/-- The bijection `Optimization.twoAssortmentTupleDistEquivExcessFlow` preserves exact objective
values. -/
theorem assignmentCost_twoAssortmentTupleDistEquivExcessFlow [Fintype α] [LinearOrder α]
    (r : α → ℝ) (S₁ S₂ S : Finset α) {v₁ v₂ : α → ℝ}
    (hv₁ : IsProbDist v₁) (hv₁_supp : ∀ i ∉ S₁, v₁ i = 0)
    (hv₂ : IsProbDist v₂) (hv₂_supp : ∀ j ∉ S₂, v₂ j = 0)
    (μ : twoAssortmentTupleDistSet S₁ S₂ v₁ v₂) :
    assignmentCost (twoAssortmentFlowCost r S₁ S₂ S)
        (twoAssortmentTupleDistEquivExcessFlow S₁ S₂ hv₁ hv₁_supp hv₂ hv₂_supp μ).val =
      ∑ sel ∈ consistentChoiceTuples ![S₁, S₂],
        minConsistentRevenue r ![S₁, S₂] sel S * μ.val sel := by
  rw [assignmentCost_eq_sum_flowVal, sum_consistentChoiceTuples_two_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i, j) ∈ twoAssortmentPairs S₁ S₂ <;>
    simp [twoAssortmentTupleDistEquivExcessFlow, flowVal, h]

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_isMinCost_real {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)]
    {lo hi : Assignment Q ℝ} {b : V → ℝ} (c : Assignment Q ℝ)
    (hne : Nonempty (ExcessFlow lo hi b)) :
    ∃ f : ExcessFlow lo hi b, ExcessFlow.IsMinCost c f := by
  let toVec : Assignment Q ℝ → ((Σ u v : V, Q u v) → ℝ) := fun f a ↦ f a.2.2
  let ofVec : ((Σ u v : V, Q u v) → ℝ) → Assignment Q ℝ := fun g _ _ h ↦ g ⟨_, _, h⟩
  let F : Set ((Σ u v : V, Q u v) → ℝ) :=
    (Set.univ.pi fun a : Σ u v : V, Q u v ↦ Set.Icc (lo a.2.2) (hi a.2.2)) ∩
      ⋂ v : V, {g | ((∑ w, ∑ a : Q w v, g ⟨w, v, a⟩) - ∑ w, ∑ a : Q v w, g ⟨v, w, a⟩) = b v}
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_iInter fun v ↦ isClosed_eq
        (Continuous.sub
          (continuous_sum_real _ _ fun w _ ↦ continuous_sum_real _ _ fun a _ ↦
            continuous_apply (⟨w, v, a⟩ : Σ u v : V, Q u v))
          (continuous_sum_real _ _ fun w _ ↦ continuous_sum_real _ _ fun a _ ↦
            continuous_apply (⟨v, w, a⟩ : Σ u v : V, Q u v)))
        continuous_const)
  have hcost_cont : Continuous fun g : (Σ u v : V, Q u v) → ℝ ↦
      ∑ u, ∑ v, ∑ a : Q u v, g ⟨u, v, a⟩ * c a :=
    continuous_sum_real _ _ fun u _ ↦ continuous_sum_real _ _ fun v _ ↦
      continuous_sum_real _ _ fun a _ ↦
        (continuous_apply (⟨u, v, a⟩ : Σ u v : V, Q u v)).mul continuous_const
  obtain ⟨f₀⟩ := hne
  have hf₀F : toVec f₀.val ∈ F := by
    refine ⟨fun a _ ↦ ⟨f₀.mem_Icc.1 _ _ a.2.2, f₀.mem_Icc.2 _ _ a.2.2⟩,
      Set.mem_iInter.mpr fun v ↦ ?_⟩
    simpa [toVec, excessAt_def] using f₀.excessAt_eq v
  obtain ⟨g₀, hg₀F, hg₀_min⟩ := hF_compact.exists_isMinOn ⟨toVec f₀.val, hf₀F⟩
    hcost_cont.continuousOn
  refine ⟨⟨ofVec g₀, ⟨fun u v a ↦ (hg₀F.1 ⟨u, v, a⟩ trivial).1,
    fun u v a ↦ (hg₀F.1 ⟨u, v, a⟩ trivial).2⟩, funext fun v ↦ ?_⟩, fun g ↦ ?_⟩
  · simpa [ofVec, excessAt_def] using Set.mem_iInter.mp hg₀F.2 v
  · have hgF : toVec g.val ∈ F := by
      refine ⟨fun a _ ↦ ⟨g.mem_Icc.1 _ _ a.2.2, g.mem_Icc.2 _ _ a.2.2⟩,
        Set.mem_iInter.mpr fun v ↦ ?_⟩
      simpa [toVec, excessAt_def] using g.excessAt_eq v
    simpa [ofVec, toVec, assignmentCost_def, smul_eq_mul] using hg₀_min hgF

/-- Attainment, tuple-distribution infimum equality, and complementary-slack strong duality for the
canonical two-assortment minimum-cost network flow problem. -/
theorem exists_isMinCost_twoAssortmentFlow [Fintype α] [LinearOrder α]
    (r : α → ℝ) (S₁ S₂ S : Finset α) {v₁ v₂ : α → ℝ}
    (hv₁ : IsProbDist v₁) (hv₁_supp : ∀ i ∉ S₁, v₁ i = 0)
    (hv₂ : IsProbDist v₂) (hv₂_supp : ∀ j ∉ S₂, v₂ j = 0)
    (hne : Nonempty (ExcessFlow (twoAssortmentFlowLower S₁ S₂)
      (twoAssortmentFlowUpper S₁ S₂) (twoAssortmentFlowDemand S₁ S₂ v₁ v₂))) :
    ∃ (f : ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
        (twoAssortmentFlowDemand S₁ S₂ v₁ v₂))
      (π : TwoAssortmentVertex S₁ S₂ → ℝ),
      ExcessFlow.IsMinCost (twoAssortmentFlowCost r S₁ S₂ S) f ∧
      assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val =
        sInf ((fun μ ↦ ∑ sel ∈ consistentChoiceTuples ![S₁, S₂],
          minConsistentRevenue r ![S₁, S₂] sel S * μ sel) ''
          twoAssortmentTupleDistSet S₁ S₂ v₁ v₂) ∧
      IsComplementarySlack (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
        (twoAssortmentFlowCost r S₁ S₂ S) f.val π ∧
      minCostDualObjective (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
        (twoAssortmentFlowDemand S₁ S₂ v₁ v₂) (twoAssortmentFlowCost r S₁ S₂ S) π =
        assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val ∧
      IsGreatest (Set.range (minCostDualObjective (twoAssortmentFlowLower S₁ S₂)
        (twoAssortmentFlowUpper S₁ S₂) (twoAssortmentFlowDemand S₁ S₂ v₁ v₂)
        (twoAssortmentFlowCost r S₁ S₂ S)))
        (assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val) := by
  obtain ⟨f, hf_min⟩ := exists_isMinCost_real (twoAssortmentFlowCost r S₁ S₂ S) hne
  obtain ⟨π, hcs, hdual_eq, hdual_max⟩ := ExcessFlow.exists_isGreatest_minCostDualObjective hf_min
  let eqv := twoAssortmentTupleDistEquivExcessFlow S₁ S₂ hv₁ hv₁_supp hv₂ hv₂_supp
  have hleast : IsLeast ((fun μ ↦ ∑ sel ∈ consistentChoiceTuples ![S₁, S₂],
      minConsistentRevenue r ![S₁, S₂] sel S * μ sel) '' twoAssortmentTupleDistSet S₁ S₂ v₁ v₂)
      (assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val) := by
    refine ⟨⟨(eqv.symm f).val, (eqv.symm f).property, ?_⟩, ?_⟩
    · simpa [eqv] using (assignmentCost_twoAssortmentTupleDistEquivExcessFlow r S₁ S₂ S
        hv₁ hv₁_supp hv₂ hv₂_supp (eqv.symm f)).symm
    · rintro _ ⟨μ, hμ, rfl⟩
      have hcost := assignmentCost_twoAssortmentTupleDistEquivExcessFlow r S₁ S₂ S
        hv₁ hv₁_supp hv₂ hv₂_supp ⟨μ, hμ⟩
      dsimp only at hcost ⊢; rw [← hcost]; exact hf_min (eqv ⟨μ, hμ⟩)
  exact ⟨f, π, hf_min, hleast.csInf_eq.symm, hcs, hdual_eq, hdual_max⟩

/-- Objective function of the tripartite flow formulation over off-diagonal variables `lam`. -/
@[expose] noncomputable def twoAssortmentTripartiteObj [Fintype α] [LinearOrder α]
    (r : α → ℝ) (S₁ S₂ S : Finset α) (v₁ : α → ℝ) (lam : α → α → ℝ) : ℝ :=
  (∑ i ∈ S₁ ∩ S₂, minConsistentRevenue r ![S₁, S₂] ![i, i] S * v₁ i) +
  (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₁ ∩ S₂, minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * lam i₁ i₂) +
  (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂ \ S₁, minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * lam i₁ i₂) +
  (∑ i₁ ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂ \ S₁,
    (minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S -
      minConsistentRevenue r ![S₁, S₂] ![i₁, i₁] S) * lam i₁ i₂)
/-- Definitional unfolding of `Optimization.twoAssortmentTripartiteObj`. -/
theorem twoAssortmentTripartiteObj_def [Fintype α] [LinearOrder α]
    (r : α → ℝ) (S₁ S₂ S : Finset α) (v₁ : α → ℝ) (lam : α → α → ℝ) :
    twoAssortmentTripartiteObj r S₁ S₂ S v₁ lam =
      (∑ i ∈ S₁ ∩ S₂, minConsistentRevenue r ![S₁, S₂] ![i, i] S * v₁ i) +
      (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₁ ∩ S₂, minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * lam i₁ i₂) +
      (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂ \ S₁, minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * lam i₁ i₂) +
      (∑ i₁ ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂ \ S₁,
        (minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S -
          minConsistentRevenue r ![S₁, S₂] ![i₁, i₁] S) * lam i₁ i₂) := rfl

/-- Feasible set of the literal tripartite flow constraints without the intersection-outflow upper
bound `∑ i₂ ∈ S₂ \ S₁, lam i i₂ ≤ v₁ i`. -/
@[expose] def twoAssortmentLiteralTripartiteSet [DecidableEq α] (S₁ S₂ : Finset α)
    (v₁ v₂ : α → ℝ) : Set (α → α → ℝ) :=
  {lam | (∀ p ∈ twoAssortmentPairs S₁ S₂, 0 ≤ lam p.1 p.2) ∧
    (∀ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂, lam i₁ i₂ = v₁ i₁) ∧
    (∀ i₂ ∈ S₂ \ S₁, ∑ i₁ ∈ S₁, lam i₁ i₂ = v₂ i₂) ∧
    (∀ i ∈ S₁ ∩ S₂, (∑ i₁ ∈ S₁ \ S₂, lam i₁ i) - (∑ i₂ ∈ S₂ \ S₁, lam i i₂) = v₂ i - v₁ i)}
/-- Definitional unfolding of `Optimization.twoAssortmentLiteralTripartiteSet`. -/
theorem twoAssortmentLiteralTripartiteSet_def [DecidableEq α] (S₁ S₂ : Finset α)
    (v₁ v₂ : α → ℝ) :
    twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂ =
      {lam | (∀ p ∈ twoAssortmentPairs S₁ S₂, 0 ≤ lam p.1 p.2) ∧
        (∀ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂, lam i₁ i₂ = v₁ i₁) ∧
        (∀ i₂ ∈ S₂ \ S₁, ∑ i₁ ∈ S₁, lam i₁ i₂ = v₂ i₂) ∧
        (∀ i ∈ S₁ ∩ S₂,
          (∑ i₁ ∈ S₁ \ S₂, lam i₁ i) - (∑ i₂ ∈ S₂ \ S₁, lam i i₂) = v₂ i - v₁ i)} := rfl
/-- Membership characterization for `Optimization.twoAssortmentLiteralTripartiteSet`. -/
@[simp, grind =] theorem mem_twoAssortmentLiteralTripartiteSet [DecidableEq α] {S₁ S₂ : Finset α}
    {v₁ v₂ : α → ℝ} {lam : α → α → ℝ} :
    lam ∈ twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂ ↔
      (∀ p ∈ twoAssortmentPairs S₁ S₂, 0 ≤ lam p.1 p.2) ∧
      (∀ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂, lam i₁ i₂ = v₁ i₁) ∧
      (∀ i₂ ∈ S₂ \ S₁, ∑ i₁ ∈ S₁, lam i₁ i₂ = v₂ i₂) ∧
      (∀ i ∈ S₁ ∩ S₂, (∑ i₁ ∈ S₁ \ S₂, lam i₁ i) - (∑ i₂ ∈ S₂ \ S₁, lam i i₂) = v₂ i - v₁ i) :=
  Iff.rfl

/-- Feasible set of the repaired tripartite flow constraints adjoining
`∑ i₂ ∈ S₂ \ S₁, lam i i₂ ≤ v₁ i` for all `i ∈ S₁ ∩ S₂`. -/
@[expose] def twoAssortmentRepairedTripartiteSet [DecidableEq α] (S₁ S₂ : Finset α)
    (v₁ v₂ : α → ℝ) : Set (α → α → ℝ) :=
  {lam | lam ∈ twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂ ∧
    ∀ i ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂ \ S₁, lam i i₂ ≤ v₁ i}
/-- Definitional unfolding of `Optimization.twoAssortmentRepairedTripartiteSet`. -/
theorem twoAssortmentRepairedTripartiteSet_def [DecidableEq α] (S₁ S₂ : Finset α)
    (v₁ v₂ : α → ℝ) :
    twoAssortmentRepairedTripartiteSet S₁ S₂ v₁ v₂ =
      {lam | lam ∈ twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂ ∧
        ∀ i ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂ \ S₁, lam i i₂ ≤ v₁ i} := rfl
/-- Membership characterization for `Optimization.twoAssortmentRepairedTripartiteSet`. -/
@[simp, grind =] theorem mem_twoAssortmentRepairedTripartiteSet [DecidableEq α] {S₁ S₂ : Finset α}
    {v₁ v₂ : α → ℝ} {lam : α → α → ℝ} :
    lam ∈ twoAssortmentRepairedTripartiteSet S₁ S₂ v₁ v₂ ↔
      lam ∈ twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂ ∧
      ∀ i ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂ \ S₁, lam i i₂ ≤ v₁ i := Iff.rfl

private lemma sum_sdiff_union_inter [DecidableEq α] (A B : Finset α) (g : α → ℝ) :
    ∑ x ∈ A, g x = (∑ x ∈ A \ B, g x) + ∑ x ∈ A ∩ B, g x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma sum_twoAssortment_split_right [DecidableEq α] {S₁ S₂ : Finset α}
    {i : α} (hi : i ∈ S₁ ∩ S₂) (g : α → ℝ)
    (hg : ∀ j ∈ S₂, (i, j) ∉ twoAssortmentPairs S₁ S₂ → g j = 0) :
    ∑ j ∈ S₂, g j = g i + ∑ j ∈ S₂ \ S₁, g j := by
  have hi12 := Finset.mem_inter.mp hi
  rw [sum_sdiff_union_inter S₂ S₁, add_comm]; congr 1; rw [Finset.sum_eq_single i]
  · intro j hj hji
    refine hg j (Finset.mem_inter.mp hj).1 fun hp ↦ ?_
    rcases (mem_twoAssortmentPairs.mp hp).2.2 with h | h | h
    · exact h hi12.2
    · exact h (Finset.mem_inter.mp hj).2
    · exact hji h.symm
  · exact fun h ↦ absurd (Finset.mem_inter.mpr ⟨hi12.2, hi12.1⟩) h

private lemma sum_twoAssortment_split_left [DecidableEq α] {S₁ S₂ : Finset α}
    {j : α} (hj : j ∈ S₁ ∩ S₂) (g : α → ℝ)
    (hg : ∀ i ∈ S₁, (i, j) ∉ twoAssortmentPairs S₁ S₂ → g i = 0) :
    ∑ i ∈ S₁, g i = g j + ∑ i ∈ S₁ \ S₂, g i := by
  have hj12 := Finset.mem_inter.mp hj
  rw [sum_sdiff_union_inter S₁ S₂, add_comm]; congr 1; rw [Finset.sum_eq_single j]
  · intro i hi hij
    refine hg i (Finset.mem_inter.mp hi).1 fun hp ↦ ?_
    rcases (mem_twoAssortmentPairs.mp hp).2.2 with h | h | h
    · exact h (Finset.mem_inter.mp hi).2
    · exact h hj12.1
    · exact hij h
  · exact fun h ↦ absurd hj h

private lemma assignmentCost_eq_twoAssortmentTripartiteObj [Fintype α] [LinearOrder α]
    (r : α → ℝ) (S₁ S₂ S : Finset α) {v₁ v₂ : α → ℝ}
    (f : ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
      (twoAssortmentFlowDemand S₁ S₂ v₁ v₂))
    (lam : α → α → ℝ)
    (hmatch : ∀ i j, (i, j) ∈ twoAssortmentPairs S₁ S₂ → i ≠ j → flowVal f.val i j = lam i j) :
    assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val =
      twoAssortmentTripartiteObj r S₁ S₂ S v₁ lam := by
  have hdiag : ∀ i ∈ S₁ ∩ S₂, flowVal f.val i i = v₁ i - ∑ j ∈ S₂ \ S₁, lam i j := by
    intro i hi; have hi12 := Finset.mem_inter.mp hi
    have hex := f.excessAt_eq (Sum.inl ⟨i, hi12.1⟩)
    rw [excessAt_inl_eq_sum_flowVal, twoAssortmentFlowDemand_inl, neg_inj,
      sum_twoAssortment_split_right hi _ (fun j _ hp ↦ by simp [flowVal, hp])] at hex
    have hsum : ∑ j ∈ S₂ \ S₁, flowVal f.val i j = ∑ j ∈ S₂ \ S₁, lam i j :=
      Finset.sum_congr rfl fun j hj ↦ hmatch i j
        (mem_twoAssortmentPairs.mpr ⟨hi12.1, (Finset.mem_sdiff.mp hj).1,
          Or.inr (Or.inl (Finset.mem_sdiff.mp hj).2)⟩)
        (fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi12.1))
    linarith
  rw [assignmentCost_eq_sum_flowVal, sum_sdiff_union_inter S₁ S₂]
  have hpart1 : (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂,
      minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * flowVal f.val i₁ i₂) =
      (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₁ ∩ S₂, minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * lam i₁ i₂) +
      (∑ i₁ ∈ S₁ \ S₂, ∑ i₂ ∈ S₂ \ S₁, minConsistentRevenue r ![S₁, S₂] ![i₁,
        i₂] S * lam i₁ i₂) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
    have hi1s := Finset.mem_sdiff.mp hi₁
    rw [sum_sdiff_union_inter S₂ S₁, add_comm, Finset.inter_comm]; congr 1
    · exact Finset.sum_congr rfl fun i₂ hi₂ ↦ by
        rw [hmatch i₁ i₂ (mem_twoAssortmentPairs.mpr ⟨hi1s.1, (Finset.mem_inter.mp hi₂).2,
          Or.inl hi1s.2⟩) (fun h ↦ hi1s.2 (h ▸ (Finset.mem_inter.mp hi₂).2))]
    · exact Finset.sum_congr rfl fun i₂ hi₂ ↦ by
        rw [hmatch i₁ i₂ (mem_twoAssortmentPairs.mpr ⟨hi1s.1, (Finset.mem_sdiff.mp hi₂).1,
          Or.inl hi1s.2⟩) (fun h ↦ hi1s.2 (h ▸ (Finset.mem_sdiff.mp hi₂).1))]
  have hpart2 : (∑ i₁ ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂,
      minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * flowVal f.val i₁ i₂) =
      (∑ i ∈ S₁ ∩ S₂, minConsistentRevenue r ![S₁, S₂] ![i, i] S * v₁ i) +
      (∑ i₁ ∈ S₁ ∩ S₂, ∑ i₂ ∈ S₂ \ S₁, (minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S -
        minConsistentRevenue r ![S₁, S₂] ![i₁, i₁] S) * lam i₁ i₂) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
    have hi12 := Finset.mem_inter.mp hi₁
    rw [sum_twoAssortment_split_right hi₁ _ (fun j _ hp ↦ by simp [flowVal, hp]), hdiag i₁ hi₁]
    have hsum : (∑ i₂ ∈ S₂ \ S₁, minConsistentRevenue r ![S₁, S₂] ![i₁,
      i₂] S * flowVal f.val i₁ i₂) =
        ∑ i₂ ∈ S₂ \ S₁, minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S * lam i₁ i₂ :=
      Finset.sum_congr rfl fun i₂ hi₂ ↦ by
        rw [hmatch i₁ i₂ (mem_twoAssortmentPairs.mpr ⟨hi12.1, (Finset.mem_sdiff.mp hi₂).1,
          Or.inr (Or.inl (Finset.mem_sdiff.mp hi₂).2)⟩)
          (fun h ↦ (Finset.mem_sdiff.mp hi₂).2 (h ▸ hi12.1))]
    rw [hsum, mul_sub, Finset.mul_sum]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
  rw [hpart1, hpart2, twoAssortmentTripartiteObj_def]; ring

/-- Exact image equivalence between the repaired tripartite flow formulation and
`TauCeti.ExcessFlow` on the canonical bipartite DAG. -/
theorem image_twoAssortmentTripartiteObj_repaired_eq_image_assignmentCost
    [Fintype α] [LinearOrder α] (r : α → ℝ) (S₁ S₂ S : Finset α) {v₁ v₂ : α → ℝ}
    (hv₁ : IsProbDist v₁) (_hv₁_supp : ∀ i ∉ S₁, v₁ i = 0)
    (_hv₂ : IsProbDist v₂) (_hv₂_supp : ∀ j ∉ S₂, v₂ j = 0) :
    (twoAssortmentTripartiteObj r S₁ S₂ S v₁) '' twoAssortmentRepairedTripartiteSet S₁ S₂ v₁ v₂ =
      Set.range (fun f : ExcessFlow (twoAssortmentFlowLower S₁ S₂)
          (twoAssortmentFlowUpper S₁ S₂) (twoAssortmentFlowDemand S₁ S₂ v₁ v₂) ↦
        assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val) := by
  ext y; constructor
  · rintro ⟨lam, ⟨⟨hnn, hs1, hs2, hbal⟩, hrep⟩, rfl⟩
    let f_raw : Assignment (TwoAssortmentArc S₁ S₂) ℝ := fun u v e ↦
      match u, v, e with
      | Sum.inl i, Sum.inr j, _ =>
        if i.1 = j.1 then v₁ i.1 - ∑ k ∈ S₂ \ S₁, lam i.1 k else lam i.1 j.1
    have hfv : ∀ i j, flowVal f_raw i j =
        if (i, j) ∈ twoAssortmentPairs S₁ S₂ then
          (if i = j then v₁ i - ∑ k ∈ S₂ \ S₁, lam i k else lam i j) else 0 := fun i j ↦ by
      by_cases h : (i, j) ∈ twoAssortmentPairs S₁ S₂ <;> simp [flowVal, f_raw, h]
    have hf_Icc : f_raw ∈ Set.Icc (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
      := by
      refine ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩
      · cases u with
        | inl i => cases v with
          | inl _ => exact nomatch e
          | inr j =>
            change 0 ≤ if i.1 = j.1 then v₁ i.1 - ∑ k ∈ S₂ \ S₁, lam i.1 k else lam i.1 j.1
            split_ifs with heq
            · exact sub_nonneg.mpr (hrep i.1 (Finset.mem_inter.mpr ⟨i.2, heq ▸ j.2⟩))
            · exact hnn (i.1, j.1) e.down
        | inr _ => exact nomatch e
      · cases u with
        | inl i => cases v with
          | inl _ => exact nomatch e
          | inr j =>
            change (if i.1 = j.1 then v₁ i.1 - ∑ k ∈ S₂ \ S₁, lam i.1 k else lam i.1 j.1) ≤ 1
            split_ifs with heq
            · have hsum_nn : 0 ≤ ∑ k ∈ S₂ \ S₁, lam i.1 k :=
                Finset.sum_nonneg fun k hk ↦ hnn (i.1, k) (mem_twoAssortmentPairs.mpr
                  ⟨i.2, (Finset.mem_sdiff.mp hk).1, Or.inr (Or.inl (Finset.mem_sdiff.mp hk).2)⟩)
              linarith [hv₁.le_one i.1]
            · by_cases hi2 : i.1 ∈ S₂
              · have hj1 : j.1 ∉ S₁ := by
                  rcases (mem_twoAssortmentPairs.mp e.down).2.2 with h | h | h
                  · exact absurd hi2 h
                  · exact h
                  · exact absurd h heq
                have hle := Finset.single_le_sum (fun k hk ↦ hnn (i.1, k)
                  (mem_twoAssortmentPairs.mpr ⟨i.2, (Finset.mem_sdiff.mp hk).1,
                    Or.inr (Or.inl (Finset.mem_sdiff.mp hk).2)⟩)) (Finset.mem_sdiff.mpr ⟨j.2, hj1⟩)
                linarith [hrep i.1 (Finset.mem_inter.mpr ⟨i.2, hi2⟩), hv₁.le_one i.1]
              · have hle := Finset.single_le_sum (fun k hk ↦ hnn (i.1, k)
                  (mem_twoAssortmentPairs.mpr ⟨i.2, hk, Or.inl hi2⟩)) j.2
                linarith [hs1 i.1 (Finset.mem_sdiff.mpr ⟨i.2, hi2⟩), hv₁.le_one i.1]
        | inr _ => exact nomatch e
    have hf_ex : excessAt f_raw = twoAssortmentFlowDemand S₁ S₂ v₁ v₂ := by
      ext u; cases u with
      | inl i =>
        rw [excessAt_inl_eq_sum_flowVal, twoAssortmentFlowDemand_inl, neg_inj]
        by_cases hi2 : i.1 ∈ S₂
        · rw [sum_twoAssortment_split_right (Finset.mem_inter.mpr ⟨i.2, hi2⟩) _
            (fun j _ hp ↦ by simp [flowVal, hp])]
          have hp_d : (i.1, i.1) ∈ twoAssortmentPairs S₁ S₂ :=
            mem_twoAssortmentPairs.mpr ⟨i.2, hi2, Or.inr (Or.inr rfl)⟩
          have hrem : ∑ j ∈ S₂ \ S₁, flowVal f_raw i.1 j = ∑ j ∈ S₂ \ S₁, lam i.1 j :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hp : (i.1, j) ∈ twoAssortmentPairs S₁ S₂ := mem_twoAssortmentPairs.mpr
                ⟨i.2, (Finset.mem_sdiff.mp hj).1, Or.inr (Or.inl (Finset.mem_sdiff.mp hj).2)⟩
              have hne : i.1 ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ i.2)
              simp [hfv, hp, hne]
          rw [hrem, hfv]; simp [hp_d]
        · have hrew : ∑ j ∈ S₂, flowVal f_raw i.1 j = ∑ j ∈ S₂, lam i.1 j :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hp : (i.1, j) ∈ twoAssortmentPairs S₁ S₂ :=
                mem_twoAssortmentPairs.mpr ⟨i.2, hj, Or.inl hi2⟩
              have hne : i.1 ≠ j := fun h ↦ hi2 (h ▸ hj)
              simp [hfv, hp, hne]
          rw [hrew]; exact hs1 i.1 (Finset.mem_sdiff.mpr ⟨i.2, hi2⟩)
      | inr j =>
        rw [excessAt_inr_eq_sum_flowVal, twoAssortmentFlowDemand_inr]
        by_cases hj1 : j.1 ∈ S₁
        · rw [sum_twoAssortment_split_left (Finset.mem_inter.mpr ⟨hj1, j.2⟩) _
            (fun i _ hp ↦ by simp [flowVal, hp])]
          have hp_d : (j.1, j.1) ∈ twoAssortmentPairs S₁ S₂ :=
            mem_twoAssortmentPairs.mpr ⟨hj1, j.2, Or.inr (Or.inr rfl)⟩
          have hrem : ∑ i ∈ S₁ \ S₂, flowVal f_raw i j.1 = ∑ i ∈ S₁ \ S₂, lam i j.1 :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hp : (i, j.1) ∈ twoAssortmentPairs S₁ S₂ := mem_twoAssortmentPairs.mpr
                ⟨(Finset.mem_sdiff.mp hi).1, j.2, Or.inl (Finset.mem_sdiff.mp hi).2⟩
              have hne : i ≠ j.1 := fun h ↦ (Finset.mem_sdiff.mp hi).2 (h ▸ j.2)
              simp [hfv, hp, hne]
          rw [hrem, hfv]; simp only [hp_d, ↓reduceIte]
          linarith [hbal j.1 (Finset.mem_inter.mpr ⟨hj1, j.2⟩)]
        · have hrew : ∑ i ∈ S₁, flowVal f_raw i j.1 = ∑ i ∈ S₁, lam i j.1 :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hp : (i, j.1) ∈ twoAssortmentPairs S₁ S₂ :=
                mem_twoAssortmentPairs.mpr ⟨hi, j.2, Or.inr (Or.inl hj1)⟩
              have hne : i ≠ j.1 := fun h ↦ hj1 (h ▸ hi)
              simp [hfv, hp, hne]
          rw [hrew]; exact hs2 j.1 (Finset.mem_sdiff.mpr ⟨j.2, hj1⟩)
    exact ⟨⟨f_raw, hf_Icc, hf_ex⟩, assignmentCost_eq_twoAssortmentTripartiteObj r S₁ S₂ S
      ⟨f_raw, hf_Icc, hf_ex⟩ lam fun i j h hne ↦ by simp [hfv, h, hne]⟩
  · rintro ⟨f, rfl⟩
    let lam : α → α → ℝ := flowVal f.val
    have hnn : ∀ p ∈ twoAssortmentPairs S₁ S₂, 0 ≤ lam p.1 p.2 := fun p hp ↦ by
      simp only [lam, flowVal, hp, ↓reduceDIte]; exact f.mem_Icc.1 _ _ _
    have hex1 : ∀ i ∈ S₁, ∑ j ∈ S₂, lam i j = v₁ i := fun i hi ↦ by
      have h := f.excessAt_eq (Sum.inl ⟨i, hi⟩)
      rwa [excessAt_inl_eq_sum_flowVal, twoAssortmentFlowDemand_inl, neg_inj] at h
    have hex2 : ∀ j ∈ S₂, ∑ i ∈ S₁, lam i j = v₂ j := fun j hj ↦ by
      have h := f.excessAt_eq (Sum.inr ⟨j, hj⟩)
      rwa [excessAt_inr_eq_sum_flowVal, twoAssortmentFlowDemand_inr] at h
    refine ⟨lam, ⟨⟨hnn, fun i₁ hi₁ ↦ hex1 i₁ (Finset.mem_sdiff.mp hi₁).1,
      fun i₂ hi₂ ↦ hex2 i₂ (Finset.mem_sdiff.mp hi₂).1, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩,
      (assignmentCost_eq_twoAssortmentTripartiteObj r S₁ S₂ S f lam fun _ _ _ _ ↦ rfl).symm⟩
    · have h1 := hex1 i (Finset.mem_inter.mp hi).1; have h2 := hex2 i (Finset.mem_inter.mp hi).2
      rw [sum_twoAssortment_split_right hi _ (fun j _ hp ↦ by simp [lam, flowVal, hp])] at h1
      rw [sum_twoAssortment_split_left hi _ (fun k _ hp ↦ by simp [lam, flowVal, hp])] at h2
      linarith
    · have hi12 := Finset.mem_inter.mp hi; have h1 := hex1 i hi12.1
      rw [sum_twoAssortment_split_right hi _ (fun j _ hp ↦ by simp [lam, flowVal, hp])] at h1
      have hd := hnn (i, i) (mem_twoAssortmentPairs.mpr ⟨hi12.1, hi12.2, Or.inr (Or.inr rfl)⟩)
      linarith

/-- Equality of infimum objective values between the repaired tripartite flow formulation and
`TauCeti.ExcessFlow` on the canonical bipartite DAG. -/
theorem sInf_twoAssortmentRepairedTripartite_eq_sInf_excessFlow
    [Fintype α] [LinearOrder α] (r : α → ℝ) (S₁ S₂ S : Finset α) {v₁ v₂ : α → ℝ}
    (hv₁ : IsProbDist v₁) (hv₁_supp : ∀ i ∉ S₁, v₁ i = 0)
    (hv₂ : IsProbDist v₂) (hv₂_supp : ∀ j ∉ S₂, v₂ j = 0) :
    sInf ((twoAssortmentTripartiteObj r S₁ S₂ S v₁) ''
        twoAssortmentRepairedTripartiteSet S₁ S₂ v₁ v₂) =
      sInf (Set.range (fun f : ExcessFlow (twoAssortmentFlowLower S₁ S₂)
          (twoAssortmentFlowUpper S₁ S₂) (twoAssortmentFlowDemand S₁ S₂ v₁ v₂) ↦
        assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val)) := by
  rw [image_twoAssortmentTripartiteObj_repaired_eq_image_assignmentCost r S₁ S₂ S
    hv₁ hv₁_supp hv₂ hv₂_supp]

/-- Concrete `Fin 4` separation witness: the canonical bipartite flow problem is feasible with
unique objective value `1`, whereas the literal tripartite formulation (omitting
`∑ i₂ ∈ S₂ \ S₁, lam i i₂ ≤ v₁ i`) attains objective value `0 < 1`. -/
theorem twoAssortmentLiteralTripartite_strictly_less_witness :
    let S₁ : Finset (Fin 4) := {0, 1, 3}
    let S₂ : Finset (Fin 4) := {0, 2, 3}
    let r : Fin 4 → ℝ := ![0, 1, 2, 3]
    let v₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
    let v₂ : Fin 4 → ℝ := ![0, 0, 1, 0]
    let S : Finset (Fin 4) := Finset.univ
    IsProbDist v₁ ∧ (∀ i ∉ S₁, v₁ i = 0) ∧ IsProbDist v₂ ∧ (∀ j ∉ S₂, v₂ j = 0) ∧
      Nonempty (ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
        (twoAssortmentFlowDemand S₁ S₂ v₁ v₂)) ∧
      (∀ f : ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
          (twoAssortmentFlowDemand S₁ S₂ v₁ v₂),
        assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val = 1) ∧
      ∃ lam ∈ twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂,
        twoAssortmentTripartiteObj r S₁ S₂ S v₁ lam = 0 := by
  intro S₁ S₂ r v₁ v₂ S
  have hr_mono : StrictMono r := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [r]
  have hcov : S₁ ∪ S₂ = Finset.univ := by decide
  have hint : S₁ ∩ S₂ = {0, 3} := by decide
  have hsd1 : S₁ \ S₂ = {1} := by decide
  have hsd2 : S₂ \ S₁ = {2} := by decide
  have hrho : ∀ i₁ i₂ : Fin 4, (i₁, i₂) ∈ twoAssortmentPairs S₁ S₂ →
      minConsistentRevenue r ![S₁, S₂] ![i₁, i₂] S = twoAssortmentMinRev r S₁ S₂ S i₁ i₂ :=
    fun i₁ i₂ hp ↦ minConsistentRevenue_two_eq_twoAssortmentMinRev hr_mono (a₀ :=
      0) (by norm_num [r])
      (fun j ↦ Fin.zero_le j) (Finset.mem_univ 0) hcov hp
  have hv1 : IsProbDist v₁ := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [v₁], by simp [Fin.sum_univ_four, v₁]⟩
  have hv1_s : ∀ i ∉ S₁, v₁ i = 0 := fun i hi ↦ by fin_cases i <;> simp [S₁, v₁] at hi ⊢
  have hv2 : IsProbDist v₂ := isProbDist_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [v₂], by simp [Fin.sum_univ_four, v₂]⟩
  have hv2_s : ∀ j ∉ S₂, v₂ j = 0 := fun j hj ↦ by fin_cases j <;> simp [S₂, v₂] at hj ⊢
  have hne : Nonempty (ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
      (twoAssortmentFlowDemand S₁ S₂ v₁ v₂)) := by
    let lam0 : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
    have hlam0 : lam0 ∈ twoAssortmentRepairedTripartiteSet S₁ S₂ v₁ v₂ :=
      ⟨⟨fun p _ ↦ by dsimp only [lam0]; split_ifs <;> norm_num,
        fun i₁ hi₁ ↦ by rw [hsd1, Finset.mem_singleton] at hi₁; subst hi₁; simp [S₂, lam0, v₁],
        fun i₂ hi₂ ↦ by rw [hsd2, Finset.mem_singleton] at hi₂; subst hi₂; simp [S₁, lam0, v₂],
        fun i hi ↦ by rw [hsd1, hsd2]; rw [hint] at hi; fin_cases i <;> simp [lam0, v₁,
          v₂] at hi ⊢⟩,
        fun i hi ↦ by rw [hsd2]; rw [hint] at hi; fin_cases i <;> simp [lam0, v₁] at hi ⊢⟩
    have hmem : twoAssortmentTripartiteObj r S₁ S₂ S v₁ lam0 ∈ Set.range (fun f : ExcessFlow
        (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
        (twoAssortmentFlowDemand S₁ S₂ v₁ v₂) ↦
        assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val) := by
      rw [← image_twoAssortmentTripartiteObj_repaired_eq_image_assignmentCost r S₁ S₂ S
        hv1 hv1_s hv2 hv2_s]; exact ⟨lam0, hlam0, rfl⟩
    exact let ⟨f, _⟩ := hmem; ⟨f⟩
  have hcost_eq : ∀ f : ExcessFlow (twoAssortmentFlowLower S₁ S₂) (twoAssortmentFlowUpper S₁ S₂)
      (twoAssortmentFlowDemand S₁ S₂ v₁ v₂),
      assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val = 1 := by
    intro f
    have hmem : assignmentCost (twoAssortmentFlowCost r S₁ S₂ S) f.val ∈
        (twoAssortmentTripartiteObj r S₁ S₂ S v₁) ''
          twoAssortmentRepairedTripartiteSet S₁ S₂ v₁ v₂ := by
      rw [image_twoAssortmentTripartiteObj_repaired_eq_image_assignmentCost r S₁ S₂ S
        hv1 hv1_s hv2 hv2_s]; exact ⟨f, rfl⟩
    obtain ⟨lam, ⟨⟨hnn, hs1, _, hbal⟩, hrep⟩, hobj⟩ := hmem
    have h02 : lam 0 2 = 0 := by
      have h1 := hrep 0 (by decide); have h2 := hnn (0, 2) (by decide)
      rw [hsd2, Finset.sum_singleton] at h1; norm_num [v₁] at h1; linarith
    have h32 : lam 3 2 = 0 := by
      have h1 := hrep 3 (by decide); have h2 := hnn (3, 2) (by decide)
      rw [hsd2, Finset.sum_singleton] at h1; norm_num [v₁] at h1; linarith
    have h10 : lam 1 0 = 0 := by
      have hb := hbal 0 (by decide)
      rw [hsd1, hsd2, Finset.sum_singleton, Finset.sum_singleton, h02] at hb
      norm_num [v₁, v₂] at hb; linarith
    have h13 : lam 1 3 = 0 := by
      have hb := hbal 3 (by decide)
      rw [hsd1, hsd2, Finset.sum_singleton, Finset.sum_singleton, h32] at hb
      norm_num [v₁, v₂] at hb; linarith
    have h12 : lam 1 2 = 1 := by
      have hsum := hs1 1 (by decide)
      have hS2 : ∑ i₂ ∈ S₂, lam 1 i₂ = lam 1 0 + lam 1 2 + lam 1 3 := by simp [S₂, add_assoc]
      rw [hS2, h10, h13] at hsum; norm_num [v₁] at hsum; linarith
    rw [← hobj, twoAssortmentTripartiteObj_def, hint, hsd1, hsd2]
    simp only [Finset.sum_pair (show (0 : Fin 4) ≠ 3 by decide), Finset.sum_singleton, h02, h32,
      h10, h13, h12, hrho 1 2 (by decide), twoAssortmentMinRev_def]; norm_num [S₁, S₂, S, r, v₁]
  have hlit : ∃ lam ∈ twoAssortmentLiteralTripartiteSet S₁ S₂ v₁ v₂,
      twoAssortmentTripartiteObj r S₁ S₂ S v₁ lam = 0 := by
    let lam : Fin 4 → Fin 4 → ℝ := fun i j ↦ if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
    refine ⟨lam, ⟨fun p _ ↦ by dsimp only [lam]; split_ifs <;> norm_num,
      fun i₁ hi₁ ↦ by rw [hsd1, Finset.mem_singleton] at hi₁; subst hi₁; simp [S₂, lam, v₁],
      fun i₂ hi₂ ↦ by rw [hsd2, Finset.mem_singleton] at hi₂; subst hi₂; simp [S₁, lam, v₂],
      fun i hi ↦ by rw [hsd1, hsd2]; rw [hint] at hi; fin_cases i <;> simp [lam, v₁, v₂] at hi ⊢⟩,
        ?_⟩
    rw [twoAssortmentTripartiteObj_def, hint, hsd1, hsd2]
    simp only [Finset.sum_pair (show (0 : Fin 4) ≠ 3 by decide), Finset.sum_singleton,
      hrho 1 3 (by decide), hrho 3 2 (by decide), hrho 3 3 (by decide), twoAssortmentMinRev_def]
    norm_num [S₁, S₂, S, r, lam, v₁]
  exact ⟨hv1, hv1_s, hv2, hv2_s, hne, hcost_eq, hlit⟩

end BipartiteMinCostFlow

end Optimization
