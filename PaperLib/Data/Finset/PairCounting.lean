/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

/-!
# Finite-Set Difference Bounds, Bounded-Fiber Sums, and Pair Avoidance

This module provides elementary finite-set cardinality bounds for set differences, sums of
cardinalities of bounded fibers, and a bipartite pair-avoidance counting lemma, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Finset.card_sdiff_ge_of_le`: lower bound on `(S \ T).card` from `k ≤ S.card` and
  `T.card ≤ r`.
* `PaperLib.Finset.sum_card_le_card_of_le_one`: upper bound `(∑ x ∈ U, (F x).card) ≤ U.card` when
  every fiber `F x` (`x ∈ U`) has cardinality at most `1`.
* `PaperLib.Finset.sum_card_le_of_eq_empty_outside`: upper bound `(∑ x ∈ U, (F x).card) ≤ E.card`
  when every fiber `F x` (`x ∈ U`) has cardinality at most `1` and vanishes outside `E`.
* `PaperLib.Finset.exists_pair_not_mem_bad`: bipartite pair-avoidance counting lemma yielding
  distinct `γ ∈ V₀` and `δ ∈ U₀` with `γ ∉ F₀ δ` and `δ ∉ F₁ γ` whenever
  `min V₀.card U₀.card + (∑ δ ∈ U₀, (F₀ δ).card) + (∑ γ ∈ V₀, (F₁ γ).card) < V₀.card * U₀.card`.

## References

* M. Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1997
  (doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477).
* S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer,
  Heidelberg, 2011 (doi:10.1007/978-3-642-17364-6).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012 (ISBN 978-1-107-60262-5).
-/

public section

namespace PaperLib.Finset

open _root_.Finset

/-- Lower bound on `(S \ T).card` from a lower bound `k ≤ S.card` and an upper bound `T.card ≤ r`,
assuming `[DecidableEq α]` for the finite set difference `S \ T`. -/
theorem card_sdiff_ge_of_le {α : Type*} [DecidableEq α] {S T : Finset α} {k r : ℕ}
    (hS : k ≤ S.card) (hT : T.card ≤ r) : k - r ≤ (S \ T).card := by
  have hcard : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
  omega

/-- Upper bound on a sum of finite-set cardinalities when every fiber has size at most `1`. -/
theorem sum_card_le_card_of_le_one {α β : Type*} {U : Finset α} {F : α → Finset β}
    (h1 : ∀ x ∈ U, (F x).card ≤ 1) : (∑ x ∈ U, (F x).card) ≤ U.card := by
  calc
    (∑ x ∈ U, (F x).card) ≤ ∑ _x ∈ U, 1 := sum_le_sum h1
    _ = U.card := by simp only [sum_const, Nat.nsmul_eq_mul, mul_one]

/-- Upper bound on a sum of finite-set cardinalities when every fiber has size at most `1` and
vanishes outside `E`. -/
theorem sum_card_le_of_eq_empty_outside {α β : Type*} {U E : Finset α} {F : α → Finset β}
    (h1 : ∀ x ∈ U, (F x).card ≤ 1) (h0 : ∀ x ∈ U, x ∉ E → F x = ∅) :
    (∑ x ∈ U, (F x).card) ≤ E.card := by
  classical
  have hsum : ∑ x ∈ U, (F x).card = ∑ x ∈ U ∩ E, (F x).card := by
    refine (sum_subset inter_subset_left fun x hxU hxUE ↦ ?_).symm
    have hxE : x ∉ E := fun hE ↦ hxUE (mem_inter.mpr ⟨hxU, hE⟩)
    simp only [h0 x hxU hxE, card_empty]
  have hle : ∑ x ∈ U ∩ E, (F x).card ≤ (U ∩ E).card :=
    sum_card_le_card_of_le_one fun x hx ↦ h1 x (mem_inter.mp hx).left
  exact hsum ▸ hle.trans (card_le_card inter_subset_right)

/-- **Bipartite pair-avoidance counting lemma**: if the Cartesian product `V₀ ×ˢ U₀` has strictly
more pairs than the diagonal plus the forbidden fiber sets `F₀ δ` (`δ ∈ U₀`) and `F₁ γ`
(`γ ∈ V₀`), then there exist distinct `γ ∈ V₀` and `δ ∈ U₀` with `γ ∉ F₀ δ` and `δ ∉ F₁ γ`. -/
theorem exists_pair_not_mem_bad {α : Type*} (V₀ U₀ : Finset α) (F₀ F₁ : α → Finset α)
    (hlt : min V₀.card U₀.card + (∑ δ ∈ U₀, (F₀ δ).card) + (∑ γ ∈ V₀, (F₁ γ).card) <
      V₀.card * U₀.card) :
    ∃ γ ∈ V₀, ∃ δ ∈ U₀, γ ≠ δ ∧ γ ∉ F₀ δ ∧ δ ∉ F₁ γ := by
  classical
  by_contra hnone
  push Not at hnone
  let D : Finset (α × α) := (V₀ ×ˢ U₀).filter fun p ↦ p.fst = p.snd
  let B₀ : Finset (α × α) := (V₀ ×ˢ U₀).filter fun p ↦ p.fst ∈ F₀ p.snd
  let B₁ : Finset (α × α) := (V₀ ×ˢ U₀).filter fun p ↦ p.snd ∈ F₁ p.fst
  have hcover : V₀ ×ˢ U₀ ⊆ D ∪ B₀ ∪ B₁ := by
    intro p hp
    rcases mem_product.mp hp with ⟨hγ, hδ⟩
    have hbad := hnone p.fst hγ p.snd hδ
    by_cases heq : p.fst = p.snd
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, heq⟩))
    · by_cases hm₀ : p.fst ∈ F₀ p.snd
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, hm₀⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hbad heq hm₀⟩)
  have hD_le_V : D.card ≤ V₀.card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    · exact (mem_product.mp (mem_filter.mp hp).left).left
    · have hpEq : p.fst = p.snd := (mem_filter.mp hp).right
      have hqEq : q.fst = q.snd := (mem_filter.mp hq).right
      ext
      · exact hpq
      · exact hpEq.symm.trans (hpq.trans hqEq)
  have hD_le_U : D.card ≤ U₀.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    · exact (mem_product.mp (mem_filter.mp hp).left).right
    · have hpEq : p.fst = p.snd := (mem_filter.mp hp).right
      have hqEq : q.fst = q.snd := (mem_filter.mp hq).right
      ext
      · exact hpEq.trans (hpq.trans hqEq.symm)
      · exact hpq
  have hD : D.card ≤ min V₀.card U₀.card := le_min hD_le_V hD_le_U
  have hB₀ : B₀.card ≤ ∑ δ ∈ U₀, (F₀ δ).card := by
    have hsub : B₀ ⊆ U₀.biUnion fun δ ↦
        (F₀ δ).map ⟨fun γ ↦ (γ, δ), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpProd, hpMem⟩
      refine mem_biUnion.mpr ⟨p.snd, (mem_product.mp hpProd).right, mem_map.mpr ?_⟩
      exact ⟨p.fst, hpMem, rfl⟩
    calc
      B₀.card ≤ (U₀.biUnion fun δ ↦
          (F₀ δ).map ⟨fun γ ↦ (γ, δ), fun _ _ h ↦ congrArg Prod.fst h⟩).card :=
        card_le_card hsub
      _ ≤ ∑ δ ∈ U₀, ((F₀ δ).map
          ⟨fun γ ↦ (γ, δ), fun _ _ h ↦ congrArg Prod.fst h⟩).card := card_biUnion_le
      _ = ∑ δ ∈ U₀, (F₀ δ).card := sum_congr rfl fun _ _ ↦ card_map _
  have hB₁ : B₁.card ≤ ∑ γ ∈ V₀, (F₁ γ).card := by
    have hsub : B₁ ⊆ V₀.biUnion fun γ ↦
        (F₁ γ).map ⟨fun δ ↦ (γ, δ), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpProd, hpMem⟩
      refine mem_biUnion.mpr ⟨p.fst, (mem_product.mp hpProd).left, mem_map.mpr ?_⟩
      exact ⟨p.snd, hpMem, rfl⟩
    calc
      B₁.card ≤ (V₀.biUnion fun γ ↦
          (F₁ γ).map ⟨fun δ ↦ (γ, δ), fun _ _ h ↦ congrArg Prod.snd h⟩).card :=
        card_le_card hsub
      _ ≤ ∑ γ ∈ V₀, ((F₁ γ).map
          ⟨fun δ ↦ (γ, δ), fun _ _ h ↦ congrArg Prod.snd h⟩).card := card_biUnion_le
      _ = ∑ γ ∈ V₀, (F₁ γ).card := sum_congr rfl fun _ _ ↦ card_map _
  have hcard : V₀.card * U₀.card ≤ D.card + B₀.card + B₁.card := by
    calc
      V₀.card * U₀.card = (V₀ ×ˢ U₀).card := (card_product V₀ U₀).symm
      _ ≤ (D ∪ B₀ ∪ B₁).card := card_le_card hcover
      _ ≤ (D ∪ B₀).card + B₁.card := card_union_le (D ∪ B₀) B₁
      _ ≤ D.card + B₀.card + B₁.card := Nat.add_le_add_right (card_union_le D B₀) B₁.card
  have hle : V₀.card * U₀.card ≤
      min V₀.card U₀.card + (∑ δ ∈ U₀, (F₀ δ).card) + (∑ γ ∈ V₀, (F₁ γ).card) :=
    hcard.trans (Nat.add_le_add (Nat.add_le_add hD hB₀) hB₁)
  omega

example :
    let V₀ : Finset ℕ := {0, 1, 2, 3}
    let U₀ : Finset ℕ := {1, 2, 3}
    let F₀ : ℕ → Finset ℕ := fun δ ↦ {δ - 1}
    let F₁ : ℕ → Finset ℕ := fun γ ↦ {γ + 1}
    min V₀.card U₀.card + (∑ δ ∈ U₀, (F₀ δ).card) + (∑ γ ∈ V₀, (F₁ γ).card) <
        V₀.card * U₀.card ∧
      ∃ γ ∈ V₀, ∃ δ ∈ U₀, γ ≠ δ ∧ γ ∉ F₀ δ ∧ δ ∉ F₁ γ := by
  dsimp only
  have hlt : min ({0, 1, 2, 3} : Finset ℕ).card ({1, 2, 3} : Finset ℕ).card +
      (∑ δ ∈ ({1, 2, 3} : Finset ℕ), ({δ - 1} : Finset ℕ).card) +
      (∑ γ ∈ ({0, 1, 2, 3} : Finset ℕ), ({γ + 1} : Finset ℕ).card) <
      ({0, 1, 2, 3} : Finset ℕ).card * ({1, 2, 3} : Finset ℕ).card := by
    decide
  exact ⟨hlt, exists_pair_not_mem_bad {0, 1, 2, 3} {1, 2, 3}
    (fun δ ↦ {δ - 1}) (fun γ ↦ {γ + 1}) hlt⟩

end PaperLib.Finset
