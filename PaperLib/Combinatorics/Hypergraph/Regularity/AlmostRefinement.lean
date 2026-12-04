/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Regularity.Partition.AlmostRefines

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Interior Covers, Uncovered Boundaries, and Additive Transitivity of Almost-Refinement

Let `s : Finset α` be a finite ground set and `P` a finite partition (`Finpartition s`) of `s`.
When `P` does not refine a target set `A : Finset α` or a coarse partition `P₀ : Finpartition s`
exactly, the best inner approximation of `A` by parts of `P` is the union
`PaperLib.Finpartition.interiorCover P A` of the subfamily
`PaperLib.Finpartition.interiorParts P A = {B ∈ P.parts | B ⊆ A}` of parts contained in `A`,
leaving the uncovered boundary
`PaperLib.Finpartition.uncoveredBoundary P A = A \ interiorCover P A`.
Across all coarse parts of `P₀`, the uncovered boundaries assemble disjointly into the global
uncovered set `PaperLib.Finpartition.globalUncovered P P₀ = {x ∈ s | ¬P.part x ⊆ P₀.part x}`.

This module (in `namespace PaperLib.Finpartition`) develops the calculus of interior covers,
uncovered boundaries, and global uncovered sets on `Finpartition s`, characterizes
`Finpartition.AlmostRefines` at zero tolerance as exact refinement `P ≤ P₀`, proves
right-monotonicity and additive transitivity of almost-refinement, and constructs explicit
four-element and nontrivial separation witnesses. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.Finpartition.interiorParts`, `PaperLib.Finpartition.interiorCover`,
  `PaperLib.Finpartition.uncoveredBoundary`, `PaperLib.Finpartition.globalUncovered`: interior
  parts, interior cover, uncovered boundary of a finite set, and global uncovered set relative to a
  coarse partition.
* `PaperLib.Finpartition.coarseBipartitionFin4`, `PaperLib.Finpartition.transverseBipartitionFin4`,
  `PaperLib.Finpartition.threePartRefinementFin4`: explicit four-element separation partitions on
  `Fin 4`.

## Main results

* `PaperLib.Finpartition.disjoint_interiorCover_uncoveredBoundary`,
  `PaperLib.Finpartition.interiorCover_union_uncoveredBoundary`,
  `PaperLib.Finpartition.card_interiorCover_add_card_uncoveredBoundary`,
  `PaperLib.Finpartition.card_interiorCover`, `PaperLib.Finpartition.interiorCover_mono_of_le`,
  `PaperLib.Finpartition.uncoveredBoundary_anti_of_le`,
  `PaperLib.Finpartition.interiorCover_eq_self_of_le`,
  `PaperLib.Finpartition.uncoveredBoundary_eq_empty_of_le`: disjoint decomposition, cardinality
  formulas, and refinement monotonicity for interior covers and uncovered boundaries.
* `PaperLib.Finpartition.almostRefines_iff_card_uncoveredBoundary`,
  `PaperLib.Finpartition.almostRefines_iff_card_interiorCover`,
  `PaperLib.Finpartition.AlmostRefines.nonneg_of_nonempty`,
  `PaperLib.Finpartition.not_almostRefines_of_neg`,
  `PaperLib.Finpartition.almostRefines_zero_iff`, `PaperLib.Finpartition.almostRefines_self`,
  `PaperLib.Finpartition.bot_almostRefines`, `PaperLib.Finpartition.almostRefines_top`,
  `PaperLib.Finpartition.almostRefines_one`: boundary and cover characterizations, tolerance sign
  laws, and the zero-tolerance equivalence with exact refinement.
* `PaperLib.Finpartition.pairwiseDisjoint_uncoveredBoundary`,
  `PaperLib.Finpartition.biUnion_uncoveredBoundary_eq_globalUncovered`,
  `PaperLib.Finpartition.card_globalUncovered_eq_sum_uncoveredBoundary`,
  `PaperLib.Finpartition.globalUncovered_eq_empty_iff`,
  `PaperLib.Finpartition.AlmostRefines.card_globalUncovered_le`,
  `PaperLib.Finpartition.globalUncovered_subset_union`,
  `PaperLib.Finpartition.card_globalUncovered_le_add`: disjoint decomposition, global error bound,
  and triangle subadditivity for `PaperLib.Finpartition.globalUncovered`.
* `PaperLib.Finpartition.uncoveredBoundary_subset_union_biUnion`,
  `PaperLib.Finpartition.card_uncoveredBoundary_le_add_sum`,
  `PaperLib.Finpartition.AlmostRefines.mono_right`, `PaperLib.Finpartition.AlmostRefines.trans`:
  iterated boundary decomposition, right-monotonicity under exact coarsening, and additive
  transitivity of almost-refinement.
* `PaperLib.Finpartition.threePartRefinementFin4_le_coarseBipartitionFin4`,
  `PaperLib.Finpartition.almostRefines_zero_threePartRefinementFin4`,
  `PaperLib.Finpartition.not_almostRefines_zero_coarseBipartitionFin4_threePartRefinementFin4`,
  `PaperLib.Finpartition.card_globalUncovered_coarseBipartitionFin4_threePartRefinementFin4`,
  `PaperLib.Finpartition.almostRefines_one_transverseBipartitionFin4`,
  `PaperLib.Finpartition.not_almostRefines_half_transverseBipartitionFin4`,
  `PaperLib.Finpartition.card_globalUncovered_transverseBipartitionFin4`,
  `PaperLib.Finpartition.almostRefines_one_threePartRefinementFin4_transverse`,
  `PaperLib.Finpartition.not_almostRefines_zero_threePartRefinementFin4_transverse`,
  `PaperLib.Finpartition.card_globalUncovered_threePartRefinementFin4_transverse`,
  `PaperLib.Finpartition.exists_almostRefines_zero_of_nontrivial`,
  `PaperLib.Finpartition.exists_not_almostRefines_zero_of_nontrivial`: explicit four-element
  separation properties and general nontrivial positive and negative existence witnesses.

## References

* [Y. Dillies and B. Mehta, *Formalising Szemerédi’s Regularity Lemma in Lean*][srl_itp] (2022),
  13th International Conference on Interactive Theorem Proving (ITP 2022), Leibniz International
  Proceedings in Informatics (LIPIcs) 237, 9:1--9:19, doi:10.4230/lipics.itp.2022.9, ISBN
  978-3-95977-252-5.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Chapter 7
  (Extremal Graph Theory), doi:10.1007/978-3-662-70107-2.

## Tags

finite partition, almost-refinement, interior cover, uncovered boundary, regularity lemma
-/

public section

namespace PaperLib.Finpartition

open Finset
open _root_.Finpartition

section InteriorCover

variable {α : Type*} [DecidableEq α] {s : Finset α} {P P₀ Q : Finpartition s} {A : Finset α}

/-! ### Interior parts, interior cover, uncovered boundary, and global uncovered set -/

/-- The family of parts of `P` contained entirely inside `A`. -/
def interiorParts (P : Finpartition s) (A : Finset α) : Finset (Finset α) :=
  {B ∈ P.parts | B ⊆ A}

/-- Unfolding lemma for `PaperLib.Finpartition.interiorParts`. -/
theorem interiorParts_def (P : Finpartition s) (A : Finset α) :
    interiorParts P A = {B ∈ P.parts | B ⊆ A} := by
  rfl

/-- A finset `B` lies in `interiorParts P A` if and only if `B` is a part of `P` contained in
`A`. -/
@[simp, grind =]
theorem mem_interiorParts {B : Finset α} :
    B ∈ interiorParts P A ↔ B ∈ P.parts ∧ B ⊆ A :=
  mem_filter

/-- Every interior part of `P` in `A` is a part of `P`. -/
theorem interiorParts_subset_parts : interiorParts P A ⊆ P.parts :=
  filter_subset _ _

/-- No part of `P` is contained in `∅`, so `interiorParts P ∅ = ∅`. -/
@[simp]
theorem interiorParts_empty : interiorParts P ∅ = ∅ := by
  ext B
  simp only [mem_interiorParts, subset_empty, notMem_empty, iff_false, not_and]
  intro hB hBe
  exact P.ne_empty hB hBe

/-- The union of all parts of `P` contained entirely inside `A`. -/
def interiorCover (P : Finpartition s) (A : Finset α) : Finset α :=
  (interiorParts P A).biUnion id

/-- Unfolding lemma for `PaperLib.Finpartition.interiorCover`. -/
theorem interiorCover_def (P : Finpartition s) (A : Finset α) :
    interiorCover P A = (interiorParts P A).biUnion id := by
  rfl

/-- Unfolded filter-`biUnion` form of `PaperLib.Finpartition.interiorCover`. -/
theorem interiorCover_eq_biUnion_filter :
    interiorCover P A = {B ∈ P.parts | B ⊆ A}.biUnion id := by
  rfl

/-- The interior cover of `A` by `P` lies inside `A`. -/
theorem interiorCover_subset : interiorCover P A ⊆ A :=
  biUnion_subset.2 fun _ hB ↦ (mem_interiorParts.1 hB).2

/-- The interior cover of `A` by `P` lies inside the ground set `s`. -/
theorem interiorCover_subset_ground : interiorCover P A ⊆ s :=
  biUnion_subset.2 fun _ hB ↦ P.le (mem_interiorParts.1 hB).1

/-- A point `x` lies in `interiorCover P A` if and only if `x ∈ s` and `P.part x ⊆ A`. -/
@[simp, grind =]
theorem mem_interiorCover {x : α} :
    x ∈ interiorCover P A ↔ x ∈ s ∧ P.part x ⊆ A := by
  rw [interiorCover_def, mem_biUnion]
  refine ⟨?_, fun ⟨hxs, hsub⟩ ↦ ⟨P.part x, mem_interiorParts.2 ⟨P.part_mem.2 hxs, hsub⟩,
    P.mem_part hxs⟩⟩
  rintro ⟨B, hB, hxB⟩
  obtain ⟨hBp, hBA⟩ := mem_interiorParts.1 hB
  exact ⟨P.le hBp hxB, P.part_eq_of_mem hBp hxB ▸ hBA⟩

/-- For a subset `A ⊆ s`, a point lies in `interiorCover P A` if and only if it lies in `A` and its
`P`-part lies in `A`. -/
theorem mem_interiorCover_of_subset {A : Finset α} (hAs : A ⊆ s) {x : α} :
    x ∈ interiorCover P A ↔ x ∈ A ∧ P.part x ⊆ A := by
  rw [mem_interiorCover]
  exact ⟨fun ⟨hxs, hPA⟩ ↦ ⟨hPA (P.mem_part hxs), hPA⟩, fun ⟨hxA, hPA⟩ ↦ ⟨hAs hxA, hPA⟩⟩

/-- The interior cover of `∅` by `P` is `∅`. -/
@[simp]
theorem interiorCover_empty : interiorCover P ∅ = ∅ := by
  rw [interiorCover_def, interiorParts_empty, biUnion_empty]

/-- The interior cover of the ground set `s` by `P` is `s`. -/
@[simp]
theorem interiorCover_ground : interiorCover P s = s := by
  ext x
  simp [P.part_subset x]

/-- The uncovered boundary of `A` relative to `P`: the points of `A` outside `interiorCover P A`. -/
def uncoveredBoundary (P : Finpartition s) (A : Finset α) : Finset α :=
  A \ interiorCover P A

/-- Unfolding lemma for `PaperLib.Finpartition.uncoveredBoundary`. -/
theorem uncoveredBoundary_def (P : Finpartition s) (A : Finset α) :
    uncoveredBoundary P A = A \ interiorCover P A := by
  rfl

/-- The uncovered boundary of `A` relative to `P` lies inside `A`. -/
theorem uncoveredBoundary_subset : uncoveredBoundary P A ⊆ A :=
  sdiff_subset

/-- A point `x` lies in `uncoveredBoundary P A` if and only if `x ∈ A` and either `x ∉ s` or
`P.part x` is not contained in `A`. -/
@[simp, grind =]
theorem mem_uncoveredBoundary {x : α} :
    x ∈ uncoveredBoundary P A ↔ x ∈ A ∧ (x ∉ s ∨ ¬P.part x ⊆ A) := by
  rw [uncoveredBoundary_def, mem_sdiff, mem_interiorCover, not_and_or]

/-- For `A ⊆ s`, a point lies in `uncoveredBoundary P A` if and only if it lies in `A` and its
`P`-part fails to lie in `A`. -/
theorem mem_uncoveredBoundary_of_subset {A : Finset α} (hAs : A ⊆ s) {x : α} :
    x ∈ uncoveredBoundary P A ↔ x ∈ A ∧ ¬P.part x ⊆ A := by
  rw [mem_uncoveredBoundary]
  exact and_congr_right fun hxA ↦ or_iff_right (not_not.2 (hAs hxA))

/-- For a part `A` of a partition `P₀` of `s`, a point lies in `uncoveredBoundary P A` if and only
if it lies in `A` and its `P`-part fails to lie in `A`. -/
theorem mem_uncoveredBoundary_of_mem_parts {A : Finset α} (hA : A ∈ P₀.parts) {x : α} :
    x ∈ uncoveredBoundary P A ↔ x ∈ A ∧ ¬P.part x ⊆ A :=
  mem_uncoveredBoundary_of_subset (P₀.le hA)

/-- The uncovered boundary of `∅` relative to `P` is `∅`. -/
@[simp]
theorem uncoveredBoundary_empty : uncoveredBoundary P ∅ = ∅ := by
  rw [uncoveredBoundary_def, empty_sdiff]

/-- The uncovered boundary of the ground set `s` relative to `P` is `∅`. -/
@[simp]
theorem uncoveredBoundary_ground : uncoveredBoundary P s = ∅ := by
  rw [uncoveredBoundary_def, interiorCover_ground, Finset.sdiff_self]

/-- The global uncovered set of `P` relative to a coarse partition `P₀`: the points of `s` whose
`P`-part fails to lie inside their `P₀`-part. -/
def globalUncovered (P P₀ : Finpartition s) : Finset α :=
  {x ∈ s | ¬P.part x ⊆ P₀.part x}

/-- Unfolding lemma for `PaperLib.Finpartition.globalUncovered`. -/
theorem globalUncovered_def (P P₀ : Finpartition s) :
    globalUncovered P P₀ = {x ∈ s | ¬P.part x ⊆ P₀.part x} := by
  rfl

/-- The global uncovered set lies inside the ground set `s`. -/
theorem globalUncovered_subset : globalUncovered P P₀ ⊆ s :=
  filter_subset _ _

/-- A point `x` lies in `globalUncovered P P₀` if and only if `x ∈ s` and `P.part x` is not
contained in `P₀.part x`. -/
@[simp, grind =]
theorem mem_globalUncovered {x : α} :
    x ∈ globalUncovered P P₀ ↔ x ∈ s ∧ ¬P.part x ⊆ P₀.part x :=
  mem_filter

/-! ### Calculus of interior covers and uncovered boundaries -/

/-- The interior cover and uncovered boundary of `A` are disjoint. -/
theorem disjoint_interiorCover_uncoveredBoundary :
    Disjoint (interiorCover P A) (uncoveredBoundary P A) :=
  disjoint_sdiff

/-- The interior cover and uncovered boundary of `A` union to `A`. -/
@[simp]
theorem interiorCover_union_uncoveredBoundary :
    interiorCover P A ∪ uncoveredBoundary P A = A :=
  union_sdiff_of_subset interiorCover_subset

/-- The cardinalities of the interior cover and uncovered boundary of `A` sum to `#A`. -/
@[simp]
theorem card_interiorCover_add_card_uncoveredBoundary :
    #(interiorCover P A) + #(uncoveredBoundary P A) = #A := by
  rw [← card_union_of_disjoint disjoint_interiorCover_uncoveredBoundary,
    interiorCover_union_uncoveredBoundary]

/-- The cardinality of the uncovered boundary equals `#A - #(interiorCover P A)`. -/
theorem card_uncoveredBoundary :
    #(uncoveredBoundary P A) = #A - #(interiorCover P A) := by
  rw [uncoveredBoundary_def, card_sdiff_of_subset interiorCover_subset]

/-- The cardinality of the interior cover is the sum of the cardinalities of the interior parts. -/
theorem card_interiorCover :
    #(interiorCover P A) = ∑ B ∈ interiorParts P A, #B :=
  card_biUnion (P.disjoint.subset interiorParts_subset_parts)

/-- Passing to a finer partition `Q ≤ P` enlarges the interior cover of any set `A`. -/
@[gcongr]
theorem interiorCover_mono_of_le (hQP : Q ≤ P) (A : Finset α) :
    interiorCover P A ⊆ interiorCover Q A := fun _ hx ↦ by
  obtain ⟨hxs, hPA⟩ := mem_interiorCover.1 hx
  exact mem_interiorCover.2 ⟨hxs, (part_mono hQP _).trans hPA⟩

/-- Passing to a finer partition `Q ≤ P` shrinks the uncovered boundary of any set `A`. -/
@[gcongr]
theorem uncoveredBoundary_anti_of_le (hQP : Q ≤ P) (A : Finset α) :
    uncoveredBoundary Q A ⊆ uncoveredBoundary P A :=
  sdiff_subset_sdiff Subset.rfl (interiorCover_mono_of_le hQP A)

/-- The discrete partition `⊥` into singletons covers every subset `A ⊆ s` completely. -/
theorem interiorCover_bot_of_subset {A : Finset α} (hAs : A ⊆ s) :
    interiorCover (⊥ : Finpartition s) A = A := by
  refine Subset.antisymm interiorCover_subset fun x hxA ↦ ?_
  rw [mem_interiorCover, part_bot (hAs hxA), singleton_subset_iff]
  exact ⟨hAs hxA, hxA⟩

/-- The discrete partition `⊥` into singletons leaves empty uncovered boundary on any `A ⊆ s`. -/
theorem uncoveredBoundary_bot_of_subset {A : Finset α} (hAs : A ⊆ s) :
    uncoveredBoundary (⊥ : Finpartition s) A = ∅ := by
  rw [uncoveredBoundary_def, interiorCover_bot_of_subset hAs, Finset.sdiff_self]

/-- Under an exact refinement `P ≤ P₀`, every part `A` of `P₀` equals its interior cover by `P`. -/
theorem interiorCover_eq_self_of_le (h : P ≤ P₀) {A : Finset α} (hA : A ∈ P₀.parts) :
    interiorCover P A = A :=
  biUnion_filter_subset_eq_of_le h hA

/-- Under an exact refinement `P ≤ P₀`, every part `A` of `P₀` has empty uncovered boundary. -/
theorem uncoveredBoundary_eq_empty_of_le (h : P ≤ P₀) {A : Finset α} (hA : A ∈ P₀.parts) :
    uncoveredBoundary P A = ∅ := by
  rw [uncoveredBoundary_def, interiorCover_eq_self_of_le h hA, Finset.sdiff_self]

/-- For any `x`, the interior cover of `P.part x` by `P` is `P.part x`. -/
@[simp]
theorem interiorCover_part_self (x : α) : interiorCover P (P.part x) = P.part x := by
  by_cases hxs : x ∈ s
  · exact interiorCover_eq_self_of_le le_rfl (P.part_mem.2 hxs)
  · rw [P.part_eq_empty.2 hxs, interiorCover_empty]

/-- For any `x`, the uncovered boundary of `P.part x` relative to `P` is `∅`. -/
@[simp]
theorem uncoveredBoundary_part_self (x : α) : uncoveredBoundary P (P.part x) = ∅ := by
  rw [uncoveredBoundary_def, interiorCover_part_self, Finset.sdiff_self]

/-! ### Zero-tolerance characterization of almost-refinement -/

section AlmostRefines

variable {δ : ℝ}

/-- `P` almost refines `P₀` up to `δ` if and only if every coarse part `A ∈ P₀.parts` has uncovered
boundary of size at most `δ * #A`. -/
theorem almostRefines_iff_card_uncoveredBoundary :
    P.AlmostRefines P₀ δ ↔ ∀ A ∈ P₀.parts, (#(uncoveredBoundary P A) : ℝ) ≤ δ * #A :=
  almostRefines_iff

/-- `P` almost refines `P₀` up to `δ` if and only if every coarse part `A ∈ P₀.parts` has interior
cover of size at least `(1 - δ) * #A`. -/
theorem almostRefines_iff_card_interiorCover :
    P.AlmostRefines P₀ δ ↔ ∀ A ∈ P₀.parts, (1 - δ) * (#A : ℝ) ≤ #(interiorCover P A) := by
  rw [almostRefines_iff_card_uncoveredBoundary]
  refine forall₂_congr fun A _ ↦ ?_
  have hsum : (#(interiorCover P A) : ℝ) + #(uncoveredBoundary P A) = #A := by
    exact_mod_cast card_interiorCover_add_card_uncoveredBoundary (P := P) (A := A)
  constructor <;> intro h <;> linarith

/-- On a nonempty ground set, any almost-refinement tolerance is nonnegative. -/
theorem AlmostRefines.nonneg_of_nonempty (h : P.AlmostRefines P₀ δ) (hs : s.Nonempty) :
    0 ≤ δ := by
  obtain ⟨A, hA⟩ := P₀.parts_nonempty hs.ne_empty
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 (card_pos.2 (P₀.nonempty_of_mem_parts hA))
  have hbound : (0 : ℝ) ≤ δ * #A :=
    (Nat.cast_nonneg _).trans (almostRefines_iff_card_uncoveredBoundary.1 h A hA)
  exact nonneg_of_mul_nonneg_left hbound hApos

/-- On a nonempty ground set, no partition almost refines another with a negative tolerance. -/
theorem not_almostRefines_of_neg (hs : s.Nonempty) (hδ : δ < 0) :
    ¬P.AlmostRefines P₀ δ :=
  fun h ↦ hδ.not_ge (AlmostRefines.nonneg_of_nonempty h hs)

/-- **Zero-tolerance characterization of almost-refinement.** `P` almost refines `P₀` up to `0` if
and only if `P ≤ P₀`. -/
theorem almostRefines_zero_iff : P.AlmostRefines P₀ 0 ↔ P ≤ P₀ := by
  refine ⟨fun h ↦ le_iff_forall_part_subset.2 fun x ↦ ?_, fun h ↦ almostRefines_of_le h le_rfl⟩
  by_cases hxs : x ∈ s
  · have hA : P₀.part x ∈ P₀.parts := P₀.part_mem.2 hxs
    have hcard := almostRefines_iff_card_uncoveredBoundary.1 h (P₀.part x) hA
    rw [zero_mul, Nat.cast_nonpos, card_eq_zero] at hcard
    by_contra hsub
    have hxmem : x ∈ uncoveredBoundary P (P₀.part x) :=
      (mem_uncoveredBoundary_of_mem_parts hA).2 ⟨P₀.mem_part hxs, hsub⟩
    rw [hcard] at hxmem
    exact notMem_empty x hxmem
  · simp [P.part_eq_empty.2 hxs]

/-- Every partition almost refines itself up to any nonnegative tolerance. -/
theorem almostRefines_self (hδ : 0 ≤ δ) : P.AlmostRefines P δ :=
  almostRefines_of_le le_rfl hδ

/-- The discrete partition `⊥` almost refines every partition up to any nonnegative tolerance. -/
theorem bot_almostRefines (hδ : 0 ≤ δ) : (⊥ : Finpartition s).AlmostRefines P₀ δ :=
  almostRefines_of_le bot_le hδ

/-- Every partition almost refines the indiscrete partition `⊤` up to any nonnegative tolerance. -/
theorem almostRefines_top (hδ : 0 ≤ δ) : P.AlmostRefines (⊤ : Finpartition s) δ :=
  almostRefines_of_le le_top hδ

/-- Every partition almost refines every partition of the same ground set up to tolerance `1`. -/
theorem almostRefines_one (P P₀ : Finpartition s) : P.AlmostRefines P₀ 1 := by
  refine almostRefines_iff_card_uncoveredBoundary.2 fun A _ ↦ ?_
  rw [one_mul]
  exact_mod_cast card_le_card uncoveredBoundary_subset

end AlmostRefines

/-! ### Decomposition and subadditivity of the global uncovered set -/

/-- The uncovered boundaries of the parts of `P₀` relative to `P` are pairwise disjoint. -/
theorem pairwiseDisjoint_uncoveredBoundary (P P₀ : Finpartition s) :
    (P₀.parts : Set (Finset α)).PairwiseDisjoint (uncoveredBoundary P) :=
  fun _ hA₁ _ hA₂ hne ↦ (P₀.disjoint hA₁ hA₂ hne).mono
    uncoveredBoundary_subset uncoveredBoundary_subset

/-- The disjoint union of `uncoveredBoundary P A` over `A ∈ P₀.parts` is `globalUncovered P P₀`.
-/
theorem biUnion_uncoveredBoundary_eq_globalUncovered (P P₀ : Finpartition s) :
    P₀.parts.biUnion (uncoveredBoundary P) = globalUncovered P P₀ := by
  ext x
  rw [mem_biUnion, mem_globalUncovered]
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨hxA, hnot⟩ := (mem_uncoveredBoundary_of_mem_parts hA).1 hx
    exact ⟨P₀.le hA hxA, P₀.part_eq_of_mem hA hxA ▸ hnot⟩
  · rintro ⟨hxs, hnot⟩
    exact ⟨P₀.part x, P₀.part_mem.2 hxs,
      (mem_uncoveredBoundary_of_mem_parts (P₀.part_mem.2 hxs)).2 ⟨P₀.mem_part hxs, hnot⟩⟩

/-- The cardinality of `globalUncovered P P₀` is the sum of `#(uncoveredBoundary P A)` over
`A ∈ P₀.parts`. -/
theorem card_globalUncovered_eq_sum_uncoveredBoundary (P P₀ : Finpartition s) :
    #(globalUncovered P P₀) = ∑ A ∈ P₀.parts, #(uncoveredBoundary P A) := by
  rw [← biUnion_uncoveredBoundary_eq_globalUncovered,
    card_biUnion (pairwiseDisjoint_uncoveredBoundary P P₀)]

/-- The global uncovered set `globalUncovered P P₀` is empty if and only if `P ≤ P₀`. -/
@[simp]
theorem globalUncovered_eq_empty_iff : globalUncovered P P₀ = ∅ ↔ P ≤ P₀ := by
  rw [eq_empty_iff_forall_notMem, le_iff_forall_part_subset]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ (mem_globalUncovered.1 hx).2 (h x)⟩
  by_cases hxs : x ∈ s
  · by_contra hsub
    exact h x (mem_globalUncovered.2 ⟨hxs, hsub⟩)
  · simp [P.part_eq_empty.2 hxs]

/-- Every partition has empty global uncovered set relative to itself. -/
@[simp]
theorem globalUncovered_self (P : Finpartition s) : globalUncovered P P = ∅ :=
  globalUncovered_eq_empty_iff.2 le_rfl

/-- The discrete partition `⊥` has empty global uncovered set relative to every partition `P₀`. -/
@[simp]
theorem globalUncovered_bot (P₀ : Finpartition s) :
    globalUncovered (⊥ : Finpartition s) P₀ = ∅ :=
  globalUncovered_eq_empty_iff.2 bot_le

/-- Every partition has empty global uncovered set relative to the indiscrete partition `⊤`. -/
@[simp]
theorem globalUncovered_top (P : Finpartition s) :
    globalUncovered P (⊤ : Finpartition s) = ∅ :=
  globalUncovered_eq_empty_iff.2 le_top

/-- If `P` almost refines `P₀` up to `δ`, then at most `δ * #s` points of `s` lie in
`globalUncovered P P₀`. -/
theorem AlmostRefines.card_globalUncovered_le {δ : ℝ} (h : P.AlmostRefines P₀ δ) :
    (#(globalUncovered P P₀) : ℝ) ≤ δ * #s := by
  rw [card_globalUncovered_eq_sum_uncoveredBoundary, Nat.cast_sum, ← P₀.sum_card_parts,
    Nat.cast_sum, Finset.mul_sum]
  exact sum_le_sum fun A hA ↦ almostRefines_iff_card_uncoveredBoundary.1 h A hA

/-- Pointwise triangle inclusion for the global uncovered set across three partitions of `s`. -/
theorem globalUncovered_subset_union (R P P₀ : Finpartition s) :
    globalUncovered R P₀ ⊆ globalUncovered R P ∪ globalUncovered P P₀ := fun x hx ↦ by
  obtain ⟨hxs, hRP₀⟩ := mem_globalUncovered.1 hx
  rw [mem_union, mem_globalUncovered, mem_globalUncovered]
  by_cases hRP : R.part x ⊆ P.part x
  · exact Or.inr ⟨hxs, fun hPP₀ ↦ hRP₀ (hRP.trans hPP₀)⟩
  · exact Or.inl ⟨hxs, hRP⟩

/-- Cardinality subadditivity for the global uncovered set across three partitions of `s`. -/
theorem card_globalUncovered_le_add (R P P₀ : Finpartition s) :
    #(globalUncovered R P₀) ≤ #(globalUncovered R P) + #(globalUncovered P P₀) :=
  (card_le_card (globalUncovered_subset_union R P P₀)).trans (card_union_le _ _)

/-! ### Right-monotonicity and additive transitivity of almost-refinement -/

/-- For any subset `A ⊆ s`, every point of `uncoveredBoundary Q A` either already lies in
`uncoveredBoundary P A` or lies in `uncoveredBoundary Q B` for some interior part
`B ∈ interiorParts P A`. -/
theorem uncoveredBoundary_subset_union_biUnion (Q P : Finpartition s) {A : Finset α}
    (hAs : A ⊆ s) :
    uncoveredBoundary Q A ⊆
      uncoveredBoundary P A ∪ (interiorParts P A).biUnion (uncoveredBoundary Q) := fun x hx ↦ by
  obtain ⟨hxA, hQA⟩ := (mem_uncoveredBoundary_of_subset hAs).1 hx
  rw [mem_union]
  by_cases hxP : x ∈ uncoveredBoundary P A
  · exact Or.inl hxP
  · right
    have hxs : x ∈ s := hAs hxA
    have hPA : P.part x ⊆ A := by
      by_contra hnot
      exact hxP ((mem_uncoveredBoundary_of_subset hAs).2 ⟨hxA, hnot⟩)
    refine mem_biUnion.2 ⟨P.part x, mem_interiorParts.2 ⟨P.part_mem.2 hxs, hPA⟩, ?_⟩
    exact (mem_uncoveredBoundary_of_subset (P.part_subset x)).2
      ⟨P.mem_part hxs, fun hQP ↦ hQA (hQP.trans hPA)⟩

/-- Cardinality bound for `uncoveredBoundary Q A` via `uncoveredBoundary P A` and the `Q`-uncovered
boundaries of `interiorParts P A`. -/
theorem card_uncoveredBoundary_le_add_sum (Q P : Finpartition s) {A : Finset α} (hAs : A ⊆ s) :
    #(uncoveredBoundary Q A) ≤
      #(uncoveredBoundary P A) + ∑ B ∈ interiorParts P A, #(uncoveredBoundary Q B) :=
  (card_le_card (uncoveredBoundary_subset_union_biUnion Q P hAs)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

private lemma card_uncoveredBoundary_cast_le_add_sum (Q P : Finpartition s) {A : Finset α}
    (hAs : A ⊆ s) :
    (#(uncoveredBoundary Q A) : ℝ) ≤
      #(uncoveredBoundary P A) + ∑ B ∈ interiorParts P A, (#(uncoveredBoundary Q B) : ℝ) := by
  rw [← Nat.cast_sum, ← Nat.cast_add]
  exact Nat.cast_le.2 (card_uncoveredBoundary_le_add_sum Q P hAs)

/-- Almost-refinement is preserved under exact coarsening on the right. -/
theorem AlmostRefines.mono_right {δ : ℝ} (hQP : Q.AlmostRefines P δ) (hPP₀ : P ≤ P₀) :
    Q.AlmostRefines P₀ δ := by
  refine almostRefines_iff_card_uncoveredBoundary.2 fun A hA ↦ ?_
  have hPempty : uncoveredBoundary P A = ∅ := uncoveredBoundary_eq_empty_of_le hPP₀ hA
  have hsumB : (∑ B ∈ interiorParts P A, (#B : ℝ)) = #A := by
    rw [← Nat.cast_sum, ← card_interiorCover, interiorCover_eq_self_of_le hPP₀ hA]
  calc (#(uncoveredBoundary Q A) : ℝ)
      ≤ #(uncoveredBoundary P A) + ∑ B ∈ interiorParts P A, (#(uncoveredBoundary Q B) : ℝ) :=
        card_uncoveredBoundary_cast_le_add_sum Q P (P₀.le hA)
    _ = ∑ B ∈ interiorParts P A, (#(uncoveredBoundary Q B) : ℝ) := by simp [hPempty]
    _ ≤ ∑ B ∈ interiorParts P A, δ * #B :=
        sum_le_sum fun B hB ↦
          almostRefines_iff_card_uncoveredBoundary.1 hQP B (mem_interiorParts.1 hB).1
    _ = δ * ∑ B ∈ interiorParts P A, (#B : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = δ * #A := by rw [hsumB]

/-- **Additive transitivity of almost-refinement.** If `Q` almost refines `P` up to `δ₁ ≥ 0` and
`P` almost refines `P₀` up to `δ₂`, then `Q` almost refines `P₀` up to `δ₁ + δ₂`. -/
theorem AlmostRefines.trans {δ₁ δ₂ : ℝ} (hQP : Q.AlmostRefines P δ₁)
    (hPP₀ : P.AlmostRefines P₀ δ₂) (hδ₁ : 0 ≤ δ₁) :
    Q.AlmostRefines P₀ (δ₁ + δ₂) := by
  refine almostRefines_iff_card_uncoveredBoundary.2 fun A hA ↦ ?_
  have hcov : (∑ B ∈ interiorParts P A, (#B : ℝ)) ≤ #A := by
    rw [← Nat.cast_sum, ← card_interiorCover]
    exact_mod_cast card_le_card interiorCover_subset
  calc (#(uncoveredBoundary Q A) : ℝ)
      ≤ #(uncoveredBoundary P A) + ∑ B ∈ interiorParts P A, (#(uncoveredBoundary Q B) : ℝ) :=
        card_uncoveredBoundary_cast_le_add_sum Q P (P₀.le hA)
    _ ≤ δ₂ * #A + ∑ B ∈ interiorParts P A, δ₁ * #B := by
        refine add_le_add (almostRefines_iff_card_uncoveredBoundary.1 hPP₀ A hA)
          (sum_le_sum fun B hB ↦ ?_)
        exact almostRefines_iff_card_uncoveredBoundary.1 hQP B (mem_interiorParts.1 hB).1
    _ = δ₂ * #A + δ₁ * ∑ B ∈ interiorParts P A, (#B : ℝ) := by rw [Finset.mul_sum]
    _ ≤ δ₂ * #A + δ₁ * #A := by gcongr
    _ = (δ₁ + δ₂) * #A := by ring

end InteriorCover

/-! ### Explicit four-element and nontrivial separation witnesses -/

section SeparationWitnesses

/-- The coarse bipartition `{{0, 1}, {2, 3}}` of `univ : Finset (Fin 4)`. -/
noncomputable def coarseBipartitionFin4 : Finpartition (univ : Finset (Fin 4)) :=
  splitPartition univ {0, 1} (insert_nonempty 0 {1}) (subset_univ _)

/-- The transverse bipartition `{{0, 2}, {1, 3}}` of `univ : Finset (Fin 4)`. -/
noncomputable def transverseBipartitionFin4 : Finpartition (univ : Finset (Fin 4)) :=
  splitPartition univ {0, 2} (insert_nonempty 0 {2}) (subset_univ _)

/-- The three-part refinement `{{0, 1}, {2}, {3}}` of `univ : Finset (Fin 4)`. -/
noncomputable def threePartRefinementFin4 : Finpartition (univ : Finset (Fin 4)) :=
  pairPartition univ 0 1 (subset_univ _)

/-- The parts of `PaperLib.Finpartition.coarseBipartitionFin4` are `{0, 1}` and `{2, 3}`. -/
@[simp]
theorem parts_coarseBipartitionFin4 :
    coarseBipartitionFin4.parts = {{0, 1}, {2, 3}} := by
  have hsC : ((univ : Finset (Fin 4)) \ {0, 1}).Nonempty := ⟨2, by decide⟩
  have hdiff : (univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
  rw [coarseBipartitionFin4, parts_splitPartition hsC, hdiff]

/-- The parts of `PaperLib.Finpartition.transverseBipartitionFin4` are `{0, 2}` and `{1, 3}`. -/
@[simp]
theorem parts_transverseBipartitionFin4 :
    transverseBipartitionFin4.parts = {{0, 2}, {1, 3}} := by
  have hsC : ((univ : Finset (Fin 4)) \ {0, 2}).Nonempty := ⟨1, by decide⟩
  have hdiff : (univ : Finset (Fin 4)) \ {0, 2} = {1, 3} := by decide
  rw [transverseBipartitionFin4, parts_splitPartition hsC, hdiff]

/-- The parts of `PaperLib.Finpartition.threePartRefinementFin4` are `{0, 1}`, `{2}`, and `{3}`.
-/
@[simp]
theorem parts_threePartRefinementFin4 :
    threePartRefinementFin4.parts = {{0, 1}, {2}, {3}} := by
  ext B
  rw [threePartRefinementFin4, mem_parts_pairPartition]
  have hdiff : (univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
  rw [hdiff]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | ⟨k, rfl | rfl, rfl⟩) <;> simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨2, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨3, Or.inr rfl, rfl⟩

private lemma card_uncoveredBoundary_transverse_pair01 :
    #(uncoveredBoundary transverseBipartitionFin4 ({0, 1} : Finset (Fin 4))) = 2 := by
  rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_transverseBipartitionFin4]
  decide

/-- `threePartRefinementFin4` refines `coarseBipartitionFin4` exactly. -/
theorem threePartRefinementFin4_le_coarseBipartitionFin4 :
    threePartRefinementFin4 ≤ coarseBipartitionFin4 := by
  rw [le_def, parts_threePartRefinementFin4, parts_coarseBipartitionFin4]
  decide

/-- `threePartRefinementFin4` almost refines `coarseBipartitionFin4` with tolerance `0`. -/
theorem almostRefines_zero_threePartRefinementFin4 :
    threePartRefinementFin4.AlmostRefines coarseBipartitionFin4 0 :=
  almostRefines_zero_iff.2 threePartRefinementFin4_le_coarseBipartitionFin4

/-- `coarseBipartitionFin4` does not almost refine `threePartRefinementFin4` with tolerance `0`. -/
theorem not_almostRefines_zero_coarseBipartitionFin4_threePartRefinementFin4 :
    ¬coarseBipartitionFin4.AlmostRefines threePartRefinementFin4 0 := by
  rw [almostRefines_zero_iff, le_def, parts_coarseBipartitionFin4, parts_threePartRefinementFin4]
  decide

/-- The global uncovered set of `coarseBipartitionFin4` relative to `threePartRefinementFin4` has
cardinality `2` (consisting of `{2, 3}`). -/
theorem card_globalUncovered_coarseBipartitionFin4_threePartRefinementFin4 :
    #(globalUncovered coarseBipartitionFin4 threePartRefinementFin4) = 2 := by
  rw [card_globalUncovered_eq_sum_uncoveredBoundary]
  have h01 : uncoveredBoundary coarseBipartitionFin4 ({0, 1} : Finset (Fin 4)) = ∅ := by
    rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_coarseBipartitionFin4]
    decide
  have h2 : uncoveredBoundary coarseBipartitionFin4 ({2} : Finset (Fin 4)) = {2} := by
    rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_coarseBipartitionFin4]
    decide
  have h3 : uncoveredBoundary coarseBipartitionFin4 ({3} : Finset (Fin 4)) = {3} := by
    rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_coarseBipartitionFin4]
    decide
  rw [parts_threePartRefinementFin4]
  have hne1 : ({0, 1} : Finset (Fin 4)) ∉ ({{2}, {3}} : Finset (Finset (Fin 4))) := by decide
  have hne2 : ({2} : Finset (Fin 4)) ≠ {3} := by decide
  rw [sum_insert hne1, sum_pair hne2, h01, h2, h3]
  decide

/-- `transverseBipartitionFin4` almost refines `coarseBipartitionFin4` with tolerance `1`. -/
theorem almostRefines_one_transverseBipartitionFin4 :
    transverseBipartitionFin4.AlmostRefines coarseBipartitionFin4 1 :=
  almostRefines_one _ _

/-- `transverseBipartitionFin4` fails to almost refine `coarseBipartitionFin4` with tolerance
`1 / 2`. -/
theorem not_almostRefines_half_transverseBipartitionFin4 :
    ¬transverseBipartitionFin4.AlmostRefines coarseBipartitionFin4 (1 / 2) := by
  rw [almostRefines_iff_card_uncoveredBoundary]
  intro h
  have hmem : ({0, 1} : Finset (Fin 4)) ∈ coarseBipartitionFin4.parts := by
    rw [parts_coarseBipartitionFin4]
    decide
  have hbound := h {0, 1} hmem
  have hAcard : #({0, 1} : Finset (Fin 4)) = 2 := by decide
  rw [card_uncoveredBoundary_transverse_pair01, hAcard] at hbound
  norm_num at hbound

/-- The global uncovered set of `transverseBipartitionFin4` relative to `coarseBipartitionFin4` has
cardinality `4` (every element of `Fin 4` is uncovered). -/
theorem card_globalUncovered_transverseBipartitionFin4 :
    #(globalUncovered transverseBipartitionFin4 coarseBipartitionFin4) = 4 := by
  rw [card_globalUncovered_eq_sum_uncoveredBoundary, parts_coarseBipartitionFin4]
  have hne : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  have h23 : #(uncoveredBoundary transverseBipartitionFin4 ({2, 3} : Finset (Fin 4))) = 2 := by
    rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_transverseBipartitionFin4]
    decide
  rw [sum_pair hne, card_uncoveredBoundary_transverse_pair01, h23]

/-- `threePartRefinementFin4` almost refines `transverseBipartitionFin4` with tolerance `1`. -/
theorem almostRefines_one_threePartRefinementFin4_transverse :
    threePartRefinementFin4.AlmostRefines transverseBipartitionFin4 1 :=
  almostRefines_one _ _

/-- `threePartRefinementFin4` fails to almost refine `transverseBipartitionFin4` with tolerance
`0`. -/
theorem not_almostRefines_zero_threePartRefinementFin4_transverse :
    ¬threePartRefinementFin4.AlmostRefines transverseBipartitionFin4 0 := by
  rw [almostRefines_zero_iff, le_def, parts_threePartRefinementFin4,
    parts_transverseBipartitionFin4]
  decide

/-- The global uncovered set of `threePartRefinementFin4` relative to `transverseBipartitionFin4`
has cardinality `2` (consisting of `{0, 1}`). -/
theorem card_globalUncovered_threePartRefinementFin4_transverse :
    #(globalUncovered threePartRefinementFin4 transverseBipartitionFin4) = 2 := by
  rw [card_globalUncovered_eq_sum_uncoveredBoundary, parts_transverseBipartitionFin4]
  have hne : ({0, 2} : Finset (Fin 4)) ≠ {1, 3} := by decide
  have h02 : #(uncoveredBoundary threePartRefinementFin4 ({0, 2} : Finset (Fin 4))) = 1 := by
    rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_threePartRefinementFin4]
    decide
  have h13 : #(uncoveredBoundary threePartRefinementFin4 ({1, 3} : Finset (Fin 4))) = 1 := by
    rw [uncoveredBoundary_def, interiorCover_eq_biUnion_filter, parts_threePartRefinementFin4]
    decide
  rw [sum_pair hne, h02, h13]

/-- On any finite nontrivial carrier `α`, there exist distinct partitions `P ≠ P₀` of `univ` such
that `P` almost refines `P₀` up to `0`. -/
theorem exists_almostRefines_zero_of_nontrivial {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] :
    ∃ P P₀ : Finpartition (univ : Finset α), P ≠ P₀ ∧ P.AlmostRefines P₀ 0 := by
  refine ⟨⊥, ⊤, fun h ↦ ?_, bot_almostRefines le_rfl⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hpart : (⊥ : Finpartition (univ : Finset α)).part x =
      (⊤ : Finpartition (univ : Finset α)).part x := by rw [h]
  rw [part_bot (mem_univ x), part_top (mem_univ x)] at hpart
  have hy : y ∈ ({x} : Finset α) := hpart ▸ mem_univ y
  exact hxy (mem_singleton.1 hy).symm

/-- On any finite nontrivial carrier `α`, there exist partitions `P, P₀` of `univ` such that `P`
does not almost refine `P₀` up to `0`. -/
theorem exists_not_almostRefines_zero_of_nontrivial {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] :
    ∃ P P₀ : Finpartition (univ : Finset α), ¬P.AlmostRefines P₀ 0 := by
  refine ⟨⊤, ⊥, ?_⟩
  rw [almostRefines_zero_iff]
  intro hle
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hsub := part_mono hle x
  rw [part_top (mem_univ x), part_bot (mem_univ x), subset_singleton_iff] at hsub
  rcases hsub with hemp | hall
  · exact (univ_nonempty (α := α)).ne_empty hemp
  · have hy : y ∈ ({x} : Finset α) := hall ▸ mem_univ y
    exact hxy (mem_singleton.1 hy).symm

end SeparationWitnesses

end PaperLib.Finpartition
