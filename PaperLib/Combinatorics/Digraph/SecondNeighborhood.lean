/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Second Out-Neighborhoods and Seymour's Second Neighborhood Conjecture

This module develops second out-neighborhoods, two-step out-reachability, second outdegrees,
Seymour vertices, the canonical open formulation of Seymour's Second Neighborhood Conjecture, and
unconditional small-outdegree theorems under standard Lean axioms:

1. **Second out-neighborhoods and two-step reachability (`SecondOutNeighborhood`)**:
   `Digraph.secondOutNeighborSet` (vertices `w ≠ v` not adjacent from `v` that are reachable from
   `v` in two directed steps), `Digraph.twoStepOutReachableSet`, empty-digraph simplification,
   self-exclusion, disjointness from `Digraph.outNeighborSet`, the set-difference identity
   `Digraph.secondOutNeighborSet_eq_twoStepOutReachableSet_sdiff`, and `Digraph.Iso`
   equivariance.
2. **Second outdegree and Seymour vertices (`SecondNeighborhoodInvariants`)**:
   `Digraph.secondOutDegree` and `Digraph.IsSeymourVertex` (`D.outDegree v ≤ D.secondOutDegree v`)
   on finite vertex types, together with `Set.ncard` and `Finset.filter` characterizations,
   decidability, empty-digraph and zero-outdegree vanishing, and isomorphism invariance.
3. **Seymour's Second Neighborhood Conjecture and small-degree bounds
   (`SecondNeighborhoodConjecture`)**:
   canonical open conjecture predicates `Digraph.SecondNeighborhoodConjectureAt` and
   `Digraph.SecondNeighborhoodConjecture`, universe-polymorphic finite-carrier equivalence
   `Digraph.secondNeighborhoodConjectureAt_iff_fintype`, unconditional existence of a Seymour
   vertex in any finite oriented digraph with a vertex of outdegree at most `2`
   (`Digraph.IsOriented.exists_isSeymourVertex_of_outDegree_le_one`,
   `Digraph.IsOriented.exists_isSeymourVertex_of_outDegree_le_two`), and the minimum outdegree `3`
   lower bound (`Digraph.IsOriented.three_le_outDegree_of_forall_not_isSeymourVertex`).

## Main definitions

- `Digraph.secondOutNeighborSet`, `Digraph.twoStepOutReachableSet`: set-level second
  out-neighborhood and two-step out-reachable set of a vertex.
- `Digraph.secondOutDegree`, `Digraph.IsSeymourVertex`: finite second outdegree and Seymour
  vertex predicate (`D.outDegree v ≤ D.secondOutDegree v`).
- `Digraph.SecondNeighborhoodConjectureAt`, `Digraph.SecondNeighborhoodConjecture`: canonical
  open conjecture predicates for Seymour's Second Neighborhood Conjecture.

## Main results

- `Digraph.disjoint_outNeighborSet_secondOutNeighborSet`,
  `Digraph.secondOutNeighborSet_eq_twoStepOutReachableSet_sdiff`,
  `Digraph.Iso.image_secondOutNeighborSet`, `Digraph.Iso.mem_secondOutNeighborSet_iff`:
  disjointness, two-step reachability difference, and isomorphism equivariance.
- `Digraph.secondOutDegree_eq_ncard`, `Digraph.secondOutDegree_eq_card_filter`,
  `Digraph.secondOutDegree_eq_zero_of_outDegree_eq_zero`, `Digraph.Iso.secondOutDegree_eq`,
  `Digraph.isSeymourVertex_of_outDegree_eq_zero`, `Digraph.Iso.isSeymourVertex_iff`:
  cardinality characterizations, zero-outdegree vanishing, and isomorphism invariance.
- `Digraph.secondNeighborhoodConjectureAt_iff_fintype`: universe-polymorphic finite-carrier
  characterization of `Digraph.SecondNeighborhoodConjectureAt`.
- `Digraph.IsOriented.exists_isSeymourVertex_of_outDegree_le_one`,
  `Digraph.IsOriented.exists_isSeymourVertex_of_outDegree_le_two`,
  `Digraph.IsOriented.three_le_outDegree_of_forall_not_isSeymourVertex`: unconditional existence
  of a Seymour vertex from a vertex of outdegree at most `2` and the resulting outdegree `3`
  obstruction bound.

## References

* N. Dean and B. J. Latka, *Squaring the tournament—an open problem*, Congressus Numerantium
  109 (1995), 73–80.
* Y. Kaneko and S. C. Locke, *The minimum degree approach for Paul Seymour's distance 2
  conjecture*, Congressus Numerantium 148 (2001), 201–206.
* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed.,
  Springer, 2009, Ch. 8.

## Tags

directed graph, second neighborhood, outdegree, Seymour conjecture, oriented digraph
-/

public section

open Finset Function

namespace Digraph

/-! ### 1. Second Out-Neighborhoods and Two-Step Out-Reachability -/

section SecondOutNeighborhood
variable {V W : Type*}

/-- The second out-neighborhood of a vertex `v` in a digraph `D`: the set of vertices `w ≠ v` not
adjacent from `v` that are reachable from `v` by a directed walk of length `2`. -/
@[expose] def secondOutNeighborSet (D : Digraph V) (v : V) : Set V :=
  {w : V | w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u : V, D.Adj v u ∧ D.Adj u w}

/-- Definitional unfolding of `Digraph.secondOutNeighborSet`. -/
lemma secondOutNeighborSet_def (D : Digraph V) (v : V) :
    D.secondOutNeighborSet v =
      {w : V | w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u : V, D.Adj v u ∧ D.Adj u w} :=
  rfl

/-- Membership characterization for `Digraph.secondOutNeighborSet`. -/
@[simp, grind =] theorem mem_secondOutNeighborSet_iff {D : Digraph V} {v w : V} :
    w ∈ D.secondOutNeighborSet v ↔ w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u : V, D.Adj v u ∧ D.Adj u w :=
  .rfl

/-- Every vertex has empty second out-neighborhood in the empty digraph `⊥`. -/
@[simp] theorem secondOutNeighborSet_bot (v : V) :
    (⊥ : Digraph V).secondOutNeighborSet v = ∅ := by
  ext w; simp

/-- No vertex belongs to its own second out-neighborhood. -/
theorem notMem_secondOutNeighborSet_self (D : Digraph V) (v : V) :
    v ∉ D.secondOutNeighborSet v :=
  fun h ↦ h.1 rfl

/-- No vertex in `D.secondOutNeighborSet v` is an out-neighbor of `v`. -/
theorem not_adj_of_mem_secondOutNeighborSet {D : Digraph V} {v w : V}
    (hw : w ∈ D.secondOutNeighborSet v) : ¬ D.Adj v w :=
  hw.2.1

/-- The first and second out-neighborhoods of any vertex `v` are disjoint. -/
theorem disjoint_outNeighborSet_secondOutNeighborSet (D : Digraph V) (v : V) :
    Disjoint (D.outNeighborSet v) (D.secondOutNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hw1 hw2 ↦ hw2.2.1 hw1

/-- The two-step out-reachable set `⋃ u ∈ D.outNeighborSet v, D.outNeighborSet u` of `v` in `D`. -/
@[expose] def twoStepOutReachableSet (D : Digraph V) (v : V) : Set V :=
  ⋃ u ∈ D.outNeighborSet v, D.outNeighborSet u

/-- Definitional unfolding of `Digraph.twoStepOutReachableSet`. -/
lemma twoStepOutReachableSet_def (D : Digraph V) (v : V) :
    D.twoStepOutReachableSet v = ⋃ u ∈ D.outNeighborSet v, D.outNeighborSet u := rfl

/-- Membership characterization for `Digraph.twoStepOutReachableSet`. -/
@[simp, grind =] theorem mem_twoStepOutReachableSet_iff {D : Digraph V} {v w : V} :
    w ∈ D.twoStepOutReachableSet v ↔ ∃ u : V, D.Adj v u ∧ D.Adj u w := by
  simp [twoStepOutReachableSet_def]

/-- Every vertex has empty two-step out-reachable set in the empty digraph `⊥`. -/
@[simp] theorem twoStepOutReachableSet_bot (v : V) :
    (⊥ : Digraph V).twoStepOutReachableSet v = ∅ := by
  ext w; simp

/-- The second out-neighborhood of `v` equals its two-step out-reachable set minus
`insert v (D.outNeighborSet v)`. -/
theorem secondOutNeighborSet_eq_twoStepOutReachableSet_sdiff (D : Digraph V) (v : V) :
    D.secondOutNeighborSet v = D.twoStepOutReachableSet v \ insert v (D.outNeighborSet v) := by
  ext w
  simp only [mem_secondOutNeighborSet_iff, Set.mem_sdiff, mem_twoStepOutReachableSet_iff,
    Set.mem_insert_iff, mem_outNeighborSet_iff, not_or]
  tauto

/-- Digraph isomorphisms map second out-neighborhoods onto second out-neighborhoods. -/
theorem Iso.image_secondOutNeighborSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ '' D.secondOutNeighborSet v = E.secondOutNeighborSet (φ v) := by
  ext w
  simp only [Set.mem_image, mem_secondOutNeighborSet_iff]
  constructor
  · rintro ⟨x, ⟨hxne, hnadj, u, hvu, hux⟩, rfl⟩
    exact ⟨φ.injective.ne hxne, fun h ↦ hnadj (φ.map_rel_iff.mp h),
      φ u, φ.map_rel_iff.mpr hvu, φ.map_rel_iff.mpr hux⟩
  · rintro ⟨hwne, hnadj, u', hvu', hu'w⟩
    obtain ⟨x, rfl⟩ := φ.surjective w
    obtain ⟨u, rfl⟩ := φ.surjective u'
    exact ⟨x, ⟨fun h ↦ hwne (congrArg φ h), fun h ↦ hnadj (φ.map_rel_iff.mpr h),
      u, φ.map_rel_iff.mp hvu', φ.map_rel_iff.mp hu'w⟩, rfl⟩

/-- Digraph isomorphisms preserve and reflect membership in second out-neighborhoods. -/
theorem Iso.mem_secondOutNeighborSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {v w : V} : φ w ∈ E.secondOutNeighborSet (φ v) ↔ w ∈ D.secondOutNeighborSet v := by
  rw [← φ.image_secondOutNeighborSet v, φ.injective.mem_set_image]

end SecondOutNeighborhood

/-! ### 2. Second Outdegree and Seymour Vertices -/

section SecondNeighborhoodInvariants
variable {V W : Type*}

/-- The second outdegree of a vertex `v` in a finite digraph `D`, counting
`D.secondOutNeighborSet v`. -/
@[expose] noncomputable def secondOutDegree [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical exact #{w : V | w ∈ D.secondOutNeighborSet v}

/-- The second outdegree of `v` equals `(D.secondOutNeighborSet v).ncard`. -/
theorem secondOutDegree_eq_ncard [Fintype V] (D : Digraph V) (v : V) :
    D.secondOutDegree v = (D.secondOutNeighborSet v).ncard := by
  classical rw [secondOutDegree, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- Alias of `Digraph.secondOutDegree_eq_ncard`. -/
lemma secondOutDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.secondOutDegree v = (D.secondOutNeighborSet v).ncard :=
  secondOutDegree_eq_ncard D v

/-- Decidability of membership in `D.secondOutNeighborSet v` on finite vertex types with decidable
equality and adjacency. -/
instance instDecidableMemSecondOutNeighborSet [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    DecidablePred (· ∈ D.secondOutNeighborSet v) :=
  fun w ↦ decidable_of_iff (w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u : V, D.Adj v u ∧ D.Adj u w)
    (mem_secondOutNeighborSet_iff).symm

/-- On a decidable second out-neighborhood predicate, `D.secondOutDegree v` equals
`#{w : V | w ∈ D.secondOutNeighborSet v}`. -/
theorem secondOutDegree_eq_card_filter [Fintype V] (D : Digraph V) (v : V)
    [DecidablePred (· ∈ D.secondOutNeighborSet v)] :
    D.secondOutDegree v = #{w : V | w ∈ D.secondOutNeighborSet v} := by
  rw [secondOutDegree]; congr

/-- Every vertex has second outdegree `0` in the empty digraph `⊥`. -/
@[simp] theorem secondOutDegree_bot [Fintype V] (v : V) :
    (⊥ : Digraph V).secondOutDegree v = 0 := by
  simp [secondOutDegree_eq_ncard]

/-- Any vertex of outdegree `0` also has second outdegree `0`. -/
theorem secondOutDegree_eq_zero_of_outDegree_eq_zero [Fintype V] {D : Digraph V} {v : V}
    (hv : D.outDegree v = 0) : D.secondOutDegree v = 0 := by
  rw [outDegree_eq_zero_iff] at hv
  have hempty : D.secondOutNeighborSet v = ∅ := by
    ext w
    simp only [mem_secondOutNeighborSet_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro _ _ u hvu _
    exact hv u hvu
  rw [secondOutDegree_eq_ncard, hempty, Set.ncard_empty]

/-- Digraph isomorphisms preserve vertex second outdegrees on finite vertex types. -/
theorem Iso.secondOutDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : E.secondOutDegree (φ v) = D.secondOutDegree v := by
  rw [secondOutDegree_eq_ncard, secondOutDegree_eq_ncard, ← φ.image_secondOutNeighborSet v,
    Set.ncard_image_of_injective _ φ.injective]

/-- A vertex `v` in a finite digraph `D` is a **Seymour vertex** if its second outdegree is at
least its outdegree: `D.outDegree v ≤ D.secondOutDegree v`. -/
@[expose] def IsSeymourVertex [Fintype V] (D : Digraph V) (v : V) : Prop :=
  D.outDegree v ≤ D.secondOutDegree v

/-- Definitional unfolding of `Digraph.IsSeymourVertex`. -/
lemma isSeymourVertex_def [Fintype V] (D : Digraph V) (v : V) :
    D.IsSeymourVertex v = (D.outDegree v ≤ D.secondOutDegree v) := rfl

/-- Characterization of `Digraph.IsSeymourVertex`. -/
@[grind =] theorem isSeymourVertex_iff [Fintype V] {D : Digraph V} {v : V} :
    D.IsSeymourVertex v ↔ D.outDegree v ≤ D.secondOutDegree v := .rfl

/-- Every vertex of outdegree `0` is a Seymour vertex. -/
theorem isSeymourVertex_of_outDegree_eq_zero [Fintype V] {D : Digraph V} {v : V}
    (hv : D.outDegree v = 0) : D.IsSeymourVertex v := by
  rw [isSeymourVertex_iff, hv]
  exact Nat.zero_le _

/-- Every vertex in the empty digraph `⊥` is a Seymour vertex. -/
@[simp] theorem isSeymourVertex_bot [Fintype V] (v : V) :
    (⊥ : Digraph V).IsSeymourVertex v :=
  isSeymourVertex_of_outDegree_eq_zero (outDegree_bot v)

/-- Digraph isomorphisms preserve and reflect Seymour vertices. -/
theorem Iso.isSeymourVertex_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : E.IsSeymourVertex (φ v) ↔ D.IsSeymourVertex v := by
  rw [Digraph.isSeymourVertex_iff, Digraph.isSeymourVertex_iff, φ.outDegree_eq v,
    φ.secondOutDegree_eq v]

end SecondNeighborhoodInvariants

/-! ### 3. Seymour's Second Neighborhood Conjecture and Small-Degree Theorems -/

section SecondNeighborhoodConjecture
variable {V : Type*}

/-- **Seymour's Second Neighborhood Conjecture** at order `n : ℕ`: for `1 ≤ n`, every oriented
digraph `D` on `Fin n` contains a Seymour vertex `v` (`D.outDegree v ≤ D.secondOutDegree v`). -/
@[expose] def SecondNeighborhoodConjectureAt (n : ℕ) : Prop :=
  1 ≤ n → ∀ D : Digraph (Fin n), D.IsOriented → ∃ v : Fin n, D.IsSeymourVertex v

/-- Definitional unfolding of `Digraph.SecondNeighborhoodConjectureAt`. -/
lemma secondNeighborhoodConjectureAt_def (n : ℕ) :
    SecondNeighborhoodConjectureAt n =
      (1 ≤ n → ∀ D : Digraph (Fin n), D.IsOriented → ∃ v : Fin n, D.IsSeymourVertex v) := rfl

/-- Characterization of `Digraph.SecondNeighborhoodConjectureAt`. -/
theorem secondNeighborhoodConjectureAt_iff {n : ℕ} :
    SecondNeighborhoodConjectureAt n ↔
      (1 ≤ n → ∀ D : Digraph (Fin n), D.IsOriented → ∃ v : Fin n, D.IsSeymourVertex v) := .rfl

/-- **Seymour's Second Neighborhood Conjecture** (1990): every nonempty finite oriented digraph
contains a vertex whose second outdegree is at least its outdegree. -/
@[expose] def SecondNeighborhoodConjecture : Prop :=
  ∀ n : ℕ, SecondNeighborhoodConjectureAt n

/-- Definitional unfolding of `Digraph.SecondNeighborhoodConjecture`. -/
lemma secondNeighborhoodConjecture_def :
    SecondNeighborhoodConjecture = ∀ n : ℕ, SecondNeighborhoodConjectureAt n := rfl

/-- Characterization of `Digraph.SecondNeighborhoodConjecture`. -/
theorem secondNeighborhoodConjecture_iff :
    SecondNeighborhoodConjecture ↔ ∀ n : ℕ, SecondNeighborhoodConjectureAt n := .rfl

/-- `SecondNeighborhoodConjectureAt n` is equivalent to the same statement quantified over
arbitrary finite vertex types `V` of cardinality `n` in any universe. -/
theorem secondNeighborhoodConjectureAt_iff_fintype.{u} {n : ℕ} :
    SecondNeighborhoodConjectureAt n ↔
      (1 ≤ n → ∀ (V : Type u) [Fintype V], Fintype.card V = n →
        ∀ (D : Digraph V), D.IsOriented → ∃ v : V, D.IsSeymourVertex v) := by
  constructor
  · intro h hn V _ hcard D hor
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let E : Digraph (Fin n) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
    let φ : D.Iso E := ⟨e, fun {_ _} ↦ by simp [E]⟩
    obtain ⟨i, hi⟩ := h hn E (φ.isOriented_iff.mp hor)
    obtain ⟨v, rfl⟩ := φ.surjective i
    exact ⟨v, (φ.isSeymourVertex_iff v).mp hi⟩
  · intro h hn D hor
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ D.Adj (e i) (e j)⟩
    let φ : E.Iso D := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    obtain ⟨i, hi⟩ := h hn (ULift.{u} (Fin n)) (by simp) E (φ.isOriented_iff.mpr hor)
    exact ⟨φ i, (φ.isSeymourVertex_iff i).mpr hi⟩

private lemma outNeighborSet_subset_sdiff_union_secondOutNeighborSet {D : Digraph V}
    (hD : D.IsOriented) {v u : V} (hvu : D.Adj v u) :
    D.outNeighborSet u ⊆ (D.outNeighborSet v \ {u}) ∪ D.secondOutNeighborSet v := by
  intro w huw
  rw [mem_outNeighborSet_iff] at huw
  by_cases hvw : D.Adj v w
  · exact Or.inl ⟨hvw, fun hwu ↦ hD.isLoopless u (hwu ▸ huw)⟩
  · refine Or.inr (mem_secondOutNeighborSet_iff.mpr ⟨?_, hvw, u, hvu, huw⟩)
    rintro rfl
    exact hD.not_adj_symm hvu huw

private lemma outNeighborSet_subset_insert_of_pair {D : Digraph V} (hD : D.IsOriented)
    {v u₁ u₂ : V} (hvu₁ : D.Adj v u₁) (hpair : D.outNeighborSet v \ {u₁} = {u₂}) :
    D.outNeighborSet u₁ ⊆ insert u₂ (D.secondOutNeighborSet v) := by
  have hsub := outNeighborSet_subset_sdiff_union_secondOutNeighborSet hD hvu₁
  rwa [hpair, Set.singleton_union] at hsub

private lemma outDegree_le_secondOutDegree_of_not_adj [Fintype V] {D : Digraph V}
    {v u₁ u₂ : V} (hsub : D.outNeighborSet u₁ ⊆ insert u₂ (D.secondOutNeighborSet v))
    (hnadj : ¬ D.Adj u₁ u₂) : D.outDegree u₁ ≤ D.secondOutDegree v := by
  have hsub' : D.outNeighborSet u₁ ⊆ D.secondOutNeighborSet v := by
    intro w hw
    rcases hsub hw with rfl | hw'
    · exact (hnadj hw).elim
    · exact hw'
  rw [outDegree_eq_ncard, secondOutDegree_eq_ncard]
  exact Set.ncard_le_ncard hsub' (Set.toFinite _)

/-- Every finite oriented digraph containing a vertex of outdegree at most `1` has a Seymour vertex.
-/
theorem IsOriented.exists_isSeymourVertex_of_outDegree_le_one [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v : V} (hv : D.outDegree v ≤ 1) :
    ∃ w : V, D.IsSeymourVertex w := by
  rcases Nat.eq_zero_or_pos (D.outDegree v) with h0 | hpos
  · exact ⟨v, isSeymourVertex_of_outDegree_eq_zero h0⟩
  · have hv1 : D.outDegree v = 1 := by omega
    by_cases hsv : D.IsSeymourVertex v
    · exact ⟨v, hsv⟩
    · have hsec0 : D.secondOutDegree v = 0 := by
        rw [isSeymourVertex_iff] at hsv
        omega
      rw [outDegree_eq_ncard, Set.ncard_eq_one] at hv1
      obtain ⟨u, hu⟩ := hv1
      have hvu : D.Adj v u := by
        rw [← mem_outNeighborSet_iff, hu]
        exact Set.mem_singleton u
      have hsub : D.outNeighborSet u ⊆ D.secondOutNeighborSet v := by
        have h1 := outNeighborSet_subset_sdiff_union_secondOutNeighborSet hD hvu
        rw [hu, Set.sdiff_self, Set.empty_union] at h1
        exact h1
      have hu_le : D.outDegree u ≤ D.secondOutDegree v := by
        rw [outDegree_eq_ncard, secondOutDegree_eq_ncard]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact ⟨u, isSeymourVertex_of_outDegree_eq_zero (by omega)⟩

/-- Every finite oriented digraph containing a vertex of outdegree at most `2` has a Seymour vertex.
-/
theorem IsOriented.exists_isSeymourVertex_of_outDegree_le_two [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v : V} (hv : D.outDegree v ≤ 2) :
    ∃ w : V, D.IsSeymourVertex w := by
  by_cases hv1 : D.outDegree v ≤ 1
  · exact hD.exists_isSeymourVertex_of_outDegree_le_one hv1
  · have hv2 : D.outDegree v = 2 := by omega
    by_cases hsv : D.IsSeymourVertex v
    · exact ⟨v, hsv⟩
    · have hsec_le : D.secondOutDegree v ≤ 1 := by
        rw [isSeymourVertex_iff] at hsv
        omega
      rw [outDegree_eq_ncard, Set.ncard_eq_two] at hv2
      obtain ⟨u₁, u₂, hne, hu⟩ := hv2
      by_cases hu₁_le : D.outDegree u₁ ≤ 1
      · exact hD.exists_isSeymourVertex_of_outDegree_le_one hu₁_le
      · by_cases hu₂_le : D.outDegree u₂ ≤ 1
        · exact hD.exists_isSeymourVertex_of_outDegree_le_one hu₂_le
        · have hvu₁ : D.Adj v u₁ := by rw [← mem_outNeighborSet_iff, hu]; simp
          have hvu₂ : D.Adj v u₂ := by rw [← mem_outNeighborSet_iff, hu]; simp
          have hsdiff₁ : D.outNeighborSet v \ {u₁} = {u₂} := by
            ext x; rw [Set.mem_sdiff, hu]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨h, h1⟩ ↦ h.resolve_left h1, fun h ↦ ⟨Or.inr h, h ▸ hne.symm⟩⟩
          have hsdiff₂ : D.outNeighborSet v \ {u₂} = {u₁} := by
            ext x; rw [Set.mem_sdiff, hu]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨h, h2⟩ ↦ h.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hne⟩⟩
          have hsub₁ := outNeighborSet_subset_insert_of_pair hD hvu₁ hsdiff₁
          have hsub₂ := outNeighborSet_subset_insert_of_pair hD hvu₂ hsdiff₂
          have hu₁_le' : D.outDegree u₁ ≤ D.secondOutDegree v + 1 := by
            rw [outDegree_eq_ncard, secondOutDegree_eq_ncard]
            exact (Set.ncard_le_ncard hsub₁ (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
          have hsec1 : D.secondOutDegree v = 1 := by omega
          have hu₁u₂ : D.Adj u₁ u₂ := by
            by_contra hnadj
            have := outDegree_le_secondOutDegree_of_not_adj hsub₁ hnadj
            omega
          have := outDegree_le_secondOutDegree_of_not_adj hsub₂ (hD.not_adj_symm hu₁u₂)
          omega

/-- In any finite oriented digraph with no Seymour vertex, every vertex has outdegree at least `3`.
-/
theorem IsOriented.three_le_outDegree_of_forall_not_isSeymourVertex [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hno : ∀ v : V, ¬ D.IsSeymourVertex v) (v : V) :
    3 ≤ D.outDegree v := by
  by_contra hlt
  obtain ⟨w, hw⟩ := hD.exists_isSeymourVertex_of_outDegree_le_two (by omega : D.outDegree v ≤ 2)
  exact hno w hw

end SecondNeighborhoodConjecture

end Digraph
