/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Max

/-!
# Abstract LP-Type Optimization, Bases, and Combinatorial Dimension

Foundational theory of abstract LP-type optimization problems (`PaperLib.Optimization.IsLPType`),
minimal defining bases (`PaperLib.Optimization.IsLPBasis`), violated constraints
(`PaperLib.Optimization.IsLPViolated`), combinatorial dimension
(`PaperLib.Optimization.lpCombinatorialDim`), and concrete witnesses on `Fin 3`:

1. **Monotonicity and locality (`IsLPType`)**: `isLPType_def`, `isLPType_iff`,
   `IsLPType.monotone`, `IsLPType.mono`, `IsLPType.le_univ`, `IsLPType.locality`,
   `IsLPType.locality_of_le`, and downward stability `IsLPType.eq_insert_of_subset_of_eq`.
2. **Bases, existence, and minimality (`IsLPBasis`)**: `isLPBasis_def`, `isLPBasis_iff`,
   `isLPBasis_empty`, `IsLPBasis.lt_of_ssubset`, `IsLPBasis.eq_of_subset_of_eq`,
   `isLPBasis_singleton_iff`, `IsLPType.exists_subset_isLPBasis_eq`, and
   `IsLPType.eq_of_isLPBasis_of_subset_of_eq`.
3. **Violated constraints (`IsLPViolated`)**: `isLPViolated_def`, `isLPViolated_iff`,
   `IsLPType.isLPViolated_iff_ne`, `IsLPType.not_isLPViolated_of_subset_of_eq`, and the locality
   optimality criterion `IsLPType.eq_iff_forall_not_isLPViolated`.
4. **Combinatorial dimension (`lpCombinatorialDim`)**: `lpCombinatorialDim_def`,
   `card_le_lpCombinatorialDim`, `exists_isLPBasis_card_eq_lpCombinatorialDim`,
   `lpCombinatorialDim_le_iff`, `lpCombinatorialDim_le_card_univ`,
   `lpCombinatorialDim_le_of_forall_isLPBasis_exists_subset`,
   `IsLPType.lpCombinatorialDim_le_of_forall_exists_subset`, and
   `IsLPType.exists_isLPBasis_eq_univ`.
5. **Concrete witnesses**: coordinate-maximum LP-type problem `maxCoordLP` on `Fin 3` with
   `isLPType_maxCoordLP` and `lpCombinatorialDim_maxCoordLP_eq_one`, together with the monotone
   non-local counterexample `nonLocalSetFn` (`monotone_nonLocalSetFn`,
   `not_isLPType_nonLocalSetFn`).

## Main declarations

* `PaperLib.Optimization.IsLPType`, `PaperLib.Optimization.isLPType_def`,
  `PaperLib.Optimization.isLPType_iff`, `PaperLib.Optimization.IsLPType.monotone`,
  `PaperLib.Optimization.IsLPType.mono`, `PaperLib.Optimization.IsLPType.le_univ`,
  `PaperLib.Optimization.IsLPType.locality`, `PaperLib.Optimization.IsLPType.locality_of_le`,
  `PaperLib.Optimization.IsLPType.eq_insert_of_subset_of_eq`.
* `PaperLib.Optimization.IsLPBasis`, `PaperLib.Optimization.isLPBasis_def`,
  `PaperLib.Optimization.isLPBasis_iff`, `PaperLib.Optimization.isLPBasis_empty`,
  `PaperLib.Optimization.IsLPBasis.lt_of_ssubset`,
  `PaperLib.Optimization.IsLPBasis.eq_of_subset_of_eq`,
  `PaperLib.Optimization.isLPBasis_singleton_iff`,
  `PaperLib.Optimization.IsLPType.exists_subset_isLPBasis_eq`,
  `PaperLib.Optimization.IsLPType.eq_of_isLPBasis_of_subset_of_eq`.
* `PaperLib.Optimization.IsLPViolated`, `PaperLib.Optimization.isLPViolated_def`,
  `PaperLib.Optimization.isLPViolated_iff`,
  `PaperLib.Optimization.IsLPType.isLPViolated_iff_ne`,
  `PaperLib.Optimization.IsLPType.not_isLPViolated_of_subset_of_eq`,
  `PaperLib.Optimization.IsLPType.eq_of_subset_of_forall_not_isLPViolated`,
  `PaperLib.Optimization.IsLPType.eq_iff_forall_not_isLPViolated`.
* `PaperLib.Optimization.lpCombinatorialDim`, `PaperLib.Optimization.lpCombinatorialDim_def`,
  `PaperLib.Optimization.card_le_lpCombinatorialDim`,
  `PaperLib.Optimization.exists_isLPBasis_card_eq_lpCombinatorialDim`,
  `PaperLib.Optimization.lpCombinatorialDim_le_iff`,
  `PaperLib.Optimization.lpCombinatorialDim_le_card_univ`,
  `PaperLib.Optimization.lpCombinatorialDim_le_of_forall_isLPBasis_exists_subset`,
  `PaperLib.Optimization.IsLPType.lpCombinatorialDim_le_of_forall_exists_subset`,
  `PaperLib.Optimization.IsLPType.exists_isLPBasis_eq_univ`.
* `PaperLib.Optimization.maxCoordLP`, `PaperLib.Optimization.maxCoordLP_def`,
  `PaperLib.Optimization.maxCoordLP_empty`, `PaperLib.Optimization.maxCoordLP_insert`,
  `PaperLib.Optimization.isLPType_maxCoordLP`,
  `PaperLib.Optimization.lpCombinatorialDim_maxCoordLP_le_one`,
  `PaperLib.Optimization.lpCombinatorialDim_maxCoordLP_eq_one`,
  `PaperLib.Optimization.nonLocalSetFn`, `PaperLib.Optimization.nonLocalSetFn_def`,
  `PaperLib.Optimization.monotone_nonLocalSetFn`,
  `PaperLib.Optimization.not_isLPType_nonLocalSetFn`.
-/

public section

namespace PaperLib.Optimization

/-! ### Abstract LP-type axioms and basic properties -/

section LPTypeAxioms

/-- A set function `ℓ : Finset ι → α` defines an abstract LP-type problem if it is monotone
(`A ⊆ B → ℓ A ≤ ℓ B`) and satisfies locality (`A ⊆ B → ℓ A = ℓ B → ℓ A = ℓ (insert i A) →
ℓ B = ℓ (insert i B)`). -/
@[expose]
def IsLPType {ι α : Type*} [DecidableEq ι] [Preorder α] (ℓ : Finset ι → α) : Prop :=
  (∀ ⦃A B : Finset ι⦄, A ⊆ B → ℓ A ≤ ℓ B) ∧
    (∀ ⦃A B : Finset ι⦄ (i : ι),
      A ⊆ B → ℓ A = ℓ B → ℓ A = ℓ (insert i A) → ℓ B = ℓ (insert i B))

/-- Definitional equality for `IsLPType`. -/
theorem isLPType_def {ι α : Type*} [DecidableEq ι] [Preorder α] (ℓ : Finset ι → α) :
    IsLPType ℓ =
      ((∀ ⦃A B : Finset ι⦄, A ⊆ B → ℓ A ≤ ℓ B) ∧
        (∀ ⦃A B : Finset ι⦄ (i : ι),
          A ⊆ B → ℓ A = ℓ B → ℓ A = ℓ (insert i A) → ℓ B = ℓ (insert i B))) :=
  rfl

/-- Characterization of `IsLPType`. -/
@[grind =]
theorem isLPType_iff {ι α : Type*} [DecidableEq ι] [Preorder α] {ℓ : Finset ι → α} :
    IsLPType ℓ ↔
      (∀ ⦃A B : Finset ι⦄, A ⊆ B → ℓ A ≤ ℓ B) ∧
        (∀ ⦃A B : Finset ι⦄ (i : ι),
          A ⊆ B → ℓ A = ℓ B → ℓ A = ℓ (insert i A) → ℓ B = ℓ (insert i B)) :=
  Iff.rfl

/-- An LP-type set function is monotone with respect to subset inclusion. -/
theorem IsLPType.monotone {ι α : Type*} [DecidableEq ι] [Preorder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) : Monotone ℓ :=
  fun _ _ hAB ↦ hℓ.1 hAB

/-- Extract monotonicity `ℓ A ≤ ℓ B` from `IsLPType ℓ` and `A ⊆ B`. -/
theorem IsLPType.mono {ι α : Type*} [DecidableEq ι] [Preorder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) {A B : Finset ι} (hAB : A ⊆ B) : ℓ A ≤ ℓ B :=
  hℓ.1 hAB

/-- On a finite ground type, an LP-type set function attains its global upper bound at
`Finset.univ`. -/
theorem IsLPType.le_univ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) (A : Finset ι) : ℓ A ≤ ℓ Finset.univ :=
  hℓ.mono (Finset.subset_univ A)

/-- Extract the locality property of `IsLPType ℓ`: if `A ⊆ B` and `ℓ A = ℓ B`, then
`ℓ A = ℓ (insert i A)` implies `ℓ B = ℓ (insert i B)`. -/
theorem IsLPType.locality {ι α : Type*} [DecidableEq ι] [Preorder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) {A B : Finset ι} {i : ι} (hAB : A ⊆ B) (hEq : ℓ A = ℓ B)
    (hIns : ℓ A = ℓ (insert i A)) : ℓ B = ℓ (insert i B) :=
  hℓ.2 i hAB hEq hIns

end LPTypeAxioms

section LPTypeOrderProps

/-- Downward stability of non-increasing insertions: if `ℓ` is an LP-type function into a partial
order, `A ⊆ B`, `ℓ A = ℓ B`, and `ℓ (insert i B) = ℓ B`, then `ℓ (insert i A) = ℓ A`. -/
theorem IsLPType.eq_insert_of_subset_of_eq {ι α : Type*} [DecidableEq ι] [PartialOrder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) {A B : Finset ι} {i : ι} (hAB : A ⊆ B)
    (hEq : ℓ A = ℓ B) (hIns : ℓ (insert i B) = ℓ B) : ℓ (insert i A) = ℓ A := by
  refine le_antisymm ?_ (hℓ.mono (Finset.subset_insert i A))
  calc
    ℓ (insert i A) ≤ ℓ (insert i B) := hℓ.mono (Finset.insert_subset_insert i hAB)
    _ = ℓ B := hIns
    _ = ℓ A := hEq.symm

/-- Inequality form of LP-type locality in a linear order: if `A ⊆ B`, `ℓ A = ℓ B`, and
`ℓ (insert i A) ≤ ℓ A`, then `ℓ (insert i B) ≤ ℓ B`. -/
theorem IsLPType.locality_of_le {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) {A B : Finset ι} {i : ι} (hAB : A ⊆ B)
    (hEq : ℓ A = ℓ B) (hIns : ℓ (insert i A) ≤ ℓ A) : ℓ (insert i B) ≤ ℓ B := by
  have hA : ℓ A = ℓ (insert i A) :=
    le_antisymm (hℓ.mono (Finset.subset_insert i A)) hIns
  exact (hℓ.locality hAB hEq hA).ge

end LPTypeOrderProps

/-! ### Bases, existence, and minimality -/

section LPBasis

/-- A finite subset `B : Finset ι` is an LP-type basis with respect to `ℓ` if every proper
subset `A ⊂ B` has strictly smaller objective value `ℓ A < ℓ B`. -/
@[expose]
def IsLPBasis {ι α : Type*} [Preorder α] (ℓ : Finset ι → α) (B : Finset ι) : Prop :=
  ∀ ⦃A : Finset ι⦄, A ⊂ B → ℓ A < ℓ B

/-- Definitional equality for `IsLPBasis`. -/
theorem isLPBasis_def {ι α : Type*} [Preorder α] (ℓ : Finset ι → α) (B : Finset ι) :
    IsLPBasis ℓ B = (∀ ⦃A : Finset ι⦄, A ⊂ B → ℓ A < ℓ B) :=
  rfl

/-- Characterization of `IsLPBasis`. -/
@[grind =]
theorem isLPBasis_iff {ι α : Type*} [Preorder α] {ℓ : Finset ι → α} {B : Finset ι} :
    IsLPBasis ℓ B ↔ ∀ ⦃A : Finset ι⦄, A ⊂ B → ℓ A < ℓ B :=
  Iff.rfl

/-- The empty set is always an LP-type basis. -/
theorem isLPBasis_empty {ι α : Type*} [Preorder α] (ℓ : Finset ι → α) :
    IsLPBasis ℓ ∅ := by
  intro A hA
  exact (Finset.not_ssubset_empty A hA).elim

/-- Every proper subset `A ⊂ B` of an LP-type basis `B` satisfies `ℓ A < ℓ B`. -/
theorem IsLPBasis.lt_of_ssubset {ι α : Type*} [Preorder α] {ℓ : Finset ι → α}
    {B : Finset ι} (hB : IsLPBasis ℓ B) {A : Finset ι} (hAB : A ⊂ B) : ℓ A < ℓ B :=
  hB hAB

/-- If `B` is an LP-type basis, `A ⊆ B`, and `ℓ B ≤ ℓ A`, then `A = B`. -/
theorem IsLPBasis.eq_of_subset_of_eq {ι α : Type*} [Preorder α] {ℓ : Finset ι → α}
    {A B : Finset ι} (hB : IsLPBasis ℓ B) (hAB : A ⊆ B) (hle : ℓ B ≤ ℓ A) : A = B := by
  rcases eq_or_lt_of_le hAB with rfl | hSS
  · rfl
  · exact absurd hle (hB hSS).not_ge

/-- A singleton `{i}` is an LP-type basis if and only if `ℓ ∅ < ℓ {i}`. -/
theorem isLPBasis_singleton_iff {ι α : Type*} [Preorder α]
    (ℓ : Finset ι → α) (i : ι) : IsLPBasis ℓ {i} ↔ ℓ ∅ < ℓ {i} := by
  simp only [isLPBasis_iff, Finset.ssubset_singleton_iff]
  exact ⟨fun h ↦ h rfl, fun h A hA ↦ hA ▸ h⟩

/-- Every finite subset `S` in an LP-type problem over a linear order contains an LP-type basis
`B ⊆ S` attaining the same objective value `ℓ B = ℓ S`. -/
theorem IsLPType.exists_subset_isLPBasis_eq {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) (S : Finset ι) :
    ∃ B ⊆ S, IsLPBasis ℓ B ∧ ℓ B = ℓ S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : IsLPBasis ℓ S
    · exact ⟨S, Finset.Subset.rfl, hS, rfl⟩
    · rw [isLPBasis_iff] at hS
      push Not at hS
      obtain ⟨T, hTS, hle⟩ := hS
      have hEq : ℓ T = ℓ S := le_antisymm (hℓ.mono hTS.subset) hle
      obtain ⟨B, hBT, hB, hBEq⟩ := ih T hTS
      exact ⟨B, hBT.trans hTS.subset, hB, hBEq.trans hEq⟩

/-- Minimality of a basis inside a constraint set: if `B ⊆ S` is an LP-type basis with
`ℓ B = ℓ S`, and `A ⊆ B` satisfies `ℓ A = ℓ S`, then `A = B`. -/
theorem IsLPType.eq_of_isLPBasis_of_subset_of_eq {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) {B S : Finset ι} (hB : IsLPBasis ℓ B)
    (hBS : B ⊆ S) (hEq : ℓ B = ℓ S) {A : Finset ι} (hAB : A ⊆ B) (hAS : ℓ A = ℓ S) :
    A = B := by
  have hle : ℓ B ≤ ℓ A := calc
    ℓ B = ℓ S := hEq
    _ = ℓ B := hEq.symm
    _ ≤ ℓ S := hℓ.mono hBS
    _ = ℓ A := hAS.symm
  exact hB.eq_of_subset_of_eq hAB hle

end LPBasis

/-! ### Violated constraints and locality optimality criterion -/

section LPViolated

/-- An element `i : ι` violates a subset `B : Finset ι` with respect to `ℓ` if adjoining `i`
strictly increases the objective value: `ℓ B < ℓ (insert i B)`. -/
@[expose]
def IsLPViolated {ι α : Type*} [DecidableEq ι] [Preorder α]
    (ℓ : Finset ι → α) (B : Finset ι) (i : ι) : Prop :=
  ℓ B < ℓ (insert i B)

/-- Definitional equality for `IsLPViolated`. -/
theorem isLPViolated_def {ι α : Type*} [DecidableEq ι] [Preorder α]
    (ℓ : Finset ι → α) (B : Finset ι) (i : ι) :
    IsLPViolated ℓ B i = (ℓ B < ℓ (insert i B)) :=
  rfl

/-- Characterization of `IsLPViolated`. -/
@[simp, grind =]
theorem isLPViolated_iff {ι α : Type*} [DecidableEq ι] [Preorder α]
    {ℓ : Finset ι → α} {B : Finset ι} {i : ι} :
    IsLPViolated ℓ B i ↔ ℓ B < ℓ (insert i B) :=
  Iff.rfl

/-- In an LP-type problem over a linear order, `i` violates `B` if and only if
`ℓ B ≠ ℓ (insert i B)`. -/
theorem IsLPType.isLPViolated_iff_ne {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) (B : Finset ι) (i : ι) :
    IsLPViolated ℓ B i ↔ ℓ B ≠ ℓ (insert i B) := by
  rw [isLPViolated_iff]
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (hℓ.mono (Finset.subset_insert i B)) hne⟩

/-- Persistence of non-violation: if `A ⊆ B` and `ℓ A = ℓ B` in an LP-type problem over a
linear order, then any constraint `i` not violating `A` also does not violate `B`. -/
theorem IsLPType.not_isLPViolated_of_subset_of_eq {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    {ℓ : Finset ι → α} (hℓ : IsLPType ℓ) {A B : Finset ι} {i : ι} (hAB : A ⊆ B)
    (hEq : ℓ A = ℓ B) (hA : ¬ IsLPViolated ℓ A i) : ¬ IsLPViolated ℓ B i := by
  rw [hℓ.isLPViolated_iff_ne] at hA ⊢
  push Not at hA ⊢
  exact hℓ.locality hAB hEq hA

/-- Locality optimality sufficiency: if `B ⊆ S` in an LP-type problem over a linear order and no
element of `S` violates `B`, then `ℓ B = ℓ S`. -/
theorem IsLPType.eq_of_subset_of_forall_not_isLPViolated
    {ι α : Type*} [DecidableEq ι] [LinearOrder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) {B S : Finset ι} (hBS : B ⊆ S)
    (hno : ∀ i ∈ S, ¬ IsLPViolated ℓ B i) : ℓ B = ℓ S := by
  have hstep : ∀ D : Finset ι, (∀ i ∈ D, ℓ B = ℓ (insert i B)) → ℓ B = ℓ (B ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty]
    | @insert i D' _ ih =>
      intro hD
      have hiB : ℓ B = ℓ (insert i B) := hD i (Finset.mem_insert_self i D')
      have hBD' : ℓ B = ℓ (B ∪ D') :=
        ih fun j hj ↦ hD j (Finset.mem_insert_of_mem hj)
      rw [Finset.union_insert]
      exact hBD'.trans (hℓ.locality Finset.subset_union_left hBD' hiB)
  have hSB : ∀ i ∈ S \ B, ℓ B = ℓ (insert i B) := by
    intro i hi
    have hnotv := hno i (Finset.mem_sdiff.mp hi).1
    rw [hℓ.isLPViolated_iff_ne] at hnotv
    push Not at hnotv
    exact hnotv
  simpa only [Finset.union_sdiff_of_subset hBS] using hstep (S \ B) hSB

/-- Locality optimality criterion: for `B ⊆ S` in an LP-type problem over a linear order,
`ℓ B = ℓ S` holds if and only if no element of `S` violates `B`. -/
theorem IsLPType.eq_iff_forall_not_isLPViolated
    {ι α : Type*} [DecidableEq ι] [LinearOrder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) {B S : Finset ι} (hBS : B ⊆ S) :
    ℓ B = ℓ S ↔ ∀ i ∈ S, ¬ IsLPViolated ℓ B i := by
  refine ⟨fun hEq i hi hviol ↦ ?_, hℓ.eq_of_subset_of_forall_not_isLPViolated hBS⟩
  have hle : ℓ (insert i B) ≤ ℓ S := hℓ.mono (Finset.insert_subset_iff.mpr ⟨hi, hBS⟩)
  exact hviol.not_ge (hle.trans_eq hEq.symm)

end LPViolated

/-! ### Combinatorial dimension and cardinality reduction -/

section CombinatorialDim

/-- The combinatorial dimension of a set function `ℓ : Finset ι → α` on a finite ground type
`ι` is the supremum of cardinalities of all LP-type bases for `ℓ`. -/
@[expose]
noncomputable def lpCombinatorialDim {ι α : Type*} [Preorder α]
    (ℓ : Finset ι → α) : ℕ :=
  sSup {k : ℕ | ∃ B : Finset ι, IsLPBasis ℓ B ∧ B.card = k}

/-- Definitional equality for `lpCombinatorialDim`. -/
theorem lpCombinatorialDim_def {ι α : Type*} [Preorder α] (ℓ : Finset ι → α) :
    lpCombinatorialDim ℓ = sSup {k : ℕ | ∃ B : Finset ι, IsLPBasis ℓ B ∧ B.card = k} :=
  rfl

private theorem bddAbove_basisCardSet {ι α : Type*} [Finite ι] [Preorder α]
    (ℓ : Finset ι → α) :
    BddAbove {k : ℕ | ∃ B : Finset ι, IsLPBasis ℓ B ∧ B.card = k} := by
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, ?_⟩
  rintro k ⟨B, _, rfl⟩
  exact Finset.card_le_univ B

/-- Every LP-type basis `B` has cardinality at most `lpCombinatorialDim ℓ`. -/
theorem card_le_lpCombinatorialDim {ι α : Type*} [Finite ι] [Preorder α]
    {ℓ : Finset ι → α} {B : Finset ι} (hB : IsLPBasis ℓ B) :
    B.card ≤ lpCombinatorialDim ℓ :=
  le_csSup (bddAbove_basisCardSet ℓ) ⟨B, hB, rfl⟩

/-- The combinatorial dimension `lpCombinatorialDim ℓ` is attained by at least one basis. -/
theorem exists_isLPBasis_card_eq_lpCombinatorialDim {ι α : Type*} [Finite ι] [Preorder α]
    (ℓ : Finset ι → α) : ∃ B : Finset ι, IsLPBasis ℓ B ∧ B.card = lpCombinatorialDim ℓ :=
  Nat.sSup_mem (s := {k : ℕ | ∃ B : Finset ι, IsLPBasis ℓ B ∧ B.card = k})
    ⟨0, ∅, isLPBasis_empty ℓ, Finset.card_empty⟩ (bddAbove_basisCardSet ℓ)

/-- Characterization of upper bounds on `lpCombinatorialDim ℓ`. -/
@[grind =]
theorem lpCombinatorialDim_le_iff {ι α : Type*} [Finite ι] [Preorder α]
    {ℓ : Finset ι → α} {k : ℕ} :
    lpCombinatorialDim ℓ ≤ k ↔ ∀ B : Finset ι, IsLPBasis ℓ B → B.card ≤ k := by
  refine ⟨fun h _ hB ↦ (card_le_lpCombinatorialDim hB).trans h, fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := exists_isLPBasis_card_eq_lpCombinatorialDim ℓ
  exact hcard ▸ h B hB

/-- The combinatorial dimension is at most `Fintype.card ι`. -/
theorem lpCombinatorialDim_le_card_univ {ι α : Type*} [Fintype ι] [Preorder α]
    (ℓ : Finset ι → α) : lpCombinatorialDim ℓ ≤ Fintype.card ι := by
  rw [lpCombinatorialDim_le_iff]
  intro B _
  exact Finset.card_le_univ B

/-- Cardinality reduction criterion: if every basis `B` of cardinality `> k` contains a subset
`T ⊆ B` of cardinality `≤ k` with `ℓ T = ℓ B`, then `lpCombinatorialDim ℓ ≤ k`. -/
theorem lpCombinatorialDim_le_of_forall_isLPBasis_exists_subset
    {ι α : Type*} [Finite ι] [LinearOrder α] {ℓ : Finset ι → α}
    (hmono : Monotone ℓ) (k : ℕ)
    (hred : ∀ B : Finset ι, IsLPBasis ℓ B → k < B.card → ∃ T ⊆ B, T.card ≤ k ∧ ℓ T = ℓ B) :
    lpCombinatorialDim ℓ ≤ k := by
  rw [lpCombinatorialDim_le_iff]
  intro B hB
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTB, hTk, hEq⟩ := hred B hB hlt
  have hle : ℓ B ≤ ℓ T := le_of_eq_of_le hEq.symm (hmono Finset.Subset.rfl)
  have hTB_eq : T = B := hB.eq_of_subset_of_eq hTB hle
  subst hTB_eq
  omega

/-- Subset reduction criterion for LP-type functions: if every subset `S` contains a subset
`T ⊆ S` of cardinality `≤ k` with `ℓ T = ℓ S`, then `lpCombinatorialDim ℓ ≤ k`. -/
theorem IsLPType.lpCombinatorialDim_le_of_forall_exists_subset
    {ι α : Type*} [Finite ι] [DecidableEq ι] [LinearOrder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) (k : ℕ)
    (hred : ∀ S : Finset ι, ∃ T ⊆ S, T.card ≤ k ∧ ℓ T = ℓ S) :
    lpCombinatorialDim ℓ ≤ k :=
  lpCombinatorialDim_le_of_forall_isLPBasis_exists_subset hℓ.monotone k fun B _ _ ↦ hred B

/-- Every LP-type problem on a finite ground type admits a global basis attaining
`ℓ B = ℓ Finset.univ` with cardinality at most `lpCombinatorialDim ℓ`. -/
theorem IsLPType.exists_isLPBasis_eq_univ
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] {ℓ : Finset ι → α}
    (hℓ : IsLPType ℓ) :
    ∃ B : Finset ι, IsLPBasis ℓ B ∧ ℓ B = ℓ Finset.univ ∧ B.card ≤ lpCombinatorialDim ℓ := by
  obtain ⟨B, _, hB, hEq⟩ := hℓ.exists_subset_isLPBasis_eq Finset.univ
  exact ⟨B, hB, hEq, card_le_lpCombinatorialDim hB⟩

end CombinatorialDim

/-! ### Concrete witnesses and non-locality counterexample -/

section Witnesses

/-- Coordinate-maximum set function on `Fin 3` taking values in `WithBot ℝ`, mapping `S` to
`S.sup fun i ↦ (v i : WithBot ℝ)` (with `∅ ↦ ⊥`). -/
@[expose]
def maxCoordLP (v : Fin 3 → ℝ) (S : Finset (Fin 3)) : WithBot ℝ :=
  S.sup fun i ↦ (v i : WithBot ℝ)

/-- Definitional equality for `maxCoordLP`. -/
theorem maxCoordLP_def (v : Fin 3 → ℝ) (S : Finset (Fin 3)) :
    maxCoordLP v S = S.sup fun i ↦ (v i : WithBot ℝ) :=
  rfl

/-- Value of `maxCoordLP v` on the empty set. -/
@[simp]
theorem maxCoordLP_empty (v : Fin 3 → ℝ) : maxCoordLP v ∅ = ⊥ :=
  Finset.sup_empty

/-- Value of `maxCoordLP v` under element insertion. -/
@[simp]
theorem maxCoordLP_insert (v : Fin 3 → ℝ) (i : Fin 3) (S : Finset (Fin 3)) :
    maxCoordLP v (insert i S) = (v i : WithBot ℝ) ⊔ maxCoordLP v S :=
  Finset.sup_insert

/-- For every `v : Fin 3 → ℝ`, `maxCoordLP v` defines an abstract LP-type problem. -/
theorem isLPType_maxCoordLP (v : Fin 3 → ℝ) : IsLPType (maxCoordLP v) := by
  refine ⟨fun A B hAB ↦ Finset.sup_mono hAB, fun A B i _ hEq hIns ↦ ?_⟩
  rw [maxCoordLP_insert] at hIns ⊢
  have hle : (v i : WithBot ℝ) ≤ maxCoordLP v B := by
    rw [← hEq, hIns]
    exact le_sup_left
  exact (sup_eq_right.mpr hle).symm

/-- For every `v : Fin 3 → ℝ`, the combinatorial dimension of `maxCoordLP v` is at most `1`. -/
theorem lpCombinatorialDim_maxCoordLP_le_one (v : Fin 3 → ℝ) :
    lpCombinatorialDim (maxCoordLP v) ≤ 1 := by
  refine (isLPType_maxCoordLP v).lpCombinatorialDim_le_of_forall_exists_subset 1 fun S ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, Finset.Subset.rfl, by simp, rfl⟩
  · obtain ⟨i, hiS, hmax⟩ := Finset.exists_max_image S (fun j ↦ (v j : WithBot ℝ)) hS
    refine ⟨{i}, Finset.singleton_subset_iff.mpr hiS, by simp, ?_⟩
    rw [maxCoordLP_def, Finset.sup_singleton, maxCoordLP_def]
    exact (le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun j ↦ (v j : WithBot ℝ)) hiS)).symm

/-- For every `v : Fin 3 → ℝ`, the combinatorial dimension of `maxCoordLP v` equals `1`. -/
theorem lpCombinatorialDim_maxCoordLP_eq_one (v : Fin 3 → ℝ) :
    lpCombinatorialDim (maxCoordLP v) = 1 := by
  refine le_antisymm (lpCombinatorialDim_maxCoordLP_le_one v) ?_
  have hbasis : IsLPBasis (maxCoordLP v) ({0} : Finset (Fin 3)) := by
    rw [isLPBasis_singleton_iff, maxCoordLP_empty, maxCoordLP_def, Finset.sup_singleton]
    exact WithBot.bot_lt_coe (v 0)
  simpa using card_le_lpCombinatorialDim hbasis

/-- Monotone set function on `Fin 3` that violates the LP-type locality axiom:
`nonLocalSetFn S = S.card` for `S.card ≤ 1`, `2` if `{0, 2} ⊆ S`, and `1` otherwise. -/
@[expose]
def nonLocalSetFn (S : Finset (Fin 3)) : ℕ :=
  if S.card ≤ 1 then S.card else if {0, 2} ⊆ S then 2 else 1

/-- Definitional equality for `nonLocalSetFn`. -/
theorem nonLocalSetFn_def (S : Finset (Fin 3)) :
    nonLocalSetFn S = if S.card ≤ 1 then S.card else if {0, 2} ⊆ S then 2 else 1 :=
  rfl

/-- `nonLocalSetFn` is monotone with respect to subset inclusion on `Finset (Fin 3)`. -/
theorem monotone_nonLocalSetFn : Monotone nonLocalSetFn := by
  intro A B hAB
  rw [nonLocalSetFn_def, nonLocalSetFn_def]
  have hcard : A.card ≤ B.card := Finset.card_le_card hAB
  have h02 : ({0, 2} : Finset (Fin 3)) ⊆ A → ({0, 2} : Finset (Fin 3)) ⊆ B :=
    fun h ↦ Finset.Subset.trans h hAB
  split_ifs <;> first
    | exact hcard
    | exact le_rfl
    | omega
    | exact absurd (h02 ‹_›) ‹_›

/-- `nonLocalSetFn` fails the locality axiom and therefore is not an LP-type function. -/
theorem not_isLPType_nonLocalSetFn : ¬ IsLPType nonLocalSetFn := by
  intro h
  have hloc := h.locality (A := ({1} : Finset (Fin 3))) (B := ({0, 1} : Finset (Fin 3)))
    (i := (2 : Fin 3)) (by decide) (by decide) (by decide)
  exact absurd hloc (by decide)

end Witnesses

end PaperLib.Optimization
