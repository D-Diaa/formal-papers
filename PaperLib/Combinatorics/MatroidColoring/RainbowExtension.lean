/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatroidColoring.RainbowCircuit
public import PaperLib.Combinatorics.Matroid.BoundedRainbowCircuit
public import PaperLib.Combinatorics.Matroid.Flat

import PaperLib.Combinatorics.StructuralDecomposition.BinarySumRank

/-!
# Extension Rainbow Circuits and Binary Sum Pair Theorems

This module develops rainbow coloring theory for matroid extensions and binary sums:
`e`-rainbow circuits and cycles in an extension `N` of `M`, `T`-short rainbow circuit/cycle
collections (`T`-SRCP, `T`-SRCT), near `T`-short rainbow circuit/cycle pairs, `x`-semi-short
rainbow circuit/cycle pairs, the binary extension short `e`-rainbow circuit theorem, and short
rainbow circuit pairs in binary `2`-sums and `3`-sums.

## Main declarations

- Extension rainbow collections: `Matroid.IsExtRainbowCircuit`, `Matroid.IsExtRainbowCycle`,
  `Matroid.IsExtRainbowCycle.exists_isExtRainbowCircuit`,
  `Matroid.IsSetExtRainbowCircuitCollection`, `Matroid.IsSetExtRainbowCycleCollection`,
  `Matroid.IsSetExtRainbowCycleCollection.exists_isSetExtRainbowCircuitCollection`,
  `Matroid.IsNearSetExtRainbowCircuitPair`, `Matroid.IsNearSetExtRainbowCyclePair`,
  `Matroid.IsNearSetExtRainbowCyclePair.exists_isNearSetExtRainbowCircuitPair`,
  `Matroid.IsSemiExtRainbowCircuitPair`, `Matroid.IsSemiExtRainbowCyclePair`,
  `Matroid.IsSemiExtRainbowCyclePair.exists_isSemiExtRainbowCircuitPair`.
- Binary extension and sum theorems:
  `Matroid.IsCircuitAchromatic.exists_isExtRainbowCircuit_of_isBinary`,
  `Matroid.HasRainbowCircuit.exists_isShortRainbowCircuitPair_of_isBinaryTwoSum`,
  `Matroid.HasRainbowCircuit.exists_isShortRainbowCircuitPair_of_isBinaryThreeSum`,
  `Matroid.exists_isExtRainbowCircuit_witness`.
-/

public section

open Set Function
open scoped BigOperators symmDiff

namespace Matroid

open _root_.PaperLib.Matroid

/-! ### 1. Extension Rainbow Circuit and Cycle Collections -/

section ExtensionAndSums

variable {α γ : Type*}

/-- A circuit `C` of an extension `N` of `M` is an `e`-rainbow circuit for `(M, c)` if `e ∈ C`
and `C \ {e}` is a rainbow subset of `(M, c)`. -/
def IsExtRainbowCircuit (M N : Matroid α) (c : α → γ) (e : α) (C : Set α) : Prop :=
  N.IsCircuit C ∧ e ∈ C ∧ IsRainbowSubset M c (C \ {e})

/-- Unfolded equality for `Matroid.IsExtRainbowCircuit`. -/
theorem isExtRainbowCircuit_def (M N : Matroid α) (c : α → γ) (e : α) (C : Set α) :
    M.IsExtRainbowCircuit N c e C =
      (N.IsCircuit C ∧ e ∈ C ∧ IsRainbowSubset M c (C \ {e})) := by rfl

/-- Logical characterization of `Matroid.IsExtRainbowCircuit`. -/
@[simp]
theorem isExtRainbowCircuit_iff {M N : Matroid α} {c : α → γ} {e : α} {C : Set α} :
    M.IsExtRainbowCircuit N c e C ↔
      N.IsCircuit C ∧ e ∈ C ∧ IsRainbowSubset M c (C \ {e}) := Iff.rfl

/-- A cycle `S` of an extension `N` of `M` is an `e`-rainbow cycle for `(M, c)` if `e ∈ S` and
`S \ {e}` is a rainbow subset of `(M, c)`. -/
def IsExtRainbowCycle (M N : Matroid α) (c : α → γ) (e : α) (S : Set α) : Prop :=
  N.IsCycle S ∧ e ∈ S ∧ IsRainbowSubset M c (S \ {e})

/-- Unfolded equality for `Matroid.IsExtRainbowCycle`. -/
theorem isExtRainbowCycle_def (M N : Matroid α) (c : α → γ) (e : α) (S : Set α) :
    M.IsExtRainbowCycle N c e S =
      (N.IsCycle S ∧ e ∈ S ∧ IsRainbowSubset M c (S \ {e})) := by rfl

/-- Logical characterization of `Matroid.IsExtRainbowCycle`. -/
@[simp]
theorem isExtRainbowCycle_iff {M N : Matroid α} {c : α → γ} {e : α} {S : Set α} :
    M.IsExtRainbowCycle N c e S ↔
      N.IsCycle S ∧ e ∈ S ∧ IsRainbowSubset M c (S \ {e}) := Iff.rfl

theorem IsExtRainbowCycle.exists_isExtRainbowCircuit {M N : Matroid α} {c : α → γ} {e : α}
    {S : Set α} (h : M.IsExtRainbowCycle N c e S) :
    ∃ C ⊆ S, M.IsExtRainbowCircuit N c e C := by
  obtain ⟨C, hCN, hCS, heC⟩ := h.1.exists_isCircuit_subset_mem h.2.1
  exact ⟨C, hCS, hCN, heC, h.2.2.mono (Set.sdiff_subset_sdiff_left hCS)⟩

/-- A pairwise disjoint family `C : ι → Set α` of circuits of `N` is a `T`-short rainbow circuit
collection (`T`-SRCP for `Fin 2`, `T`-SRCT for `Fin 3`) for `(M, c)` if each `C i` meets `T` in
exactly one element, `C i \ T` is a rainbow subset of `(M, c)`, and any two members have
extended cardinalities summing to at most `M.eRank + 2`. -/
def IsSetExtRainbowCircuitCollection (M N : Matroid α) (c : α → γ) (T : Set α)
    {ι : Type*} (C : ι → Set α) : Prop :=
  Pairwise (Disjoint on C) ∧
    (∀ i, N.IsCircuit (C i) ∧ (C i ∩ T).encard = 1 ∧ IsRainbowSubset M c (C i \ T)) ∧
    (∀ i j, i ≠ j → (C i).encard + (C j).encard ≤ M.eRank + 2)

/-- Unfolded equality for `Matroid.IsSetExtRainbowCircuitCollection`. -/
theorem isSetExtRainbowCircuitCollection_def (M N : Matroid α) (c : α → γ) (T : Set α)
    {ι : Type*} (C : ι → Set α) :
    M.IsSetExtRainbowCircuitCollection N c T C =
      (Pairwise (Disjoint on C) ∧
        (∀ i, N.IsCircuit (C i) ∧ (C i ∩ T).encard = 1 ∧ IsRainbowSubset M c (C i \ T)) ∧
        (∀ i j, i ≠ j → (C i).encard + (C j).encard ≤ M.eRank + 2)) := by rfl

/-- Logical characterization of `Matroid.IsSetExtRainbowCircuitCollection`. -/
@[simp]
theorem isSetExtRainbowCircuitCollection_iff {M N : Matroid α} {c : α → γ} {T : Set α}
    {ι : Type*} {C : ι → Set α} :
    M.IsSetExtRainbowCircuitCollection N c T C ↔
      Pairwise (Disjoint on C) ∧
        (∀ i, N.IsCircuit (C i) ∧ (C i ∩ T).encard = 1 ∧ IsRainbowSubset M c (C i \ T)) ∧
        (∀ i j, i ≠ j → (C i).encard + (C j).encard ≤ M.eRank + 2) := Iff.rfl

/-- Cycle analogue of `Matroid.IsSetExtRainbowCircuitCollection` (`T`-SRCyP / `T`-SRCyT). -/
def IsSetExtRainbowCycleCollection (M N : Matroid α) (c : α → γ) (T : Set α)
    {ι : Type*} (S : ι → Set α) : Prop :=
  Pairwise (Disjoint on S) ∧
    (∀ i, N.IsCycle (S i) ∧ (S i ∩ T).encard = 1 ∧ IsRainbowSubset M c (S i \ T)) ∧
    (∀ i j, i ≠ j → (S i).encard + (S j).encard ≤ M.eRank + 2)

/-- Unfolded equality for `Matroid.IsSetExtRainbowCycleCollection`. -/
theorem isSetExtRainbowCycleCollection_def (M N : Matroid α) (c : α → γ) (T : Set α)
    {ι : Type*} (S : ι → Set α) :
    M.IsSetExtRainbowCycleCollection N c T S =
      (Pairwise (Disjoint on S) ∧
        (∀ i, N.IsCycle (S i) ∧ (S i ∩ T).encard = 1 ∧ IsRainbowSubset M c (S i \ T)) ∧
        (∀ i j, i ≠ j → (S i).encard + (S j).encard ≤ M.eRank + 2)) := by rfl

/-- Logical characterization of `Matroid.IsSetExtRainbowCycleCollection`. -/
@[simp]
theorem isSetExtRainbowCycleCollection_iff {M N : Matroid α} {c : α → γ} {T : Set α}
    {ι : Type*} {S : ι → Set α} :
    M.IsSetExtRainbowCycleCollection N c T S ↔
      Pairwise (Disjoint on S) ∧
        (∀ i, N.IsCycle (S i) ∧ (S i ∩ T).encard = 1 ∧ IsRainbowSubset M c (S i \ T)) ∧
        (∀ i j, i ≠ j → (S i).encard + (S j).encard ≤ M.eRank + 2) := Iff.rfl

theorem IsSetExtRainbowCycleCollection.exists_isSetExtRainbowCircuitCollection
    {M N : Matroid α} {c : α → γ} {T : Set α} {ι : Type*} {S : ι → Set α}
    (h : M.IsSetExtRainbowCycleCollection N c T S) :
    ∃ C : ι → Set α, (∀ i, C i ⊆ S i) ∧ M.IsSetExtRainbowCircuitCollection N c T C := by
  have hpick : ∀ i, ∃ t, S i ∩ T = {t} := fun i ↦ Set.encard_eq_one.mp (h.2.1 i).2.1
  have hcirc : ∀ i, ∃ C, N.IsCircuit C ∧ C ⊆ S i ∧ Classical.choose (hpick i) ∈ C := by
    intro i
    have ht_mem : Classical.choose (hpick i) ∈ S i :=
      ((Classical.choose_spec (hpick i)).symm.subset (Set.mem_singleton _)).1
    exact (h.2.1 i).1.exists_isCircuit_subset_mem ht_mem
  refine ⟨fun i ↦ Classical.choose (hcirc i), fun i ↦ (Classical.choose_spec (hcirc i)).2.1,
    ?_, ?_, ?_⟩
  · intro i j hij
    exact (h.1 hij).mono (Classical.choose_spec (hcirc i)).2.1
      (Classical.choose_spec (hcirc j)).2.1
  · intro i
    obtain ⟨hCiN, hCiS, hti⟩ := Classical.choose_spec (hcirc i)
    have ht_T : Classical.choose (hpick i) ∈ T :=
      ((Classical.choose_spec (hpick i)).symm.subset (Set.mem_singleton _)).2
    have hCT : Classical.choose (hcirc i) ∩ T = {Classical.choose (hpick i)} := by
      apply Set.Subset.antisymm
      · exact (Set.inter_subset_inter_left T hCiS).trans (Classical.choose_spec (hpick i)).le
      · exact Set.singleton_subset_iff.mpr ⟨hti, ht_T⟩
    refine ⟨hCiN, ?_, (h.2.1 i).2.2.mono (Set.sdiff_subset_sdiff_left hCiS)⟩
    rw [hCT, Set.encard_singleton]
  · intro i j hij
    exact (add_le_add (Set.encard_le_encard (Classical.choose_spec (hcirc i)).2.1)
      (Set.encard_le_encard (Classical.choose_spec (hcirc j)).2.1)).trans (h.2.2 i j hij)

/-- A disjoint pair `{C₁, C₂}` of circuits of `N` is a near `T`-short rainbow circuit pair
(near `T`-SRCP) for `(M, c)` if `|Cᵢ ∩ T| = 1`, `Cᵢ \ T` is rainbow in `(M, c)`, and
`|C₁| + |C₂| ≤ r(M) + 3`. -/
def IsNearSetExtRainbowCircuitPair (M N : Matroid α) (c : α → γ) (T : Set α)
    (C₁ C₂ : Set α) : Prop :=
  Disjoint C₁ C₂ ∧ N.IsCircuit C₁ ∧ N.IsCircuit C₂ ∧
    (C₁ ∩ T).encard = 1 ∧ (C₂ ∩ T).encard = 1 ∧
    IsRainbowSubset M c (C₁ \ T) ∧ IsRainbowSubset M c (C₂ \ T) ∧
    C₁.encard + C₂.encard ≤ M.eRank + 3

/-- Unfolded equality for `Matroid.IsNearSetExtRainbowCircuitPair`. -/
theorem isNearSetExtRainbowCircuitPair_def (M N : Matroid α) (c : α → γ) (T : Set α)
    (C₁ C₂ : Set α) :
    M.IsNearSetExtRainbowCircuitPair N c T C₁ C₂ =
      (Disjoint C₁ C₂ ∧ N.IsCircuit C₁ ∧ N.IsCircuit C₂ ∧
        (C₁ ∩ T).encard = 1 ∧ (C₂ ∩ T).encard = 1 ∧
        IsRainbowSubset M c (C₁ \ T) ∧ IsRainbowSubset M c (C₂ \ T) ∧
        C₁.encard + C₂.encard ≤ M.eRank + 3) := by rfl

/-- Logical characterization of `Matroid.IsNearSetExtRainbowCircuitPair`. -/
@[simp]
theorem isNearSetExtRainbowCircuitPair_iff {M N : Matroid α} {c : α → γ} {T : Set α}
    {C₁ C₂ : Set α} :
    M.IsNearSetExtRainbowCircuitPair N c T C₁ C₂ ↔
      Disjoint C₁ C₂ ∧ N.IsCircuit C₁ ∧ N.IsCircuit C₂ ∧
        (C₁ ∩ T).encard = 1 ∧ (C₂ ∩ T).encard = 1 ∧
        IsRainbowSubset M c (C₁ \ T) ∧ IsRainbowSubset M c (C₂ \ T) ∧
        C₁.encard + C₂.encard ≤ M.eRank + 3 := Iff.rfl

/-- Cycle analogue of `Matroid.IsNearSetExtRainbowCircuitPair` (near `T`-SRCyP). -/
def IsNearSetExtRainbowCyclePair (M N : Matroid α) (c : α → γ) (T : Set α)
    (S₁ S₂ : Set α) : Prop :=
  Disjoint S₁ S₂ ∧ N.IsCycle S₁ ∧ N.IsCycle S₂ ∧
    (S₁ ∩ T).encard = 1 ∧ (S₂ ∩ T).encard = 1 ∧
    IsRainbowSubset M c (S₁ \ T) ∧ IsRainbowSubset M c (S₂ \ T) ∧
    S₁.encard + S₂.encard ≤ M.eRank + 3

/-- Unfolded equality for `Matroid.IsNearSetExtRainbowCyclePair`. -/
theorem isNearSetExtRainbowCyclePair_def (M N : Matroid α) (c : α → γ) (T : Set α)
    (S₁ S₂ : Set α) :
    M.IsNearSetExtRainbowCyclePair N c T S₁ S₂ =
      (Disjoint S₁ S₂ ∧ N.IsCycle S₁ ∧ N.IsCycle S₂ ∧
        (S₁ ∩ T).encard = 1 ∧ (S₂ ∩ T).encard = 1 ∧
        IsRainbowSubset M c (S₁ \ T) ∧ IsRainbowSubset M c (S₂ \ T) ∧
        S₁.encard + S₂.encard ≤ M.eRank + 3) := by rfl

/-- Logical characterization of `Matroid.IsNearSetExtRainbowCyclePair`. -/
@[simp]
theorem isNearSetExtRainbowCyclePair_iff {M N : Matroid α} {c : α → γ} {T : Set α}
    {S₁ S₂ : Set α} :
    M.IsNearSetExtRainbowCyclePair N c T S₁ S₂ ↔
      Disjoint S₁ S₂ ∧ N.IsCycle S₁ ∧ N.IsCycle S₂ ∧
        (S₁ ∩ T).encard = 1 ∧ (S₂ ∩ T).encard = 1 ∧
        IsRainbowSubset M c (S₁ \ T) ∧ IsRainbowSubset M c (S₂ \ T) ∧
        S₁.encard + S₂.encard ≤ M.eRank + 3 := Iff.rfl

theorem IsNearSetExtRainbowCyclePair.exists_isNearSetExtRainbowCircuitPair
    {M N : Matroid α} {c : α → γ} {T S₁ S₂ : Set α}
    (h : M.IsNearSetExtRainbowCyclePair N c T S₁ S₂) :
    ∃ C₁ ⊆ S₁, ∃ C₂ ⊆ S₂, M.IsNearSetExtRainbowCircuitPair N c T C₁ C₂ := by
  obtain ⟨t₁, ht₁⟩ := Set.encard_eq_one.mp h.2.2.2.1
  obtain ⟨t₂, ht₂⟩ := Set.encard_eq_one.mp h.2.2.2.2.1
  have ht₁S : t₁ ∈ S₁ ∩ T := ht₁.symm.subset (Set.mem_singleton t₁)
  have ht₂S : t₂ ∈ S₂ ∩ T := ht₂.symm.subset (Set.mem_singleton t₂)
  obtain ⟨C₁, hC₁N, hC₁S, ht₁C⟩ := h.2.1.exists_isCircuit_subset_mem ht₁S.1
  obtain ⟨C₂, hC₂N, hC₂S, ht₂C⟩ := h.2.2.1.exists_isCircuit_subset_mem ht₂S.1
  have hC₁T : C₁ ∩ T = {t₁} :=
    Set.Subset.antisymm ((Set.inter_subset_inter_left T hC₁S).trans ht₁.le)
      (Set.singleton_subset_iff.mpr ⟨ht₁C, ht₁S.2⟩)
  have hC₂T : C₂ ∩ T = {t₂} :=
    Set.Subset.antisymm ((Set.inter_subset_inter_left T hC₂S).trans ht₂.le)
      (Set.singleton_subset_iff.mpr ⟨ht₂C, ht₂S.2⟩)
  refine ⟨C₁, hC₁S, C₂, hC₂S, h.1.mono hC₁S hC₂S, hC₁N, hC₂N, ?_, ?_,
    h.2.2.2.2.2.1.mono (Set.sdiff_subset_sdiff_left hC₁S),
    h.2.2.2.2.2.2.1.mono (Set.sdiff_subset_sdiff_left hC₂S),
    (add_le_add (Set.encard_le_encard hC₁S) (Set.encard_le_encard hC₂S)).trans h.2.2.2.2.2.2.2⟩
  · rw [hC₁T, Set.encard_singleton]
  · rw [hC₂T, Set.encard_singleton]

/-- A pair `{C₁, C₂}` of distinct circuits of `N` is an `x`-semi-short rainbow circuit pair
(`x`-semi-SRCP) for `(M, c)` if `C₁ ∩ C₂ = {x}`, `Cᵢ \ {x}` is a rainbow subset of `(M, c)`
for `i = 1, 2`, and `|C₁| + |C₂| ≤ r(M) + 3`. -/
def IsSemiExtRainbowCircuitPair (M N : Matroid α) (c : α → γ) (x : α)
    (C₁ C₂ : Set α) : Prop :=
  C₁ ≠ C₂ ∧ N.IsCircuit C₁ ∧ N.IsCircuit C₂ ∧ C₁ ∩ C₂ = {x} ∧
    IsRainbowSubset M c (C₁ \ {x}) ∧ IsRainbowSubset M c (C₂ \ {x}) ∧
    C₁.encard + C₂.encard ≤ M.eRank + 3

/-- Unfolded equality for `Matroid.IsSemiExtRainbowCircuitPair`. -/
theorem isSemiExtRainbowCircuitPair_def (M N : Matroid α) (c : α → γ) (x : α)
    (C₁ C₂ : Set α) :
    M.IsSemiExtRainbowCircuitPair N c x C₁ C₂ =
      (C₁ ≠ C₂ ∧ N.IsCircuit C₁ ∧ N.IsCircuit C₂ ∧ C₁ ∩ C₂ = {x} ∧
        IsRainbowSubset M c (C₁ \ {x}) ∧ IsRainbowSubset M c (C₂ \ {x}) ∧
        C₁.encard + C₂.encard ≤ M.eRank + 3) := by rfl

/-- Logical characterization of `Matroid.IsSemiExtRainbowCircuitPair`. -/
@[simp]
theorem isSemiExtRainbowCircuitPair_iff {M N : Matroid α} {c : α → γ} {x : α}
    {C₁ C₂ : Set α} :
    M.IsSemiExtRainbowCircuitPair N c x C₁ C₂ ↔
      C₁ ≠ C₂ ∧ N.IsCircuit C₁ ∧ N.IsCircuit C₂ ∧ C₁ ∩ C₂ = {x} ∧
        IsRainbowSubset M c (C₁ \ {x}) ∧ IsRainbowSubset M c (C₂ \ {x}) ∧
        C₁.encard + C₂.encard ≤ M.eRank + 3 := Iff.rfl

/-- Cycle analogue of `Matroid.IsSemiExtRainbowCircuitPair` (`x`-semi-SRCyP). -/
def IsSemiExtRainbowCyclePair (M N : Matroid α) (c : α → γ) (x : α)
    (S₁ S₂ : Set α) : Prop :=
  S₁ ≠ S₂ ∧ N.IsCycle S₁ ∧ N.IsCycle S₂ ∧ S₁ ∩ S₂ = {x} ∧
    IsRainbowSubset M c (S₁ \ {x}) ∧ IsRainbowSubset M c (S₂ \ {x}) ∧
    S₁.encard + S₂.encard ≤ M.eRank + 3

/-- Unfolded equality for `Matroid.IsSemiExtRainbowCyclePair`. -/
theorem isSemiExtRainbowCyclePair_def (M N : Matroid α) (c : α → γ) (x : α)
    (S₁ S₂ : Set α) :
    M.IsSemiExtRainbowCyclePair N c x S₁ S₂ =
      (S₁ ≠ S₂ ∧ N.IsCycle S₁ ∧ N.IsCycle S₂ ∧ S₁ ∩ S₂ = {x} ∧
        IsRainbowSubset M c (S₁ \ {x}) ∧ IsRainbowSubset M c (S₂ \ {x}) ∧
        S₁.encard + S₂.encard ≤ M.eRank + 3) := by rfl

/-- Logical characterization of `Matroid.IsSemiExtRainbowCyclePair`. -/
@[simp]
theorem isSemiExtRainbowCyclePair_iff {M N : Matroid α} {c : α → γ} {x : α}
    {S₁ S₂ : Set α} :
    M.IsSemiExtRainbowCyclePair N c x S₁ S₂ ↔
      S₁ ≠ S₂ ∧ N.IsCycle S₁ ∧ N.IsCycle S₂ ∧ S₁ ∩ S₂ = {x} ∧
        IsRainbowSubset M c (S₁ \ {x}) ∧ IsRainbowSubset M c (S₂ \ {x}) ∧
        S₁.encard + S₂.encard ≤ M.eRank + 3 := Iff.rfl

theorem IsSemiExtRainbowCyclePair.exists_isSemiExtRainbowCircuitPair
    {M N : Matroid α} {c : α → γ} {x : α} {S₁ S₂ : Set α}
    (h : M.IsSemiExtRainbowCyclePair N c x S₁ S₂) (hnl : ¬ N.IsLoop x) :
    ∃ C₁ ⊆ S₁, ∃ C₂ ⊆ S₂, M.IsSemiExtRainbowCircuitPair N c x C₁ C₂ := by
  have hxS : x ∈ S₁ ∩ S₂ := h.2.2.2.1.symm.subset (Set.mem_singleton x)
  obtain ⟨C₁, hC₁N, hC₁S, hxC₁⟩ := h.2.1.exists_isCircuit_subset_mem hxS.1
  obtain ⟨C₂, hC₂N, hC₂S, hxC₂⟩ := h.2.2.1.exists_isCircuit_subset_mem hxS.2
  have hC₁C₂ : C₁ ∩ C₂ = {x} :=
    Set.Subset.antisymm ((Set.inter_subset_inter hC₁S hC₂S).trans h.2.2.2.1.le)
      (Set.singleton_subset_iff.mpr ⟨hxC₁, hxC₂⟩)
  have hne : C₁ ≠ C₂ := by
    intro heq
    have hCx : C₁ = {x} := by
      calc
        C₁ = C₁ ∩ C₂ := by rw [heq, inter_self]
        _ = {x} := hC₁C₂
    rw [hCx, singleton_isCircuit] at hC₁N
    exact hnl hC₁N
  exact ⟨C₁, hC₁S, C₂, hC₂S, hne, hC₁N, hC₂N, hC₁C₂,
    h.2.2.2.2.1.mono (Set.sdiff_subset_sdiff_left hC₁S),
    h.2.2.2.2.2.1.mono (Set.sdiff_subset_sdiff_left hC₂S),
    (add_le_add (Set.encard_le_encard hC₁S) (Set.encard_le_encard hC₂S)).trans h.2.2.2.2.2.2⟩

/-! ### 2. Short Extension Rainbow Circuits in Binary Extensions -/

private lemma indep_isBase_of_ncard_eq_rank {M : Matroid α} [M.Finite] {I : Set α}
    (hI : M.Indep I) (hcard : I.ncard = M.rank) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
  have hBcard : B.ncard = M.rank := by
    have h := hB.encard_eq_eRank
    rw [← hBfin.cast_ncard_eq, ← M.cast_rank_eq] at h
    exact Nat.cast_injective h
  have hEq : I = B := Set.eq_of_subset_of_ncard_le hIB (by omega) hBfin
  exact hEq ▸ hB

private lemma indep_ncard_le_rank {M : Matroid α} [M.Finite] {I : Set α}
    (hI : M.Indep I) : I.ncard ≤ M.rank := by
  have h := hI.encard_le_eRank
  have hIfin : I.Finite := M.ground_finite.subset hI.subset_ground
  rw [← hIfin.cast_ncard_eq, ← M.cast_rank_eq] at h
  exact Nat.cast_le.mp h

private lemma coindep_singleton_of_not_isColoop {M : Matroid α} {e : α}
    (he : e ∈ M.E) (hnecol : ¬ M.IsColoop e) : M.Coindep {e} := by
  rw [coindep_def, indep_singleton]
  have hnl : ¬ M✶.IsLoop e := by
    rwa [dual_isLoop_iff_isColoop]
  exact (not_isLoop_iff (M := M✶) (e := e) (by simpa using he)).mp hnl

/-- In a binary extension `N` of a finite simple circuit-achromatic matroid `M = N ＼ {e}` where
`e ∈ N.E` is not a coloop, `|E(M)| ≥ r(M) + 1`, and `|c(E(M))| ≥ r(M)`, there is an `e`-rainbow
circuit `C` for `(M, c)` in `N` with `C.ncard ≤ M.rank`. -/
theorem IsCircuitAchromatic.exists_isExtRainbowCircuit_of_isBinary
    {M N : Matroid α} [M.Finite] [M.Simple] {c : α → γ} {e : α}
    (hNbin : N.IsBinary) (hM_eq : N ＼ {e} = M) (heN : e ∈ N.E) (hnecol : ¬ N.IsColoop e)
    (hach : IsCircuitAchromatic M c) (heps : M.rank + 1 ≤ M.E.ncard)
    (hcols : M.rank ≤ (c '' M.E).ncard) :
    ∃ C, M.IsExtRainbowCircuit N c e C ∧ C.ncard ≤ M.rank := by
  classical
  have heM : e ∉ M.E := by
    rw [← hM_eq, delete_ground]
    exact fun h ↦ h.2 rfl
  have hME_sub : M.E ⊆ N.E := by
    rw [← hM_eq, delete_ground]
    exact sdiff_subset
  have hN_fin : N.Finite := by
    have hNE : N.E = insert e M.E := by
      rw [← hM_eq, delete_ground]
      exact (Set.insert_sdiff_singleton.trans (Set.insert_eq_self.mpr heN)).symm
    refine ⟨?_⟩
    rw [hNE]
    exact M.ground_finite.insert e
  have hcoind : N.Coindep {e} := coindep_singleton_of_not_isColoop heN hnecol
  have hrk_eq : M.rank = N.rank := by
    rw [← hM_eq]
    exact hcoind.delete_rank_eq
  have himg_eq : (c '' M.E).ncard = M.rank :=
    le_antisymm hach.ncard_image_le_rank hcols
  have hmem : ∀ s : (c '' M.E), ∃ a ∈ M.E, c a = s.1 := fun s ↦ s.2
  let pick : (c '' M.E) → α := fun s ↦ Classical.choose (hmem s)
  have hpick_mem : ∀ s, pick s ∈ M.E := fun s ↦ (Classical.choose_spec (hmem s)).1
  have hpick_eq : ∀ s, c (pick s) = s.1 := fun s ↦ (Classical.choose_spec (hmem s)).2
  have hpick_inj : Function.Injective pick := by
    intro s₁ s₂ h
    apply Subtype.ext
    rw [← hpick_eq s₁, ← hpick_eq s₂, h]
  let T : Set α := Set.range pick
  have hTE : T ⊆ M.E := by
    rintro _ ⟨s, rfl⟩
    exact hpick_mem s
  have hTinj : Set.InjOn c T := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hcs
    rw [hpick_eq s₁, hpick_eq s₂] at hcs
    exact congrArg pick (Subtype.ext hcs)
  have hTfin : T.Finite := M.ground_finite.subset hTE
  have hTcard : T.ncard = M.rank := by
    have himg_fin : (c '' M.E).Finite := M.ground_finite.image c
    have : Finite (c '' M.E) := himg_fin.to_subtype
    dsimp only [T]
    rw [← himg_eq, Set.ncard_range_of_injective hpick_inj, Nat.card_coe_set_eq]
  have hTindM : M.Indep T := hach.indep_of_injOn hTE hTinj
  have hTindN : N.Indep T := by
    rw [← hM_eq, delete_indep_iff] at hTindM
    exact hTindM.1
  have hTbaseM : M.IsBase T := indep_isBase_of_ncard_eq_rank hTindM hTcard
  have hTbaseN : N.IsBase T := indep_isBase_of_ncard_eq_rank hTindN (hTcard.trans hrk_eq)
  have he_clN : e ∈ N.closure T := hTbaseN.closure_eq ▸ heN
  have he_nT : e ∉ T := fun h ↦ heM (hTE h)
  have hdepN : N.Dep (insert e T) :=
    hTindN.insert_dep_iff.mpr ⟨he_clN, he_nT⟩
  obtain ⟨C, hCT, hCN⟩ := hdepN.exists_isCircuit_subset
  have heC : e ∈ C := by
    by_contra hneC
    have hCT' : C ⊆ T := fun x hx ↦ (hCT hx).resolve_left (fun hx_eq ↦ hneC (hx_eq ▸ hx))
    exact hCN.not_indep (hTindN.subset hCT')
  have hCdiff_sub : C \ {e} ⊆ T := by
    intro x ⟨hxC, hxne⟩
    exact (hCT hxC).resolve_left hxne
  have hCext : M.IsExtRainbowCircuit N c e C :=
    ⟨hCN, heC, isRainbowSubset_iff.mpr ⟨hCdiff_sub.trans hTE, hTinj.mono hCdiff_sub⟩⟩
  have hCfin : C.Finite := hCN.finite
  by_cases hle : C.ncard ≤ M.rank
  · exact ⟨C, hCext, hle⟩
  · have hCcard_le : C.ncard ≤ M.rank + 1 := by
      have := Set.ncard_le_ncard hCT (hTfin.insert e)
      rw [Set.ncard_insert_of_notMem he_nT hTfin, hTcard] at this
      exact this
    have hCeq : C = insert e T := by
      apply Set.eq_of_subset_of_ncard_le hCT _ (hTfin.insert e)
      rw [Set.ncard_insert_of_notMem he_nT hTfin, hTcard]
      omega
    have hME_ss : T ⊂ M.E := by
      refine ssubset_of_subset_of_ne hTE fun hEq ↦ ?_
      rw [← hEq, hTcard] at heps
      omega
    obtain ⟨f, hfM, hfnT⟩ := exists_of_ssubset hME_ss
    have hf_clM : f ∈ M.closure T := hTbaseM.closure_eq ▸ hfM
    have hdepM : M.Dep (insert f T) := hTindM.insert_dep_iff.mpr ⟨hf_clM, hfnT⟩
    obtain ⟨K, hKT, hKM⟩ := hdepM.exists_isCircuit_subset
    have hfK : f ∈ K := by
      by_contra hnfK
      have hKT' : K ⊆ T := fun x hx ↦ (hKT hx).resolve_left (fun hx_eq ↦ hnfK (hx_eq ▸ hx))
      exact hKM.not_indep (hTindM.subset hKT')
    have hKN : N.IsCircuit K := by
      rw [← hM_eq, delete_isCircuit_iff] at hKM
      exact hKM.1
    have hK_not_rb : ¬ Set.InjOn c K := (isCircuitAchromatic_iff.mp hach) K hKM
    have hKdiff_sub : K \ {f} ⊆ T := by
      intro x ⟨hxK, hxne⟩
      exact (hKT hxK).resolve_left hxne
    have hK_color : ∃ g ∈ K ∩ T, c g = c f := by
      by_contra hno
      push Not at hno
      apply hK_not_rb
      intro x hx y hy hxy
      by_cases hxf : x = f
      · by_cases hyf : y = f
        · exact hxf.trans hyf.symm
        · have hyT : y ∈ K ∩ T := ⟨hy, hKdiff_sub ⟨hy, hyf⟩⟩
          exact absurd (hxf ▸ hxy.symm) (hno y hyT)
      · by_cases hyf : y = f
        · have hxT : x ∈ K ∩ T := ⟨hx, hKdiff_sub ⟨hx, hxf⟩⟩
          exact absurd (hyf ▸ hxy) (hno x hxT)
        · exact hTinj (hKdiff_sub ⟨hx, hxf⟩) (hKdiff_sub ⟨hy, hyf⟩) hxy
    obtain ⟨g, ⟨hgK, hgT⟩, hcgf⟩ := hK_color
    have hS_cyc : N.IsCycle (C ∆ K) :=
      hCN.isCycle.symmDiff hKN.isCycle hNbin
    have heK_n : e ∉ K := fun heK ↦ heM (hKM.subset_ground heK)
    have heS : e ∈ C ∆ K := Or.inl ⟨heC, heK_n⟩
    have hfC_n : f ∉ C := by
      rw [hCeq, mem_insert_iff]
      rintro (rfl | hfT)
      · exact heM hfM
      · exact hfnT hfT
    have hS_sub : (C ∆ K) \ {e} ⊆ insert f (T \ K) := by
      intro x ⟨hxS, hxne⟩
      rcases hxS with ⟨hxC, hxnK⟩ | ⟨hxK, hxnC⟩
      · have hxT : x ∈ T := (hCeq ▸ hxC).resolve_left hxne
        exact Or.inr ⟨hxT, hxnK⟩
      · have hxft : x = f ∨ x ∈ T := hKT hxK
        rcases hxft with rfl | hxT
        · exact Or.inl rfl
        · exfalso
          exact hxnC (hCeq ▸ Or.inr hxT)
    have hS_inj : Set.InjOn c (insert f (T \ K)) := by
      intro x hx y hy hxy
      rcases hx with rfl | ⟨hxT, hxnK⟩ <;> rcases hy with rfl | ⟨hyT, hynK⟩
      · rfl
      · have hye : c y = c g := hxy.symm.trans hcgf.symm
        have hy_eq : y = g := hTinj hyT hgT hye
        exact absurd (hy_eq ▸ hgK) hynK
      · have hxe : c x = c g := hxy.trans hcgf.symm
        have hx_eq : x = g := hTinj hxT hgT hxe
        exact absurd (hx_eq ▸ hgK) hxnK
      · exact hTinj hxT hyT hxy
    have hK_ge3 : 3 ≤ K.encard := hKM.three_le_encard
    have hKfin : K.Finite := hKM.finite
    have hKdiff_ge2 : 2 ≤ (K \ {f}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hfK]
      rw [← hKfin.cast_ncard_eq] at hK_ge3
      norm_cast at hK_ge3
      omega
    have hKinter_sub : K \ {f} ⊆ T ∩ K := fun x hx ↦ ⟨hKdiff_sub hx, hx.1⟩
    have hTK_ge2 : 2 ≤ (T ∩ K).ncard :=
      hKdiff_ge2.trans (Set.ncard_le_ncard hKinter_sub (hTfin.inter_of_left K))
    have hTdK_le : (T \ K).ncard + 2 ≤ M.rank := by
      have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard T K hTfin
      rw [hTcard] at hpart
      omega
    have hS_sub_ins : C ∆ K ⊆ insert e (insert f (T \ K)) := by
      intro x hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr (hS_sub ⟨hx, hxe⟩)
    have hS_card : (C ∆ K).ncard ≤ M.rank := by
      have hfinR : (insert e (insert f (T \ K))).Finite :=
        (hTfin.sdiff.insert f).insert e
      refine (Set.ncard_le_ncard hS_sub_ins hfinR).trans ?_
      have h1 : (insert e (insert f (T \ K))).ncard ≤ (insert f (T \ K)).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h2 : (insert f (T \ K)).ncard ≤ (T \ K).ncard + 1 := Set.ncard_insert_le _ _
      omega
    obtain ⟨C', hC'N, hC'S, heC'⟩ := hS_cyc.exists_isCircuit_subset_mem heS
    have hC'diff : C' \ {e} ⊆ insert f (T \ K) :=
      (Set.sdiff_subset_sdiff_left hC'S).trans hS_sub
    have hC'subM : C' \ {e} ⊆ M.E :=
      hC'diff.trans (Set.insert_subset hfM (sdiff_subset.trans hTE))
    refine ⟨C', ⟨hC'N, heC', isRainbowSubset_iff.mpr ⟨hC'subM, hS_inj.mono hC'diff⟩⟩, ?_⟩
    exact (Set.ncard_le_ncard hC'S (hCfin.symmDiff hKfin)).trans hS_card

private def extWitnessVec : Fin 5 → (Fin 3 → ZMod 2)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![1, 1, 0]

/-- Non-vacuity witness for `IsExtRainbowCircuit`: adding chord `4` to the `4`-circuit
`{0, 1, 2, 3}` colored by `[0, 1, 2, 0]` produces a `4`-rainbow circuit `{0, 1, 4}` of size `3`. -/
theorem exists_isExtRainbowCircuit_witness :
    ∃ (M N : Matroid (Fin 5)) (c : Fin 5 → Fin 3) (e : Fin 5) (C : Set (Fin 5)),
      M.Finite ∧ N.Finite ∧ M.Simple ∧ N.IsBinary ∧ N ＼ {e} = M ∧ e ∈ N.E ∧ ¬ N.IsColoop e ∧
        IsCircuitAchromatic M c ∧ M.rank + 1 ≤ M.E.ncard ∧ M.rank ≤ (c '' M.E).ncard ∧
        M.IsExtRainbowCircuit N c e C ∧ C.ncard ≤ M.rank := by
  classical
  let N : Matroid (Fin 5) := vectorMatroid (ZMod 2) extWitnessVec Set.univ
  let e : Fin 5 := 4
  let M : Matroid (Fin 5) := N ＼ {e}
  let c : Fin 5 → Fin 3 := ![0, 1, 2, 0, 0]
  let C : Set (Fin 5) := {0, 1, 4}
  have hNbin : N.IsBinary :=
    isBinary_iff.mpr (vectorMatroid_isRepresentableOver (ZMod 2) extWitnessVec Set.univ)
  have hME : M.E = {0, 1, 2, 3} := by
    ext x
    fin_cases x <;> simp [M, N, e]
  have hne0 : ∀ i : Fin 5, extWitnessVec i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hpair_ne : ∀ i j : Fin 5, i ≠ j → extWitnessVec i ≠ extWitnessVec j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hindN_pair : ∀ i j : Fin 5, N.Indep {i, j} := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Set.pair_eq_singleton, vectorMatroid_indep_iff_linearIndepOn]
      exact ⟨Set.subset_univ _, LinearIndepOn.singleton (hne0 i)⟩
    · rw [vectorMatroid_indep_iff_linearIndepOn]
      refine ⟨Set.subset_univ _, (linearIndepOn_insert (by simp [hij])).mpr
        ⟨LinearIndepOn.singleton (hne0 j), ?_⟩⟩
      rw [Set.image_singleton, Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      have ha01 : a = 0 ∨ a = 1 := by fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
      rcases ha01 with rfl | rfl
      · rw [zero_smul] at ha
        exact hne0 i ha.symm
      · rw [one_smul] at ha
        exact hpair_ne i j hij ha.symm
  have hNsimp : N.Simple := by
    rw [simple_iff_loopless_and_forall_pair_indep]
    refine ⟨loopless_iff_forall_isNonloop.mpr fun i _ ↦ ?_, fun i j _ _ ↦ hindN_pair i j⟩
    rw [← indep_singleton, ← Set.pair_eq_singleton]
    exact hindN_pair i i
  have hMsimp : M.Simple := by
    rw [simple_iff_loopless_and_forall_pair_indep]
    refine ⟨loopless_iff_forall_isNonloop.mpr fun i hi ↦ ?_, fun i j hi hj ↦ ?_⟩
    · rw [← indep_singleton]
      refine delete_indep_iff.mpr ⟨?_, Set.disjoint_singleton.mpr ?_⟩
      · rw [← Set.pair_eq_singleton]
        exact hindN_pair i i
      · rw [hME] at hi
        fin_cases i <;> simp_all [e]
    · have hid : i ≠ e := by rw [hME] at hi; fin_cases i <;> simp_all [e]
      have hjd : j ≠ e := by rw [hME] at hj; fin_cases j <;> simp_all [e]
      exact delete_indep_iff.mpr ⟨hindN_pair i j, Set.disjoint_iff_forall_ne.mpr
        fun x hx y hy ↦ by
          rcases hx with rfl | rfl <;> rw [Set.mem_singleton_iff.mp hy] <;> assumption⟩
  have hCcirc : N.IsCircuit C := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, Set.subset_univ _⟩, fun x hx ↦ ?_⟩
    · rw [vectorMatroid_indep_iff_linearIndepOn, linearIndepOn_iff'] at hind
      have hsum : ∑ i ∈ ({0, 1, 4} : Finset (Fin 5)), (1 : ZMod 2) • extWitnessVec i = 0 := by
        decide
      exact one_ne_zero (hind.2 {0, 1, 4} (fun _ ↦ 1) (by simp [C]) hsum 0 (by simp))
    · refine N.indep_of_encard_le_two (Set.subset_univ _) ?_
      rcases hx with rfl | rfl | rfl
      · have hsub : C \ {0} ⊆ {1, 4} := fun y hy ↦ by
          rcases hy.1 with rfl | rfl | rfl <;> simp_all
        exact (Set.encard_le_encard hsub).trans (Set.encard_pair (by decide)).le
      · have hsub : C \ {1} ⊆ {0, 4} := fun y hy ↦ by
          rcases hy.1 with rfl | rfl | rfl <;> simp_all
        exact (Set.encard_le_encard hsub).trans (Set.encard_pair (by decide)).le
      · have hsub : C \ {4} ⊆ {0, 1} := fun y hy ↦ by
          rcases hy.1 with rfl | rfl | rfl <;> simp_all
        exact (Set.encard_le_encard hsub).trans (Set.encard_pair (by decide)).le
  have hnecol : ¬ N.IsColoop e := hCcirc.not_isColoop_of_mem (by simp [C, e])
  have h012_ind : M.Indep ({0, 1, 2} : Set (Fin 5)) := by
    rw [delete_indep_iff]
    refine ⟨?_, Set.disjoint_singleton_right.mpr (by decide)⟩
    rw [vectorMatroid_indep_iff_linearIndepOn, linearIndepOn_iff']
    refine ⟨Set.subset_univ _, fun t g ht hsum i hit ↦ ?_⟩
    have hsub : t ⊆ ({0, 1, 2} : Finset (Fin 5)) := fun x hx ↦ by
      have := ht hx
      simpa using this
    have hc : ∀ k : Fin 3,
        ∑ j ∈ ({0, 1, 2} : Finset (Fin 5)),
          (if j ∈ t then g j else 0) * extWitnessVec j k = 0 := by
      intro k
      have hk := congr_fun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      have hfilt : ({0, 1, 2} : Finset (Fin 5)).filter (· ∈ t) = t := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [hfilt, hk]
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      at hc0 hc1 hc2
    have h00 : extWitnessVec 0 0 = 1 := rfl
    have h10 : extWitnessVec 1 0 = 0 := rfl
    have h20 : extWitnessVec 2 0 = 0 := rfl
    have h01 : extWitnessVec 0 1 = 0 := rfl
    have h11 : extWitnessVec 1 1 = 1 := rfl
    have h21 : extWitnessVec 2 1 = 0 := rfl
    have h02 : extWitnessVec 0 2 = 0 := rfl
    have h12 : extWitnessVec 1 2 = 0 := rfl
    have h22 : extWitnessVec 2 2 = 1 := rfl
    rw [h00, h10, h20] at hc0
    rw [h01, h11, h21] at hc1
    rw [h02, h12, h22] at hc2
    simp only [mul_one, mul_zero, add_zero, zero_add] at hc0 hc1 hc2
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using hsub hit
    rcases hi3 with rfl | rfl | rfl
    · simpa [hit] using hc0
    · simpa [hit] using hc1
    · simpa [hit] using hc2
  have h123_ind : M.Indep ({1, 2, 3} : Set (Fin 5)) := by
    rw [delete_indep_iff]
    refine ⟨?_, Set.disjoint_singleton_right.mpr (by decide)⟩
    rw [vectorMatroid_indep_iff_linearIndepOn, linearIndepOn_iff']
    refine ⟨Set.subset_univ _, fun t g ht hsum i hit ↦ ?_⟩
    have hsub : t ⊆ ({1, 2, 3} : Finset (Fin 5)) := fun x hx ↦ by
      have := ht hx
      simpa using this
    have hc : ∀ k : Fin 3,
        ∑ j ∈ ({1, 2, 3} : Finset (Fin 5)),
          (if j ∈ t then g j else 0) * extWitnessVec j k = 0 := by
      intro k
      have hk := congr_fun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      have hfilt : ({1, 2, 3} : Finset (Fin 5)).filter (· ∈ t) = t := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [hfilt, hk]
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      at hc0 hc1 hc2
    have h10 : extWitnessVec 1 0 = 0 := rfl
    have h20 : extWitnessVec 2 0 = 0 := rfl
    have h30 : extWitnessVec 3 0 = 1 := rfl
    have h11 : extWitnessVec 1 1 = 1 := rfl
    have h21 : extWitnessVec 2 1 = 0 := rfl
    have h31 : extWitnessVec 3 1 = 1 := rfl
    have h12 : extWitnessVec 1 2 = 0 := rfl
    have h22 : extWitnessVec 2 2 = 1 := rfl
    have h32 : extWitnessVec 3 2 = 1 := rfl
    rw [h10, h20, h30] at hc0
    rw [h11, h21, h31] at hc1
    rw [h12, h22, h32] at hc2
    simp only [mul_one, mul_zero, zero_add] at hc0 hc1 hc2
    rw [hc0, add_zero] at hc1 hc2
    have hi3 : i = 1 ∨ i = 2 ∨ i = 3 := by simpa using hsub hit
    rcases hi3 with rfl | rfl | rfl
    · simpa [hit] using hc1
    · simpa [hit] using hc2
    · simpa [hit] using hc0
  have hMach : IsCircuitAchromatic M c := by
    rw [isCircuitAchromatic_iff]
    intro D hD hinj
    have hDsub : D ⊆ {0, 1, 2, 3} := hME ▸ hD.subset_ground
    have hnot_both : ¬ (0 ∈ D ∧ 3 ∈ D) := by
      rintro ⟨h0, h3⟩
      have h03 : c 0 = c 3 := by decide
      exact absurd (hinj h0 h3 h03) (by decide)
    by_cases h0 : 0 ∈ D
    · have h3 : 3 ∉ D := fun h3 ↦ hnot_both ⟨h0, h3⟩
      have hsub012 : D ⊆ {0, 1, 2} := fun x hx ↦ by
        rcases hDsub hx with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd hx h3
      exact hD.not_indep (h012_ind.subset hsub012)
    · have hsub123 : D ⊆ {1, 2, 3} := fun x hx ↦ by
        rcases hDsub hx with rfl | rfl | rfl | rfl
        · exact absurd hx h0
        · simp
        · simp
        · simp
      exact hD.not_indep (h123_ind.subset hsub123)
  have hCdiff_sub : C \ {e} ⊆ M.E := by
    rw [hME]
    intro x ⟨hxC, hxne⟩
    rcases hxC with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd rfl hxne
  have hCdiff_inj : Set.InjOn c (C \ {e}) := by
    intro x ⟨hxC, hxne⟩ y ⟨hyC, hyne⟩ hxy
    rcases hxC with rfl | rfl | rfl <;> rcases hyC with rfl | rfl | rfl
    · rfl
    · exfalso; revert hxy; decide
    · exact absurd rfl hyne
    · exfalso; revert hxy; decide
    · rfl
    · exact absurd rfl hyne
    · exact absurd rfl hxne
    · exact absurd rfl hxne
    · exact absurd rfl hxne
  have hrank3 : 3 ≤ M.rank := by
    have hcard3 : ({0, 1, 2} : Set (Fin 5)).ncard = 3 := by
      have hset : ({0, 1, 2} : Set (Fin 5)) = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
        simp
      rw [hset, Set.ncard_coe_finset]
      decide
    exact hcard3 ▸ indep_ncard_le_rank h012_ind
  have hMcard4 : M.E.ncard = 4 := by
    have hset : M.E = (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [hME]
      simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have hM_not_ind : ¬ M.Indep M.E := by
    intro hind
    rw [delete_indep_iff, vectorMatroid_indep_iff_linearIndepOn, linearIndepOn_iff'] at hind
    have hsum :
        ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (1 : ZMod 2) • extWitnessVec i = 0 := by
      decide
    have hsub : (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) ⊆ M.E := by
      rw [hME]
      intro x hx
      simpa using hx
    exact one_ne_zero (hind.1.2 {0, 1, 2, 3} (fun _ ↦ 1) hsub hsum 0 (by simp))
  have hrank_le3 : M.rank ≤ 3 := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBss : B ⊂ M.E :=
      ssubset_iff_subset_ne.mpr ⟨hB.subset_ground, fun hEq ↦ hM_not_ind (hEq ▸ hB.indep)⟩
    have hlt : B.ncard < M.E.ncard := Set.ncard_lt_ncard hBss (Set.toFinite _)
    have hB_card : B.ncard = M.rank := by
      have h1 : B.encard = M.eRank := hB.encard_eq_eRank
      rw [← (Set.toFinite B).cast_ncard_eq, ← M.cast_rank_eq] at h1
      exact Nat.cast_injective h1
    omega
  have hrank_eq3 : M.rank = 3 := Nat.le_antisymm hrank_le3 hrank3
  have himg_card3 : (c '' M.E).ncard = 3 := by
    have himg : c '' M.E = Set.univ := by
      ext s
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      fin_cases s
      · exact ⟨0, by rw [hME]; simp, rfl⟩
      · exact ⟨1, by rw [hME]; simp, rfl⟩
      · exact ⟨2, by rw [hME]; simp, rfl⟩
    rw [himg, Set.ncard_univ, Nat.card_fin]
  have hCcard3 : C.ncard = 3 := by
    have hset : C = (({0, 1, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      simp [C]
    rw [hset, Set.ncard_coe_finset]
    decide
  exact ⟨M, N, c, e, C, inferInstance, inferInstance, hMsimp, hNbin, rfl, Set.mem_univ _, hnecol,
    hMach, by omega, by omega,
    ⟨hCcirc, by simp [C, e], isRainbowSubset_iff.mpr ⟨hCdiff_sub, hCdiff_inj⟩⟩,
    hCcard3.symm ▸ hrank3⟩

/-! ### 3. Short Rainbow Circuit Pairs in Binary 2-Sums and 3-Sums -/

private lemma simple_restrict {M : Matroid α} [M.Simple] {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).Simple :=
  simple_iff_loopless_and_forall_pair_indep.mpr
    ⟨(M.restrict_isRestriction R hR).loopless, fun e f he hf ↦
      restrict_indep_iff.mpr
        ⟨(simple_iff_loopless_and_forall_pair_indep.mp ‹M.Simple›).2 (hR he) (hR hf),
          Set.pair_subset he hf⟩⟩

private lemma isBinary_restrict {M : Matroid α} (hM : M.IsBinary) {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).IsBinary :=
  isBinary_iff.mpr ((isBinary_iff.mp hM).restrict hR)

/-- Internal helper: if a rainbow circuit `C` of `M'` has size `> M'.rank` while
`|M'.E| > M'.rank + 1`, then a binary chordal circuit yields a rainbow circuit `D` of size
`≤ M'.rank`. -/
private theorem exists_rainbow_isCircuit_ncard_le_of_isBinary
    {M' : Matroid α} [M'.Finite] [M'.Simple] {c : α → γ} (hbin : M'.IsBinary)
    {C : Set α} (hC : IsRainbowCircuit M' c C)
    (heps : M'.rank + 1 < M'.E.ncard) :
    ∃ D, IsRainbowCircuit M' c D ∧ D.ncard ≤ M'.rank := by
  by_cases hCle : C.ncard ≤ M'.rank
  · exact ⟨C, hC, hCle⟩
  · have hCfin : C.Finite := hC.isCircuit.finite
    have hC_ge : M'.rank + 1 ≤ C.ncard := by omega
    have hC_le : C.ncard ≤ M'.rank + 1 := by
      obtain ⟨x, hxC⟩ := hC.isCircuit.nonempty
      have hind : M'.Indep (C \ {x}) := hC.isCircuit.sdiff_singleton_indep hxC
      have hcard := indep_ncard_le_rank hind
      rw [Set.ncard_sdiff_singleton_of_mem hxC] at hcard
      omega
    have hC_eq : C.ncard = M'.rank + 1 := le_antisymm hC_le hC_ge
    have hCspan : M'.closure C = M'.E := by
      obtain ⟨x, hxC⟩ := hC.isCircuit.nonempty
      have hind : M'.Indep (C \ {x}) := hC.isCircuit.sdiff_singleton_indep hxC
      have hbase : M'.IsBase (C \ {x}) := by
        apply indep_isBase_of_ncard_eq_rank hind
        rw [Set.ncard_sdiff_singleton_of_mem hxC, hC_eq]
        simp
      exact Set.Subset.antisymm (M'.closure_subset_ground C)
        (hbase.closure_eq ▸ M'.closure_subset_closure sdiff_subset)
    have hC_ss : C ⊂ M'.E := by
      refine ssubset_of_subset_of_ne hC.isCircuit.subset_ground fun hEq ↦ ?_
      rw [← hEq, hC_eq] at heps
      omega
    obtain ⟨e, heE, hneC⟩ := exists_of_ssubset hC_ss
    have he_cl : e ∈ M'.closure C \ C := ⟨hCspan ▸ heE, hneC⟩
    have he_nl : ¬ M'.IsLoop e := M'.not_isLoop e
    obtain ⟨D₁, D₂, hD₁, hD₂, hneD, hD₁sub, hD₂sub, heD₁, heD₂, _⟩ :=
      hbin.exists_two_chordal_isCircuit_of_mem_closure hC.isCircuit he_cl he_nl
    have hsymm_cyc : M'.IsCycle (D₁ ∆ D₂) :=
      hD₁.isCycle.symmDiff hD₂.isCycle hbin
    have hsymm_sub : D₁ ∆ D₂ ⊆ C := by
      intro x hx
      rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩
      · exact (hD₁sub hx₁).resolve_left (fun h ↦ hx₂ (h ▸ heD₂))
      · exact (hD₂sub hx₂).resolve_left (fun h ↦ hx₁ (h ▸ heD₁))
    have hsymm_ne : (D₁ ∆ D₂).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp hneD)
    obtain ⟨K, hKM, hKsub⟩ := hsymm_cyc.exists_isCircuit_subset hsymm_ne
    have hKC : K ⊆ C := hKsub.trans hsymm_sub
    have hK_eq_C : K = C := hKM.eq_of_subset_isCircuit hC.isCircuit hKC
    have hsymm_eq : D₁ ∆ D₂ = C := Set.Subset.antisymm hsymm_sub (hK_eq_C ▸ hKsub)
    have hdisj : Disjoint (D₁ \ {e}) (D₂ \ {e}) := by
      rw [Set.disjoint_left]
      intro x ⟨hx₁, hxne⟩ ⟨hx₂, _⟩
      have hxC : x ∈ C := by
        have hxD : x ∈ insert e C := hD₁sub hx₁
        exact hxD.resolve_left hxne
      rw [← hsymm_eq] at hxC
      simp [mem_symmDiff, hx₁, hx₂] at hxC
    have hunion : (D₁ \ {e}) ∪ (D₂ \ {e}) = C := by
      rw [← hsymm_eq]
      ext x
      simp only [mem_union, mem_sdiff, mem_singleton_iff, mem_symmDiff]
      constructor
      · rintro (⟨hx₁, hxne⟩ | ⟨hx₂, hxne⟩)
        · by_cases hx₂ : x ∈ D₂
          · exfalso
            have hxC : x ∈ C := (hD₁sub hx₁).resolve_left hxne
            rw [← hsymm_eq] at hxC
            simp [mem_symmDiff, hx₁, hx₂] at hxC
          · exact Or.inl ⟨hx₁, hx₂⟩
        · by_cases hx₁ : x ∈ D₁
          · exfalso
            have hxC : x ∈ C := (hD₂sub hx₂).resolve_left hxne
            rw [← hsymm_eq] at hxC
            simp [mem_symmDiff, hx₁, hx₂] at hxC
          · exact Or.inr ⟨hx₂, hx₁⟩
      · rintro (⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩)
        · exact Or.inl ⟨hx₁, fun h ↦ hx₂ (h ▸ heD₂)⟩
        · exact Or.inr ⟨hx₂, fun h ↦ hx₁ (h ▸ heD₁)⟩
    have hsum : (D₁ \ {e}).ncard + (D₂ \ {e}).ncard = C.ncard := by
      rw [← Set.ncard_union_eq hdisj hD₁.finite.sdiff hD₂.finite.sdiff, hunion]
    have hD₁_ge3 : 3 ≤ D₁.ncard := by
      have := hD₁.three_le_encard
      rw [← hD₁.finite.cast_ncard_eq] at this
      norm_cast at this
    have hD₂_ge3 : 3 ≤ D₂.ncard := by
      have := hD₂.three_le_encard
      rw [← hD₂.finite.cast_ncard_eq] at this
      norm_cast at this
    have hD₁_card : D₁.ncard ≤ M'.rank := by
      rw [Set.ncard_sdiff_singleton_of_mem heD₁, Set.ncard_sdiff_singleton_of_mem heD₂] at hsum
      omega
    have hD₂_card : D₂.ncard ≤ M'.rank := by
      rw [Set.ncard_sdiff_singleton_of_mem heD₁, Set.ncard_sdiff_singleton_of_mem heD₂] at hsum
      omega
    have hD₁diff : D₁ \ {e} ⊆ C := fun x ⟨hx, hne⟩ ↦ (hD₁sub hx).resolve_left hne
    have hD₂diff : D₂ \ {e} ⊆ C := fun x ⟨hx, hne⟩ ↦ (hD₂sub hx).resolve_left hne
    by_cases hc₁ : ∀ x ∈ D₁ \ {e}, c x ≠ c e
    · refine ⟨D₁, isRainbowCircuit_iff.mpr ⟨hD₁, ?_⟩, hD₁_card⟩
      intro x hx y hy hxy
      by_cases hxe : x = e <;> by_cases hye : y = e
      · exact hxe.trans hye.symm
      · subst hxe
        exact absurd hxy.symm (hc₁ y ⟨hy, hye⟩)
      · subst hye
        exact absurd hxy (hc₁ x ⟨hx, hxe⟩)
      · exact hC.injOn (hD₁diff ⟨hx, hxe⟩) (hD₁diff ⟨hy, hye⟩) hxy
    · push Not at hc₁
      obtain ⟨g, ⟨hgD₁, hgne⟩, hcge⟩ := hc₁
      have hgC : g ∈ C := hD₁diff ⟨hgD₁, hgne⟩
      have hgnD₂ : g ∉ D₂ := by
        intro hgD₂
        exact Set.disjoint_left.mp hdisj ⟨hgD₁, hgne⟩ ⟨hgD₂, hgne⟩
      refine ⟨D₂, isRainbowCircuit_iff.mpr ⟨hD₂, ?_⟩, hD₂_card⟩
      intro x hx y hy hxy
      by_cases hxe : x = e <;> by_cases hye : y = e
      · exact hxe.trans hye.symm
      · subst hxe
        have hyC : y ∈ C := hD₂diff ⟨hy, hye⟩
        have hy_eq : y = g := hC.injOn hyC hgC (hxy.symm.trans hcge.symm)
        exact absurd (hy_eq ▸ hy) hgnD₂
      · subst hye
        have hxC : x ∈ C := hD₂diff ⟨hx, hxe⟩
        have hx_eq : x = g := hC.injOn hxC hgC (hxy.trans hcge.symm)
        exact absurd (hx_eq ▸ hx) hgnD₂
      · exact hC.injOn (hD₂diff ⟨hx, hxe⟩) (hD₂diff ⟨hy, hye⟩) hxy

/-- If `M = M₁ ⊕_2 M₂` is a finite simple binary `2`-sum with `|E(M)| > r(M) + 3` and both
`M₁ \ M₂.E`, `M₂ \ M₁.E` contain a rainbow circuit, then `(M, c)` has a short rainbow circuit
pair. -/
theorem HasRainbowCircuit.exists_isShortRainbowCircuitPair_of_isBinaryTwoSum
    {M M₁ M₂ : Matroid α} [M.Finite] [M.Simple] {c : α → γ} {p : α}
    (hsum : M₁.IsBinaryTwoSum M₂ p) (hM_eq : M = M₁.binarySum M₂)
    (heps : M.rank + 3 < M.E.ncard)
    (h₁ : HasRainbowCircuit (M₁ ＼ M₂.E) c) (h₂ : HasRainbowCircuit (M₂ ＼ M₁.E) c) :
    HasBoundedRainbowCircuitPair M c (M.eRank + 2) := by
  obtain ⟨hfin₁, hfin₂, _, _, hinter, _, _, _, hnc₁, _, hnc₂⟩ := isBinaryTwoSum_iff.mp hsum
  have hpM₁ : p ∈ M₁.E := (hinter.symm.subset (Set.mem_singleton p)).1
  have hpM₂ : p ∈ M₂.E := (hinter.symm.subset (Set.mem_singleton p)).2
  have hMbin : M.IsBinary := hM_eq ▸ isBinary_binarySum M₁ M₂
  have hM₁p : M₁ ＼ {p} = M ↾ (M₁.E \ {p}) := by
    rw [hM_eq]
    exact hsum.restrict_left_eq_delete.symm
  have hM₂p : M₂ ＼ {p} = M ↾ (M₂.E \ {p}) := by
    rw [hM_eq]
    exact hsum.restrict_right_eq_delete.symm
  have hp₁ : M₁ ＼ M₂.E = M₁ ＼ {p} := by
    rw [← M₁.delete_inter_ground_eq M₂.E, ← M₁.delete_inter_ground_eq {p}, inter_comm M₂.E M₁.E,
      hinter, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hpM₁)]
  have hp₂ : M₂ ＼ M₁.E = M₂ ＼ {p} := by
    rw [← M₂.delete_inter_ground_eq M₁.E, ← M₂.delete_inter_ground_eq {p}, hinter,
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hpM₂)]
  rw [hp₁, hM₁p] at h₁
  rw [hp₂, hM₂p] at h₂
  have hrk₁ : (M ↾ (M₁.E \ {p})).rank = M₁.rank := by
    rw [← hM₁p]
    exact (coindep_singleton_of_not_isColoop hpM₁ hnc₁).delete_rank_eq
  have hrk₂ : (M ↾ (M₂.E \ {p})).rank = M₂.rank := by
    rw [← hM₂p]
    exact (coindep_singleton_of_not_isColoop hpM₂ hnc₂).delete_rank_eq
  have hsub₁ : M₁.E \ {p} ⊆ M.E := by
    rw [hM_eq, hsum.ground_eq_union]
    exact subset_union_left
  have hsub₂ : M₂.E \ {p} ⊆ M.E := by
    rw [hM_eq, hsum.ground_eq_union]
    exact subset_union_right
  have : (M ↾ (M₁.E \ {p})).Finite := ⟨M.ground_finite.subset hsub₁⟩
  have : (M ↾ (M₂.E \ {p})).Finite := ⟨M.ground_finite.subset hsub₂⟩
  have : (M ↾ (M₁.E \ {p})).Simple := simple_restrict hsub₁
  have : (M ↾ (M₂.E \ {p})).Simple := simple_restrict hsub₂
  have hbin₁ : (M ↾ (M₁.E \ {p})).IsBinary := isBinary_restrict hMbin hsub₁
  have hbin₂ : (M ↾ (M₂.E \ {p})).IsBinary := isBinary_restrict hMbin hsub₂
  obtain ⟨C₁, hC₁⟩ := hasRainbowCircuit_iff.mp h₁
  obtain ⟨C₂, hC₂⟩ := hasRainbowCircuit_iff.mp h₂
  have hC₁_le : C₁.ncard ≤ M₁.rank + 1 := by
    obtain ⟨x, hx⟩ := hC₁.isCircuit.nonempty
    have := indep_ncard_le_rank (hC₁.isCircuit.sdiff_singleton_indep hx)
    rw [Set.ncard_sdiff_singleton_of_mem hx, hrk₁] at this
    omega
  have hC₂_le : C₂.ncard ≤ M₂.rank + 1 := by
    obtain ⟨x, hx⟩ := hC₂.isCircuit.nonempty
    have := indep_ncard_le_rank (hC₂.isCircuit.sdiff_singleton_indep hx)
    rw [Set.ncard_sdiff_singleton_of_mem hx, hrk₂] at this
    omega
  have hrk_sum : M.rank + 1 = M₁.rank + M₂.rank := by
    rw [hM_eq]
    exact hsum.rank_add_one
  have hground_sum : M.E.ncard = (M₁.E \ {p}).ncard + (M₂.E \ {p}).ncard := by
    rw [hM_eq, hsum.ground_eq_union]
    exact Set.ncard_union_eq hsum.disjoint_sdiff M₁.ground_finite.sdiff M₂.ground_finite.sdiff
  have make_pair : ∀ {D₁ D₂ : Set α},
      IsRainbowCircuit (M ↾ (M₁.E \ {p})) c D₁ →
      IsRainbowCircuit (M ↾ (M₂.E \ {p})) c D₂ →
      D₁.ncard + D₂.ncard ≤ M.rank + 2 →
      HasBoundedRainbowCircuitPair M c (M.eRank + 2) := by
    intro D₁ D₂ hD₁ hD₂ hsum_card
    refine hasBoundedRainbowCircuitPair_iff.mpr ⟨D₁, D₂, isBoundedRainbowCircuitPair_iff.mpr
      ⟨isRainbowCircuitPair_iff.mpr
        ⟨isRainbowCircuit_iff.mpr ⟨((restrict_isCircuit_iff hsub₁).mp hD₁.isCircuit).1, hD₁.injOn⟩,
         isRainbowCircuit_iff.mpr ⟨((restrict_isCircuit_iff hsub₂).mp hD₂.isCircuit).1, hD₂.injOn⟩,
         hsum.disjoint_sdiff.mono hD₁.isCircuit.subset_ground hD₂.isCircuit.subset_ground⟩, ?_⟩⟩
    rw [← hD₁.isCircuit.finite.cast_ncard_eq, ← hD₂.isCircuit.finite.cast_ncard_eq,
      ← M.cast_rank_eq]
    norm_cast
  by_cases hC₁_short : C₁.ncard ≤ M₁.rank
  · exact make_pair hC₁ hC₂ (by omega)
  · by_cases hC₂_short : C₂.ncard ≤ M₂.rank
    · exact make_pair hC₁ hC₂ (by omega)
    · have h_or : M₁.rank + 1 < (M₁.E \ {p}).ncard ∨ M₂.rank + 1 < (M₂.E \ {p}).ncard := by
        omega
      rcases h_or with heps₁ | heps₂
      · rw [← hrk₁] at heps₁
        obtain ⟨D₁, hD₁, hD₁_le⟩ :=
          exists_rainbow_isCircuit_ncard_le_of_isBinary hbin₁ hC₁ heps₁
        rw [hrk₁] at hD₁_le
        exact make_pair hD₁ hC₂ (by omega)
      · rw [← hrk₂] at heps₂
        obtain ⟨D₂, hD₂, hD₂_le⟩ :=
          exists_rainbow_isCircuit_ncard_le_of_isBinary hbin₂ hC₂ heps₂
        rw [hrk₂] at hD₂_le
        exact make_pair hC₁ hD₂ (by omega)

/-- If `M = M₁ ⊕_3 M₂` is a finite simple binary `3`-sum across `T` with
`|(M ↾ (M.E ∩ Mᵢ.E)).E| > r(Mᵢ) + 1` for `i = 1, 2` and both `M₁ \ M₂.E`, `M₂ \ M₁.E` contain a
rainbow circuit, then `(M, c)` has a short rainbow circuit pair. -/
theorem HasRainbowCircuit.exists_isShortRainbowCircuitPair_of_isBinaryThreeSum
    {M M₁ M₂ : Matroid α} [M.Finite] [M.Simple] {c : α → γ} {T : Set α}
    (hsum : M₁.IsBinaryThreeSum M₂ T) (hM_eq : M = M₁.binarySum M₂)
    (heps₁ : M₁.rank + 1 < (M ↾ (M.E ∩ M₁.E)).E.ncard)
    (heps₂ : M₂.rank + 1 < (M ↾ (M.E ∩ M₂.E)).E.ncard)
    (h₁ : HasRainbowCircuit (M₁ ＼ M₂.E) c) (h₂ : HasRainbowCircuit (M₂ ＼ M₁.E) c) :
    HasBoundedRainbowCircuitPair M c (M.eRank + 2) := by
  obtain ⟨hfin₁, hfin₂, _, _, hinter, _, _, _, _, _, hco₁, hco₂⟩ := isBinaryThreeSum_iff.mp hsum
  have hMbin : M.IsBinary := hM_eq ▸ isBinary_binarySum M₁ M₂
  have hground : M.E = (M₁.E \ T) ∪ (M₂.E \ T) := by
    rw [hM_eq, binarySum_ground]
    ext x
    simp only [mem_symmDiff, mem_union, mem_sdiff]
    constructor
    · rintro (⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩)
      · exact Or.inl ⟨hx₁, fun hxT ↦ hx₂ (hsum.mem_ground_right hxT)⟩
      · exact Or.inr ⟨hx₂, fun hxT ↦ hx₁ (hsum.mem_ground_left hxT)⟩
    · rintro (⟨hx₁, hxT⟩ | ⟨hx₂, hxT⟩)
      · exact Or.inl ⟨hx₁, fun hx₂ ↦ hxT (hinter ▸ ⟨hx₁, hx₂⟩)⟩
      · exact Or.inr ⟨hx₂, fun hx₁ ↦ hxT (hinter ▸ ⟨hx₁, hx₂⟩)⟩
  have hdisj : Disjoint (M₁.E \ T) (M₂.E \ T) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 (hinter ▸ ⟨hx₁.1, hx₂.1⟩)
  have hM₁T : M₁ ＼ T = M ↾ (M₁.E \ T) := by
    rw [hM_eq]
    exact hsum.restrict_left_eq_delete.symm
  have hM₂T : M₂ ＼ T = M ↾ (M₂.E \ T) := by
    rw [hM_eq]
    exact hsum.restrict_right_eq_delete.symm
  have hT₁ : M₁ ＼ M₂.E = M₁ ＼ T := by
    rw [← M₁.delete_inter_ground_eq M₂.E, ← M₁.delete_inter_ground_eq T, inter_comm M₂.E M₁.E,
      hinter, Set.inter_eq_left.mpr hsum.mem_ground_left]
  have hT₂ : M₂ ＼ M₁.E = M₂ ＼ T := by
    rw [← M₂.delete_inter_ground_eq M₁.E, ← M₂.delete_inter_ground_eq T, hinter,
      Set.inter_eq_left.mpr hsum.mem_ground_right]
  rw [hT₁, hM₁T] at h₁
  rw [hT₂, hM₂T] at h₂
  have hME₁ : M.E ∩ M₁.E = M₁.E \ T := by
    rw [hground]
    ext x
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hx₁ | hx₂, hxM₁⟩
      · exact hx₁
      · exfalso
        have hxint : x ∈ M₁.E ∩ M₂.E := ⟨hxM₁, hx₂.1⟩
        rw [hinter] at hxint
        exact hx₂.2 hxint
    · intro hx
      exact ⟨Or.inl hx, hx.1⟩
  have hME₂ : M.E ∩ M₂.E = M₂.E \ T := by
    rw [hground]
    ext x
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hx₁ | hx₂, hxM₂⟩
      · exfalso
        have hxint : x ∈ M₁.E ∩ M₂.E := ⟨hx₁.1, hxM₂⟩
        rw [hinter] at hxint
        exact hx₁.2 hxint
      · exact hx₂
    · intro hx
      exact ⟨Or.inr hx, hx.1⟩
  simp only [restrict_ground_eq] at heps₁ heps₂
  rw [hME₁] at heps₁
  rw [hME₂] at heps₂
  have hrk₁ : (M ↾ (M₁.E \ T)).rank = M₁.rank := by
    rw [← hM₁T]
    exact hco₁.delete_rank_eq
  have hrk₂ : (M ↾ (M₂.E \ T)).rank = M₂.rank := by
    rw [← hM₂T]
    exact hco₂.delete_rank_eq
  have hsub₁ : M₁.E \ T ⊆ M.E := by
    rw [hground]
    exact subset_union_left
  have hsub₂ : M₂.E \ T ⊆ M.E := by
    rw [hground]
    exact subset_union_right
  have : (M ↾ (M₁.E \ T)).Finite := ⟨M.ground_finite.subset hsub₁⟩
  have : (M ↾ (M₂.E \ T)).Finite := ⟨M.ground_finite.subset hsub₂⟩
  have : (M ↾ (M₁.E \ T)).Simple := simple_restrict hsub₁
  have : (M ↾ (M₂.E \ T)).Simple := simple_restrict hsub₂
  have hbin₁ : (M ↾ (M₁.E \ T)).IsBinary := isBinary_restrict hMbin hsub₁
  have hbin₂ : (M ↾ (M₂.E \ T)).IsBinary := isBinary_restrict hMbin hsub₂
  obtain ⟨C₁, hC₁⟩ := hasRainbowCircuit_iff.mp h₁
  obtain ⟨C₂, hC₂⟩ := hasRainbowCircuit_iff.mp h₂
  rw [← hrk₁] at heps₁
  rw [← hrk₂] at heps₂
  obtain ⟨D₁, hD₁, hD₁_le⟩ := exists_rainbow_isCircuit_ncard_le_of_isBinary hbin₁ hC₁ heps₁
  obtain ⟨D₂, hD₂, hD₂_le⟩ := exists_rainbow_isCircuit_ncard_le_of_isBinary hbin₂ hC₂ heps₂
  rw [hrk₁] at hD₁_le
  rw [hrk₂] at hD₂_le
  have hrk_sum : M.rank + 2 = M₁.rank + M₂.rank := by
    rw [hM_eq]
    exact hsum.rank_add_two
  refine hasBoundedRainbowCircuitPair_iff.mpr ⟨D₁, D₂, isBoundedRainbowCircuitPair_iff.mpr
    ⟨isRainbowCircuitPair_iff.mpr
      ⟨isRainbowCircuit_iff.mpr ⟨((restrict_isCircuit_iff hsub₁).mp hD₁.isCircuit).1, hD₁.injOn⟩,
       isRainbowCircuit_iff.mpr ⟨((restrict_isCircuit_iff hsub₂).mp hD₂.isCircuit).1, hD₂.injOn⟩,
       hdisj.mono hD₁.isCircuit.subset_ground hD₂.isCircuit.subset_ground⟩, ?_⟩⟩
  rw [← hD₁.isCircuit.finite.cast_ncard_eq, ← hD₂.isCircuit.finite.cast_ncard_eq,
    ← M.cast_rank_eq]
  norm_cast
  omega

end ExtensionAndSums

end Matroid
