module

public import TauCeti.Order.Partition.Pairing

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partition Block-Size Trichotomy and Excess Block-Intersection Bounds

This module classifies finite partitions (`Finpartition s`) by block cardinalities, proves their
mutually exclusive trichotomy with `Finpartition.IsPairing` from `TauCeti.Order.Partition.Pairing`,
and establishes excess block-intersection lower bounds between pairs of finite partitions together
with sharpness witnesses on `Fin 6`.

## Main declarations

- `Finpartition.singletonBlocks`: the finset of singleton blocks `{B ∈ P.parts | #B = 1}` of `P`.
- `Finpartition.HasSingletonPart`: predicate asserting that some block of `P` has cardinality `1`.
- `Finpartition.IsAtLeastTwoPart`: predicate asserting that every block of `P` has cardinality at
  least `2`.
- `Finpartition.IsHigherBlockPart`: predicate asserting that every block of `P` has cardinality at
  least `2` and some block has cardinality at least `3`.
- `Finpartition.hasSingletonPart_or_isHigherBlockPart_or_isPairing`: mutually exclusive block-size
  trichotomy of finite partitions.
- `Finpartition.IsAtLeastTwoPart.two_mul_card_parts_le`: if every block of `P` has size at least
  `2`, then `2 * #P.parts ≤ #s`.
- `Finpartition.IsHigherBlockPart.two_mul_card_parts_add_one_le`: if `P` is a higher-block
  partition of `s`, then `2 * #P.parts + 1 ≤ #s`.
- `Finpartition.intersectingPartsCount`: the number of blocks of `π` having nonempty intersection
  with a finset `K`.
- `Finpartition.forall_intersectingPartsCount_eq_one_iff_le`: every block of `κ` meets exactly one
  block of `π` if and only if `κ ≤ π`.
- `Finpartition.one_le_sum_intersectingPartsCount_sub_one_of_not_le`: if `¬ (κ ≤ π)`, the excess
  block-intersection sum over `κ.parts` is at least `1`.
- `Finpartition.card_singletonBlocks_le_two_mul_sum_intersectingPartsCount_sub_one`: if `κ` has all
  blocks of cardinality at least `2`, the number of singleton blocks of `π` is at most twice the
  excess block-intersection sum over `κ.parts`.
- `Finpartition.examplePairPartitionFinSix`, `Finpartition.exampleFourTwoPartitionFinSix`,
  `Finpartition.exampleFourSingletonsPartitionFinSix`: explicit partitions on `Fin 6` witnessing
  sharpness of the excess block-intersection lower bounds.
-/

public section

open Finset

namespace Finpartition

section BlockSizeClassification

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The finite set `{B ∈ P.parts | #B = 1}` of singleton blocks of a finite partition `P`. -/
def singletonBlocks (P : Finpartition s) : Finset (Finset α) :=
  P.parts.filter fun B ↦ #B = 1

/-- Definitional unfolding of `Finpartition.singletonBlocks`. -/
theorem singletonBlocks_def (P : Finpartition s) :
    P.singletonBlocks = P.parts.filter fun B ↦ #B = 1 := by
  rfl

/-- A block `B` belongs to `P.singletonBlocks` if and only if `B ∈ P.parts` and `#B = 1`. -/
@[simp, grind =]
theorem mem_singletonBlocks_iff {P : Finpartition s} {B : Finset α} :
    B ∈ P.singletonBlocks ↔ B ∈ P.parts ∧ #B = 1 :=
  mem_filter

/-- The cardinality of `P.singletonBlocks` equals the number of blocks of `P` of cardinality `1`. -/
@[simp, grind =]
theorem card_singletonBlocks (P : Finpartition s) :
    #P.singletonBlocks = #(P.parts.filter fun B ↦ #B = 1) := by
  rfl

/-- Every singleton block of `P` belongs to `P.parts`. -/
theorem singletonBlocks_subset_parts (P : Finpartition s) :
    P.singletonBlocks ⊆ P.parts :=
  filter_subset _ _

/-- A finite partition `P` has a singleton part if some block `B ∈ P.parts` has cardinality `1`. -/
def HasSingletonPart (P : Finpartition s) : Prop :=
  ∃ B ∈ P.parts, #B = 1

/-- Definitional unfolding of `Finpartition.HasSingletonPart`. -/
theorem hasSingletonPart_def (P : Finpartition s) :
    P.HasSingletonPart = (∃ B ∈ P.parts, #B = 1) := by
  rfl

/-- `P` satisfies `Finpartition.HasSingletonPart` if and only if some `B ∈ P.parts` has `#B = 1`. -/
@[simp, grind =]
theorem hasSingletonPart_iff {P : Finpartition s} :
    P.HasSingletonPart ↔ ∃ B ∈ P.parts, #B = 1 := by
  rfl

/-- Decidable instance for `Finpartition.HasSingletonPart`. -/
instance instDecidableHasSingletonPart (P : Finpartition s) : Decidable P.HasSingletonPart :=
  decidable_of_iff (∃ B ∈ P.parts, #B = 1) hasSingletonPart_iff.symm

/-- The finset `P.singletonBlocks` is nonempty if and only if `P` has a singleton part. -/
theorem singletonBlocks_nonempty_iff_hasSingletonPart {P : Finpartition s} :
    P.singletonBlocks.Nonempty ↔ P.HasSingletonPart := by
  simp only [Finset.Nonempty, mem_singletonBlocks_iff, hasSingletonPart_iff]

/-- `P` has a singleton part if and only if `P.singletonBlocks` is nonempty. -/
theorem hasSingletonPart_iff_singletonBlocks_nonempty {P : Finpartition s} :
    P.HasSingletonPart ↔ P.singletonBlocks.Nonempty :=
  singletonBlocks_nonempty_iff_hasSingletonPart.symm

/-- A finite partition `P` is an at-least-two-part partition if every block `B ∈ P.parts` has
cardinality at least `2`. -/
def IsAtLeastTwoPart (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, 2 ≤ #B

/-- Definitional unfolding of `Finpartition.IsAtLeastTwoPart`. -/
theorem isAtLeastTwoPart_def (P : Finpartition s) :
    P.IsAtLeastTwoPart = (∀ B ∈ P.parts, 2 ≤ #B) := by
  rfl

/-- `P` satisfies `Finpartition.IsAtLeastTwoPart` if and only if every `B ∈ P.parts` has
`2 ≤ #B`. -/
@[simp, grind =]
theorem isAtLeastTwoPart_iff {P : Finpartition s} :
    P.IsAtLeastTwoPart ↔ ∀ B ∈ P.parts, 2 ≤ #B := by
  rfl

/-- Decidable instance for `Finpartition.IsAtLeastTwoPart`. -/
instance instDecidableIsAtLeastTwoPart (P : Finpartition s) : Decidable P.IsAtLeastTwoPart :=
  decidable_of_iff (∀ B ∈ P.parts, 2 ≤ #B) isAtLeastTwoPart_iff.symm

/-- A finite partition `P` is a higher-block partition if every block has cardinality at least `2`
and at least one block has cardinality at least `3`. -/
def IsHigherBlockPart (P : Finpartition s) : Prop :=
  (∀ B ∈ P.parts, 2 ≤ #B) ∧ ∃ B ∈ P.parts, 3 ≤ #B

/-- Definitional unfolding of `Finpartition.IsHigherBlockPart`. -/
theorem isHigherBlockPart_def (P : Finpartition s) :
    P.IsHigherBlockPart = ((∀ B ∈ P.parts, 2 ≤ #B) ∧ ∃ B ∈ P.parts, 3 ≤ #B) := by
  rfl

/-- `P` satisfies `Finpartition.IsHigherBlockPart` if and only if every block of `P` has
cardinality at least `2` and some block has cardinality at least `3`. -/
@[simp, grind =]
theorem isHigherBlockPart_iff {P : Finpartition s} :
    P.IsHigherBlockPart ↔ (∀ B ∈ P.parts, 2 ≤ #B) ∧ ∃ B ∈ P.parts, 3 ≤ #B := by
  rfl

/-- Decidable instance for `Finpartition.IsHigherBlockPart`. -/
instance instDecidableIsHigherBlockPart (P : Finpartition s) : Decidable P.IsHigherBlockPart :=
  decidable_of_iff ((∀ B ∈ P.parts, 2 ≤ #B) ∧ ∃ B ∈ P.parts, 3 ≤ #B) isHigherBlockPart_iff.symm

/-- Every block `B ∈ P.parts` of a finite partition `P` has cardinality at least `1`. -/
theorem one_le_card_of_mem_parts (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    1 ≤ #B :=
  (P.nonempty_of_mem_parts hB).card_pos

/-- A partition fails `Finpartition.IsAtLeastTwoPart` if and only if it satisfies
`Finpartition.HasSingletonPart`. -/
theorem not_isAtLeastTwoPart_iff_hasSingletonPart {P : Finpartition s} :
    ¬ P.IsAtLeastTwoPart ↔ P.HasSingletonPart := by
  rw [isAtLeastTwoPart_iff, hasSingletonPart_iff]
  simp only [not_forall, not_le]
  refine exists_congr fun B ↦ ⟨fun ⟨hB, hlt⟩ ↦ ?_, fun ⟨hB, heq⟩ ↦ ⟨hB, by omega⟩⟩
  have hpos : 1 ≤ #B := P.one_le_card_of_mem_parts hB
  exact ⟨hB, by omega⟩

/-- A partition satisfies `Finpartition.IsAtLeastTwoPart` if and only if it has no singleton
block. -/
theorem isAtLeastTwoPart_iff_not_hasSingletonPart {P : Finpartition s} :
    P.IsAtLeastTwoPart ↔ ¬ P.HasSingletonPart :=
  (not_iff_comm.1 not_isAtLeastTwoPart_iff_hasSingletonPart).symm

/-- The finset `P.singletonBlocks` is empty if and only if every block of `P` has cardinality at
least `2`. -/
theorem singletonBlocks_eq_empty_iff_isAtLeastTwoPart {P : Finpartition s} :
    P.singletonBlocks = ∅ ↔ P.IsAtLeastTwoPart := by
  rw [← not_nonempty_iff_eq_empty, singletonBlocks_nonempty_iff_hasSingletonPart,
    isAtLeastTwoPart_iff_not_hasSingletonPart]

/-- Every pairing satisfies `Finpartition.IsAtLeastTwoPart`. -/
theorem IsPairing.isAtLeastTwoPart {P : Finpartition s} (hP : P.IsPairing) :
    P.IsAtLeastTwoPart :=
  fun B hB ↦ by
    have h2 : #B = 2 := isPairing_iff.mp hP B hB
    omega

/-- Every higher-block partition satisfies `Finpartition.IsAtLeastTwoPart`. -/
theorem IsHigherBlockPart.isAtLeastTwoPart {P : Finpartition s} (hP : P.IsHigherBlockPart) :
    P.IsAtLeastTwoPart :=
  hP.1

/-- A partition satisfies `Finpartition.IsAtLeastTwoPart` if and only if it satisfies either
`Finpartition.IsHigherBlockPart` or `Finpartition.IsPairing`. -/
theorem isAtLeastTwoPart_iff_isHigherBlockPart_or_isPairing {P : Finpartition s} :
    P.IsAtLeastTwoPart ↔ P.IsHigherBlockPart ∨ P.IsPairing := by
  refine ⟨fun hP ↦ ?_, fun h ↦ h.elim (·.isAtLeastTwoPart) (·.isAtLeastTwoPart)⟩
  by_cases h3 : ∃ B ∈ P.parts, 3 ≤ #B
  · exact Or.inl ⟨hP, h3⟩
  · refine Or.inr (isPairing_iff.mpr fun B hB ↦ ?_)
    simp only [not_exists, not_and, not_le] at h3
    have h2 : 2 ≤ #B := hP B hB
    have hlt : #B < 3 := h3 B hB
    omega

/-- Trichotomy of finite set partitions into `Finpartition.HasSingletonPart`,
`Finpartition.IsHigherBlockPart`, or `Finpartition.IsPairing`. -/
theorem hasSingletonPart_or_isHigherBlockPart_or_isPairing (P : Finpartition s) :
    P.HasSingletonPart ∨ P.IsHigherBlockPart ∨ P.IsPairing := by
  by_cases h : P.HasSingletonPart
  · exact Or.inl h
  · exact Or.inr (isAtLeastTwoPart_iff_isHigherBlockPart_or_isPairing.1
      (isAtLeastTwoPart_iff_not_hasSingletonPart.2 h))

/-- A partition with a singleton block is not a higher-block partition. -/
theorem HasSingletonPart.not_isHigherBlockPart {P : Finpartition s} (hP : P.HasSingletonPart) :
    ¬ P.IsHigherBlockPart :=
  fun h ↦ isAtLeastTwoPart_iff_not_hasSingletonPart.1 h.isAtLeastTwoPart hP

/-- A partition with a singleton block is not a pairing. -/
theorem HasSingletonPart.not_isPairing {P : Finpartition s} (hP : P.HasSingletonPart) :
    ¬ P.IsPairing :=
  fun h ↦ isAtLeastTwoPart_iff_not_hasSingletonPart.1 h.isAtLeastTwoPart hP

/-- A higher-block partition is not a pairing. -/
theorem IsHigherBlockPart.not_isPairing {P : Finpartition s} (hP : P.IsHigherBlockPart) :
    ¬ P.IsPairing := by
  intro hpair
  obtain ⟨B, hB, h3⟩ := hP.2
  have h2 : #B = 2 := isPairing_iff.mp hpair B hB
  omega

/-- If every block of `P` has cardinality at least `2`, then `2 * #P.parts ≤ #s`. -/
theorem IsAtLeastTwoPart.two_mul_card_parts_le {P : Finpartition s} (hP : P.IsAtLeastTwoPart) :
    2 * #P.parts ≤ #s := by
  calc
    2 * #P.parts = ∑ _B ∈ P.parts, 2 := by
      rw [sum_const_nat fun _ _ ↦ rfl, mul_comm]
    _ ≤ ∑ B ∈ P.parts, #B := sum_le_sum hP
    _ = #s := P.sum_card_parts

/-- If `P` is a higher-block partition of `s`, then `2 * #P.parts + 1 ≤ #s`. -/
theorem IsHigherBlockPart.two_mul_card_parts_add_one_le {P : Finpartition s}
    (hP : P.IsHigherBlockPart) : 2 * #P.parts + 1 ≤ #s := by
  obtain ⟨B₀, hB₀, h3⟩ := hP.2
  have hsum : ∑ _B ∈ P.parts.erase B₀, 2 + 3 ≤ ∑ B ∈ P.parts.erase B₀, #B + #B₀ :=
    add_le_add (sum_le_sum fun B hB ↦ hP.1 B (mem_of_mem_erase hB)) h3
  rw [sum_const_nat fun _ _ ↦ rfl, card_erase_of_mem hB₀, sum_erase_add _ _ hB₀,
    P.sum_card_parts] at hsum
  have hpos : 1 ≤ #P.parts := card_pos.2 ⟨B₀, hB₀⟩
  omega

/-- If `P` is a higher-block partition of `s`, then `#P.parts ≤ (#s - 1) / 2`. -/
theorem IsHigherBlockPart.card_parts_le_sub_one_div_two {P : Finpartition s}
    (hP : P.IsHigherBlockPart) : #P.parts ≤ (#s - 1) / 2 := by
  have h := hP.two_mul_card_parts_add_one_le
  omega

/-- Positive non-vacuity witness: the discrete partition of `Fin 3` satisfies
`Finpartition.HasSingletonPart`. -/
theorem exists_hasSingletonPart_fin_three :
    ∃ P : Finpartition (univ : Finset (Fin 3)), P.HasSingletonPart :=
  ⟨⊥, by decide⟩

/-- Negative non-vacuity witness: the indiscrete partition of `Fin 3` does not satisfy
`Finpartition.HasSingletonPart`. -/
theorem exists_not_hasSingletonPart_fin_three :
    ∃ P : Finpartition (univ : Finset (Fin 3)), ¬ P.HasSingletonPart :=
  ⟨⊤, by decide⟩

/-- Positive non-vacuity witness: the indiscrete partition of `Fin 3` satisfies
`Finpartition.IsAtLeastTwoPart`. -/
theorem exists_isAtLeastTwoPart_fin_three :
    ∃ P : Finpartition (univ : Finset (Fin 3)), P.IsAtLeastTwoPart :=
  ⟨⊤, by decide⟩

/-- Negative non-vacuity witness: the discrete partition of `Fin 3` does not satisfy
`Finpartition.IsAtLeastTwoPart`. -/
theorem exists_not_isAtLeastTwoPart_fin_three :
    ∃ P : Finpartition (univ : Finset (Fin 3)), ¬ P.IsAtLeastTwoPart :=
  ⟨⊥, by decide⟩

/-- Positive non-vacuity witness: the indiscrete partition of `Fin 3` satisfies
`Finpartition.IsHigherBlockPart`. -/
theorem exists_isHigherBlockPart_fin_three :
    ∃ P : Finpartition (univ : Finset (Fin 3)), P.IsHigherBlockPart :=
  ⟨⊤, by decide⟩

/-- Negative non-vacuity witness: the discrete partition of `Fin 3` does not satisfy
`Finpartition.IsHigherBlockPart`. -/
theorem exists_not_isHigherBlockPart_fin_three :
    ∃ P : Finpartition (univ : Finset (Fin 3)), ¬ P.IsHigherBlockPart :=
  ⟨⊥, by decide⟩

end BlockSizeClassification

section BlockIntersectionCount

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The number of blocks of a finite partition `π` of `s` that have nonempty intersection with a
finset `K`. -/
def intersectingPartsCount (π : Finpartition s) (K : Finset α) : ℕ :=
  #(π.parts.filter fun B ↦ (B ∩ K).Nonempty)

/-- Definitional unfolding of `Finpartition.intersectingPartsCount`. -/
theorem intersectingPartsCount_def (π : Finpartition s) (K : Finset α) :
    π.intersectingPartsCount K = #(π.parts.filter fun B ↦ (B ∩ K).Nonempty) := by
  rfl

/-- No block of a finite partition `π` intersects the empty finset `∅`. -/
@[simp, grind =]
theorem intersectingPartsCount_empty (π : Finpartition s) :
    π.intersectingPartsCount ∅ = 0 := by
  simp [intersectingPartsCount_def]

/-- Every block of `π : Finpartition s` intersects `s`, so
`π.intersectingPartsCount s = #π.parts`. -/
@[simp, grind =]
theorem intersectingPartsCount_self (π : Finpartition s) :
    π.intersectingPartsCount s = #π.parts := by
  rw [intersectingPartsCount_def, filter_true_of_mem]
  intro B hB
  rw [inter_eq_left.2 (π.subset hB)]
  exact π.nonempty_of_mem_parts hB

/-- Any nonempty finset `K ⊆ s` intersects at least one block of `π`. -/
theorem one_le_intersectingPartsCount (π : Finpartition s) {K : Finset α}
    (hKs : K ⊆ s) (hKne : K.Nonempty) : 1 ≤ π.intersectingPartsCount K := by
  obtain ⟨x, hxK⟩ := hKne
  have hxs : x ∈ s := hKs hxK
  rw [intersectingPartsCount_def]
  exact card_pos.2
    ⟨π.part x, mem_filter.2 ⟨π.part_mem.2 hxs, ⟨x, mem_inter.2 ⟨π.mem_part hxs, hxK⟩⟩⟩⟩

/-- Every block `K ∈ κ.parts` of a finite partition `κ` of `s` intersects at least one block of
`π`. -/
theorem one_le_intersectingPartsCount_of_mem_parts (π κ : Finpartition s) {K : Finset α}
    (hK : K ∈ κ.parts) : 1 ≤ π.intersectingPartsCount K :=
  π.one_le_intersectingPartsCount (κ.subset hK) (κ.nonempty_of_mem_parts hK)

/-- The number of blocks of `π` intersecting `K` is at most `#K`. -/
theorem intersectingPartsCount_le_card (π : Finpartition s) (K : Finset α) :
    π.intersectingPartsCount K ≤ #K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  rw [intersectingPartsCount_def]
  refine card_le_card_of_injOn
    (fun B ↦ if h : (B ∩ K).Nonempty then h.choose else hKne.choose) ?_ ?_
  · intro B hB
    rw [mem_coe, mem_filter] at hB
    simp only [hB.2, ↓reduceDIte]
    exact (mem_inter.1 hB.2.choose_spec).2
  · intro B₁ hB₁ B₂ hB₂ h_eq
    rw [mem_coe, mem_filter] at hB₁ hB₂
    simp only [hB₁.2, hB₂.2, ↓reduceDIte] at h_eq
    exact π.eq_of_mem_parts hB₁.1 hB₂.1 (mem_inter.1 hB₁.2.choose_spec).1
      (h_eq ▸ (mem_inter.1 hB₂.2.choose_spec).1)

/-- For a nonempty finset `K ⊆ s`, `π.intersectingPartsCount K = 1` if and only if `K` is contained
in some block `B ∈ π.parts`. -/
theorem intersectingPartsCount_eq_one_iff (π : Finpartition s) {K : Finset α}
    (hKs : K ⊆ s) (hKne : K.Nonempty) :
    π.intersectingPartsCount K = 1 ↔ ∃ B ∈ π.parts, K ⊆ B := by
  rw [intersectingPartsCount_def, card_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    have hBmem : B ∈ π.parts.filter (fun B' ↦ (B' ∩ K).Nonempty) := hB ▸ mem_singleton_self B
    refine ⟨B, (mem_filter.1 hBmem).1, fun x hxK ↦ ?_⟩
    have hxs : x ∈ s := hKs hxK
    have hpart : π.part x ∈ π.parts.filter (fun B' ↦ (B' ∩ K).Nonempty) :=
      mem_filter.2 ⟨π.part_mem.2 hxs, ⟨x, mem_inter.2 ⟨π.mem_part hxs, hxK⟩⟩⟩
    exact (mem_singleton.1 (hB ▸ hpart)) ▸ π.mem_part hxs
  · rintro ⟨B, hB, hKB⟩
    refine ⟨B, eq_singleton_iff_unique_mem.2 ⟨?_, fun B' hB' ↦ ?_⟩⟩
    · obtain ⟨x, hxK⟩ := hKne
      exact mem_filter.2 ⟨hB, ⟨x, mem_inter.2 ⟨hKB hxK, hxK⟩⟩⟩
    · obtain ⟨x, hx⟩ := (mem_filter.1 hB').2
      exact π.eq_of_mem_parts (mem_filter.1 hB').1 hB (mem_inter.1 hx).1 (hKB (mem_inter.1 hx).2)

/-- Any block `B ∈ π.parts` intersects `π` in `B` alone, so `π.intersectingPartsCount B = 1`. -/
theorem intersectingPartsCount_of_mem_parts (π : Finpartition s) {B : Finset α}
    (hB : B ∈ π.parts) : π.intersectingPartsCount B = 1 :=
  (π.intersectingPartsCount_eq_one_iff (π.subset hB) (π.nonempty_of_mem_parts hB)).2
    ⟨B, hB, Subset.rfl⟩

/-- Every block `K ∈ κ.parts` has `π.intersectingPartsCount K = 1` if and only if `κ` refines `π`
(`κ ≤ π`). -/
theorem forall_intersectingPartsCount_eq_one_iff_le {π κ : Finpartition s} :
    (∀ K ∈ κ.parts, π.intersectingPartsCount K = 1) ↔ κ ≤ π :=
  forall₂_congr fun _ hK ↦
    π.intersectingPartsCount_eq_one_iff (κ.subset hK) (κ.nonempty_of_mem_parts hK)

/-- If `κ` does not refine `π` (`¬ (κ ≤ π)`), then
`1 ≤ ∑ K ∈ κ.parts, (π.intersectingPartsCount K - 1)`. -/
theorem one_le_sum_intersectingPartsCount_sub_one_of_not_le {π κ : Finpartition s}
    (h : ¬ (κ ≤ π)) : 1 ≤ ∑ K ∈ κ.parts, (π.intersectingPartsCount K - 1) := by
  rw [← forall_intersectingPartsCount_eq_one_iff_le] at h
  simp only [not_forall] at h
  obtain ⟨K, hK, hne⟩ := h
  have hge1 : 1 ≤ π.intersectingPartsCount K :=
    π.one_le_intersectingPartsCount_of_mem_parts κ hK
  have hge2 : 1 ≤ π.intersectingPartsCount K - 1 := by omega
  exact hge2.trans
    (single_le_sum (f := fun K ↦ π.intersectingPartsCount K - 1) (fun _ _ ↦ Nat.zero_le _) hK)

/-- If `κ` is an at-least-two-part partition, then for any block `K ∈ κ.parts`, the number of
singleton blocks of `π` intersecting `K` is at most `2 * (π.intersectingPartsCount K - 1)`. -/
theorem card_singletons_inter_le_two_mul_intersectingPartsCount_sub_one {π κ : Finpartition s}
    (hκ : κ.IsAtLeastTwoPart) {K : Finset α} (hK : K ∈ κ.parts) :
    #(π.parts.filter fun B ↦ #B = 1 ∧ (B ∩ K).Nonempty) ≤
      2 * (π.intersectingPartsCount K - 1) := by
  set S_K := π.parts.filter fun B ↦ #B = 1 ∧ (B ∩ K).Nonempty
  have hle : #S_K ≤ π.intersectingPartsCount K :=
    card_le_card fun B hB ↦ mem_filter.2 ⟨(mem_filter.1 hB).1, (mem_filter.1 hB).2.2⟩
  rcases Nat.eq_zero_or_pos #S_K with h0 | hpos
  · omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
  · obtain ⟨B, hB⟩ := card_eq_one.1 h1.symm
    have hBmem := mem_filter.1 (hB ▸ mem_singleton_self B : B ∈ S_K)
    have hnot1 : π.intersectingPartsCount K ≠ 1 := by
      rw [ne_eq, π.intersectingPartsCount_eq_one_iff (κ.subset hK) (κ.nonempty_of_mem_parts hK)]
      rintro ⟨B', hB', hKB'⟩
      obtain ⟨x, hx⟩ := hBmem.2.2
      have hBB' : B = B' :=
        π.eq_of_mem_parts hBmem.1 hB' (mem_inter.1 hx).1 (hKB' (mem_inter.1 hx).2)
      subst hBB'
      have hKcard : #K ≤ #B := card_le_card hKB'
      have hK2 : 2 ≤ #K := hκ K hK
      omega
    have hge1 : 1 ≤ π.intersectingPartsCount K :=
      π.one_le_intersectingPartsCount_of_mem_parts κ hK
    omega
  · omega

/-- If `κ` is an at-least-two-part partition, the number of singleton blocks of `π` is at most
`2 * ∑ K ∈ κ.parts, (π.intersectingPartsCount K - 1)`. -/
theorem card_singletonBlocks_le_two_mul_sum_intersectingPartsCount_sub_one {π κ : Finpartition s}
    (hκ : κ.IsAtLeastTwoPart) :
    #π.singletonBlocks ≤ 2 * ∑ K ∈ κ.parts, (π.intersectingPartsCount K - 1) := by
  have hdecomp : #π.singletonBlocks =
      ∑ K ∈ κ.parts, #(π.parts.filter fun B ↦ #B = 1 ∧ (B ∩ K).Nonempty) := by
    rw [singletonBlocks_def, ← card_biUnion]
    · congr 1
      ext B
      simp only [mem_filter, mem_biUnion]
      refine ⟨fun ⟨hB, hB1⟩ ↦ ?_, fun ⟨_, _, hB, hB1, _⟩ ↦ ⟨hB, hB1⟩⟩
      obtain ⟨x, hxB⟩ := π.nonempty_of_mem_parts hB
      have hxs : x ∈ s := π.subset hB hxB
      exact ⟨κ.part x, κ.part_mem.2 hxs, hB, hB1, ⟨x, mem_inter.2 ⟨hxB, κ.mem_part hxs⟩⟩⟩
    · intro K₁ hK₁ K₂ hK₂ hne
      rw [Function.onFun, disjoint_left]
      intro B hB₁ hB₂
      obtain ⟨x, rfl⟩ := card_eq_one.1 (mem_filter.1 hB₁).2.1
      obtain ⟨y₁, hy₁⟩ := (mem_filter.1 hB₁).2.2
      obtain ⟨y₂, hy₂⟩ := (mem_filter.1 hB₂).2.2
      rw [mem_inter, mem_singleton] at hy₁ hy₂
      exact hne (κ.eq_of_mem_parts hK₁ hK₂ (hy₁.1 ▸ hy₁.2) (hy₂.1 ▸ hy₂.2))
  rw [hdecomp, Nat.two_mul, ← sum_add_distrib]
  exact sum_le_sum fun K hK ↦ by
    rw [← Nat.two_mul]
    exact card_singletons_inter_le_two_mul_intersectingPartsCount_sub_one hκ hK

/-- Filter-cardinality form of
`Finpartition.card_singletonBlocks_le_two_mul_sum_intersectingPartsCount_sub_one`: if `κ` is an
at-least-two-part partition, `#(π.parts.filter fun B ↦ #B = 1)` is at most
`2 * ∑ K ∈ κ.parts, (π.intersectingPartsCount K - 1)`. -/
theorem card_singletons_le_two_mul_sum_intersectingPartsCount_sub_one {π κ : Finpartition s}
    (hκ : κ.IsAtLeastTwoPart) :
    #(π.parts.filter fun B ↦ #B = 1) ≤
      2 * ∑ K ∈ κ.parts, (π.intersectingPartsCount K - 1) := by
  rw [← card_singletonBlocks]
  exact card_singletonBlocks_le_two_mul_sum_intersectingPartsCount_sub_one hκ

/-- The pair partition `π₁ = {{0, 1}, {2, 3}, {4, 5}}` of `Fin 6`. -/
def examplePairPartitionFinSix : Finpartition (univ : Finset (Fin 6)) where
  parts := {{0, 1}, {2, 3}, {4, 5}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Definitional characterization of `Finpartition.examplePairPartitionFinSix` via its parts. -/
theorem examplePairPartitionFinSix_def :
    examplePairPartitionFinSix =
      ⟨{{0, 1}, {2, 3}, {4, 5}}, by decide, by decide, by decide⟩ := by
  rfl

/-- The parts of `Finpartition.examplePairPartitionFinSix` are `{{0, 1}, {2, 3}, {4, 5}}`. -/
@[simp, grind =]
theorem examplePairPartitionFinSix_parts :
    examplePairPartitionFinSix.parts = {{0, 1}, {2, 3}, {4, 5}} := by
  rfl

/-- The two-block partition `κ₁ = {{0, 1, 2, 3}, {4, 5}}` of `Fin 6`. -/
def exampleFourTwoPartitionFinSix : Finpartition (univ : Finset (Fin 6)) where
  parts := {{0, 1, 2, 3}, {4, 5}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Definitional characterization of `Finpartition.exampleFourTwoPartitionFinSix` via its parts. -/
theorem exampleFourTwoPartitionFinSix_def :
    exampleFourTwoPartitionFinSix =
      ⟨{{0, 1, 2, 3}, {4, 5}}, by decide, by decide, by decide⟩ := by
  rfl

/-- The parts of `Finpartition.exampleFourTwoPartitionFinSix` are `{{0, 1, 2, 3}, {4, 5}}`. -/
@[simp, grind =]
theorem exampleFourTwoPartitionFinSix_parts :
    exampleFourTwoPartitionFinSix.parts = {{0, 1, 2, 3}, {4, 5}} := by
  rfl

/-- The partition `π₂ = {{0}, {1}, {2}, {3}, {4, 5}}` of `Fin 6` with four singleton blocks. -/
def exampleFourSingletonsPartitionFinSix : Finpartition (univ : Finset (Fin 6)) where
  parts := {{0}, {1}, {2}, {3}, {4, 5}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Definitional characterization of `Finpartition.exampleFourSingletonsPartitionFinSix` via its
parts. -/
theorem exampleFourSingletonsPartitionFinSix_def :
    exampleFourSingletonsPartitionFinSix =
      ⟨{{0}, {1}, {2}, {3}, {4, 5}}, by decide, by decide, by decide⟩ := by
  rfl

/-- The parts of `Finpartition.exampleFourSingletonsPartitionFinSix` are
`{{0}, {1}, {2}, {3}, {4, 5}}`. -/
@[simp, grind =]
theorem exampleFourSingletonsPartitionFinSix_parts :
    exampleFourSingletonsPartitionFinSix.parts = {{0}, {1}, {2}, {3}, {4, 5}} := by
  rfl

/-- On `Fin 6`, `κ₁ = {{0, 1, 2, 3}, {4, 5}}` does not refine `π₁ = {{0, 1}, {2, 3}, {4, 5}}`. -/
theorem not_exampleFourTwoPartitionFinSix_le_examplePairPartitionFinSix :
    ¬ (exampleFourTwoPartitionFinSix ≤ examplePairPartitionFinSix) := by
  rw [← forall_intersectingPartsCount_eq_one_iff_le, exampleFourTwoPartitionFinSix_parts]
  simp only [intersectingPartsCount_def, examplePairPartitionFinSix_parts]
  decide

/-- The pair partition `π₁ = {{0, 1}, {2, 3}, {4, 5}}` on `Fin 6` has all blocks of size at least
`2`. -/
theorem isAtLeastTwoPart_examplePairPartitionFinSix :
    examplePairPartitionFinSix.IsAtLeastTwoPart := by
  rw [isAtLeastTwoPart_iff, examplePairPartitionFinSix_parts]
  decide

/-- The partition `κ₁ = {{0, 1, 2, 3}, {4, 5}}` on `Fin 6` has all blocks of size at least `2`. -/
theorem isAtLeastTwoPart_exampleFourTwoPartitionFinSix :
    exampleFourTwoPartitionFinSix.IsAtLeastTwoPart := by
  rw [isAtLeastTwoPart_iff, exampleFourTwoPartitionFinSix_parts]
  decide

/-- The partition `π₂ = {{0}, {1}, {2}, {3}, {4, 5}}` on `Fin 6` has exactly `4` singleton
blocks. -/
theorem card_singletonBlocks_exampleFourSingletonsPartitionFinSix :
    #exampleFourSingletonsPartitionFinSix.singletonBlocks = 4 := by
  rw [card_singletonBlocks, exampleFourSingletonsPartitionFinSix_parts]
  decide

/-- For `π₁ = {{0, 1}, {2, 3}, {4, 5}}` and `κ₁ = {{0, 1, 2, 3}, {4, 5}}` (satisfying `¬ (κ₁ ≤ π₁)`
by `not_exampleFourTwoPartitionFinSix_le_examplePairPartitionFinSix`),
`∑ K ∈ κ₁.parts, (π₁.intersectingPartsCount K - 1) = 1`, attaining the lower bound `1` of
`Finpartition.one_le_sum_intersectingPartsCount_sub_one_of_not_le`. -/
theorem sum_intersectingPartsCount_sub_one_example_one :
    ∑ K ∈ exampleFourTwoPartitionFinSix.parts,
      (examplePairPartitionFinSix.intersectingPartsCount K - 1) = 1 := by
  rw [exampleFourTwoPartitionFinSix_parts]
  simp only [intersectingPartsCount_def, examplePairPartitionFinSix_parts]
  decide

/-- For `π₂ = {{0}, {1}, {2}, {3}, {4, 5}}` and `π₁ = {{0, 1}, {2, 3}, {4, 5}}`,
`∑ K ∈ π₁.parts, (π₂.intersectingPartsCount K - 1) = 2`. -/
theorem sum_intersectingPartsCount_sub_one_example_two :
    ∑ K ∈ examplePairPartitionFinSix.parts,
      (exampleFourSingletonsPartitionFinSix.intersectingPartsCount K - 1) = 2 := by
  rw [examplePairPartitionFinSix_parts]
  simp only [intersectingPartsCount_def, exampleFourSingletonsPartitionFinSix_parts]
  decide

/-- Global singleton-bound sharpness on `Fin 6`: for `π₂ = {{0}, {1}, {2}, {3}, {4, 5}}` and
`π₁ = {{0, 1}, {2, 3}, {4, 5}}`, the excess block-intersection sum equals
`#π₂.singletonBlocks / 2 = 2` (equivalently `#π₂.singletonBlocks = 2 * ∑ K ∈ π₁.parts, ...`). -/
theorem sum_intersectingPartsCount_sub_one_example_two_eq_div_two :
    (∑ K ∈ examplePairPartitionFinSix.parts,
        (exampleFourSingletonsPartitionFinSix.intersectingPartsCount K - 1) =
      #exampleFourSingletonsPartitionFinSix.singletonBlocks / 2) ∧
    (#exampleFourSingletonsPartitionFinSix.singletonBlocks =
      2 * ∑ K ∈ examplePairPartitionFinSix.parts,
        (exampleFourSingletonsPartitionFinSix.intersectingPartsCount K - 1)) := by
  rw [sum_intersectingPartsCount_sub_one_example_two,
    card_singletonBlocks_exampleFourSingletonsPartitionFinSix]
  decide

/-- Local singleton-intersection bound sharpness on `Fin 6`: on the block
`K = {0, 1} ∈ examplePairPartitionFinSix.parts`, `π₂ = exampleFourSingletonsPartitionFinSix`
attains equality `#(π₂.parts.filter fun B ↦ #B = 1 ∧ (B ∩ K).Nonempty) =
2 * (π₂.intersectingPartsCount K - 1) = 2`. -/
theorem card_singletons_inter_example_pair_zero_one :
    #(exampleFourSingletonsPartitionFinSix.parts.filter
        fun B ↦ #B = 1 ∧ (B ∩ ({0, 1} : Finset (Fin 6))).Nonempty) =
      2 * (exampleFourSingletonsPartitionFinSix.intersectingPartsCount {0, 1} - 1) := by
  simp only [intersectingPartsCount_def, exampleFourSingletonsPartitionFinSix_parts]
  decide

/-- For `π₂ = {{0}, {1}, {2}, {3}, {4, 5}}` and `κ₁ = {{0, 1, 2, 3}, {4, 5}}`,
`∑ K ∈ κ₁.parts, (π₂.intersectingPartsCount K - 1) = 3`. -/
theorem sum_intersectingPartsCount_sub_one_example_three :
    ∑ K ∈ exampleFourTwoPartitionFinSix.parts,
      (exampleFourSingletonsPartitionFinSix.intersectingPartsCount K - 1) = 3 := by
  rw [exampleFourTwoPartitionFinSix_parts]
  simp only [intersectingPartsCount_def, exampleFourSingletonsPartitionFinSix_parts]
  decide

end BlockIntersectionCount

end Finpartition
