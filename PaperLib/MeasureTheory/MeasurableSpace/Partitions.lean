/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Finite, Countable, and Sequential Measurable Partitions

Finite, countable, and `ℕ`-indexed measurable partitions of `E : Set S` in a measurable space `S`,
with refinement semilattices, fiber decompositions, restrictions, disjoint unions, countable
`Σ`-gluings, finite tail-collapse coarsenings, and tag selections. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.CountableMeasPartition`: countable measurable partitions of `E : Set S`,
  with `empty`, `single`, `binary`, `commonRefinement`, `fiberPartition`, `fiberEquivOfLe`,
  `restrict`, `restrictOfSubset`, `disjointUnion`, `disjointUnionPartsEquiv`, `sigmaGlue`,
  `sigmaGluePartsEquiv`, and `IsTagging`.
* `PaperLib.MeasureTheory.FinMeasPartition`: finite measurable partitions of `E : Set S`, with
  `single`, `commonRefinement`, `disjointUnion`, `IsTagging`, `toCountable`,
  `toCountablePartsEquiv`, and `collapseComplement`.
* `PaperLib.MeasureTheory.SeqMeasPartition`: `ℕ`-indexed measurable partitions of `E : Set S`, with
  `Refines`, `toCountable`, `nonemptyIndexEquiv`, `IsTagging`, `toCountableTagging`, and
  `ofCountableTagging`.

## Main results

* `PaperLib.MeasureTheory.CountableMeasPartition.instPartialOrder`,
  `PaperLib.MeasureTheory.CountableMeasPartition.instSemilatticeSup`,
  `PaperLib.MeasureTheory.CountableMeasPartition.single_le`,
  `PaperLib.MeasureTheory.CountableMeasPartition.fiberEquivOfLe`: refinement semilattice and
  canonical fiber decomposition for countable measurable partitions.
* `PaperLib.MeasureTheory.CountableMeasPartition.restrict_mono`,
  `PaperLib.MeasureTheory.CountableMeasPartition.disjointUnionPartsEquiv`,
  `PaperLib.MeasureTheory.CountableMeasPartition.le_sigmaGlue`,
  `PaperLib.MeasureTheory.CountableMeasPartition.sigmaGluePartsEquiv`,
  `PaperLib.MeasureTheory.CountableMeasPartition.sigmaGlue_mono`,
  `PaperLib.MeasureTheory.CountableMeasPartition.exists_isTagging`: monotonicity, canonical
  decompositions, and tagging existence/gluing.
* `PaperLib.MeasureTheory.FinMeasPartition.instPartialOrder`,
  `PaperLib.MeasureTheory.FinMeasPartition.instSemilatticeSup`,
  `PaperLib.MeasureTheory.FinMeasPartition.collapseComplement_toCountable_le`,
  `PaperLib.MeasureTheory.FinMeasPartition.exists_isTagging`: refinement semilattice, complement
  collapse coarsening, and tagging existence for finite measurable partitions.
* `PaperLib.MeasureTheory.CountableMeasPartition.exists_seqMeasPartition`,
  `PaperLib.MeasureTheory.SeqMeasPartition.refines_iff_le_toCountable`,
  `PaperLib.MeasureTheory.SeqMeasPartition.exists_isTagging`: bridges between sequential and
  unindexed countable measurable partitions.

## References

* G. Birkhoff, *Integration of functions with values in a Banach space*, Trans. Amer. Math. Soc.
  **38** (1935), no. 2, 357–378, `doi:10.1090/s0002-9947-1935-1501815-3`.
* G. Birkhoff, *Lattice Theory*, Amer. Math. Soc. Colloq. Publ. **25**, Providence, RI, 1940.
* P. R. Halmos, *Measure Theory*, Springer-Verlag, New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`, `ISBN 978-1-4684-9440-2`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.

## Tags

measurable partition, refinement semilattice, fiber partition, tagging, sequential partition
-/

public section

open Set

namespace PaperLib.MeasureTheory

/-! ### 1. Countable Measurable Partitions -/

/-- A countable measurable partition of `E : Set S`: a countable pairwise-disjoint collection of
nonempty measurable subsets of `S` whose union equals `E`. -/
@[ext]
structure CountableMeasPartition {S : Type*} [MeasurableSpace S] (E : Set S) where
  /-- The underlying set of partition cells. -/
  parts : Set (Set S)
  /-- Countability of the collection of cells. -/
  countable_parts : parts.Countable
  /-- Measurability of every cell in `parts`. -/
  measurableSet_of_mem : ∀ ⦃A : Set S⦄, A ∈ parts → MeasurableSet A
  /-- Nonemptiness of every cell in `parts`. -/
  nonempty_of_mem : ∀ ⦃A : Set S⦄, A ∈ parts → A.Nonempty
  /-- Pairwise disjointness of distinct cells in `parts`. -/
  pairwiseDisjoint : parts.PairwiseDisjoint id
  /-- The union of all cells in `parts` equals `E`. -/
  sUnion_eq : ⋃₀ parts = E

namespace CountableMeasPartition
variable {S : Type*} [MeasurableSpace S] {E E' : Set S}

/-- Subtype `Countable` instance on the cells `P.parts` of a countable measurable partition. -/
instance instCountableParts (P : CountableMeasPartition E) : Countable P.parts :=
  P.countable_parts.to_subtype

/-- Every cell `(A : P.parts)` of a countable measurable partition is measurable. -/
@[simp, measurability] theorem measurableSet_coe (P : CountableMeasPartition E) (A : P.parts) :
    MeasurableSet (A : Set S) := P.measurableSet_of_mem A.2

/-- Every cell of `P` is contained in `E`. -/
theorem subset_of_mem (P : CountableMeasPartition E) {A : Set S} (hA : A ∈ P.parts) : A ⊆ E :=
  P.sUnion_eq ▸ subset_sUnion_of_mem hA

/-- The empty set never belongs to `P.parts`. -/
@[simp] theorem empty_notMem (P : CountableMeasPartition E) : ∅ ∉ P.parts :=
  fun h ↦ (P.nonempty_of_mem h).ne_empty rfl

/-- Two cells of `P` that are not disjoint must be equal. -/
theorem eq_of_mem_of_not_disjoint (P : CountableMeasPartition E) {A B : Set S}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (h : ¬ Disjoint A B) : A = B := by
  by_contra hab; exact h (P.pairwiseDisjoint hA hB hab)

/-- Two cells of `P` sharing a common element `x` must be equal. -/
theorem eq_of_mem_of_mem (P : CountableMeasPartition E) {A B : Set S} {x : S}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  P.eq_of_mem_of_not_disjoint hA hB (not_disjoint_iff.mpr ⟨x, hxA, hxB⟩)

/-- Every element `x ∈ E` belongs to some cell of `P`. -/
theorem exists_mem_of_mem (P : CountableMeasPartition E) {x : S} (hx : x ∈ E) :
    ∃ A ∈ P.parts, x ∈ A := by rwa [← P.sUnion_eq, mem_sUnion] at hx

/-- Reindex the ambient set of a countable measurable partition along `E = E'`. -/
@[expose] def cast (h : E = E') (P : CountableMeasPartition E) : CountableMeasPartition E' :=
  ⟨P.parts, P.countable_parts, P.measurableSet_of_mem, P.nonempty_of_mem, P.pairwiseDisjoint,
    P.sUnion_eq.trans h⟩

/-- Reindexing along `E = E'` preserves the cell collection `parts`. -/
@[simp, grind =] theorem parts_cast (h : E = E') (P : CountableMeasPartition E) :
    (P.cast h).parts = P.parts := rfl

/-- The unique countable measurable partition of `∅`. -/
def empty : CountableMeasPartition (∅ : Set S) :=
  ⟨∅, countable_empty, by simp, by simp, pairwiseDisjoint_empty, sUnion_empty⟩

/-- The unique countable measurable partition of `∅` has no cells. -/
@[simp, grind =] theorem parts_empty :
    (empty : CountableMeasPartition (∅ : Set S)).parts = ∅ := by rfl

/-- The trivial one-cell measurable partition of `E` (`{E}` if `E.Nonempty`, else `∅`). -/
def single (hE : MeasurableSet E) : CountableMeasPartition E where
  parts := {A : Set S | A = E ∧ A.Nonempty}
  countable_parts := (finite_singleton E).countable.mono fun _ hA ↦ hA.1
  measurableSet_of_mem := fun _ hA ↦ hA.1 ▸ hE
  nonempty_of_mem := fun _ hA ↦ hA.2
  pairwiseDisjoint := fun _ hA _ hB hab ↦ False.elim (hab (hA.1.trans hB.1.symm))
  sUnion_eq := Set.ext fun x ↦ ⟨fun ⟨_, hA, hx⟩ ↦ hA.1 ▸ hx, fun hx ↦ ⟨E, ⟨rfl, ⟨x, hx⟩⟩, hx⟩⟩

/-- Membership characterization for the cells of `single hE`. -/
@[grind =] theorem mem_parts_single_iff {A : Set S} (hE : MeasurableSet E) :
    A ∈ (single hE).parts ↔ A = E ∧ E.Nonempty :=
  ⟨fun ⟨hAE, hne⟩ ↦ ⟨hAE, hAE ▸ hne⟩, fun ⟨hAE, hne⟩ ↦ ⟨hAE, hAE.symm ▸ hne⟩⟩

/-- Explicit expression for `(single hE).parts` via decidability of `E.Nonempty`. -/
theorem parts_single (hE : MeasurableSet E) [Decidable E.Nonempty] :
    (single hE).parts = if E.Nonempty then {E} else ∅ := by
  ext A; split_ifs with h <;> simp [mem_parts_single_iff, h]

/-- When `E.Nonempty`, `(single hE).parts` is the singleton `{E}`. -/
theorem parts_single_of_nonempty (hE : MeasurableSet E) (h : E.Nonempty) :
    (single hE).parts = {E} := by ext A; simp [mem_parts_single_iff, h]

/-- Binary measurable partition of `E` cut by measurable `A`: nonempty cells among `E ∩ A`,
`E \ A`. -/
def binary (hE : MeasurableSet E) {A : Set S} (hA : MeasurableSet A) :
    CountableMeasPartition E where
  parts := {C : Set S | (C = E ∩ A ∨ C = E \ A) ∧ C.Nonempty}
  countable_parts := ((finite_singleton (E ∩ A)).insert (E \ A)).countable.mono fun _ hC ↦ by
    rcases hC.1 with rfl | rfl <;> simp
  measurableSet_of_mem := fun _ hC ↦ by
    rcases hC.1 with rfl | rfl; exacts [hE.inter hA, hE.diff hA]
  nonempty_of_mem := fun _ hC ↦ hC.2
  pairwiseDisjoint := fun _ hC₁ _ hC₂ hne ↦ by
    rcases hC₁.1 with rfl | rfl <;> rcases hC₂.1 with rfl | rfl
    · exact False.elim (hne rfl)
    · exact disjoint_sdiff_self_right.mono inf_le_right le_rfl
    · exact disjoint_sdiff_self_left.mono le_rfl inf_le_right
    · exact False.elim (hne rfl)
  sUnion_eq := Set.ext fun x ↦ ⟨by rintro ⟨_, ⟨rfl | rfl, -⟩, hx⟩ <;> exact hx.1, fun hx ↦ by
    by_cases hxA : x ∈ A
    · exact ⟨E ∩ A, ⟨Or.inl rfl, ⟨x, hx, hxA⟩⟩, hx, hxA⟩
    · exact ⟨E \ A, ⟨Or.inr rfl, ⟨x, hx, hxA⟩⟩, hx, hxA⟩⟩

/-- Set-comprehension formula for `(binary hE hA).parts`. -/
theorem parts_binary (hE : MeasurableSet E) {A : Set S} (hA : MeasurableSet A) :
    (binary hE hA).parts = {C : Set S | (C = E ∩ A ∨ C = E \ A) ∧ C.Nonempty} := by rfl

/-- Membership characterization for the cells of `binary hE hA`. -/
@[grind =] theorem mem_parts_binary_iff {C A : Set S} (hE : MeasurableSet E)
    (hA : MeasurableSet A) :
    C ∈ (binary hE hA).parts ↔ (C = E ∩ A ∨ C = E \ A) ∧ C.Nonempty := Iff.rfl

/-- Refinement `PartialOrder` on `CountableMeasPartition E`: `P ≤ P'` means `P'` refines `P`. -/
instance instPartialOrder : PartialOrder (CountableMeasPartition E) where
  le P P' := ∀ ⦃B : Set S⦄, B ∈ P'.parts → ∃ A ∈ P.parts, B ⊆ A
  le_refl _ B hB := ⟨B, hB, Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ _ hC :=
    let ⟨B, hB, hCB⟩ := h₂₃ hC; let ⟨A, hA, hBA⟩ := h₁₂ hB; ⟨A, hA, hCB.trans hBA⟩
  le_antisymm P P' h₁ h₂ := by
    have sub : ∀ {Q Q' : CountableMeasPartition E},
        (∀ ⦃B⦄, B ∈ Q'.parts → ∃ A ∈ Q.parts, B ⊆ A) →
        (∀ ⦃A⦄, A ∈ Q.parts → ∃ B ∈ Q'.parts, A ⊆ B) → Q'.parts ⊆ Q.parts := by
      intro Q Q' hQQ' hQ'Q B hB
      obtain ⟨A, hA, hBA⟩ := hQQ' hB
      obtain ⟨B', hB', hAB'⟩ := hQ'Q hA
      obtain ⟨x, hxB⟩ := Q'.nonempty_of_mem hB
      exact Subset.antisymm hBA (Q'.eq_of_mem_of_mem hB hB' hxB (hAB' (hBA hxB)) ▸ hAB') ▸ hA
    exact CountableMeasPartition.ext (Subset.antisymm (sub h₂ h₁) (sub h₁ h₂))

/-- Characterization of refinement `P ≤ P'` for countable measurable partitions. -/
theorem le_def {P P' : CountableMeasPartition E} :
    P ≤ P' ↔ ∀ ⦃B : Set S⦄, B ∈ P'.parts → ∃ A ∈ P.parts, B ⊆ A := Iff.rfl

/-- The one-cell partition `single hE` is the coarsest measurable partition of `E`. -/
theorem single_le (hE : MeasurableSet E) (P : CountableMeasPartition E) : single hE ≤ P :=
  fun _ hB ↦ ⟨E, (mem_parts_single_iff hE).mpr
    ⟨rfl, (P.nonempty_of_mem hB).mono (P.subset_of_mem hB)⟩, P.subset_of_mem hB⟩

/-- Common refinement of `P` and `P'`, formed by all nonempty intersections `A ∩ B`. -/
def commonRefinement (P P' : CountableMeasPartition E) : CountableMeasPartition E where
  parts := {C : Set S | ∃ A ∈ P.parts, ∃ B ∈ P'.parts, C = A ∩ B ∧ C.Nonempty}
  countable_parts := (P.countable_parts.image2 P'.countable_parts (· ∩ ·)).mono <| by
    rintro _ ⟨A, hA, B, hB, rfl, -⟩; exact mem_image2_of_mem hA hB
  measurableSet_of_mem := by
    rintro _ ⟨A, hA, B, hB, rfl, -⟩
    exact (P.measurableSet_of_mem hA).inter (P'.measurableSet_of_mem hB)
  nonempty_of_mem := by rintro _ ⟨_, -, _, -, -, hne⟩; exact hne
  pairwiseDisjoint := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl, -⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl, -⟩ hne
    by_contra h; obtain ⟨x, ⟨hxA₁, hxB₁⟩, hxA₂, hxB₂⟩ := not_disjoint_iff.mp h
    exact hne (congrArg₂ (· ∩ ·) (P.eq_of_mem_of_mem hA₁ hA₂ hxA₁ hxA₂)
      (P'.eq_of_mem_of_mem hB₁ hB₂ hxB₁ hxB₂))
  sUnion_eq := Set.ext fun x ↦ ⟨by
    rintro ⟨_, ⟨A, hA, _, -, rfl, -⟩, hx⟩; exact P.subset_of_mem hA hx.1,
    fun hx ↦ by
      obtain ⟨A, hA, hxA⟩ := P.exists_mem_of_mem hx
      obtain ⟨B, hB, hxB⟩ := P'.exists_mem_of_mem hx
      exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl, ⟨x, hxA, hxB⟩⟩, hxA, hxB⟩⟩

/-- Set-comprehension formula for `(P.commonRefinement P').parts`. -/
theorem parts_commonRefinement (P P' : CountableMeasPartition E) :
    (P.commonRefinement P').parts =
      {C : Set S | ∃ A ∈ P.parts, ∃ B ∈ P'.parts, C = A ∩ B ∧ C.Nonempty} := by rfl

/-- Membership characterization for the cells of `P.commonRefinement P'`. -/
@[grind =] theorem mem_parts_commonRefinement_iff {P P' : CountableMeasPartition E}
    {C : Set S} : C ∈ (P.commonRefinement P').parts ↔
      ∃ A ∈ P.parts, ∃ B ∈ P'.parts, C = A ∩ B ∧ C.Nonempty := Iff.rfl

/-- `SemilatticeSup` on `CountableMeasPartition E` given by `commonRefinement`. -/
instance instSemilatticeSup : SemilatticeSup (CountableMeasPartition E) where
  sup := commonRefinement
  le_sup_left _ _ := by rintro _ ⟨A, hA, _, -, rfl, -⟩; exact ⟨A, hA, inter_subset_left⟩
  le_sup_right _ _ := by rintro _ ⟨_, -, B, hB, rfl, -⟩; exact ⟨B, hB, inter_subset_right⟩
  sup_le _ _ Q h₁ h₂ C hC := by
    obtain ⟨A, hA, hCA⟩ := h₁ hC; obtain ⟨B, hB, hCB⟩ := h₂ hC
    exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl, (Q.nonempty_of_mem hC).mono (subset_inter hCA hCB)⟩,
      subset_inter hCA hCB⟩

/-- The supremum `P ⊔ P'` coincides with `P.commonRefinement P'`. -/
theorem sup_def (P P' : CountableMeasPartition E) : P ⊔ P' = P.commonRefinement P' := rfl

/-- Membership characterization for the cells of `P ⊔ P'`. -/
@[grind =] theorem mem_parts_sup_iff {P P' : CountableMeasPartition E} {C : Set S} :
    C ∈ (P ⊔ P').parts ↔ ∃ A ∈ P.parts, ∃ B ∈ P'.parts, C = A ∩ B ∧ C.Nonempty := Iff.rfl

/-- Induced partition of `(A : P.parts)` by all cells of `P'` contained in `A`. -/
def fiberPartition {P P' : CountableMeasPartition E} (h : P ≤ P') (A : P.parts) :
    CountableMeasPartition (A : Set S) where
  parts := {B ∈ P'.parts | B ⊆ (A : Set S)}
  countable_parts := P'.countable_parts.mono fun _ hB ↦ hB.1
  measurableSet_of_mem := fun _ hB ↦ P'.measurableSet_of_mem hB.1
  nonempty_of_mem := fun _ hB ↦ P'.nonempty_of_mem hB.1
  pairwiseDisjoint := fun _ hB₁ _ hB₂ hne ↦ P'.pairwiseDisjoint hB₁.1 hB₂.1 hne
  sUnion_eq := Set.ext fun x ↦ ⟨by rintro ⟨_, ⟨-, hBA⟩, hxB⟩; exact hBA hxB, fun hxA ↦ by
    obtain ⟨B, hB, hxB⟩ := P'.exists_mem_of_mem (P.subset_of_mem A.2 hxA)
    obtain ⟨A', hA', hBA'⟩ := h hB
    exact ⟨B, ⟨hB, P.eq_of_mem_of_mem A.2 hA' hxA (hBA' hxB) ▸ hBA'⟩, hxB⟩⟩

/-- Set-comprehension formula for `(fiberPartition h A).parts`. -/
theorem parts_fiberPartition {P P' : CountableMeasPartition E} (h : P ≤ P') (A : P.parts) :
    (fiberPartition h A).parts = {B ∈ P'.parts | B ⊆ (A : Set S)} := by rfl

/-- Membership characterization for the cells of `fiberPartition h A`. -/
@[grind =] theorem mem_parts_fiberPartition_iff {P P' : CountableMeasPartition E}
    (h : P ≤ P') (A : P.parts) {B : Set S} :
    B ∈ (fiberPartition h A).parts ↔ B ∈ P'.parts ∧ B ⊆ (A : Set S) := Iff.rfl

/-- Canonical equivalence decomposing `P'.parts` across the fiber partitions over `A : P.parts`. -/
noncomputable def fiberEquivOfLe {P P' : CountableMeasPartition E} (h : P ≤ P') :
    (Σ A : P.parts, (fiberPartition h A).parts) ≃ P'.parts :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, p.2.2.1⟩) ⟨by
    rintro ⟨A₁, ⟨B₁, hB₁, hsub₁⟩⟩ ⟨A₂, ⟨_, _, hsub₂⟩⟩ heq
    cases congrArg Subtype.val heq
    obtain ⟨x, hx⟩ := P'.nonempty_of_mem hB₁
    cases Subtype.ext (P.eq_of_mem_of_mem A₁.2 A₂.2 (hsub₁ hx) (hsub₂ hx))
    rfl, by
    rintro ⟨B, hB⟩; obtain ⟨A, hA, hBA⟩ := h hB; exact ⟨⟨⟨A, hA⟩, ⟨B, hB, hBA⟩⟩, rfl⟩⟩

/-- Forward coercion value of `fiberEquivOfLe`. -/
@[simp, grind =] theorem coe_fiberEquivOfLe_apply {P P' : CountableMeasPartition E} (h : P ≤ P')
    (p : Σ A : P.parts, (fiberPartition h A).parts) :
    (fiberEquivOfLe h p : Set S) = (p.2 : Set S) := by rfl

/-- Inverse second-component coercion value of `fiberEquivOfLe`. -/
@[simp, grind =] theorem coe_snd_fiberEquivOfLe_symm_apply {P P' : CountableMeasPartition E}
    (h : P ≤ P') (B : P'.parts) : (((fiberEquivOfLe h).symm B).2 : Set S) = (B : Set S) :=
  congrArg Subtype.val ((fiberEquivOfLe h).apply_symm_apply B)

/-- Restriction of a countable measurable partition `P` of `E` to `E ∩ A` for measurable `A`. -/
def restrict (P : CountableMeasPartition E) {A : Set S} (hA : MeasurableSet A) :
    CountableMeasPartition (E ∩ A) where
  parts := {C : Set S | ∃ B ∈ P.parts, C = B ∩ A ∧ C.Nonempty}
  countable_parts := (P.countable_parts.image (· ∩ A)).mono <| by
    rintro _ ⟨B, hB, rfl, -⟩; exact mem_image_of_mem (· ∩ A) hB
  measurableSet_of_mem := by rintro _ ⟨B, hB, rfl, -⟩; exact (P.measurableSet_of_mem hB).inter hA
  nonempty_of_mem := by rintro _ ⟨_, -, -, hne⟩; exact hne
  pairwiseDisjoint := by
    rintro _ ⟨B₁, hB₁, rfl, -⟩ _ ⟨B₂, hB₂, rfl, -⟩ hne
    exact (P.pairwiseDisjoint hB₁ hB₂ fun h ↦ hne (congrArg (· ∩ A) h)).mono
      inter_subset_left inter_subset_left
  sUnion_eq := Set.ext fun x ↦ ⟨by
    rintro ⟨_, ⟨B, hB, rfl, -⟩, hxB, hxA⟩; exact ⟨P.subset_of_mem hB hxB, hxA⟩,
    fun ⟨hxE, hxA⟩ ↦ by
      obtain ⟨B, hB, hxB⟩ := P.exists_mem_of_mem hxE
      exact ⟨B ∩ A, ⟨B, hB, rfl, ⟨x, hxB, hxA⟩⟩, hxB, hxA⟩⟩

/-- Set-comprehension formula for `(P.restrict hA).parts`. -/
theorem parts_restrict (P : CountableMeasPartition E) {A : Set S} (hA : MeasurableSet A) :
    (P.restrict hA).parts = {C : Set S | ∃ B ∈ P.parts, C = B ∩ A ∧ C.Nonempty} := by rfl

/-- Membership characterization for the cells of `P.restrict hA`. -/
@[grind =] theorem mem_parts_restrict_iff (P : CountableMeasPartition E) {A C : Set S}
    (hA : MeasurableSet A) :
    C ∈ (P.restrict hA).parts ↔ ∃ B ∈ P.parts, C = B ∩ A ∧ C.Nonempty := Iff.rfl

/-- Restriction of countable measurable partitions is monotone with respect to refinement. -/
@[gcongr] theorem restrict_mono {P P' : CountableMeasPartition E} (h : P ≤ P') {A : Set S}
    (hA : MeasurableSet A) : P.restrict hA ≤ P'.restrict hA := by
  rintro _ ⟨B', hB', rfl, hne⟩
  obtain ⟨B, hB, hB'B⟩ := h hB'
  exact ⟨B ∩ A, ⟨B, hB, rfl, hne.mono (inter_subset_inter_left A hB'B)⟩,
    inter_subset_inter_left A hB'B⟩

/-- Restriction of `P` to a measurable subset `A ⊆ E`. -/
def restrictOfSubset (P : CountableMeasPartition E) {A : Set S} (hA : MeasurableSet A)
    (hAE : A ⊆ E) : CountableMeasPartition A :=
  (P.restrict hA).cast (inter_eq_self_of_subset_right hAE)

/-- Membership characterization for the cells of `P.restrictOfSubset hA hAE`. -/
@[grind =] theorem mem_parts_restrictOfSubset_iff (P : CountableMeasPartition E)
    {A C : Set S} (hA : MeasurableSet A) (hAE : A ⊆ E) :
    C ∈ (P.restrictOfSubset hA hAE).parts ↔ ∃ B ∈ P.parts, C = B ∩ A ∧ C.Nonempty := Iff.rfl

/-- Countable measurable partitions of disjoint sets have disjoint cell collections. -/
theorem disjoint_parts_of_disjoint {A B : Set S} (hAB : Disjoint A B)
    (PA : CountableMeasPartition A) (PB : CountableMeasPartition B) :
    Disjoint PA.parts PB.parts := by
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  rintro C ⟨hCA, hCB⟩; obtain ⟨x, hx⟩ := PA.nonempty_of_mem hCA
  exact disjoint_left.mp hAB (PA.subset_of_mem hCA hx) (PB.subset_of_mem hCB hx)

/-- Disjoint union of countable measurable partitions `PA` of `A` and `PB` of `B`. -/
def disjointUnion {A B : Set S} (hAB : Disjoint A B)
    (PA : CountableMeasPartition A) (PB : CountableMeasPartition B) :
    CountableMeasPartition (A ∪ B) where
  parts := PA.parts ∪ PB.parts
  countable_parts := PA.countable_parts.union PB.countable_parts
  measurableSet_of_mem := fun _ hC ↦ hC.elim (PA.measurableSet_of_mem ·) (PB.measurableSet_of_mem ·)
  nonempty_of_mem := fun _ hC ↦ hC.elim (PA.nonempty_of_mem ·) (PB.nonempty_of_mem ·)
  pairwiseDisjoint := fun _ hC₁ _ hC₂ hne ↦ by
    rcases hC₁ with h₁ | h₁ <;> rcases hC₂ with h₂ | h₂
    · exact PA.pairwiseDisjoint h₁ h₂ hne
    · exact hAB.mono (PA.subset_of_mem h₁) (PB.subset_of_mem h₂)
    · exact hAB.symm.mono (PB.subset_of_mem h₁) (PA.subset_of_mem h₂)
    · exact PB.pairwiseDisjoint h₁ h₂ hne
  sUnion_eq := by rw [sUnion_union, PA.sUnion_eq, PB.sUnion_eq]

section DisjointUnion
variable {A B : Set S} (hAB : Disjoint A B)
  (PA : CountableMeasPartition A) (PB : CountableMeasPartition B)

/-- Union formula for `(disjointUnion hAB PA PB).parts`. -/
theorem parts_disjointUnion : (disjointUnion hAB PA PB).parts = PA.parts ∪ PB.parts := by rfl

/-- Membership characterization for the cells of `disjointUnion hAB PA PB`. -/
@[simp, grind =] theorem mem_parts_disjointUnion_iff {C : Set S} :
    C ∈ (disjointUnion hAB PA PB).parts ↔ C ∈ PA.parts ∨ C ∈ PB.parts := Iff.rfl

/-- Canonical sum equivalence decomposing the cells of `disjointUnion hAB PA PB`. -/
noncomputable def disjointUnionPartsEquiv : PA.parts ⊕ PB.parts ≃ (disjointUnion hAB PA PB).parts :=
  Equiv.ofBijective
    (Sum.elim (fun C : PA.parts ↦ (⟨C.1, Or.inl C.2⟩ : (disjointUnion hAB PA PB).parts))
      (fun C : PB.parts ↦ ⟨C.1, Or.inr C.2⟩)) ⟨by
    have hdisj := disjoint_left.mp (disjoint_parts_of_disjoint hAB PA PB)
    rintro (C₁ | C₁) (C₂ | C₂) heq <;>
      have hval := congrArg (Subtype.val : (disjointUnion hAB PA PB).parts → Set S) heq
    · exact congrArg Sum.inl (Subtype.ext hval)
    · exact False.elim (hdisj C₁.2 (hval.symm ▸ C₂.2))
    · exact False.elim (hdisj (hval ▸ C₂.2) C₁.2)
    · exact congrArg Sum.inr (Subtype.ext hval), by
    rintro ⟨C, hCA | hCB⟩; exacts [⟨Sum.inl ⟨C, hCA⟩, rfl⟩, ⟨Sum.inr ⟨C, hCB⟩, rfl⟩]⟩

/-- Left-summand coercion value of `disjointUnionPartsEquiv`. -/
@[simp, grind =] theorem coe_disjointUnionPartsEquiv_inl (C : PA.parts) :
    (disjointUnionPartsEquiv hAB PA PB (Sum.inl C) : Set S) = (C : Set S) := by rfl

/-- Right-summand coercion value of `disjointUnionPartsEquiv`. -/
@[simp, grind =] theorem coe_disjointUnionPartsEquiv_inr (C : PB.parts) :
    (disjointUnionPartsEquiv hAB PA PB (Sum.inr C) : Set S) = (C : Set S) := by rfl

end DisjointUnion

section SigmaGlue
variable (P : CountableMeasPartition E) (Q : ∀ A : P.parts, CountableMeasPartition (A : Set S))

/-- Countable `Σ`-gluing of a family of countable measurable partitions `Q A` over `A : P.parts`. -/
def sigmaGlue : CountableMeasPartition E where
  parts := {C : Set S | ∃ A : P.parts, C ∈ (Q A).parts}
  countable_parts := (countable_iUnion fun A ↦ (Q A).countable_parts).mono
    fun _ ⟨A, hC⟩ ↦ mem_iUnion.mpr ⟨A, hC⟩
  measurableSet_of_mem := by rintro _ ⟨A, hC⟩; exact (Q A).measurableSet_of_mem hC
  nonempty_of_mem := by rintro _ ⟨A, hC⟩; exact (Q A).nonempty_of_mem hC
  pairwiseDisjoint := by
    rintro _ ⟨A₁, hC₁⟩ _ ⟨A₂, hC₂⟩ hne
    by_cases hA : A₁ = A₂
    · subst hA; exact (Q A₁).pairwiseDisjoint hC₁ hC₂ hne
    · exact (P.pairwiseDisjoint A₁.2 A₂.2 (Subtype.coe_ne_coe.mpr hA)).mono
        ((Q A₁).subset_of_mem hC₁) ((Q A₂).subset_of_mem hC₂)
  sUnion_eq := Set.ext fun x ↦ ⟨by
    rintro ⟨_, ⟨A, hC⟩, hxC⟩; exact P.subset_of_mem A.2 ((Q A).subset_of_mem hC hxC),
    fun hxE ↦ by
      obtain ⟨A, hA, hxA⟩ := P.exists_mem_of_mem hxE
      obtain ⟨C, hC, hxC⟩ := (Q ⟨A, hA⟩).exists_mem_of_mem hxA
      exact ⟨C, ⟨⟨A, hA⟩, hC⟩, hxC⟩⟩

/-- Set-comprehension formula for `(sigmaGlue P Q).parts`. -/
theorem parts_sigmaGlue : (sigmaGlue P Q).parts = {C : Set S | ∃ A : P.parts, C ∈ (Q A).parts} :=
  by rfl

/-- Membership characterization for the cells of `sigmaGlue P Q`. -/
@[grind =] theorem mem_parts_sigmaGlue_iff {C : Set S} :
    C ∈ (sigmaGlue P Q).parts ↔ ∃ A : P.parts, C ∈ (Q A).parts := Iff.rfl

/-- `sigmaGlue P Q` refines the base partition `P`. -/
theorem le_sigmaGlue : P ≤ sigmaGlue P Q := by
  rintro _ ⟨A, hC⟩; exact ⟨(A : Set S), A.2, (Q A).subset_of_mem hC⟩

/-- Canonical `Σ`-type equivalence between `(Σ A : P.parts, (Q A).parts)` and
`(sigmaGlue P Q).parts`. -/
noncomputable def sigmaGluePartsEquiv : (Σ A : P.parts, (Q A).parts) ≃ (sigmaGlue P Q).parts :=
  Equiv.ofBijective (fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩) ⟨by
    rintro ⟨A₁, ⟨_, hC₁⟩⟩ ⟨A₂, ⟨_, hC₂⟩⟩ heq
    cases congrArg Subtype.val heq
    obtain ⟨x, hx⟩ := (Q A₁).nonempty_of_mem hC₁
    cases Subtype.ext
      (P.eq_of_mem_of_mem A₁.2 A₂.2 ((Q A₁).subset_of_mem hC₁ hx) ((Q A₂).subset_of_mem hC₂ hx))
    rfl, by rintro ⟨C, ⟨A, hC⟩⟩; exact ⟨⟨A, ⟨C, hC⟩⟩, rfl⟩⟩

/-- Forward coercion value of `sigmaGluePartsEquiv`. -/
@[simp, grind =] theorem coe_sigmaGluePartsEquiv_apply (p : Σ A : P.parts, (Q A).parts) :
    (sigmaGluePartsEquiv P Q p : Set S) = (p.2 : Set S) := by rfl

/-- Inverse second-component coercion value of `sigmaGluePartsEquiv`. -/
@[simp, grind =] theorem coe_snd_sigmaGluePartsEquiv_symm_apply (C : (sigmaGlue P Q).parts) :
    (((sigmaGluePartsEquiv P Q).symm C).2 : Set S) = (C : Set S) :=
  congrArg Subtype.val ((sigmaGluePartsEquiv P Q).apply_symm_apply C)

end SigmaGlue

/-- Cellwise refinement `Q₀ A ≤ Q A` induces refinement `sigmaGlue P Q₀ ≤ sigmaGlue P Q`. -/
@[gcongr] theorem sigmaGlue_mono (P : CountableMeasPartition E)
    {Q₀ Q : ∀ A : P.parts, CountableMeasPartition (A : Set S)}
    (h : ∀ A : P.parts, Q₀ A ≤ Q A) : sigmaGlue P Q₀ ≤ sigmaGlue P Q := by
  rintro _ ⟨A, hC⟩; obtain ⟨B, hB, hCB⟩ := h A hC; exact ⟨B, ⟨A, hB⟩, hCB⟩

/-- A tagging of `P` selects a representative `t A ∈ A` in each cell `A : P.parts`. -/
@[expose] def IsTagging (P : CountableMeasPartition E) (t : P.parts → S) : Prop :=
  ∀ A : P.parts, t A ∈ (A : Set S)

/-- Unfolding characterization of `CountableMeasPartition.IsTagging`. -/
theorem isTagging_def (P : CountableMeasPartition E) (t : P.parts → S) :
    P.IsTagging t ↔ ∀ A : P.parts, t A ∈ (A : Set S) := Iff.rfl

/-- Every countable measurable partition admits a tagging. -/
theorem exists_isTagging (P : CountableMeasPartition E) : ∃ t : P.parts → S, P.IsTagging t :=
  ⟨fun A ↦ (P.nonempty_of_mem A.2).some, fun A ↦ (P.nonempty_of_mem A.2).some_mem⟩

section DisjointUnionTagging
variable {A B : Set S} (hAB : Disjoint A B)
  {PA : CountableMeasPartition A} {PB : CountableMeasPartition B}

/-- Combined tagging on `disjointUnion hAB PA PB` transported along `disjointUnionPartsEquiv`. -/
noncomputable def disjointUnionTagging (tA : PA.parts → S) (tB : PB.parts → S) :
    (disjointUnion hAB PA PB).parts → S :=
  Sum.elim tA tB ∘ (disjointUnionPartsEquiv hAB PA PB).symm

/-- Evaluation of `disjointUnionTagging` on left-component cells. -/
@[simp, grind =] theorem disjointUnionTagging_apply_inl
    (tA : PA.parts → S) (tB : PB.parts → S) (C : PA.parts) :
    disjointUnionTagging hAB tA tB (disjointUnionPartsEquiv hAB PA PB (Sum.inl C)) = tA C := by
  simp [disjointUnionTagging]

/-- Evaluation of `disjointUnionTagging` on right-component cells. -/
@[simp, grind =] theorem disjointUnionTagging_apply_inr
    (tA : PA.parts → S) (tB : PB.parts → S) (C : PB.parts) :
    disjointUnionTagging hAB tA tB (disjointUnionPartsEquiv hAB PA PB (Sum.inr C)) = tB C := by
  simp [disjointUnionTagging]

/-- Combining taggings on disjoint partitions yields a tagging of `disjointUnion`. -/
theorem IsTagging.disjointUnion {tA : PA.parts → S} {tB : PB.parts → S}
    (htA : PA.IsTagging tA) (htB : PB.IsTagging tB) :
    (CountableMeasPartition.disjointUnion hAB PA PB).IsTagging
      (disjointUnionTagging hAB tA tB) := fun C ↦ by
  obtain ⟨s, rfl⟩ := (disjointUnionPartsEquiv hAB PA PB).surjective C
  rcases s with CA | CB <;> [simpa using htA CA; simpa using htB CB]

end DisjointUnionTagging

/-- Glued tagging on `sigmaGlue P Q` transported along `sigmaGluePartsEquiv`. -/
noncomputable def sigmaGlueTagging (P : CountableMeasPartition E)
    (Q : ∀ A : P.parts, CountableMeasPartition (A : Set S))
    (t : ∀ A : P.parts, (Q A).parts → S) : (sigmaGlue P Q).parts → S :=
  (fun p ↦ t p.1 p.2) ∘ (sigmaGluePartsEquiv P Q).symm

/-- Evaluation of `sigmaGlueTagging` along `sigmaGluePartsEquiv`. -/
@[simp, grind =] theorem sigmaGlueTagging_apply_equiv (P : CountableMeasPartition E)
    (Q : ∀ A : P.parts, CountableMeasPartition (A : Set S))
    (t : ∀ A : P.parts, (Q A).parts → S) (A : P.parts) (C : (Q A).parts) :
    sigmaGlueTagging P Q t (sigmaGluePartsEquiv P Q ⟨A, C⟩) = t A C := by
  change (fun p : Σ A : P.parts, (Q A).parts ↦ t p.1 p.2)
    ((sigmaGluePartsEquiv P Q).symm (sigmaGluePartsEquiv P Q ⟨A, C⟩)) = t A C
  rw [Equiv.symm_apply_apply]

/-- Combining cellwise taggings across `Q A` yields a tagging of `sigmaGlue P Q`. -/
theorem IsTagging.sigmaGlue {P : CountableMeasPartition E}
    {Q : ∀ A : P.parts, CountableMeasPartition (A : Set S)}
    {t : ∀ A : P.parts, (Q A).parts → S} (ht : ∀ A : P.parts, (Q A).IsTagging (t A)) :
    (CountableMeasPartition.sigmaGlue P Q).IsTagging (sigmaGlueTagging P Q t) := fun C ↦ by
  obtain ⟨⟨A, B⟩, rfl⟩ := (sigmaGluePartsEquiv P Q).surjective C; simpa using ht A B

end CountableMeasPartition

/-! ### 2. Finite Measurable Partitions -/

/-- A finite measurable partition of `E : Set S`: a `Finset` of pairwise-disjoint nonempty
measurable subsets of `S` whose supremum `parts.sup id` equals `E`. -/
@[ext]
structure FinMeasPartition {S : Type*} [MeasurableSpace S] (E : Set S) where
  /-- The finite collection of partition cells. -/
  parts : Finset (Set S)
  /-- Measurability of every cell in `parts`. -/
  measurableSet_of_mem : ∀ ⦃A : Set S⦄, A ∈ parts → MeasurableSet A
  /-- Nonemptiness of every cell in `parts`. -/
  nonempty_of_mem : ∀ ⦃A : Set S⦄, A ∈ parts → A.Nonempty
  /-- Pairwise disjointness of distinct cells in `parts`. -/
  pairwiseDisjoint : (parts : Set (Set S)).PairwiseDisjoint id
  /-- The union `parts.sup id` of all cells in `parts` equals `E`. -/
  biUnion_eq : parts.sup id = E

namespace FinMeasPartition
variable {S : Type*} [MeasurableSpace S] {E E' : Set S}

/-- Every cell `(A : P.parts)` of a finite measurable partition is measurable. -/
@[simp, measurability] theorem measurableSet_coe (P : FinMeasPartition E) (A : P.parts) :
    MeasurableSet (A : Set S) := P.measurableSet_of_mem A.2

/-- Embed a finite measurable partition into `CountableMeasPartition E`. -/
@[expose] def toCountable (P : FinMeasPartition E) : CountableMeasPartition E :=
  ⟨P.parts, P.parts.countable_toSet, P.measurableSet_of_mem, P.nonempty_of_mem,
    P.pairwiseDisjoint, (Finset.sup_id_set_eq_sUnion P.parts).symm.trans P.biUnion_eq⟩

/-- Underlying cell set of `P.toCountable` as the coercion of `P.parts`. -/
theorem parts_toCountable (P : FinMeasPartition E) :
    P.toCountable.parts = (P.parts : Set (Set S)) := rfl

/-- Membership characterization for the cells of `P.toCountable`. -/
@[simp, grind =] theorem mem_parts_toCountable_iff (P : FinMeasPartition E) {A : Set S} :
    A ∈ P.toCountable.parts ↔ A ∈ P.parts := Finset.mem_coe

/-- The embedding `FinMeasPartition.toCountable` is injective. -/
theorem toCountable_injective :
    Function.Injective (toCountable : FinMeasPartition E → CountableMeasPartition E) :=
  fun _ _ h ↦ FinMeasPartition.ext (Finset.coe_inj.mp (congrArg CountableMeasPartition.parts h))

/-- Canonical equivalence between the subtype of `P.parts` and `P.toCountable.parts`. -/
@[expose] def toCountablePartsEquiv (P : FinMeasPartition E) : P.parts ≃ P.toCountable.parts :=
  ⟨fun A ↦ ⟨A.1, A.2⟩, fun A ↦ ⟨A.1, A.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward coercion value of `toCountablePartsEquiv`. -/
@[simp, grind =] theorem coe_toCountablePartsEquiv_apply (P : FinMeasPartition E) (A : P.parts) :
    (P.toCountablePartsEquiv A : Set S) = (A : Set S) := rfl

/-- Inverse coercion value of `toCountablePartsEquiv`. -/
@[simp, grind =] theorem coe_toCountablePartsEquiv_symm_apply (P : FinMeasPartition E)
    (A : P.toCountable.parts) : (P.toCountablePartsEquiv.symm A : Set S) = (A : Set S) := rfl

/-- Every cell of `P` is contained in `E`. -/
theorem subset_of_mem (P : FinMeasPartition E) {A : Set S} (hA : A ∈ P.parts) : A ⊆ E :=
  P.toCountable.subset_of_mem hA

/-- The empty set never belongs to `P.parts`. -/
@[simp] theorem empty_notMem (P : FinMeasPartition E) : ∅ ∉ P.parts := P.toCountable.empty_notMem

/-- Two cells of `P` that are not disjoint must be equal. -/
theorem eq_of_mem_of_not_disjoint (P : FinMeasPartition E) {A B : Set S}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (h : ¬ Disjoint A B) : A = B :=
  P.toCountable.eq_of_mem_of_not_disjoint hA hB h

/-- Reindex the ambient set of a finite measurable partition along `E = E'`. -/
@[expose] def cast (h : E = E') (P : FinMeasPartition E) : FinMeasPartition E' :=
  ⟨P.parts, P.measurableSet_of_mem, P.nonempty_of_mem, P.pairwiseDisjoint, P.biUnion_eq.trans h⟩

/-- Reindexing along `E = E'` preserves the cell finset `parts`. -/
@[simp, grind =] theorem parts_cast (h : E = E') (P : FinMeasPartition E) :
    (P.cast h).parts = P.parts := rfl

/-- Promote a `CountableMeasPartition E` with `Finset`-realized cell collection `s`. -/
def ofCountableParts (Q : CountableMeasPartition E) (s : Finset (Set S))
    (hs : (s : Set (Set S)) = Q.parts) : FinMeasPartition E :=
  ⟨s, fun _ hA ↦ Q.measurableSet_of_mem (hs ▸ Finset.mem_coe.mpr hA),
    fun _ hA ↦ Q.nonempty_of_mem (hs ▸ Finset.mem_coe.mpr hA), hs.symm ▸ Q.pairwiseDisjoint,
    by rw [Finset.sup_id_set_eq_sUnion, hs, Q.sUnion_eq]⟩

/-- Embedding `ofCountableParts Q s hs` via `toCountable` recovers `Q`. -/
@[simp] theorem toCountable_ofCountableParts (Q : CountableMeasPartition E) (s : Finset (Set S))
    (hs : (s : Set (Set S)) = Q.parts) : (ofCountableParts Q s hs).toCountable = Q :=
  CountableMeasPartition.ext hs

/-- Refinement `PartialOrder` on `FinMeasPartition E` induced by `toCountable`. -/
instance instPartialOrder : PartialOrder (FinMeasPartition E) where
  le P P' := P.toCountable ≤ P'.toCountable
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := toCountable_injective (le_antisymm h₁ h₂)

/-- Characterization of refinement `P ≤ P'` for finite measurable partitions. -/
theorem le_def {P P' : FinMeasPartition E} :
    P ≤ P' ↔ ∀ ⦃B : Set S⦄, B ∈ P'.parts → ∃ A ∈ P.parts, B ⊆ A := Iff.rfl

/-- `toCountable` reflects and preserves the refinement order. -/
@[simp, grind =] theorem toCountable_le_toCountable_iff {P P' : FinMeasPartition E} :
    P.toCountable ≤ P'.toCountable ↔ P ≤ P' := Iff.rfl

/-- Trivial one-cell finite measurable partition of `E`. -/
noncomputable def single (hE : MeasurableSet E) : FinMeasPartition E :=
  ofCountableParts (CountableMeasPartition.single hE)
    (by classical exact if E.Nonempty then {E} else ∅)
    (by classical ext A; split_ifs with h <;> simp [CountableMeasPartition.mem_parts_single_iff, h])

/-- `single hE` embeds to `CountableMeasPartition.single hE`. -/
@[simp] theorem toCountable_single (hE : MeasurableSet E) :
    (single hE).toCountable = CountableMeasPartition.single hE := toCountable_ofCountableParts _ _ _

/-- Membership characterization for the cells of `FinMeasPartition.single hE`. -/
@[grind =] theorem mem_parts_single_iff {A : Set S} (hE : MeasurableSet E) :
    A ∈ (single hE).parts ↔ A = E ∧ E.Nonempty := by
  rw [← mem_parts_toCountable_iff, toCountable_single,
    CountableMeasPartition.mem_parts_single_iff]

/-- `single hE` is the coarsest finite measurable partition of `E`. -/
theorem single_le (hE : MeasurableSet E) (P : FinMeasPartition E) : single hE ≤ P := by
  rw [← toCountable_le_toCountable_iff, toCountable_single]
  exact CountableMeasPartition.single_le hE P.toCountable

/-- Common refinement of two finite measurable partitions `P` and `P'`. -/
noncomputable def commonRefinement (P P' : FinMeasPartition E) : FinMeasPartition E :=
  ofCountableParts (P.toCountable.commonRefinement P'.toCountable)
    (by classical exact P.parts.sup fun A ↦ (P'.parts.image (A ∩ ·)).filter Set.Nonempty)
    (by
      classical
      ext C
      simp only [Finset.mem_coe, Finset.mem_sup, Finset.mem_filter, Finset.mem_image,
        CountableMeasPartition.mem_parts_commonRefinement_iff, mem_parts_toCountable_iff]
      exact ⟨fun ⟨A, hA, ⟨B, hB, hEq⟩, hne⟩ ↦ ⟨A, hA, B, hB, hEq.symm, hne⟩,
        fun ⟨A, hA, B, hB, hEq, hne⟩ ↦ ⟨A, hA, ⟨B, hB, hEq.symm⟩, hne⟩⟩)

/-- `commonRefinement` commutes with `toCountable`. -/
@[simp] theorem toCountable_commonRefinement (P P' : FinMeasPartition E) :
    (P.commonRefinement P').toCountable = P.toCountable.commonRefinement P'.toCountable :=
  toCountable_ofCountableParts _ _ _

/-- Membership characterization for the cells of `FinMeasPartition.commonRefinement P P'`. -/
@[grind =] theorem mem_parts_commonRefinement_iff {P P' : FinMeasPartition E} {C : Set S} :
    C ∈ (P.commonRefinement P').parts ↔
      ∃ A ∈ P.parts, ∃ B ∈ P'.parts, C = A ∩ B ∧ C.Nonempty := by
  rw [← mem_parts_toCountable_iff, toCountable_commonRefinement,
    CountableMeasPartition.mem_parts_commonRefinement_iff]
  simp only [mem_parts_toCountable_iff]

/-- `SemilatticeSup` on `FinMeasPartition E` given by `commonRefinement`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (FinMeasPartition E) where
  sup := commonRefinement
  le_sup_left _ _ := by
    rw [← toCountable_le_toCountable_iff, toCountable_commonRefinement]; exact le_sup_left
  le_sup_right _ _ := by
    rw [← toCountable_le_toCountable_iff, toCountable_commonRefinement]; exact le_sup_right
  sup_le _ _ _ h₁ h₂ := by
    rw [← toCountable_le_toCountable_iff, toCountable_commonRefinement]; exact sup_le h₁ h₂

/-- `toCountable` preserves binary suprema (`⊔`). -/
@[simp] theorem toCountable_sup (P P' : FinMeasPartition E) :
    (P ⊔ P').toCountable = P.toCountable ⊔ P'.toCountable := toCountable_commonRefinement P P'

/-- Membership characterization for the cells of `P ⊔ P'`. -/
@[grind =] theorem mem_parts_sup_iff {P P' : FinMeasPartition E} {C : Set S} :
    C ∈ (P ⊔ P').parts ↔ ∃ A ∈ P.parts, ∃ B ∈ P'.parts, C = A ∩ B ∧ C.Nonempty :=
  mem_parts_commonRefinement_iff

section DisjointUnion
variable {A B : Set S} (hAB : Disjoint A B) (PA : FinMeasPartition A) (PB : FinMeasPartition B)

/-- Disjoint union of finite measurable partitions `PA` of `A` and `PB` of `B`. -/
def disjointUnion : FinMeasPartition (A ∪ B) :=
  ofCountableParts (CountableMeasPartition.disjointUnion hAB PA.toCountable PB.toCountable)
    (PA.parts.disjUnion PB.parts (Finset.disjoint_coe.mp
      (CountableMeasPartition.disjoint_parts_of_disjoint hAB PA.toCountable PB.toCountable)))
    (Finset.coe_disjUnion _)

/-- `disjointUnion` commutes with `toCountable`. -/
@[simp] theorem toCountable_disjointUnion :
    (disjointUnion hAB PA PB).toCountable =
      CountableMeasPartition.disjointUnion hAB PA.toCountable PB.toCountable :=
  toCountable_ofCountableParts _ _ _

/-- Membership characterization for the cells of `FinMeasPartition.disjointUnion`. -/
@[simp, grind =] theorem mem_parts_disjointUnion_iff {C : Set S} :
    C ∈ (disjointUnion hAB PA PB).parts ↔ C ∈ PA.parts ∨ C ∈ PB.parts := by
  rw [← mem_parts_toCountable_iff, toCountable_disjointUnion,
    CountableMeasPartition.mem_parts_disjointUnion_iff, mem_parts_toCountable_iff,
    mem_parts_toCountable_iff]

/-- Sum equivalence decomposing `(disjointUnion hAB PA PB).parts` into `PA.parts ⊕ PB.parts`. -/
noncomputable def disjointUnionPartsEquiv : PA.parts ⊕ PB.parts ≃ (disjointUnion hAB PA PB).parts :=
  Equiv.ofBijective
    (Sum.elim (fun C : PA.parts ↦
        (⟨C.1, (mem_parts_disjointUnion_iff hAB PA PB).mpr (Or.inl C.2)⟩ :
          (disjointUnion hAB PA PB).parts))
      (fun C : PB.parts ↦ ⟨C.1, (mem_parts_disjointUnion_iff hAB PA PB).mpr (Or.inr C.2)⟩)) ⟨by
    have hdisj := disjoint_left.mp
      (CountableMeasPartition.disjoint_parts_of_disjoint hAB PA.toCountable PB.toCountable)
    rintro (C₁ | C₁) (C₂ | C₂) heq <;>
      have hval := congrArg (Subtype.val : (disjointUnion hAB PA PB).parts → Set S) heq
    · exact congrArg Sum.inl (Subtype.ext hval)
    · exact False.elim (hdisj C₁.2 (hval.symm ▸ C₂.2))
    · exact False.elim (hdisj (hval ▸ C₂.2) C₁.2)
    · exact congrArg Sum.inr (Subtype.ext hval), by
    rintro ⟨C, hC⟩
    rcases (mem_parts_disjointUnion_iff hAB PA PB).mp hC with hCA | hCB
    · exact ⟨Sum.inl ⟨C, hCA⟩, rfl⟩
    · exact ⟨Sum.inr ⟨C, hCB⟩, rfl⟩⟩

/-- Left-summand coercion value of `FinMeasPartition.disjointUnionPartsEquiv`. -/
@[simp, grind =] theorem coe_disjointUnionPartsEquiv_inl (C : PA.parts) :
    (disjointUnionPartsEquiv hAB PA PB (Sum.inl C) : Set S) = (C : Set S) := by rfl

/-- Right-summand coercion value of `FinMeasPartition.disjointUnionPartsEquiv`. -/
@[simp, grind =] theorem coe_disjointUnionPartsEquiv_inr (C : PB.parts) :
    (disjointUnionPartsEquiv hAB PA PB (Sum.inr C) : Set S) = (C : Set S) := by rfl

end DisjointUnion

/-- A tagging of a finite measurable partition `P` selects `t A ∈ A` for every `A : P.parts`. -/
@[expose] def IsTagging (P : FinMeasPartition E) (t : P.parts → S) : Prop :=
  ∀ A : P.parts, t A ∈ (A : Set S)

/-- Unfolding characterization of `FinMeasPartition.IsTagging`. -/
theorem isTagging_def (P : FinMeasPartition E) (t : P.parts → S) :
    P.IsTagging t ↔ ∀ A : P.parts, t A ∈ (A : Set S) := Iff.rfl

/-- Compatibility of `IsTagging` under the embedding `toCountable`. -/
@[simp, grind =] theorem isTagging_toCountable_iff (P : FinMeasPartition E)
    (t : P.toCountable.parts → S) :
    P.toCountable.IsTagging t ↔ P.IsTagging (t ∘ P.toCountablePartsEquiv) :=
  P.toCountablePartsEquiv.forall_congr_right.symm

/-- Every finite measurable partition admits a tagging. -/
theorem exists_isTagging (P : FinMeasPartition E) : ∃ t : P.parts → S, P.IsTagging t :=
  ⟨fun A ↦ (P.nonempty_of_mem A.2).some, fun A ↦ (P.nonempty_of_mem A.2).some_mem⟩

section CollapseComplement
variable (hE : MeasurableSet E) (P : CountableMeasPartition E) (F : Finset P.parts)

/-- Finite coarsening of `P` keeping `A ∈ F` and collapsing `E \ F.sup Subtype.val` if nonempty. -/
noncomputable def collapseComplement : FinMeasPartition E := by
  classical
  have hU : MeasurableSet (F.sup Subtype.val) := by
    induction F using Finset.induction_on with
    | empty => exact MeasurableSet.empty
    | insert A F' _ ih => rw [Finset.sup_insert]; exact (P.measurableSet_coe A).union ih
  let PF : FinMeasPartition (F.sup Subtype.val) :=
    ⟨F.image Subtype.val,
      fun _ hC ↦ let ⟨A, _, hEq⟩ := Finset.mem_image.mp hC; hEq ▸ P.measurableSet_coe A,
      fun _ hC ↦ let ⟨A, _, hEq⟩ := Finset.mem_image.mp hC; hEq ▸ P.nonempty_of_mem A.2,
      fun _ h₁ _ h₂ hne ↦ by
        obtain ⟨A₁, -, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨A₂, -, rfl⟩ := Finset.mem_image.mp h₂
        exact P.pairwiseDisjoint A₁.2 A₂.2 hne,
      by rw [Finset.sup_image, Function.id_comp]⟩
  exact (disjointUnion disjoint_sdiff_self_right PF (single (hE.diff hU))).cast
    (union_sdiff_cancel (Finset.sup_le fun A _ ↦ P.subset_of_mem A.2))

/-- Membership characterization for the cells of `collapseComplement hE P F`. -/
@[grind =] theorem mem_parts_collapseComplement_iff {C : Set S} :
    C ∈ (collapseComplement hE P F).parts ↔
      (∃ A ∈ F, C = (A : Set S)) ∨ (C = E \ F.sup Subtype.val ∧ C.Nonempty) := by
  classical
  dsimp only [collapseComplement]
  rw [parts_cast, mem_parts_disjointUnion_iff, Finset.mem_image, mem_parts_single_iff]
  exact ⟨by rintro (⟨A, hAF, rfl⟩ | ⟨rfl, hne⟩); exacts [Or.inl ⟨A, hAF, rfl⟩, Or.inr ⟨rfl, hne⟩],
    by rintro (⟨A, hAF, rfl⟩ | ⟨rfl, hne⟩); exacts [Or.inl ⟨A, hAF, rfl⟩, Or.inr ⟨rfl, hne⟩]⟩

/-- The collapsed complement `E \ F.sup Subtype.val` is a cell iff it is nonempty. -/
theorem diff_mem_parts_collapseComplement_iff :
    E \ F.sup Subtype.val ∈ (collapseComplement hE P F).parts ↔
      (E \ F.sup Subtype.val).Nonempty := by
  rw [mem_parts_collapseComplement_iff]; refine ⟨?_, fun hne ↦ Or.inr ⟨rfl, hne⟩⟩
  rintro (⟨A, hAF, hEq⟩ | ⟨-, hne⟩)
  · obtain ⟨x, hxA⟩ := P.nonempty_of_mem A.2
    exact False.elim ((hEq ▸ hxA : x ∈ E \ F.sup Subtype.val).2
      (Finset.le_sup (f := Subtype.val) hAF hxA))
  · exact hne

/-- Every countable measurable partition `P` refines `collapseComplement hE P F`. -/
theorem collapseComplement_toCountable_le : (collapseComplement hE P F).toCountable ≤ P := by
  classical
  intro B hB
  by_cases hBF : (⟨B, hB⟩ : P.parts) ∈ F
  · exact ⟨B, (mem_parts_collapseComplement_iff hE P F).mpr (Or.inl ⟨⟨B, hB⟩, hBF, rfl⟩),
      Subset.rfl⟩
  · have hsub : B ⊆ E \ F.sup Subtype.val := fun x hxB ↦ ⟨P.subset_of_mem hB hxB, fun hxU ↦ by
      rw [← Function.id_comp Subtype.val, ← Finset.sup_image, Finset.sup_id_set_eq_sUnion,
        mem_sUnion] at hxU
      obtain ⟨_, hmem, hxA⟩ := hxU
      obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      have hBA : (⟨B, hB⟩ : P.parts) = A := Subtype.ext (P.eq_of_mem_of_mem hB A.2 hxB hxA)
      exact hBF (hBA ▸ hAF)⟩
    exact ⟨E \ F.sup Subtype.val, (diff_mem_parts_collapseComplement_iff hE P F).mpr
      ((P.nonempty_of_mem hB).mono hsub), hsub⟩

end CollapseComplement
end FinMeasPartition

/-! ### 3. Sequential Measurable Partitions -/

/-- A sequential measurable partition of `E : Set S`: an `ℕ`-indexed pairwise-disjoint sequence of
(possibly empty) measurable subsets of `S` whose countable union equals `E`. -/
@[ext]
structure SeqMeasPartition {S : Type*} [MeasurableSpace S] (E : Set S) where
  /-- The `ℕ`-indexed sequence of measurable cells (empty cells permitted). -/
  seq : ℕ → Set S
  /-- Measurability of each cell `seq n`. -/
  measurableSet_seq : ∀ n : ℕ, MeasurableSet (seq n)
  /-- Pairwise disjointness of `seq m` and `seq n` for `m ≠ n`. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint seq)
  /-- The countable union `⋃ n, seq n` equals `E`. -/
  iUnion_eq : (⋃ n : ℕ, seq n) = E

namespace SeqMeasPartition
variable {S : Type*} [MeasurableSpace S] {E : Set S}

/-- Every sequential cell `Q.seq n` is measurable. -/
@[simp, measurability] theorem measurableSet_apply (Q : SeqMeasPartition E) (n : ℕ) :
    MeasurableSet (Q.seq n) := Q.measurableSet_seq n

/-- Every sequential cell `Q.seq n` is contained in `E`. -/
theorem seq_subset (Q : SeqMeasPartition E) (n : ℕ) : Q.seq n ⊆ E :=
  fun _ hx ↦ Q.iUnion_eq ▸ mem_iUnion.mpr ⟨n, hx⟩

/-- Two sequential cells that are not disjoint must have equal indices. -/
theorem eq_of_not_disjoint (Q : SeqMeasPartition E) {m n : ℕ}
    (h : ¬ Disjoint (Q.seq m) (Q.seq n)) : m = n := by
  by_contra hmn; exact h (Q.pairwiseDisjoint hmn)

/-- Convert `Q` into a `CountableMeasPartition E` by retaining its nonempty cells. -/
def toCountable (Q : SeqMeasPartition E) : CountableMeasPartition E where
  parts := {A : Set S | ∃ n : ℕ, Q.seq n = A ∧ A.Nonempty}
  countable_parts := (countable_range Q.seq).mono fun _ ⟨n, hn, _⟩ ↦ hn ▸ mem_range_self n
  measurableSet_of_mem := by rintro _ ⟨n, rfl, -⟩; exact Q.measurableSet_seq n
  nonempty_of_mem := by rintro _ ⟨_, -, hne⟩; exact hne
  pairwiseDisjoint := by
    rintro _ ⟨m, rfl, -⟩ _ ⟨n, rfl, -⟩ hne
    exact Q.pairwiseDisjoint fun hmn ↦ hne (congrArg Q.seq hmn)
  sUnion_eq := Set.ext fun x ↦ ⟨by rintro ⟨_, ⟨n, rfl, -⟩, hx⟩; exact Q.seq_subset n hx,
    fun hxE ↦ by
      rw [← Q.iUnion_eq, mem_iUnion] at hxE
      obtain ⟨n, hx⟩ := hxE; exact ⟨Q.seq n, ⟨n, rfl, ⟨x, hx⟩⟩, hx⟩⟩

/-- Set-comprehension formula for `Q.toCountable.parts`. -/
theorem parts_toCountable (Q : SeqMeasPartition E) :
    Q.toCountable.parts = {A : Set S | ∃ n : ℕ, Q.seq n = A ∧ A.Nonempty} := by rfl

/-- Membership characterization for the cells of `Q.toCountable`. -/
@[grind =] theorem mem_parts_toCountable_iff (Q : SeqMeasPartition E) {A : Set S} :
    A ∈ Q.toCountable.parts ↔ ∃ n : ℕ, Q.seq n = A ∧ A.Nonempty := Iff.rfl

/-- Every nonempty cell `Q.seq n` belongs to `Q.toCountable.parts`. -/
theorem seq_mem_parts_toCountable (Q : SeqMeasPartition E) {n : ℕ} (hn : (Q.seq n).Nonempty) :
    Q.seq n ∈ Q.toCountable.parts := ⟨n, rfl, hn⟩

/-- `Q` refines `P` if every nonempty cell `Q.seq n` is contained in some cell of `P`. -/
@[expose] def Refines (Q : SeqMeasPartition E) (P : CountableMeasPartition E) : Prop :=
  ∀ n : ℕ, (Q.seq n).Nonempty → ∃ A ∈ P.parts, Q.seq n ⊆ A

/-- Unfolding characterization of `SeqMeasPartition.Refines`. -/
theorem refines_def (Q : SeqMeasPartition E) (P : CountableMeasPartition E) :
    Q.Refines P ↔ ∀ n : ℕ, (Q.seq n).Nonempty → ∃ A ∈ P.parts, Q.seq n ⊆ A := Iff.rfl

/-- `Q.Refines P` holds if and only if `P ≤ Q.toCountable` in the refinement order. -/
@[simp, grind =] theorem refines_iff_le_toCountable {Q : SeqMeasPartition E}
    {P : CountableMeasPartition E} : Q.Refines P ↔ P ≤ Q.toCountable :=
  ⟨by rintro h _ ⟨n, rfl, hne⟩; exact h n hne, fun h n hn ↦ h (Q.seq_mem_parts_toCountable hn)⟩

/-- Equivalence between `{n : ℕ // (Q.seq n).Nonempty}` and `Q.toCountable.parts`. -/
noncomputable def nonemptyIndexEquiv (Q : SeqMeasPartition E) :
    {n : ℕ // (Q.seq n).Nonempty} ≃ Q.toCountable.parts :=
  Equiv.ofBijective (fun i ↦ ⟨Q.seq i.1, Q.seq_mem_parts_toCountable i.2⟩) ⟨by
    rintro ⟨m, ⟨x, hxm⟩⟩ ⟨n, _⟩ heq
    have hseq : Q.seq m = Q.seq n := congrArg Subtype.val heq
    exact Subtype.ext (Q.eq_of_not_disjoint (not_disjoint_iff.mpr ⟨x, hxm, hseq ▸ hxm⟩)), by
    rintro ⟨_, ⟨n, rfl, hne⟩⟩; exact ⟨⟨n, hne⟩, rfl⟩⟩

/-- Forward coercion value of `nonemptyIndexEquiv`. -/
@[simp, grind =] theorem coe_nonemptyIndexEquiv_apply (Q : SeqMeasPartition E)
    (i : {n : ℕ // (Q.seq n).Nonempty}) :
    (Q.nonemptyIndexEquiv i : Set S) = Q.seq i.1 := by rfl

/-- Inverse evaluation identity for `nonemptyIndexEquiv`. -/
@[simp, grind =] theorem seq_nonemptyIndexEquiv_symm_apply (Q : SeqMeasPartition E)
    (A : Q.toCountable.parts) : Q.seq (Q.nonemptyIndexEquiv.symm A).1 = (A : Set S) :=
  congrArg Subtype.val (Q.nonemptyIndexEquiv.apply_symm_apply A)

end SeqMeasPartition

/-- Every countable measurable partition is `Q.toCountable` for some `SeqMeasPartition E`. -/
theorem CountableMeasPartition.exists_seqMeasPartition {S : Type*} [MeasurableSpace S] {E : Set S}
    (P : CountableMeasPartition E) : ∃ Q : SeqMeasPartition E, Q.toCountable = P := by
  obtain ⟨e, he⟩ := exists_injective_nat P.parts
  have hfiber : ∀ A : P.parts, {x : S | ∃ B : P.parts, e B = e A ∧ x ∈ (B : Set S)} = A :=
    fun A ↦ Set.ext fun x ↦ ⟨fun ⟨B, hBA, hx⟩ ↦ he hBA ▸ hx, fun hx ↦ ⟨A, rfl, hx⟩⟩
  refine ⟨{
    seq := fun n ↦ {x : S | ∃ A : P.parts, e A = n ∧ x ∈ (A : Set S)}
    measurableSet_seq := fun n ↦ by
      by_cases hn : ∃ A : P.parts, e A = n
      · obtain ⟨A, rfl⟩ := hn; exact (hfiber A).symm ▸ P.measurableSet_coe A
      · convert MeasurableSet.empty using 1
        exact eq_empty_iff_forall_notMem.mpr fun _ ⟨A, hAn, _⟩ ↦ hn ⟨A, hAn⟩
    pairwiseDisjoint := fun _ _ hmn ↦ by
      rw [Function.onFun, disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x ⟨⟨A₁, rfl, hx₁⟩, ⟨A₂, rfl, hx₂⟩⟩
      exact hmn (congrArg e (Subtype.ext (P.eq_of_mem_of_mem A₁.2 A₂.2 hx₁ hx₂)))
    iUnion_eq := Set.ext fun x ↦ by
      rw [mem_iUnion]; exact ⟨fun ⟨_, A, _, hxA⟩ ↦ P.subset_of_mem A.2 hxA, fun hxE ↦
        let ⟨A, hA, hxA⟩ := P.exists_mem_of_mem hxE; ⟨e ⟨A, hA⟩, ⟨A, hA⟩, rfl, hxA⟩⟩ }, ?_⟩
  ext B; simp only [SeqMeasPartition.mem_parts_toCountable_iff]
  refine ⟨?_, fun hB ↦ ⟨e ⟨B, hB⟩, hfiber ⟨B, hB⟩, P.nonempty_of_mem hB⟩⟩
  rintro ⟨_, rfl, ⟨_, A, rfl, _⟩⟩; exact hfiber A ▸ A.2

namespace SeqMeasPartition
variable {S : Type*} [MeasurableSpace S] {E : Set S}

/-- A sequential tagging of `Q` assigns `s : ℕ → S` with `s n ∈ Q.seq n` when nonempty. -/
@[expose] def IsTagging (Q : SeqMeasPartition E) (s : ℕ → S) : Prop :=
  ∀ n, (Q.seq n).Nonempty → s n ∈ Q.seq n

/-- Unfolding characterization of `SeqMeasPartition.IsTagging`. -/
theorem isTagging_def (Q : SeqMeasPartition E) (s : ℕ → S) :
    Q.IsTagging s ↔ ∀ n : ℕ, (Q.seq n).Nonempty → s n ∈ Q.seq n := Iff.rfl

/-- Transport `s : ℕ → S` to `Q.toCountable.parts → S` via `nonemptyIndexEquiv`. -/
noncomputable def toCountableTagging (Q : SeqMeasPartition E) (s : ℕ → S) :
    Q.toCountable.parts → S := fun A ↦ s (Q.nonemptyIndexEquiv.symm A).1

/-- Evaluation of `toCountableTagging` along `nonemptyIndexEquiv`. -/
@[simp, grind =] theorem toCountableTagging_apply_nonemptyIndexEquiv (Q : SeqMeasPartition E)
    (s : ℕ → S) (i : {n : ℕ // (Q.seq n).Nonempty}) :
    Q.toCountableTagging s (Q.nonemptyIndexEquiv i) = s i.1 := by simp [toCountableTagging]

/-- A tagging of `Q` induces a tagging of `Q.toCountable`. -/
theorem IsTagging.toCountable {Q : SeqMeasPartition E} {s : ℕ → S} (hs : Q.IsTagging s) :
    Q.toCountable.IsTagging (Q.toCountableTagging s) := fun A ↦ by
  obtain ⟨i, rfl⟩ := Q.nonemptyIndexEquiv.surjective A; simpa using hs i.1 i.2

section OfCountableTagging
variable [Nonempty S] (Q : SeqMeasPartition E) (t : Q.toCountable.parts → S)

/-- Lift `t : Q.toCountable.parts → S` on `[Nonempty S]` to `ℕ → S`. -/
noncomputable def ofCountableTagging : ℕ → S := fun n ↦ by
  classical
  exact if hn : (Q.seq n).Nonempty then t (Q.nonemptyIndexEquiv ⟨n, hn⟩) else Classical.arbitrary S

/-- Value of `ofCountableTagging` on a nonempty cell `Q.seq n`. -/
@[simp] theorem ofCountableTagging_apply_of_nonempty {n : ℕ} (hn : (Q.seq n).Nonempty) :
    Q.ofCountableTagging t n = t (Q.nonemptyIndexEquiv ⟨n, hn⟩) := by
  classical simp [ofCountableTagging, hn]

/-- Round-trip identity `toCountableTagging ∘ ofCountableTagging = id`. -/
@[simp] theorem toCountableTagging_ofCountableTagging :
    Q.toCountableTagging (Q.ofCountableTagging t) = t := by
  ext A; obtain ⟨i, rfl⟩ := Q.nonemptyIndexEquiv.surjective A; simp [i.2]

/-- `ofCountableTagging t` is a sequential tagging iff `t` is a tagging of `Q.toCountable`. -/
@[simp, grind =] theorem isTagging_ofCountableTagging_iff :
    Q.IsTagging (Q.ofCountableTagging t) ↔ Q.toCountable.IsTagging t :=
  ⟨fun hs ↦ by simpa using hs.toCountable, fun ht n hn ↦ by
    rw [ofCountableTagging_apply_of_nonempty Q t hn]; exact ht (Q.nonemptyIndexEquiv ⟨n, hn⟩)⟩

/-- Every sequential measurable partition on `[Nonempty S]` admits a tagging. -/
theorem exists_isTagging : ∃ s : ℕ → S, Q.IsTagging s :=
  let ⟨t₀, ht₀⟩ := Q.toCountable.exists_isTagging
  ⟨Q.ofCountableTagging t₀, (Q.isTagging_ofCountableTagging_iff t₀).mpr ht₀⟩

end OfCountableTagging
end SeqMeasPartition

section Examples

/-- Discrete measurable space on `Bool` for local non-vacuity examples. -/
local instance instMeasurableSpaceBool : MeasurableSpace Bool := ⊤

/- Intended-domain non-vacuity checks on `Bool` (equipped with the discrete measurable space):
a nontrivial binary finite/countable partition `{ {true}, {false} }` of `Set.univ : Set Bool`,
its sequential realization, and taggings. -/
example : ∃ (P : FinMeasPartition (Set.univ : Set Bool)) (t : P.parts → Bool),
    ({true} : Set Bool) ∈ P.parts ∧ ({false} : Set Bool) ∈ P.parts ∧ P.IsTagging t := by
  have htrue : MeasurableSet ({true} : Set Bool) := trivial
  let P : FinMeasPartition (Set.univ : Set Bool) :=
    FinMeasPartition.ofCountableParts
      (CountableMeasPartition.binary MeasurableSet.univ htrue)
      {{true}, {false}} (by
        ext C
        rw [Finset.coe_insert, Finset.coe_singleton,
          CountableMeasPartition.mem_parts_binary_iff MeasurableSet.univ htrue, Set.univ_inter]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Set.singleton_nonempty true⟩
          · refine ⟨Or.inr ?_, Set.singleton_nonempty false⟩
            ext b; cases b <;> simp
        · rintro ⟨rfl | hdiff, -⟩
          · exact Or.inl rfl
          · refine Or.inr (hdiff.trans ?_)
            ext b; cases b <;> simp)
  obtain ⟨t, ht⟩ := P.exists_isTagging
  refine ⟨P, t, ?_, ?_, ht⟩ <;> simp [P, FinMeasPartition.ofCountableParts]

example : ∃ (Q : SeqMeasPartition (Set.univ : Set Bool)) (s : ℕ → Bool),
    Q.IsTagging s ∧ Q.toCountable.parts = {{true}, {false}} := by
  let Q : SeqMeasPartition (Set.univ : Set Bool) :=
    { seq := fun n ↦ match n with | 0 => {true} | 1 => {false} | _ + 2 => ∅
      measurableSet_seq := fun _ ↦ trivial
      pairwiseDisjoint := fun m n hmn ↦ by
        rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp at hmn ⊢
      iUnion_eq := by
        ext b
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        cases b
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩ }
  obtain ⟨s, hs⟩ := Q.exists_isTagging
  refine ⟨Q, s, hs, ?_⟩
  ext C
  rw [SeqMeasPartition.mem_parts_toCountable_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_ | _ | n, rfl, hne⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (Set.not_nonempty_empty hne)
  · rintro (rfl | rfl)
    · exact ⟨0, rfl, Set.singleton_nonempty true⟩
    · exact ⟨1, rfl, Set.singleton_nonempty false⟩

end Examples

end PaperLib.MeasureTheory
