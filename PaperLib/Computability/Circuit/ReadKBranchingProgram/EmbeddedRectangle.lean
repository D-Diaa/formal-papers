/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Computability.Communication.Discrepancy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Variable Tripartitions, Embedded Rectangles, and Discrepancy

This module formalizes balanced variable tripartitions, embedded combinatorial rectangles,
embedded discrepancy, slice-discrepancy upper bounds, and the Chebyshev segment-partition lemma
for bounded-read families of variable subsets. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Circuit.ReadKBranchingProgram.VariablePartition`: a balanced
  tripartition `(A, B, W)` of a finite coordinate set `ι` with `|A| = |B| = m`.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.EmbeddedRectangle`: an `m`-embedded
  combinatorial rectangle whose `W`-fibers are Cartesian products on `(A → Bool) × (B → Bool)`.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.IsEmbeddedRectangle`: predicate asserting
  that a subset of `ι → Bool` is realized by an `m`-embedded rectangle.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.IsConstOn`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.IsMonochromaticOn`: constant and
  monochromatic restrictions on subsets.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.rectBias`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.embeddedDiscrepancy`: signed bias under a
  discrete probability distribution and its supremum over `m`-embedded rectangles.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.sliceConditionalPMF`: conditional
  distribution on `(P.A → Bool) × (P.B → Bool)` given a `W`-assignment.

## Main results

* `PaperLib.Computability.Circuit.ReadKBranchingProgram.isEmbeddedRectangle_iff_cross_closed`:
  characterization of `m`-embedded rectangles via fiberwise coordinate-swap closure.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.rectBias_le_sum_discrepancy`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.rectBias_uniform_le_avg_discrepancy`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.rectBias_uniform_le_iSup_discrepancy`:
  slice-discrepancy upper bounds for general and uniform distributions.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.card_le_two_pow_mul_sum_discrepancy`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.card_le_two_pow_mul_embeddedDiscrepancy`:
  monochromatic measure and cardinality slice bounds.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.exists_variablePartition_avoiding`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.exists_variablePartition_avoiding_nat`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.exists_variablePartition_avoiding_div`:
  Chebyshev segment-partition lemmas avoiding intersections with both `A` and `B`.

## References

* A. Borodin, A. A. Razborov, and R. Smolensky, *On lower bounds for read-$k$-times branching
  programs*, Computational Complexity 3 (1993), 1–18, doi:10.1007/BF01200404.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics
  27, Springer, 2012, ISBN 978-3-642-24507-7, doi:10.1007/978-3-642-24508-4.

## Tags

branching programs, embedded rectangles, discrepancy, communication complexity, Chebyshev bound
-/

public section

namespace PaperLib.Computability.Circuit.ReadKBranchingProgram

/-! ### Section 1: Balanced Variable Tripartitions -/

/-- A balanced `m`-tripartition of a finite coordinate type `ι` consists of pairwise disjoint
blocks `A`, `B`, `W` covering `ι` with `A.card = m` and `B.card = m`. -/
@[ext]
structure VariablePartition (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  /-- First balanced coordinate block. -/
  A : Finset ι
  /-- Second balanced coordinate block. -/
  B : Finset ι
  /-- Remaining witness coordinate block. -/
  W : Finset ι
  /-- `A` and `B` are disjoint. -/
  disjoint_AB : Disjoint A B
  /-- `A` and `W` are disjoint. -/
  disjoint_AW : Disjoint A W
  /-- `B` and `W` are disjoint. -/
  disjoint_BW : Disjoint B W
  /-- `A`, `B`, and `W` cover the entire coordinate type `ι`. -/
  union_eq_univ : A ∪ B ∪ W = Finset.univ
  /-- Cardinality of `A` equals `m`. -/
  card_A : A.card = m
  /-- Cardinality of `B` equals `m`. -/
  card_B : B.card = m

namespace VariablePartition

section PartitionAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The cardinalities of `A`, `B`, and `W` sum to `Fintype.card ι`. -/
theorem two_mul_add_card_W (P : VariablePartition ι m) :
    2 * m + P.W.card = Fintype.card ι := by
  have hABW : Disjoint (P.A ∪ P.B) P.W :=
    Finset.disjoint_union_left.mpr ⟨P.disjoint_AW, P.disjoint_BW⟩
  have hcard : (P.A ∪ P.B ∪ P.W).card = P.A.card + P.B.card + P.W.card := by
    rw [Finset.card_union_of_disjoint hABW, Finset.card_union_of_disjoint P.disjoint_AB]
  rw [P.union_eq_univ, Finset.card_univ, P.card_A, P.card_B] at hcard
  omega

/-- Existence of a balanced `m`-tripartition forces `2 * m ≤ Fintype.card ι`. -/
theorem two_mul_le_card (P : VariablePartition ι m) : 2 * m ≤ Fintype.card ι := by
  have h := P.two_mul_add_card_W; omega

/-- The witness block `W` has cardinality `Fintype.card ι - 2 * m`. -/
theorem card_W (P : VariablePartition ι m) : P.W.card = Fintype.card ι - 2 * m := by
  have h := P.two_mul_add_card_W; omega

/-- Any coordinate outside `P.A` and `P.B` belongs to `P.W`. -/
theorem mem_W_of_notMem (P : VariablePartition ι m) {i : ι}
    (hA : i ∉ P.A) (hB : i ∉ P.B) : i ∈ P.W := by
  have hu : i ∈ P.A ∪ P.B ∪ P.W := P.union_eq_univ ▸ Finset.mem_univ i
  simp only [Finset.mem_union] at hu
  tauto

/-- Restrict an input assignment on `ι` to the first block `P.A`. -/
@[expose]
def restrictA (P : VariablePartition ι m) (x : ι → Bool) : P.A → Bool := fun i ↦ x i.val

/-- Restrict an input assignment on `ι` to the second block `P.B`. -/
@[expose]
def restrictB (P : VariablePartition ι m) (x : ι → Bool) : P.B → Bool := fun i ↦ x i.val

/-- Restrict an input assignment on `ι` to the witness block `P.W`. -/
@[expose]
def restrictW (P : VariablePartition ι m) (x : ι → Bool) : P.W → Bool := fun i ↦ x i.val

/-- Combine partial assignments on `P.A`, `P.B`, and `P.W` into a full assignment on `ι`. -/
@[expose]
def combine (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) (i : ι) : Bool :=
  if hA : i ∈ P.A then xA ⟨i, hA⟩
  else if hB : i ∈ P.B then xB ⟨i, hB⟩
  else xW ⟨i, P.mem_W_of_notMem hA hB⟩

/-- Value of `P.combine` at a coordinate in `P.A`. -/
@[simp]
theorem combine_apply_mem_A (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) {i : ι} (hi : i ∈ P.A) :
    P.combine xA xB xW i = xA ⟨i, hi⟩ := by
  simp only [combine]; exact dite_eq_left hi

/-- Value of `P.combine` at a coordinate in `P.B`. -/
@[simp]
theorem combine_apply_mem_B (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) {i : ι} (hi : i ∈ P.B) :
    P.combine xA xB xW i = xB ⟨i, hi⟩ := by
  have hnotA : i ∉ P.A := Finset.disjoint_right.mp P.disjoint_AB hi
  simp only [combine, dite_eq_right hnotA]; exact dite_eq_left hi

/-- Value of `P.combine` at a coordinate in `P.W`. -/
@[simp]
theorem combine_apply_mem_W (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) {i : ι} (hi : i ∈ P.W) :
    P.combine xA xB xW i = xW ⟨i, hi⟩ := by
  have hnotA : i ∉ P.A := Finset.disjoint_right.mp P.disjoint_AW hi
  have hnotB : i ∉ P.B := Finset.disjoint_right.mp P.disjoint_BW hi
  simp only [combine, dite_eq_right hnotA, dite_eq_right hnotB]

/-- Restricting `P.combine xA xB xW` to `P.A` recovers `xA`. -/
@[simp, grind =]
theorem restrictA_combine (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) :
    P.restrictA (P.combine xA xB xW) = xA :=
  funext fun i ↦ P.combine_apply_mem_A xA xB xW i.property

/-- Restricting `P.combine xA xB xW` to `P.B` recovers `xB`. -/
@[simp, grind =]
theorem restrictB_combine (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) :
    P.restrictB (P.combine xA xB xW) = xB :=
  funext fun i ↦ P.combine_apply_mem_B xA xB xW i.property

/-- Restricting `P.combine xA xB xW` to `P.W` recovers `xW`. -/
@[simp, grind =]
theorem restrictW_combine (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) :
    P.restrictW (P.combine xA xB xW) = xW :=
  funext fun i ↦ P.combine_apply_mem_W xA xB xW i.property

/-- Recombining the restrictions of `x` recovers `x`. -/
@[simp, grind =]
theorem combine_restrict (P : VariablePartition ι m) (x : ι → Bool) :
    P.combine (P.restrictA x) (P.restrictB x) (P.restrictW x) = x := by
  funext i
  by_cases hA : i ∈ P.A
  · simp only [combine_apply_mem_A _ _ _ _ hA, restrictA]
  · by_cases hB : i ∈ P.B
    · simp only [combine_apply_mem_B _ _ _ _ hB, restrictB]
    · simp only [combine_apply_mem_W _ _ _ _ (P.mem_W_of_notMem hA hB), restrictW]

/-- Canonical equivalence between full assignments on `ι` and triples of restricted assignments
on `P.A`, `P.B`, and `P.W`. -/
@[expose]
def inputEquiv (P : VariablePartition ι m) :
    (ι → Bool) ≃ (P.A → Bool) × (P.B → Bool) × (P.W → Bool) where
  toFun x := (P.restrictA x, P.restrictB x, P.restrictW x)
  invFun := fun (xA, xB, xW) ↦ P.combine xA xB xW
  left_inv x := P.combine_restrict x
  right_inv := fun (xA, xB, xW) ↦ by
    simp only [restrictA_combine, restrictB_combine, restrictW_combine]

/-- Forward evaluation of `P.inputEquiv`. -/
@[simp, grind =]
theorem inputEquiv_apply (P : VariablePartition ι m) (x : ι → Bool) :
    P.inputEquiv x = (P.restrictA x, P.restrictB x, P.restrictW x) := rfl

/-- Inverse evaluation of `P.inputEquiv`. -/
@[simp, grind =]
theorem inputEquiv_symm_apply (P : VariablePartition ι m) (xA : P.A → Bool) (xB : P.B → Bool)
    (xW : P.W → Bool) :
    P.inputEquiv.symm (xA, xB, xW) = P.combine xA xB xW := rfl

end PartitionAPI

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mkOfDisjoint {m : ℕ} (A B : Finset ι) (hAB : Disjoint A B)
    (hA : A.card = m) (hB : B.card = m) : VariablePartition ι m where
  A := A; B := B; W := Finset.univ \ (A ∪ B)
  disjoint_AB := hAB
  disjoint_AW := disjoint_sdiff_self_right.mono_left Finset.subset_union_left
  disjoint_BW := disjoint_sdiff_self_right.mono_left Finset.subset_union_right
  union_eq_univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  card_A := hA; card_B := hB

private def trivialPartitionOfZero {m : ℕ} (hm : m = 0) : VariablePartition ι m where
  A := ∅; B := ∅; W := Finset.univ
  disjoint_AB := Finset.disjoint_empty_left _
  disjoint_AW := Finset.disjoint_empty_left _
  disjoint_BW := Finset.disjoint_empty_left _
  union_eq_univ := by ext i; simp only [Finset.empty_union, Finset.mem_univ]
  card_A := hm.symm; card_B := hm.symm

private def castPartition {m₁ m₂ : ℕ} (hm : m₁ = m₂) (P : VariablePartition ι m₁) :
    VariablePartition ι m₂ where
  A := P.A; B := P.B; W := P.W
  disjoint_AB := P.disjoint_AB; disjoint_AW := P.disjoint_AW; disjoint_BW := P.disjoint_BW
  union_eq_univ := P.union_eq_univ; card_A := P.card_A.trans hm; card_B := P.card_B.trans hm

/-- Whenever `2 * m ≤ Fintype.card ι`, there exists a balanced `m`-tripartition of `ι`. -/
theorem exists_of_two_mul_le_card {m : ℕ} (hm : 2 * m ≤ Fintype.card ι) :
    Nonempty (VariablePartition ι m) := by
  have hmA : m ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hmA
  have hmB : m ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAcard]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hmB
  exact ⟨mkOfDisjoint A B (Finset.disjoint_left.mpr fun _ hiA hiB ↦
    (Finset.mem_sdiff.mp (hBsub hiB)).2 hiA) hAcard hBcard⟩

/-- A balanced `m`-tripartition can be shrunk to any smaller block size `m' ≤ m` by moving the
discarded coordinates from `A` and `B` into `W`. -/
theorem exists_shrink {m m' : ℕ} (hm : m' ≤ m) (P : VariablePartition ι m) :
    ∃ P' : VariablePartition ι m', P.W ⊆ P'.W ∧ P'.A ⊆ P.A ∧ P'.B ⊆ P.B := by
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (hm.trans_eq P.card_A.symm)
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (hm.trans_eq P.card_B.symm)
  refine ⟨mkOfDisjoint A' B' (P.disjoint_AB.mono hA'sub hB'sub) hA'card hB'card,
    ?_, hA'sub, hB'sub⟩
  intro i hiW; rw [mkOfDisjoint, Finset.mem_sdiff]
  exact ⟨Finset.mem_univ i, fun hiAB ↦ (Finset.mem_union.mp hiAB).elim
    (fun h ↦ Finset.disjoint_left.mp P.disjoint_AW (hA'sub h) hiW)
    (fun h ↦ Finset.disjoint_left.mp P.disjoint_BW (hB'sub h) hiW)⟩

end Existence

end VariablePartition

/-! ### Section 2: Embedded Combinatorial Rectangles -/

/-- An `m`-embedded combinatorial rectangle on `ι` consists of a balanced `m`-tripartition
`part` and fiberwise left/right sets indexed by assignments to `part.W`. -/
@[ext]
structure EmbeddedRectangle (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  /-- Underlying balanced `m`-tripartition of the coordinates. -/
  part : VariablePartition ι m
  /-- Left rectangle factor for each `part.W`-assignment. -/
  leftSet : (part.W → Bool) → Set (part.A → Bool)
  /-- Right rectangle factor for each `part.W`-assignment. -/
  rightSet : (part.W → Bool) → Set (part.B → Bool)

namespace EmbeddedRectangle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The set of full inputs realized by an embedded rectangle. -/
@[expose] def toSet (R : EmbeddedRectangle ι m) : Set (ι → Bool) :=
  {x | R.part.restrictA x ∈ R.leftSet (R.part.restrictW x) ∧
    R.part.restrictB x ∈ R.rightSet (R.part.restrictW x)}

/-- Membership characterization for `R.toSet`. -/
theorem mem_toSet_iff (R : EmbeddedRectangle ι m) (x : ι → Bool) :
    x ∈ R.toSet ↔
      R.part.restrictA x ∈ R.leftSet (R.part.restrictW x) ∧
        R.part.restrictB x ∈ R.rightSet (R.part.restrictW x) :=
  Iff.rfl

/-- Membership characterization for `R.part.combine xA xB xW` in `R.toSet`. -/
theorem combine_mem_iff (R : EmbeddedRectangle ι m) (xA : R.part.A → Bool)
    (xB : R.part.B → Bool) (xW : R.part.W → Bool) :
    R.part.combine xA xB xW ∈ R.toSet ↔ xA ∈ R.leftSet xW ∧ xB ∈ R.rightSet xW := by
  simp only [mem_toSet_iff, VariablePartition.restrictA_combine,
    VariablePartition.restrictB_combine, VariablePartition.restrictW_combine]

end EmbeddedRectangle

/-- A subset `S ⊆ (ι → Bool)` is `m`-embedded if it is realized by some `m`-embedded
rectangle. -/
@[expose] def IsEmbeddedRectangle {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (S : Set (ι → Bool)) : Prop :=
  ∃ R : EmbeddedRectangle ι m, R.toSet = S

section EmbeddedRectangleLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any `m`-embedded set forces `2 * m ≤ Fintype.card ι`. -/
theorem IsEmbeddedRectangle.two_mul_le_card {m : ℕ} {S : Set (ι → Bool)}
    (hS : IsEmbeddedRectangle m S) : 2 * m ≤ Fintype.card ι := by
  obtain ⟨R, _⟩ := hS
  exact R.part.two_mul_le_card

/-- A subset `S ⊆ (ι → Bool)` is an `m`-embedded rectangle if and only if there exists a
balanced `m`-tripartition `P` such that every `P.W`-fiber of `S` is closed under swapping
coordinates between `P.A` and `P.B`. -/
theorem isEmbeddedRectangle_iff_cross_closed (m : ℕ) (S : Set (ι → Bool)) :
    IsEmbeddedRectangle m S ↔
      ∃ P : VariablePartition ι m,
        ∀ (xA₁ xA₂ : P.A → Bool) (xB₁ xB₂ : P.B → Bool) (xW : P.W → Bool),
          P.combine xA₁ xB₁ xW ∈ S → P.combine xA₂ xB₂ xW ∈ S →
            P.combine xA₁ xB₂ xW ∈ S := by
  constructor
  · rintro ⟨R, rfl⟩
    refine ⟨R.part, fun xA₁ xA₂ xB₁ xB₂ xW h₁ h₂ ↦ ?_⟩
    rw [R.combine_mem_iff] at h₁ h₂ ⊢
    exact ⟨h₁.left, h₂.right⟩
  · rintro ⟨P, hclosed⟩
    let R : EmbeddedRectangle ι m :=
      { part := P
        leftSet := fun xW ↦ {xA | ∃ xB, P.combine xA xB xW ∈ S}
        rightSet := fun xW ↦ {xB | ∃ xA, P.combine xA xB xW ∈ S} }
    refine ⟨R, ?_⟩
    ext x
    rw [R.mem_toSet_iff]
    constructor
    · rintro ⟨⟨xB₁, h₁⟩, ⟨xA₂, h₂⟩⟩
      simpa only [VariablePartition.combine_restrict] using
        hclosed (P.restrictA x) xA₂ xB₁ (P.restrictB x) (P.restrictW x) h₁ h₂
    · intro hx
      have hx' : P.combine (P.restrictA x) (P.restrictB x) (P.restrictW x) ∈ S := by
        rw [P.combine_restrict]
        exact hx
      exact ⟨⟨P.restrictB x, hx'⟩, ⟨P.restrictA x, hx'⟩⟩

/-- Every subset of `ι → Bool` is a `0`-embedded rectangle. -/
theorem isEmbeddedRectangle_zero (S : Set (ι → Bool)) :
    IsEmbeddedRectangle 0 S := by
  rw [isEmbeddedRectangle_iff_cross_closed]
  refine ⟨VariablePartition.trivialPartitionOfZero rfl, fun xA₁ xA₂ xB₁ xB₂ xW h₁ _ ↦ ?_⟩
  have hBeq : xB₁ = xB₂ := funext fun ⟨i, hi⟩ ↦ absurd hi (Finset.notMem_empty i)
  simpa only [hBeq] using h₁

/-- The empty set is `m`-embedded whenever `2 * m ≤ Fintype.card ι`. -/
theorem isEmbeddedRectangle_empty {m : ℕ} (hm : 2 * m ≤ Fintype.card ι) :
    IsEmbeddedRectangle m (∅ : Set (ι → Bool)) := by
  obtain ⟨P⟩ := VariablePartition.exists_of_two_mul_le_card (ι := ι) hm
  refine ⟨⟨P, fun _ ↦ ∅, fun _ ↦ ∅⟩, ?_⟩
  ext x
  simp only [EmbeddedRectangle.mem_toSet_iff, Set.mem_empty_iff_false, and_self]

end EmbeddedRectangleLemmas

/-! ### Section 3: Monochromaticity, Embedded Discrepancy, and Slice Bounds -/

section Monochromaticity

variable {α β : Type*}

/-- Predicate asserting that `f` takes the constant value `c` on `S`. -/
@[expose] def IsConstOn (f : α → β) (S : Set α) (c : β) : Prop :=
  ∀ x ∈ S, f x = c

/-- Predicate asserting that `f` is constant (monochromatic) on `S`. -/
@[expose] def IsMonochromaticOn (f : α → β) (S : Set α) : Prop :=
  ∃ c : β, IsConstOn f S c

/-- For nonempty codomains, monochromaticity on `S` is equivalent to pairwise equality on `S`. -/
theorem isMonochromaticOn_iff_pairwise [Nonempty β] (f : α → β) (S : Set α) :
    IsMonochromaticOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  constructor
  · rintro ⟨c, hc⟩ x hx y hy
    rw [hc x hx, hc y hy]
  · intro hpair
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨f x₀, fun x hx ↦ hpair x hx x₀ hx₀⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨Classical.arbitrary β, fun x hx ↦ absurd hx (Set.notMem_empty x)⟩

end Monochromaticity

section DiscrepancyDefs

open Cslib.BitString

/-- The signed bias of a Boolean function `f` on `S` under a discrete probability distribution
`μ`, defined as `|∑ x ∈ S, μ(x) * (-1)^{f x}|`. -/
@[expose] noncomputable def rectBias {ι : Type*} (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    (S : Set (ι → Bool)) : ℝ :=
  |∑' x : ι → Bool, S.indicator (fun y ↦ (μ y).toReal * signVal (f y)) x|

/-- Explicit sum formula for `rectBias` with an arbitrary decidability predicate. -/
theorem rectBias_eq_abs_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (ι → Bool))
    (f : (ι → Bool) → Bool) (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    rectBias μ f S = |∑ x : ι → Bool, if x ∈ S then (μ x).toReal * signVal (f x) else 0| := by
  rw [rectBias, tsum_fintype]
  refine congrArg abs (Finset.sum_congr rfl fun x _ ↦ ?_)
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]

/-- Rectangle bias is nonnegative. -/
theorem rectBias_nonneg {ι : Type*} (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    (S : Set (ι → Bool)) : 0 ≤ rectBias μ f S := abs_nonneg _

/-- Rectangle bias on the empty set is zero. -/
@[simp] theorem rectBias_empty {ι : Type*} (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) :
    rectBias μ f ∅ = 0 := by
  simp only [rectBias, Set.indicator_empty, tsum_zero, abs_zero]

/-- Rectangle bias is at most `1`. -/
theorem rectBias_le_one {ι : Type*} [Finite ι] (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    (S : Set (ι → Bool)) :
    rectBias μ f S ≤ 1 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [rectBias, tsum_fintype]
  calc
    |∑ x : ι → Bool, S.indicator (fun y ↦ (μ y).toReal * signVal (f y)) x|
        ≤ ∑ x : ι → Bool, |S.indicator (fun y ↦ (μ y).toReal * signVal (f y)) x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ι → Bool, (μ x).toReal := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : x ∈ S
          · simp [Set.indicator_of_mem hx, abs_mul, abs_signVal,
              abs_of_nonneg ENNReal.toReal_nonneg]
          · simp [Set.indicator_of_notMem hx, ENNReal.toReal_nonneg]
    _ = 1 := Cslib.Probability.PMF.sum_toReal μ

/-- If `f` is constant on `S`, then `rectBias μ f S` equals the `μ`-measure of `S`. -/
theorem rectBias_eq_toOuterMeasure_of_isConstOn {ι : Type*} [Finite ι] (μ : PMF (ι → Bool))
    {f : (ι → Bool) → Bool} {S : Set (ι → Bool)} {c : Bool}
    (hf : IsConstOn f S c) :
    rectBias μ f S = (μ.toOuterMeasure S).toReal := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hsum :
      (∑ x : ι → Bool, S.indicator (fun y ↦ (μ y).toReal * signVal (f y)) x) =
        signVal c * ∑ x : ι → Bool, if x ∈ S then (μ x).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp [hf x hx, mul_comm, hx]
    · simp [hx]
  have hnonneg : 0 ≤ ∑ x : ι → Bool, if x ∈ S then (μ x).toReal else 0 :=
    Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  rw [rectBias, tsum_fintype, hsum, abs_mul, abs_signVal, one_mul, abs_of_nonneg hnonneg,
    ← Cslib.Probability.PMF.toOuterMeasure_apply_toReal]

/-- If `f` is monochromatic on `S`, then `rectBias μ f S` equals the `μ`-measure of `S`. -/
theorem rectBias_eq_toOuterMeasure_of_isMonochromaticOn {ι : Type*} [Finite ι] (μ : PMF (ι → Bool))
    {f : (ι → Bool) → Bool} {S : Set (ι → Bool)} (hf : IsMonochromaticOn f S) :
    rectBias μ f S = (μ.toOuterMeasure S).toReal := by
  obtain ⟨c, hc⟩ := hf
  exact rectBias_eq_toOuterMeasure_of_isConstOn μ hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `m`-embedded discrepancy of `f` under `μ`, defined as the supremum of `rectBias μ f S`
over all finite `m`-embedded rectangles `S`. -/
@[expose] noncomputable def embeddedDiscrepancy (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ S : Finset (ι → Bool),
    IsEmbeddedRectangle m (S : Set (ι → Bool)) ∧ rectBias μ f S = r}

private lemma embeddedDiscrepancySet_finite (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    (m : ℕ) :
    {r : ℝ | ∃ S : Finset (ι → Bool),
      IsEmbeddedRectangle m (S : Set (ι → Bool)) ∧ rectBias μ f S = r}.Finite := by
  refine (Set.finite_range (fun S : Finset (ι → Bool) ↦ rectBias μ f S)).subset ?_
  rintro r ⟨S, _, rfl⟩
  exact ⟨S, rfl⟩

/-- When `Fintype.card ι < 2 * m`, no `m`-embedded rectangles exist, so `embeddedDiscrepancy = 0`.
-/
theorem embeddedDiscrepancy_eq_zero_of_lt (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) {m : ℕ}
    (hm : Fintype.card ι < 2 * m) : embeddedDiscrepancy μ f m = 0 := by
  have hempty : {r : ℝ | ∃ S : Finset (ι → Bool),
      IsEmbeddedRectangle m (S : Set (ι → Bool)) ∧ rectBias μ f S = r} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, hS, _⟩; exact Nat.not_le_of_lt hm hS.two_mul_le_card
  simp only [embeddedDiscrepancy, hempty, Real.sSup_empty]

/-- The `m`-embedded discrepancy is always nonnegative. -/
theorem embeddedDiscrepancy_nonneg (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) (m : ℕ) :
    0 ≤ embeddedDiscrepancy μ f m := by
  by_cases hm : 2 * m ≤ Fintype.card ι
  · exact le_csSup (embeddedDiscrepancySet_finite μ f m).bddAbove
      ⟨∅, by simpa only [Finset.coe_empty] using isEmbeddedRectangle_empty (ι := ι) hm,
        by simp only [Finset.coe_empty, rectBias_empty]⟩
  · rw [embeddedDiscrepancy_eq_zero_of_lt μ f (Nat.lt_of_not_ge hm)]

/-- The bias on any `m`-embedded rectangle is at most the `m`-embedded discrepancy. -/
theorem rectBias_le_embeddedDiscrepancy (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    {m : ℕ} {S : Set (ι → Bool)} (hS : IsEmbeddedRectangle m S) :
    rectBias μ f S ≤ embeddedDiscrepancy μ f m := by
  classical
  have hmem : rectBias μ f (S.toFinset : Set (ι → Bool)) ∈
      {r : ℝ | ∃ T : Finset (ι → Bool),
        IsEmbeddedRectangle m (T : Set (ι → Bool)) ∧ rectBias μ f T = r} :=
    ⟨S.toFinset, by simpa only [Set.coe_toFinset] using hS, rfl⟩
  have hle : rectBias μ f (S.toFinset : Set (ι → Bool)) ≤ embeddedDiscrepancy μ f m :=
    le_csSup (embeddedDiscrepancySet_finite μ f m).bddAbove hmem
  simpa only [Set.coe_toFinset] using hle

/-- Whenever `2 * m ≤ Fintype.card ι`, the `m`-embedded discrepancy is attained by some finite
`m`-embedded rectangle. -/
theorem exists_rectBias_eq_embeddedDiscrepancy (μ : PMF (ι → Bool))
    (f : (ι → Bool) → Bool) {m : ℕ} (hm : 2 * m ≤ Fintype.card ι) :
    ∃ S : Finset (ι → Bool),
      IsEmbeddedRectangle m (S : Set (ι → Bool)) ∧
        rectBias μ f S = embeddedDiscrepancy μ f m :=
  (embeddedDiscrepancySet_finite μ f m).isClosed.csSup_mem
    ⟨0, ∅, by simpa only [Finset.coe_empty] using isEmbeddedRectangle_empty (ι := ι) hm,
      by simp only [Finset.coe_empty, rectBias_empty]⟩
    (embeddedDiscrepancySet_finite μ f m).bddAbove

end DiscrepancyDefs

section SliceDiscrepancy

open scoped ENNReal
open Cslib.BitString Cslib.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma map_restrictW_apply {m : ℕ} (P : VariablePartition ι m) (μ : PMF (ι → Bool))
    (w : P.W → Bool) :
    (μ.map P.restrictW) w =
      ∑ xA : P.A → Bool, ∑ xB : P.B → Bool, μ (P.combine xA xB w) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  refine (Fintype.sum_equiv P.inputEquiv _ (fun p ↦
    if w = P.restrictW (P.inputEquiv.symm p) then μ (P.inputEquiv.symm p) else 0)
    fun x ↦ ite_congr (by simp only [Equiv.symm_apply_apply])
      (fun _ ↦ by simp only [Equiv.symm_apply_apply]) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xA _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xB _ ↦ ?_
  simp only [VariablePartition.inputEquiv_symm_apply, VariablePartition.restrictW_combine,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_slice_eq_map_restrictW {m : ℕ} (P : VariablePartition ι m) (μ : PMF (ι → Bool))
    (w : P.W → Bool) :
    (∑ p : (P.A → Bool) × (P.B → Bool), μ (P.combine p.fst p.snd w)) =
      (μ.map P.restrictW) w := by
  rw [Fintype.sum_prod_type, map_restrictW_apply]

/-- The conditional distribution on `(P.A → Bool) × (P.B → Bool)` given `P.restrictW x = w`,
defaulting to the uniform distribution when `(μ.map P.restrictW) w = 0`. -/
noncomputable def sliceConditionalPMF {m : ℕ} (P : VariablePartition ι m)
    (μ : PMF (ι → Bool)) (w : P.W → Bool) :
    PMF ((P.A → Bool) × (P.B → Bool)) :=
  if hw : (μ.map P.restrictW) w = 0 then
    PMF.uniformOfFintype ((P.A → Bool) × (P.B → Bool))
  else
    ⟨fun p ↦ μ (P.combine p.fst p.snd w) / (μ.map P.restrictW) w, by
      have hsum : (∑ p : (P.A → Bool) × (P.B → Bool),
          μ (P.combine p.fst p.snd w) / (μ.map P.restrictW) w) = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_slice_eq_map_restrictW]
        exact ENNReal.mul_inv_cancel hw (PMF.apply_ne_top _ w)
      exact hsum ▸ hasSum_fintype _⟩

/-- Conditional probability evaluation on a positive-weight `W`-slice. -/
theorem sliceConditionalPMF_apply {m : ℕ} (P : VariablePartition ι m)
    (μ : PMF (ι → Bool)) {w : P.W → Bool} (hw : (μ.map P.restrictW) w ≠ 0)
    (p : (P.A → Bool) × (P.B → Bool)) :
    sliceConditionalPMF P μ w p = μ (P.combine p.fst p.snd w) / (μ.map P.restrictW) w := by
  have hnu : sliceConditionalPMF P μ w =
      ⟨fun q ↦ μ (P.combine q.fst q.snd w) / (μ.map P.restrictW) w, by
        have hsum : (∑ q : (P.A → Bool) × (P.B → Bool),
            μ (P.combine q.fst q.snd w) / (μ.map P.restrictW) w) = 1 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_slice_eq_map_restrictW]
          exact ENNReal.mul_inv_cancel hw (PMF.apply_ne_top _ w)
        exact hsum ▸ hasSum_fintype _⟩ := dite_eq_right hw
  rw [hnu]
  rfl

/-- Real-valued slice probability factorization along a positive-weight `W`-slice. -/
theorem sliceConditionalPMF_apply_toReal {m : ℕ} (P : VariablePartition ι m)
    (μ : PMF (ι → Bool)) {w : P.W → Bool} (hw : (μ.map P.restrictW) w ≠ 0)
    (xA : P.A → Bool) (xB : P.B → Bool) :
    ((μ.map P.restrictW) w).toReal * (sliceConditionalPMF P μ w (xA, xB)).toReal =
      (μ (P.combine xA xB w)).toReal := by
  rw [sliceConditionalPMF_apply P μ hw (xA, xB), ENNReal.toReal_div,
    mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.mpr ⟨hw, PMF.apply_ne_top _ w⟩)]

private lemma slice_zero_apply_eq_zero {m : ℕ} (P : VariablePartition ι m) (μ : PMF (ι → Bool))
    {w : P.W → Bool} (hw : (μ.map P.restrictW) w = 0)
    (xA : P.A → Bool) (xB : P.B → Bool) :
    μ (P.combine xA xB w) = 0 := by
  have hsum : ∑ a : P.A → Bool, ∑ b : P.B → Bool, μ (P.combine a b w) = 0 := by
    rw [← map_restrictW_apply, hw]
  exact Finset.sum_eq_zero_iff.mp
    (Finset.sum_eq_zero_iff.mp hsum xA (Finset.mem_univ xA)) xB (Finset.mem_univ xB)

private lemma rectBias_eq_abs_sum_reindex {m : ℕ} (R : EmbeddedRectangle ι m)
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    [∀ (w : R.part.W → Bool) (xA : R.part.A → Bool) (xB : R.part.B → Bool),
      Decidable (xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w)] :
    rectBias μ f R.toSet =
      |∑ w : R.part.W → Bool, ∑ xA : R.part.A → Bool, ∑ xB : R.part.B → Bool,
        if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
          (μ (R.part.combine xA xB w)).toReal * signVal (f (R.part.combine xA xB w))
        else 0| := by
  classical
  let P := R.part
  rw [rectBias, tsum_fintype]
  refine congrArg abs ?_
  have hbridge :
      (∑ x : ι → Bool, R.toSet.indicator (fun y ↦ (μ y).toReal * signVal (f y)) x) =
        ∑ x : ι → Bool,
          if P.restrictA x ∈ R.leftSet (P.restrictW x) ∧
              P.restrictB x ∈ R.rightSet (P.restrictW x) then
            (μ x).toReal * signVal (f x)
          else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ R.toSet
    · have h1 : P.restrictA x ∈ R.leftSet (P.restrictW x) ∧
          P.restrictB x ∈ R.rightSet (P.restrictW x) := (R.mem_toSet_iff x).mp hx
      simp [hx, h1.1, h1.2]
    · have h1 : ¬ (P.restrictA x ∈ R.leftSet (P.restrictW x) ∧
          P.restrictB x ∈ R.rightSet (P.restrictW x)) := mt (R.mem_toSet_iff x).mpr hx
      simp [hx, h1]
  refine hbridge.trans ((Fintype.sum_equiv P.inputEquiv _ (fun p ↦
    if p.fst ∈ R.leftSet p.snd.snd ∧ p.snd.fst ∈ R.rightSet p.snd.snd then
      (μ (P.combine p.fst p.snd.fst p.snd.snd)).toReal *
        signVal (f (P.combine p.fst p.snd.fst p.snd.snd))
    else 0) fun x ↦ ite_congr rfl
      (fun _ ↦ by
        simp only [VariablePartition.inputEquiv_apply, VariablePartition.combine_restrict])
      (fun _ ↦ rfl)).trans ?_)
  rw [Fintype.sum_prod_type]
  have h2 :
      (∑ xA : P.A → Bool, ∑ p : (P.B → Bool) × (P.W → Bool),
        if xA ∈ R.leftSet p.snd ∧ p.fst ∈ R.rightSet p.snd then
          (μ (P.combine xA p.fst p.snd)).toReal * signVal (f (P.combine xA p.fst p.snd))
        else 0) =
        ∑ xA : P.A → Bool, ∑ w : P.W → Bool, ∑ xB : P.B → Bool,
          if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
            (μ (P.combine xA xB w)).toReal * signVal (f (P.combine xA xB w))
          else 0 := by
    refine Finset.sum_congr rfl fun xA _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h2, Finset.sum_comm]

private lemma abs_slice_sum_le_discrepancy {m : ℕ} (R : EmbeddedRectangle ι m)
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) (w : R.part.W → Bool)
    [∀ (xA : R.part.A → Bool) (xB : R.part.B → Bool),
      Decidable (xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w)] :
    |∑ xA : R.part.A → Bool, ∑ xB : R.part.B → Bool,
        if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
          (μ (R.part.combine xA xB w)).toReal * signVal (f (R.part.combine xA xB w))
        else 0| ≤
      ((μ.map R.part.restrictW) w).toReal *
        Cslib.Communication.discrepancy (sliceConditionalPMF R.part μ w)
          (fun xA xB ↦ f (R.part.combine xA xB w)) := by
  classical
  let P := R.part
  by_cases hw : (μ.map P.restrictW) w = 0
  · have hzero :
        (∑ xA : P.A → Bool, ∑ xB : P.B → Bool,
          if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
            (μ (P.combine xA xB w)).toReal * signVal (f (P.combine xA xB w))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun xA _ ↦ Finset.sum_eq_zero fun xB _ ↦ ?_
      split_ifs
      · rw [slice_zero_apply_eq_zero P μ hw xA xB, ENNReal.toReal_zero, zero_mul]
      · rfl
    rw [hzero, abs_zero, hw, ENNReal.toReal_zero, zero_mul]
  · let Aw : Finset (P.A → Bool) := (R.leftSet w).toFinset
    let Bw : Finset (P.B → Bool) := (R.rightSet w).toFinset
    have hinner :
        (∑ xA : P.A → Bool, ∑ xB : P.B → Bool,
          if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
            (μ (P.combine xA xB w)).toReal * signVal (f (P.combine xA xB w))
          else 0) =
          ((μ.map P.restrictW) w).toReal *
            ∑ xA ∈ Aw, ∑ xB ∈ Bw,
              (sliceConditionalPMF P μ w (xA, xB)).toReal *
                signVal (f (P.combine xA xB w)) := by
      have hite_split :
          (∑ xA : P.A → Bool, ∑ xB : P.B → Bool,
            if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
              (μ (P.combine xA xB w)).toReal * signVal (f (P.combine xA xB w))
            else 0) =
            ∑ xA : P.A → Bool, if xA ∈ Aw then
              ∑ xB : P.B → Bool, if xB ∈ Bw then
                (μ (P.combine xA xB w)).toReal * signVal (f (P.combine xA xB w))
              else 0 else 0 := by
        refine Finset.sum_congr rfl fun xA _ ↦ ?_
        by_cases hxA : xA ∈ R.leftSet w
        · have hxAw : xA ∈ Aw := Set.mem_toFinset.mpr hxA
          rw [ite_eq_left hxAw]
          refine Finset.sum_congr rfl fun xB _ ↦ ?_
          exact ite_congr (propext (by simp only [Bw, Set.mem_toFinset, hxA, true_and]))
            (fun _ ↦ rfl) (fun _ ↦ rfl)
        · have hxAw : xA ∉ Aw := fun h ↦ hxA (Set.mem_toFinset.mp h)
          rw [ite_eq_right hxAw]
          refine Finset.sum_eq_zero fun xB _ ↦ ?_
          exact ite_eq_right fun h ↦ absurd h.left hxA
      rw [hite_split, ← Finset.sum_filter (p := fun xA ↦ xA ∈ Aw), Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xA _ ↦ ?_
      rw [← Finset.sum_filter (p := fun xB ↦ xB ∈ Bw), Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun xB _ ↦ by
        rw [← mul_assoc, sliceConditionalPMF_apply_toReal P μ hw xA xB]
    rw [hinner, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (Cslib.Communication.abs_sum_le_discrepancy (sliceConditionalPMF P μ w)
        (fun xA xB ↦ f (P.combine xA xB w)) Aw Bw)
      ENNReal.toReal_nonneg

/-- **Slice-discrepancy upper bound**: for any `m`-embedded rectangle `R` and distribution `μ`,
the rectangle bias of `f` on `R.toSet` is bounded by the `R.part.W`-marginal weighted sum of
the two-party communication discrepancies of the `W`-slices of `f`. -/
theorem rectBias_le_sum_discrepancy {m : ℕ} (R : EmbeddedRectangle ι m)
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) :
    rectBias μ f R.toSet ≤
      ∑ w : R.part.W → Bool,
        ((μ.map R.part.restrictW) w).toReal *
          Cslib.Communication.discrepancy (sliceConditionalPMF R.part μ w)
            (fun xA xB ↦ f (R.part.combine xA xB w)) := by
  classical
  calc
    rectBias μ f R.toSet
        = |∑ w : R.part.W → Bool, ∑ xA : R.part.A → Bool, ∑ xB : R.part.B → Bool,
            if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
              (μ (R.part.combine xA xB w)).toReal * signVal (f (R.part.combine xA xB w))
            else 0| := rectBias_eq_abs_sum_reindex R μ f
    _ ≤ ∑ w : R.part.W → Bool,
          |∑ xA : R.part.A → Bool, ∑ xB : R.part.B → Bool,
            if xA ∈ R.leftSet w ∧ xB ∈ R.rightSet w then
              (μ (R.part.combine xA xB w)).toReal * signVal (f (R.part.combine xA xB w))
            else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun w _ ↦ abs_slice_sum_le_discrepancy R μ f w

private lemma card_prod_ABW {m : ℕ} (P : VariablePartition ι m) :
    Fintype.card (ι → Bool) =
      Fintype.card ((P.A → Bool) × (P.B → Bool)) * Fintype.card (P.W → Bool) := by
  rw [Fintype.card_congr P.inputEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, mul_assoc]

private lemma uniform_map_restrictW {m : ℕ} (P : VariablePartition ι m) (w : P.W → Bool) :
    ((PMF.uniformOfFintype (ι → Bool)).map P.restrictW) w =
      (Fintype.card (P.W → Bool) : ℝ≥0∞)⁻¹ := by
  rw [map_restrictW_apply]
  have hconst : ∀ (xA : P.A → Bool) (xB : P.B → Bool),
      PMF.uniformOfFintype (ι → Bool) (P.combine xA xB w) =
        (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ := fun _ _ ↦
    PMF.uniformOfFintype_apply _
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod, card_prod_ABW P, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- On a zero-weight `W`-slice, `sliceConditionalPMF` defaults to the uniform distribution. -/
theorem sliceConditionalPMF_eq_uniform_of_zero {m : ℕ} (P : VariablePartition ι m)
    (μ : PMF (ι → Bool)) {w : P.W → Bool} (hw : (μ.map P.restrictW) w = 0) :
    sliceConditionalPMF P μ w = PMF.uniformOfFintype ((P.A → Bool) × (P.B → Bool)) :=
  dite_eq_left hw

/-- Under the uniform input distribution, every slice conditional distribution is uniform. -/
theorem sliceConditionalPMF_uniform {m : ℕ} (P : VariablePartition ι m)
    (w : P.W → Bool) :
    sliceConditionalPMF P (PMF.uniformOfFintype (ι → Bool)) w =
      PMF.uniformOfFintype ((P.A → Bool) × (P.B → Bool)) := by
  have hw : ((PMF.uniformOfFintype (ι → Bool)).map P.restrictW) w ≠ 0 := by
    rw [uniform_map_restrictW]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  ext ⟨xA, xB⟩
  rw [sliceConditionalPMF_apply P _ hw (xA, xB), uniform_map_restrictW,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, card_prod_ABW P, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.div_eq_inv_mul, inv_inv, mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    mul_one]

/-- **Uniform slice-discrepancy average bound**: under the uniform distribution on `ι → Bool`,
the bias of `f` on `R.toSet` is at most the average over `w : R.part.W → Bool` of the uniform
two-party communication discrepancy of the `w`-slice of `f`. -/
theorem rectBias_uniform_le_avg_discrepancy {m : ℕ} (R : EmbeddedRectangle ι m)
    (f : (ι → Bool) → Bool) :
    rectBias (PMF.uniformOfFintype (ι → Bool)) f R.toSet ≤
      (∑ w : R.part.W → Bool,
        Cslib.Communication.discrepancy
          (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
          (fun xA xB ↦ f (R.part.combine xA xB w))) /
        (Fintype.card (R.part.W → Bool) : ℝ) := by
  have h := rectBias_le_sum_discrepancy R (PMF.uniformOfFintype (ι → Bool)) f
  have hrhs :
      (∑ w : R.part.W → Bool,
        ((PMF.uniformOfFintype (ι → Bool)).map R.part.restrictW w).toReal *
          Cslib.Communication.discrepancy
            (sliceConditionalPMF R.part (PMF.uniformOfFintype (ι → Bool)) w)
            (fun xA xB ↦ f (R.part.combine xA xB w))) =
        (∑ w : R.part.W → Bool,
          Cslib.Communication.discrepancy
            (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
            (fun xA xB ↦ f (R.part.combine xA xB w))) /
          (Fintype.card (R.part.W → Bool) : ℝ) := by
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [uniform_map_restrictW, sliceConditionalPMF_uniform, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  exact h.trans_eq hrhs

/-- **Uniform slice-discrepancy supremum bound**: under the uniform distribution on `ι → Bool`,
the bias of `f` on `R.toSet` is at most the supremum over `w : R.part.W → Bool` of the uniform
two-party communication discrepancy of the `w`-slice of `f`. -/
theorem rectBias_uniform_le_iSup_discrepancy {m : ℕ} (R : EmbeddedRectangle ι m)
    (f : (ι → Bool) → Bool) :
    rectBias (PMF.uniformOfFintype (ι → Bool)) f R.toSet ≤
      ⨆ w : R.part.W → Bool,
        Cslib.Communication.discrepancy
          (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
          (fun xA xB ↦ f (R.part.combine xA xB w)) := by
  have hbdd :
      BddAbove (Set.range fun w : R.part.W → Bool ↦
        Cslib.Communication.discrepancy
          (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
          (fun xA xB ↦ f (R.part.combine xA xB w))) :=
    (Set.finite_range _).bddAbove
  have havg :
      (∑ w : R.part.W → Bool,
        Cslib.Communication.discrepancy
          (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
          (fun xA xB ↦ f (R.part.combine xA xB w))) /
        (Fintype.card (R.part.W → Bool) : ℝ) ≤
        ⨆ w : R.part.W → Bool,
          Cslib.Communication.discrepancy
            (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
            (fun xA xB ↦ f (R.part.combine xA xB w)) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc
      _ ≤ ∑ _w : R.part.W → Bool,
            ⨆ w : R.part.W → Bool,
              Cslib.Communication.discrepancy
                (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
                (fun xA xB ↦ f (R.part.combine xA xB w)) :=
          Finset.sum_le_sum fun w _ ↦ le_ciSup hbdd w
      _ = (⨆ w : R.part.W → Bool,
            Cslib.Communication.discrepancy
              (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
              (fun xA xB ↦ f (R.part.combine xA xB w))) *
            (Fintype.card (R.part.W → Bool) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact (rectBias_uniform_le_avg_discrepancy R f).trans havg

/-- **Monochromatic measure slice bound**: if `f` is monochromatic on `R.toSet`, then the
`μ`-measure of `R.toSet` is bounded by the `W`-marginal weighted sum of slice communication
discrepancies. -/
theorem toOuterMeasure_toReal_le_sum_discrepancy {m : ℕ}
    (R : EmbeddedRectangle ι m) (μ : PMF (ι → Bool)) {f : (ι → Bool) → Bool}
    (hf : IsMonochromaticOn f R.toSet) :
    (μ.toOuterMeasure R.toSet).toReal ≤
      ∑ w : R.part.W → Bool,
        ((μ.map R.part.restrictW) w).toReal *
          Cslib.Communication.discrepancy (sliceConditionalPMF R.part μ w)
            (fun xA xB ↦ f (R.part.combine xA xB w)) := by
  rw [← rectBias_eq_toOuterMeasure_of_isMonochromaticOn μ hf]
  exact rectBias_le_sum_discrepancy R μ f

/-- **Monochromatic measure discrepancy bound**: if `f` is monochromatic on `R.toSet`, then the
`μ`-measure of `R.toSet` is at most the `m`-embedded discrepancy of `f` under `μ`. -/
theorem toOuterMeasure_toReal_le_embeddedDiscrepancy {m : ℕ}
    (R : EmbeddedRectangle ι m) (μ : PMF (ι → Bool)) {f : (ι → Bool) → Bool}
    (hf : IsMonochromaticOn f R.toSet) :
    (μ.toOuterMeasure R.toSet).toReal ≤ embeddedDiscrepancy μ f m := by
  rw [← rectBias_eq_toOuterMeasure_of_isMonochromaticOn μ hf]
  exact rectBias_le_embeddedDiscrepancy μ f ⟨R, rfl⟩

private lemma uniform_toOuterMeasure_toReal_eq_card_div (S : Set (ι → Bool))
    [DecidablePred (· ∈ S)] :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure S).toReal =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- **Monochromatic cardinality slice-sum bound**: if `f` is monochromatic on `R.toSet`, then
the cardinality of `R.toSet` is at most `2 ^ (2 * m)` times the sum over `w : R.part.W → Bool`
of the uniform two-party communication discrepancies on the `W`-slices of `f`. -/
theorem card_le_two_pow_mul_sum_discrepancy {m : ℕ}
    (R : EmbeddedRectangle ι m) {f : (ι → Bool) → Bool}
    (hf : IsMonochromaticOn f R.toSet) [DecidablePred (· ∈ R.toSet)] :
    ((Finset.univ.filter (· ∈ R.toSet)).card : ℝ) ≤
      (2 : ℝ) ^ (2 * m) *
        ∑ w : R.part.W → Bool,
          Cslib.Communication.discrepancy
            (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
            (fun xA xB ↦ f (R.part.combine xA xB w)) := by
  have hmeas := rectBias_uniform_le_avg_discrepancy R f
  rw [rectBias_eq_toOuterMeasure_of_isMonochromaticOn _ hf,
    uniform_toOuterMeasure_toReal_eq_card_div] at hmeas
  have hcardW : (Fintype.card (R.part.W → Bool) : ℝ) = (2 : ℝ) ^ R.part.W.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ R.part.W.card := by
    rw [← pow_add, R.part.two_mul_add_card_W]
  have hpos_all : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hpos_W : (0 : ℝ) < (2 : ℝ) ^ R.part.W.card := by positivity
  rw [hcardW, div_le_div_iff₀ hpos_all hpos_W, hpow] at hmeas
  have hmul :
      ((Finset.univ.filter (· ∈ R.toSet)).card : ℝ) * (2 : ℝ) ^ R.part.W.card ≤
        ((2 : ℝ) ^ (2 * m) *
          ∑ w : R.part.W → Bool,
            Cslib.Communication.discrepancy
              (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
              (fun xA xB ↦ f (R.part.combine xA xB w))) *
          (2 : ℝ) ^ R.part.W.card := by linarith [hmeas]
  exact le_of_mul_le_mul_right hmul hpos_W

/-- **Monochromatic cardinality slice-supremum bound**: if `f` is monochromatic on `R.toSet`,
then the cardinality of `R.toSet` is at most `2 ^ Fintype.card ι` times the supremum of the
uniform slice communication discrepancies. -/
theorem card_le_two_pow_mul_iSup_discrepancy {m : ℕ}
    (R : EmbeddedRectangle ι m) {f : (ι → Bool) → Bool}
    (hf : IsMonochromaticOn f R.toSet) [DecidablePred (· ∈ R.toSet)] :
    ((Finset.univ.filter (· ∈ R.toSet)).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι *
        ⨆ w : R.part.W → Bool,
          Cslib.Communication.discrepancy
            (PMF.uniformOfFintype ((R.part.A → Bool) × (R.part.B → Bool)))
            (fun xA xB ↦ f (R.part.combine xA xB w)) := by
  have hmeas := rectBias_uniform_le_iSup_discrepancy R f
  rw [rectBias_eq_toOuterMeasure_of_isMonochromaticOn _ hf,
    uniform_toOuterMeasure_toReal_eq_card_div] at hmeas
  rw [div_le_iff₀ (by positivity)] at hmeas
  simpa only [mul_comm] using hmeas

/-- **Monochromatic cardinality embedded-discrepancy bound**: if `f` is monochromatic on
`R.toSet`, then the cardinality of `R.toSet` is at most `2 ^ Fintype.card ι` times the uniform
`m`-embedded discrepancy of `f`. -/
theorem card_le_two_pow_mul_embeddedDiscrepancy {m : ℕ}
    (R : EmbeddedRectangle ι m) {f : (ι → Bool) → Bool}
    (hf : IsMonochromaticOn f R.toSet) [DecidablePred (· ∈ R.toSet)] :
    ((Finset.univ.filter (· ∈ R.toSet)).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι *
        embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f m := by
  have hmeas := toOuterMeasure_toReal_le_embeddedDiscrepancy
    R (PMF.uniformOfFintype (ι → Bool)) hf
  rw [uniform_toOuterMeasure_toReal_eq_card_div] at hmeas
  rw [div_le_iff₀ (by positivity)] at hmeas
  simpa only [mul_comm] using hmeas

end SliceDiscrepancy

/-! ### Section 4: Chebyshev Segment-Partition Lemma -/

section ChebyshevPartition

private lemma card_filter_subset_finset {r : ℕ} (K : Finset (Fin r)) :
    (Finset.univ.filter (fun S : Finset (Fin r) ↦ K ⊆ S)).card = 2 ^ (r - K.card) := by
  have hcard :
      (Finset.univ.filter (fun S : Finset (Fin r) ↦ K ⊆ S)).card =
        ((Finset.univ \ K).powerset).card := by
    refine Finset.card_bij (fun S _ ↦ S \ K) ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, heq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨T ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hnot⟩ ↦ h.elim id (fun hk ↦ absurd hk hnot),
        fun hj ↦ ⟨Or.inl hj, (Finset.mem_sdiff.mp (hT hj)).2⟩⟩
  rw [hcard, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ K),
    Finset.card_univ, Fintype.card_fin]

private lemma pow_sub_add_mul_pow_eq {r a b : ℕ} (hab : a + b ≤ r) :
    (2 : ℝ) ^ (r - (a + b)) * (2 : ℝ) ^ r = (2 : ℝ) ^ (r - a) * (2 : ℝ) ^ (r - b) := by
  have hnat : 2 ^ (r - (a + b)) * 2 ^ r = 2 ^ (r - a) * 2 ^ (r - b) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  exact_mod_cast hnat

private lemma chebyshev_first_moment {ι : Type*} {r : ℕ}
    (U₁ : Finset ι) (J : ι → Finset (Fin r)) :
    (∑ S : Finset (Fin r), ((U₁.filter (fun i ↦ J i ⊆ S)).card : ℝ)) =
      ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) := by
  classical
  calc
    _ = ∑ S : Finset (Fin r), ∑ i ∈ U₁, if J i ⊆ S then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ i ∈ U₁, ∑ S : Finset (Fin r), if J i ⊆ S then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_subset_finset,
            Nat.cast_pow, Nat.cast_ofNat]

private lemma chebyshev_second_moment {ι : Type*} {r : ℕ}
    (U₁ : Finset ι) (J : ι → Finset (Fin r)) :
    (∑ S : Finset (Fin r), ((U₁.filter (fun i ↦ J i ⊆ S)).card : ℝ) ^ 2) =
      ∑ i ∈ U₁, ∑ i' ∈ U₁, (2 : ℝ) ^ (r - (J i ∪ J i').card) := by
  classical
  calc
    _ = ∑ S : Finset (Fin r), ∑ i ∈ U₁, ∑ i' ∈ U₁,
          if J i ∪ J i' ⊆ S then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          simp only [Finset.union_subset_iff]
          split_ifs <;> simp_all
    _ = ∑ i ∈ U₁, ∑ i' ∈ U₁, ∑ S : Finset (Fin r),
          if J i ∪ J i' ⊆ S then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i ∈ U₁, ∑ i' ∈ U₁, (2 : ℝ) ^ (r - (J i ∪ J i').card) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_subset_finset,
            Nat.cast_pow, Nat.cast_ofNat]

private lemma chebyshev_variance_bound {ι : Type*} [DecidableEq ι] {r k L : ℕ}
    (Z : Fin r → Finset ι) (U₁ : Finset ι) (hZ : ∀ j, (Z j).card ≤ L)
    (hk : ∀ i ∈ U₁, (Finset.univ.filter (fun j : Fin r ↦ i ∈ Z j)).card ≤ k) :
    let J := fun i ↦ Finset.univ.filter (fun j : Fin r ↦ i ∈ Z j)
    let A₀ := fun S : Finset (Fin r) ↦ U₁.filter (fun i ↦ J i ⊆ S)
    let N : ℝ := (2 : ℝ) ^ r
    let M₁ : ℝ := ∑ S : Finset (Fin r), ((A₀ S).card : ℝ)
    ∑ S : Finset (Fin r), (N * ((A₀ S).card : ℝ) - M₁) ^ 2 ≤
      (k : ℝ) * (L : ℝ) * N ^ 2 * M₁ := by
  intro J A₀ N M₁
  have hcard_univ : ((Finset.univ : Finset (Finset (Fin r))).card : ℝ) = N := by
    simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, N]
  have hsum_sq :
      ∑ S : Finset (Fin r), (N * ((A₀ S).card : ℝ) - M₁) ^ 2 =
        N * (N * ∑ S : Finset (Fin r), ((A₀ S).card : ℝ) ^ 2 - M₁ ^ 2) := by
    have hexp : ∑ S : Finset (Fin r), (N * ((A₀ S).card : ℝ) - M₁) ^ 2 =
        ∑ S : Finset (Fin r),
          (N ^ 2 * ((A₀ S).card : ℝ) ^ 2 - 2 * N * M₁ * ((A₀ S).card : ℝ) + M₁ ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hcard_univ, show ∑ S, ((A₀ S).card : ℝ) = M₁ from rfl] at hexp
    rw [hexp]
    ring
  rw [hsum_sq]
  have hM₁ : M₁ = ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) := chebyshev_first_moment U₁ J
  have hM₂ : ∑ S : Finset (Fin r), ((A₀ S).card : ℝ) ^ 2 =
      ∑ i ∈ U₁, ∑ i' ∈ U₁, (2 : ℝ) ^ (r - (J i ∪ J i').card) := chebyshev_second_moment U₁ J
  have hdiff :
      N * ∑ S : Finset (Fin r), ((A₀ S).card : ℝ) ^ 2 - M₁ ^ 2 =
        ∑ i ∈ U₁, ∑ i' ∈ U₁, ((2 : ℝ) ^ (r - (J i ∪ J i').card) * N -
          (2 : ℝ) ^ (r - (J i).card) * (2 : ℝ) ^ (r - (J i').card)) := by
    rw [hM₂, hM₁, sq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair_le :
      ∑ i ∈ U₁, ∑ i' ∈ U₁, ((2 : ℝ) ^ (r - (J i ∪ J i').card) * N -
        (2 : ℝ) ^ (r - (J i).card) * (2 : ℝ) ^ (r - (J i').card)) ≤ (k : ℝ) * (L : ℝ) * N * M₁ := by
    calc
      _ ≤ ∑ i ∈ U₁, ∑ i' ∈ U₁,
            if ¬ Disjoint (J i) (J i') then (2 : ℝ) ^ (r - (J i).card) * N else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ ?_
          by_cases hdisj : Disjoint (J i) (J i')
          · simp only [hdisj, not_true_eq_false, ↓reduceIte]
            have hcu := Finset.card_union_of_disjoint hdisj
            have hle_r : (J i).card + (J i').card ≤ r :=
              hcu ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
            rw [hcu, pow_sub_add_mul_pow_eq hle_r, sub_self]
          · simp only [hdisj, not_false_eq_true, ↓reduceIte]
            have hpow_le : (2 : ℝ) ^ (r - (J i ∪ J i').card) ≤ (2 : ℝ) ^ (r - (J i).card) :=
              pow_le_pow_right₀ (by norm_num)
                (Nat.sub_le_sub_left (Finset.card_le_card Finset.subset_union_left) r)
            have h1 := mul_le_mul_of_nonneg_right hpow_le (show 0 ≤ N by positivity)
            have h2 : 0 ≤ (2 : ℝ) ^ (r - (J i).card) * (2 : ℝ) ^ (r - (J i').card) := by positivity
            linarith
      _ = ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) * N *
            ((U₁.filter (fun i' ↦ ¬ Disjoint (J i) (J i'))).card : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) * N * ((k : ℝ) * (L : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : U₁.filter (fun i' ↦ ¬ Disjoint (J i) (J i')) ⊆ (J i).biUnion Z := by
            intro i' hi'
            obtain ⟨j, hj₁, hj₂⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi').2
            exact Finset.mem_biUnion.mpr ⟨j, hj₁, (Finset.mem_filter.mp hj₂).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
            ((Finset.sum_le_sum fun j _ ↦ hZ j).trans (by
              rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right L (hk i hi))))
      _ = (k : ℝ) * (L : ℝ) * N * M₁ := by
          rw [hM₁, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  exact (mul_le_mul_of_nonneg_left hpair_le (by positivity)).trans_eq (by ring)

private lemma two_pow_sub_mul_two_pow_ge {r c k : ℕ} (hc_r : c ≤ r) (hc_k : c ≤ k) :
    (2 : ℝ) ^ (r - c) * (2 : ℝ) ^ k ≥ (2 : ℝ) ^ r := by
  have hnat : 2 ^ (r - c) * 2 ^ k ≥ 2 ^ r := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hnat

private lemma chebyshev_bad_set_bound {α : Type*} [Fintype α] {r k L n m : ℕ}
    (size : α → ℕ) (hcard : 8 * k * 2 ^ k * L < n)
    (hM₁_strict : (3 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ r / (2 : ℝ) ^ k < ∑ a : α, (size a : ℝ))
    (hm_le : (m : ℝ) ≤ (n : ℝ) / 2 ^ (k + 2))
    (hvar : ∑ a : α, ((2 : ℝ) ^ r * (size a : ℝ) - ∑ b : α, (size b : ℝ)) ^ 2 ≤
        (k : ℝ) * (L : ℝ) * ((2 : ℝ) ^ r) ^ 2 * ∑ b : α, (size b : ℝ)) :
    2 * ((Finset.univ.filter (fun a ↦ size a < m)).card : ℝ) < (2 : ℝ) ^ r := by
  let N : ℝ := (2 : ℝ) ^ r
  let M₁ : ℝ := ∑ a : α, (size a : ℝ)
  let bad : Finset α := Finset.univ.filter (fun a ↦ size a < m)
  have hN_pos : 0 < N := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM₁_pos : 0 < M₁ := lt_trans (by positivity) hM₁_strict
  have hNm_lt : N * (m : ℝ) < (1 / 3 : ℝ) * M₁ :=
    (mul_le_mul_of_nonneg_left hm_le (by positivity)).trans_lt
      ((by rw [pow_add]; ring : N * ((n : ℝ) / 2 ^ (k + 2)) =
        (1 / 3 : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) * N / (2 : ℝ) ^ k)).symm ▸
        mul_lt_mul_of_pos_left hM₁_strict (by norm_num))
  by_cases hbad0 : bad.card = 0
  · rw [show (Finset.univ.filter (fun a ↦ size a < m)).card = 0 from hbad0, Nat.cast_zero, mul_zero]
    exact hN_pos
  · have hbad_pos : (0 : ℝ) < bad.card := by exact_mod_cast Nat.pos_of_ne_zero hbad0
    have hcheb : (bad.card : ℝ) * (M₁ - N * (m : ℝ)) ^ 2 <
        ∑ a ∈ bad, (N * (size a : ℝ) - M₁) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0))
        fun a ha ↦ ?_
      have hlt_m : (size a : ℝ) < m := by exact_mod_cast (Finset.mem_filter.mp ha).2
      have h2 : M₁ - N * (m : ℝ) < M₁ - N * (size a : ℝ) := by
        linarith [mul_lt_mul_of_pos_left hlt_m hN_pos]
      have hsq := sq_lt_sq' (by linarith) h2
      linarith [show (M₁ - N * (size a : ℝ)) ^ 2 = (N * (size a : ℝ) - M₁) ^ 2 by ring]
    have hsum_le : ∑ a ∈ bad, (N * (size a : ℝ) - M₁) ^ 2 ≤
        ∑ a : α, (N * (size a : ℝ) - M₁) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hsq_gap : (4 / 9 : ℝ) * M₁ ^ 2 < (M₁ - N * (m : ℝ)) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith) (by linarith : (2 / 3 : ℝ) * M₁ < M₁ - N * (m : ℝ))
      linarith
    have hbad_sq : (bad.card : ℝ) * ((4 / 9 : ℝ) * M₁ ^ 2) < (k : ℝ) * (L : ℝ) * N ^ 2 * M₁ :=
      ((mul_lt_mul_of_pos_left hsq_gap hbad_pos).trans hcheb).trans_le (hsum_le.trans hvar)
    have hbad_lin : (bad.card : ℝ) * ((4 / 9 : ℝ) * M₁) < (k : ℝ) * (L : ℝ) * N ^ 2 :=
      lt_of_mul_lt_mul_right (by linarith) (le_of_lt hM₁_pos)
    have hbad_n :
        (bad.card : ℝ) * ((4 / 9 : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) * N / (2 : ℝ) ^ k)) <
          (k : ℝ) * (L : ℝ) * N ^ 2 :=
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hM₁_strict (by norm_num)) hbad_pos).trans
        hbad_lin
    have hrew : (bad.card : ℝ) * ((4 / 9 : ℝ) * ((3 / 4 : ℝ) * (n : ℝ) * N / (2 : ℝ) ^ k)) =
        (1 / 3 : ℝ) * ((bad.card : ℝ) * (n : ℝ) * N / (2 : ℝ) ^ k) := by ring
    rw [hrew] at hbad_n
    have hmul1 : (bad.card : ℝ) * (n : ℝ) * N / (2 : ℝ) ^ k < 3 * (k : ℝ) * (L : ℝ) * N ^ 2 := by
      linarith
    rw [div_lt_iff₀ (by positivity)] at hmul1
    have h6 : 2 * (bad.card : ℝ) * (n : ℝ) < (6 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * N :=
      lt_of_mul_lt_mul_right (by linarith) (le_of_lt hN_pos)
    have hcard_real : (8 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k * (L : ℝ) < (n : ℝ) := by exact_mod_cast hcard
    have hL_nonneg : (0 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * N := by positivity
    have hfinal : (2 * (bad.card : ℝ)) * (n : ℝ) < N * (n : ℝ) := by
      calc 2 * (bad.card : ℝ) * (n : ℝ) < 6 * (k : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * N := h6
        _ ≤ 8 * (k : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * N := by linarith
        _ < (n : ℝ) * N := mul_lt_mul_of_pos_right hcard_real hN_pos
        _ = N * (n : ℝ) := mul_comm _ _
    exact lt_of_mul_lt_mul_right hfinal (le_of_lt hn_pos)

private lemma exists_good_subset_of_bad_bound {ι : Type*} {r m : ℕ}
    (A₀ B₀ : Finset (Fin r) → Finset ι) (hB₀ : ∀ S, B₀ S = A₀ Sᶜ)
    (hbad : 2 * ((Finset.univ.filter (fun S ↦ (A₀ S).card < m)).card : ℝ) < (2 : ℝ) ^ r) :
    ∃ S : Finset (Fin r), m ≤ (A₀ S).card ∧ m ≤ (B₀ S).card := by
  let badA := Finset.univ.filter (fun S ↦ (A₀ S).card < m)
  let badB := Finset.univ.filter (fun S ↦ (B₀ S).card < m)
  have hbadB_eq : badB.card = badA.card := by
    refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_
    · intro S hS; rw [Finset.mem_filter] at hS ⊢
      exact ⟨Finset.mem_univ _, by simpa only [hB₀, compl_compl] using hS.2⟩
    · intro S hS; rw [Finset.mem_filter] at hS
      exact ⟨Sᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [hB₀, compl_compl] using hS.2⟩, compl_compl S⟩
  have hbad_sum : badA.card + badB.card < (Finset.univ : Finset (Finset (Fin r))).card := by
    have hlt : ((badA.card + badB.card : ℕ) : ℝ) <
        ((Finset.univ : Finset (Finset (Fin r))).card : ℝ) := by
      simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [Nat.cast_add, hbadB_eq, ← two_mul]; exact hbad
    exact_mod_cast hlt
  have hgood_nonempty : ((Finset.univ \ badA) ∩ (Finset.univ \ badB)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : Finset.univ ⊆ badA ∪ badB := fun S _ ↦ by
      by_contra hnot
      have hmem : S ∈ (Finset.univ \ badA) ∩ (Finset.univ \ badB) := Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hnot (Finset.mem_union_left _ h)⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hnot (Finset.mem_union_right _ h)⟩⟩
      exact Finset.notMem_empty S (hempty ▸ hmem)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le badA badB); omega
  obtain ⟨S, hS⟩ := hgood_nonempty
  exact ⟨S, by simpa only [badA, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hS).1).2,
    by simpa only [badB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hS).2).2⟩

private lemma partition_of_univ_sdiff_subsets {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {W₀ A B : Finset ι} (hAB : Disjoint A B) (hAU : A ⊆ Finset.univ \ W₀)
    (hBU : B ⊆ Finset.univ \ W₀) (hA : A.card = m) (hB : B.card = m) :
    ∃ P : VariablePartition ι m, W₀ ⊆ P.W ∧ P.A = A ∧ P.B = B := by
  refine ⟨VariablePartition.mkOfDisjoint A B hAB hA hB, ?_, rfl, rfl⟩
  intro i hiW₀; rw [VariablePartition.mkOfDisjoint, Finset.mem_sdiff]
  exact ⟨Finset.mem_univ i, fun hiAB ↦ (Finset.mem_union.mp hiAB).elim
    (fun h ↦ (Finset.mem_sdiff.mp (hAU h)).2 hiW₀)
    (fun h ↦ (Finset.mem_sdiff.mp (hBU h)).2 hiW₀)⟩

/-- **Chebyshev Segment-Partition Lemma**: given a family `Z : Fin r → Finset ι` of variable sets
of size at most `L` and an excluded set `W₀` such that every coordinate outside `W₀` belongs to at
most `k` sets `Z j`, whenever `8 * k * 2 ^ k * L < (Finset.univ \ W₀).card` there exists a
balanced `m`-tripartition `P` with `m = (Finset.univ \ W₀).card / 2 ^ (k + 2)`, `W₀ ⊆ P.W`, and
`Disjoint (Z j) P.A ∨ Disjoint (Z j) P.B` for every `j`. -/
theorem exists_variablePartition_avoiding {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k L : ℕ} (Z : Fin r → Finset ι) (W₀ : Finset ι) (hZ : ∀ j, (Z j).card ≤ L)
    (hk : ∀ i ∈ Finset.univ \ W₀, (Finset.univ.filter fun j ↦ i ∈ Z j).card ≤ k)
    (hcard : 8 * k * 2 ^ k * L < (Finset.univ \ W₀).card) :
    ∃ P : VariablePartition ι ((Finset.univ \ W₀).card / 2 ^ (k + 2)),
      W₀ ⊆ P.W ∧ ∀ j : Fin r, Disjoint (Z j) P.A ∨ Disjoint (Z j) P.B := by
  let U : Finset ι := Finset.univ \ W₀
  let n : ℕ := U.card
  let m : ℕ := n / 2 ^ (k + 2)
  let J : ι → Finset (Fin r) := fun i ↦ Finset.univ.filter (fun j ↦ i ∈ Z j)
  let U₀ : Finset ι := U.filter (fun i ↦ J i = ∅)
  let U₁ : Finset ι := U.filter (fun i ↦ (J i).Nonempty)
  have hn_eq : U₀.card + U₁.card = n := by
    have hdisj : Disjoint U₀ U₁ := Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦
      Finset.not_nonempty_empty ((Finset.mem_filter.mp hi₀).2 ▸ (Finset.mem_filter.mp hi₁).2)
    have hunion : U₀ ∪ U₁ = U := by
      ext i; simp only [U₀, U₁, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hi ↦ (J i).eq_empty_or_nonempty.elim (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hm0 : m = 0
  · exact ⟨VariablePartition.trivialPartitionOfZero hm0, Finset.subset_univ _,
      fun j ↦ Or.inl (Finset.disjoint_empty_right _)⟩
  · by_cases hU₀ : 2 * m ≤ U₀.card
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ U₀.card)
      have hmB : m ≤ (U₀ \ A).card := by rw [Finset.card_sdiff_of_subset hAsub, hAcard]; omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hmB
      have hAB : Disjoint A B :=
        Finset.disjoint_left.mpr fun _ _ hiB ↦ (Finset.mem_sdiff.mp (hBsub hiB)).2 ‹_›
      obtain ⟨P, hPW, hPA, _⟩ := partition_of_univ_sdiff_subsets hAB
        (hAsub.trans (Finset.filter_subset _ _))
        ((hBsub.trans Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hAcard hBcard
      refine ⟨P, hPW, fun j ↦ Or.inl ?_⟩
      rw [hPA, Finset.disjoint_right]
      exact fun i hiA hiZ ↦ Finset.notMem_empty j
        ((Finset.mem_filter.mp (hAsub hiA)).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiZ⟩)
    · have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have hU₀_all : U₀ = U := by
          ext i; simp only [U₀, Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hi ↦ Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk_eq ▸ hk i hi))
        have h2m_le : 2 * m ≤ n := by
          have h4 : 2 * (n / 4) ≤ n := by omega
          simpa only [m, hk_eq, zero_add, show (2 : ℕ) ^ 2 = 4 by norm_num] using h4
        exact hU₀ (hU₀_all ▸ h2m_le)
      let A₀ : Finset (Fin r) → Finset ι := fun S ↦ U₁.filter (fun i ↦ J i ⊆ S)
      let B₀ : Finset (Fin r) → Finset ι := fun S ↦ U₁.filter (fun i ↦ J i ⊆ Sᶜ)
      let N : ℝ := (2 : ℝ) ^ r
      let M₁ : ℝ := ∑ S : Finset (Fin r), ((A₀ S).card : ℝ)
      have hN_pos : 0 < N := by positivity
      have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 ^ (k + 2) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n _
      have hU₀_lt : (U₀.card : ℝ) < (n : ℝ) / 2 ^ (k + 1) := by
        have h1 : (U₀.card : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : U₀.card < 2 * m)
        calc (U₀.card : ℝ) < 2 * (m : ℝ) := h1
          _ ≤ 2 * ((n : ℝ) / 2 ^ (k + 2)) := by linarith
          _ = (n : ℝ) / 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hU₁_gt : (3 / 4 : ℝ) * (n : ℝ) < (U₁.card : ℝ) := by
        have hn_cast : (U₀.card : ℝ) + (U₁.card : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
        have h2k_ge : (2 : ℝ) ^ (k + 1) ≥ 4 := by
          exact_mod_cast (show 2 ^ 2 = 4 by norm_num) ▸
            Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ k + 1)
        linarith [hU₀_lt.trans_le (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2k_ge)]
      have hM₁_eq : M₁ = ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) := chebyshev_first_moment U₁ J
      have hM₁_lb : (U₁.card : ℝ) * N / (2 : ℝ) ^ k ≤ M₁ := by
        rw [div_le_iff₀ (by positivity)]
        calc (U₁.card : ℝ) * N = ∑ _i ∈ U₁, N := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ U₁, (2 : ℝ) ^ (r - (J i).card) * (2 : ℝ) ^ k :=
              Finset.sum_le_sum fun i hi ↦ two_pow_sub_mul_two_pow_ge
                ((Finset.card_le_univ _).trans_eq (Fintype.card_fin r))
                (hk i (Finset.filter_subset _ _ hi))
          _ = M₁ * (2 : ℝ) ^ k := by rw [hM₁_eq, Finset.sum_mul]
      have hM₁_strict : (3 / 4 : ℝ) * (n : ℝ) * N / (2 : ℝ) ^ k < M₁ :=
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hU₁_gt hN_pos) (by positivity)).trans_le
          hM₁_lb
      have hbad := chebyshev_bad_set_bound (fun S ↦ (A₀ S).card) hcard hM₁_strict hm_le
        (chebyshev_variance_bound Z U₁ hZ (fun i hi ↦ hk i (Finset.filter_subset _ _ hi)))
      obtain ⟨S, hSA, hSB⟩ := exists_good_subset_of_bad_bound A₀ B₀ (fun _ ↦ rfl) hbad
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hSA
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hSB
      have hA₀B₀ : Disjoint (A₀ S) (B₀ S) := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hiA).1).2
        exact Finset.mem_compl.mp ((Finset.mem_filter.mp hiB).2 hj)
          ((Finset.mem_filter.mp hiA).2 hj)
      obtain ⟨P, hPW, hPA, hPB⟩ := partition_of_univ_sdiff_subsets (hA₀B₀.mono hAsub hBsub)
        (hAsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        (hBsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hAcard hBcard
      refine ⟨P, hPW, fun j ↦ ?_⟩
      by_cases hjS : j ∈ S
      · refine Or.inr ?_; rw [hPB, Finset.disjoint_right]
        exact fun i hiB hiZ ↦ Finset.mem_compl.mp
          ((Finset.mem_filter.mp (hBsub hiB)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiZ⟩))
          hjS
      · refine Or.inl ?_; rw [hPA, Finset.disjoint_right]
        exact fun i hiA hiZ ↦ hjS
          ((Finset.mem_filter.mp (hAsub hiA)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiZ⟩))

/-- Unconditional variant of `exists_variablePartition_avoiding`, returning a balanced
tripartition of block size `m := if 8 * k * 2 ^ k * L < (Finset.univ \ W₀).card then
(Finset.univ \ W₀).card / 2 ^ (k + 2) else 0`. -/
theorem exists_variablePartition_avoiding_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k L : ℕ} (Z : Fin r → Finset ι) (W₀ : Finset ι)
    (hZ : ∀ j, (Z j).card ≤ L)
    (hk : ∀ i ∈ Finset.univ \ W₀, (Finset.univ.filter fun j ↦ i ∈ Z j).card ≤ k) :
    ∃ P : VariablePartition ι
      (if 8 * k * 2 ^ k * L < (Finset.univ \ W₀).card then
        (Finset.univ \ W₀).card / 2 ^ (k + 2)
      else 0),
      W₀ ⊆ P.W ∧ ∀ j : Fin r, Disjoint (Z j) P.A ∨ Disjoint (Z j) P.B := by
  by_cases h : 8 * k * 2 ^ k * L < (Finset.univ \ W₀).card
  · obtain ⟨P, hPW, hPZ⟩ := exists_variablePartition_avoiding Z W₀ hZ hk h
    exact ⟨VariablePartition.castPartition (ite_eq_left h).symm P, hPW, hPZ⟩
  · exact ⟨VariablePartition.castPartition (ite_eq_right h).symm
      (VariablePartition.trivialPartitionOfZero rfl), Finset.subset_univ _,
      fun j ↦ Or.inl (Finset.disjoint_empty_right _)⟩

/-- Division corollary of `exists_variablePartition_avoiding`: when `L = Fintype.card ι / a` with
`10 * k * 2 ^ k ≤ a`, `10 * k * a ≤ Fintype.card ι`, and `W₀.card ≤ k * a`, there exists a
balanced tripartition of block size `Fintype.card ι / 2 ^ (k + 3)` avoiding `Z j` on at least one
side for every `j`. -/
theorem exists_variablePartition_avoiding_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k a : ℕ} (Z : Fin r → Finset ι) (W₀ : Finset ι)
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) (hW₀ : W₀.card ≤ k * a)
    (hZ : ∀ j, (Z j).card ≤ Fintype.card ι / a)
    (hk : ∀ i ∈ Finset.univ \ W₀, (Finset.univ.filter fun j ↦ i ∈ Z j).card ≤ k) :
    ∃ P : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3)),
      W₀ ⊆ P.W ∧ ∀ j : Fin r, Disjoint (Z j) P.A ∨ Disjoint (Z j) P.B := by
  let n := Fintype.card ι
  by_cases hn0 : n = 0
  · have hm0 : Fintype.card ι / 2 ^ (k + 3) = 0 := by
      rw [show Fintype.card ι = 0 from hn0, Nat.zero_div]
    exact ⟨VariablePartition.trivialPartitionOfZero hm0, Finset.subset_univ _,
      fun j ↦ Or.inl (Finset.disjoint_empty_right _)⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hU_card : (Finset.univ \ W₀).card = n - W₀.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W₀), Finset.card_univ]
    have h10W : 10 * W₀.card ≤ n := by
      calc 10 * W₀.card ≤ 10 * (k * a) := Nat.mul_le_mul_left 10 hW₀
        _ = 10 * k * a := by ring
        _ ≤ n := hn
    have hcond : 8 * k * 2 ^ k * (n / a) < (Finset.univ \ W₀).card := by
      rw [hU_card]
      by_cases hk0 : k = 0
      · have hW₀0 : W₀.card = 0 := by rw [hk0, zero_mul] at hW₀; omega
        rw [hk0, hW₀0]; simp only [mul_zero, zero_mul, pow_zero, Nat.sub_zero]; exact hn_pos
      · have h10_lhs : 10 * (8 * k * 2 ^ k * (n / a)) ≤ 8 * n := by
          calc 10 * (8 * k * 2 ^ k * (n / a)) = 8 * ((10 * k * 2 ^ k) * (n / a)) := by ring
            _ ≤ 8 * (a * (n / a)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (n / a) ha)
            _ ≤ 8 * n := Nat.mul_le_mul_left 8 (Nat.mul_div_le n a)
        omega
    obtain ⟨P, hPW, hPZ⟩ := exists_variablePartition_avoiding Z W₀ hZ hk hcond
    have hm_le : n / 2 ^ (k + 3) ≤ (Finset.univ \ W₀).card / 2 ^ (k + 2) := by
      have hhalf : n / 2 ≤ (Finset.univ \ W₀).card := by rw [hU_card]; omega
      calc n / 2 ^ (k + 3) = n / (2 * 2 ^ (k + 2)) := by rw [pow_succ, mul_comm]
        _ = (n / 2) / 2 ^ (k + 2) := (Nat.div_div_eq_div_mul n 2 _).symm
        _ ≤ (Finset.univ \ W₀).card / 2 ^ (k + 2) := Nat.div_le_div_right hhalf
    obtain ⟨P', hWsub, hAsub, hBsub⟩ := VariablePartition.exists_shrink hm_le P
    exact ⟨P', hPW.trans hWsub, fun j ↦ (hPZ j).elim
      (fun hA ↦ Or.inl (hA.mono_right hAsub)) (fun hB ↦ Or.inr (hB.mono_right hBsub))⟩

end ChebyshevPartition

/-! ### Section 5: Non-Degenerate Witnesses -/

section Witnesses

open Cslib.Probability

private def witnessPart2 : VariablePartition (Fin 2) 1 :=
  { A := {0}, B := {1}, W := ∅, disjoint_AB := by decide, disjoint_AW := by decide,
    disjoint_BW := by decide, union_eq_univ := by decide, card_A := rfl, card_B := rfl }

private def witnessPart4 : VariablePartition (Fin 4) 1 :=
  { A := {0}, B := {1}, W := {2, 3}, disjoint_AB := by decide, disjoint_AW := by decide,
    disjoint_BW := by decide, union_eq_univ := by decide, card_A := rfl, card_B := rfl }

private def witnessRect4 : EmbeddedRectangle (Fin 4) 1 where
  part := witnessPart4
  leftSet _ := {xA | xA ⟨0, by decide⟩ = true}
  rightSet _ := {xB | xB ⟨1, by decide⟩ = true}

example : IsMonochromaticOn (fun x : Fin 4 → Bool ↦ x 0 && x 1) witnessRect4.toSet :=
  ⟨true, fun x hx ↦ by
    rw [witnessRect4.mem_toSet_iff] at hx
    simp only [show x 0 = true from hx.left, show x 1 = true from hx.right, Bool.and_self]⟩

example :
    0 < rectBias (PMF.uniformOfFintype (Fin 4 → Bool))
      (fun x : Fin 4 → Bool ↦ x 0 && x 1) witnessRect4.toSet := by
  rw [rectBias_eq_toOuterMeasure_of_isMonochromaticOn _ ⟨true, fun x hx ↦ by
    rw [witnessRect4.mem_toSet_iff] at hx
    simp only [show x 0 = true from hx.left, show x 1 = true from hx.right, Bool.and_self]⟩]
  let x0 : Fin 4 → Bool := fun i ↦ if i = 0 ∨ i = 1 then true else false
  have hx0 : x0 ∈ witnessRect4.toSet := by
    rw [witnessRect4.mem_toSet_iff]; constructor <;> simp only [witnessRect4, x0] <;> decide
  exact (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr ⟨x0, hx0, PMF.mem_support_uniformOfFintype x0⟩

example :
    0 < embeddedDiscrepancy (PMF.uniformOfFintype (Fin 2 → Bool))
      (fun x : Fin 2 → Bool ↦ x 0 && x 1) 1 := by
  let R : EmbeddedRectangle (Fin 2) 1 :=
    { part := witnessPart2, leftSet := fun _ ↦ {xA | xA ⟨0, by decide⟩ = true},
      rightSet := fun _ ↦ {xB | xB ⟨1, by decide⟩ = true} }
  have hle := rectBias_le_embeddedDiscrepancy (PMF.uniformOfFintype (Fin 2 → Bool))
    (fun x : Fin 2 → Bool ↦ x 0 && x 1) ⟨R, rfl⟩
  rw [rectBias_eq_toOuterMeasure_of_isMonochromaticOn _ ⟨true, fun x hx ↦ by
    rw [R.mem_toSet_iff] at hx
    simp only [show x 0 = true from hx.left, show x 1 = true from hx.right, Bool.and_self]⟩] at hle
  have hx0 : (fun _ : Fin 2 ↦ true) ∈ R.toSet := by
    rw [R.mem_toSet_iff]; constructor <;>
      simp only [R, VariablePartition.restrictA, VariablePartition.restrictB, Set.mem_ofPred_eq]
  exact lt_of_lt_of_le ((PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
    ⟨_, hx0, PMF.mem_support_uniformOfFintype _⟩) hle

example :
    ∃ P : VariablePartition (Fin 18) 2, ({0} : Finset (Fin 18)) ⊆ P.W ∧
      ∀ j : Fin 2, Disjoint (if j = 0 then {1} else {2}) P.A ∨
        Disjoint (if j = 0 then {1} else {2}) P.B := by
  obtain ⟨P, hPW, hPZ⟩ := exists_variablePartition_avoiding (ι := Fin 18) (r := 2) (k := 1) (L := 1)
    (fun j ↦ if j = 0 then {1} else {2}) {0} (fun j ↦ by split_ifs <;> decide) (fun i _ ↦ by
      by_cases hi1 : i = 1; · subst hi1; decide
      by_cases hi2 : i = 2; · subst hi2; decide
      have hempty : (Finset.univ.filter fun j : Fin 2 ↦
            i ∈ (if j = 0 then ({1} : Finset (Fin 18)) else {2})).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; split_ifs <;> simp only [Finset.mem_singleton] <;> assumption
      omega) (by decide)
  exact ⟨VariablePartition.castPartition (by decide) P, hPW, hPZ⟩
end Witnesses

end PaperLib.Computability.Circuit.ReadKBranchingProgram
