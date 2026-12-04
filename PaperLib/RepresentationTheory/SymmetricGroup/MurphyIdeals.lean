/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import PaperLib.Combinatorics.Young.BitableauOrder
public import PaperLib.LinearAlgebra.BilinearForm.GramBasis
public import PaperLib.RepresentationTheory.SymmetricGroup.MurphyBasis
public import PaperLib.RepresentationTheory.SymmetricGroup.MurphyElements
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Two-Sided Ideals from the Murphy Bases of the Symmetric Group Algebra

This module constructs two-sided ideals of `MonoidAlgebra R (Equiv.Perm (Fin n))` over an
arbitrary commutative ring `R` from the row and column Murphy bases, establishes their
orthogonal-complement duality for non-dominated partition splits and partition-length
filtrations, and characterizes the length-filtered column ideals via subset antisymmetrizers.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

All declarations live in `namespace PaperLib.RepresentationTheory.SymmetricGroup`:

* `murphyStdRowSet`, `murphyStdColSet`, `murphyAllRowSet`, `murphyAllColSet`:
  `R`-submodules spanned by standard and unrestricted row and column Murphy elements with shapes
  in a given set of partitions.
* `murphyAllRowIdeal`, `murphyAllColIdeal`:
  unrestricted row and column Murphy spans packaged as `TwoSidedIdeal`s.
* `murphyStdRowLenLe`, `murphyStdColLenGt`, `murphyAllRowLenLe`, `murphyAllColLenGt`:
  length-filtered standard and unrestricted Murphy spans.
* `signIntegralSpan`:
  `R`-submodule spanned by subset antisymmetrizers on subsets of size `> k`.

## Main results

* `not_dominates_iff_exists_sum_rowLen_lt`, `not_dominates_of_parts_card_lt`:
  prefix-sum and part-count criteria for non-dominance of partitions.
* `groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_not_dominates`,
  `groupDotBilin_eq_zero_of_mem_murphyAllColSet_mem_murphyAllRowSet`:
  orthogonality of column and row Murphy elements under non-dominance.
* `murphyStdRowSet_twoSided_orth`, `murphyStdColSet_twoSided_orth`:
  two-sided ideal closure and orthogonal duality for non-dominated partition splits.
* `murphyStdRowLenLe_twoSided_orth`, `murphyStdColLenGt_twoSided_orth`:
  length-filtered two-sided ideal orthogonality.
* `exists_columnAntisymmetrizer_eq_antisymmetrizerOn_zero_mul`,
  `columnAntisymmetrizer_eq_antisymmetrizerOn_zero_of_colLen_le_one`:
  first-column factorization and hook specialization for column antisymmetrizers.
* `murphyStdColLenGt_eq_top_mul_signIntegralSpan`,
  `murphyStdColLenGt_eq_signIntegralSpan_mul_top`,
  `murphyStdColLenGt_eq_top_mul_signIntegralSpan_mul_top`:
  left, right, and two-sided generation of length-filtered column ideals by antisymmetrizers.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra **152** (1992), 492–513, `doi:10.1016/0021-8693(92)90045-n`.
* G. E. Murphy, *The representations of Hecke algebras of type $A_n$*, J. Algebra **173** (1995),
  97–121, `doi:10.1006/jabr.1995.1079`.
* A. Mathas, *Iwahori-Hecke Algebras and Schur Algebras of the Symmetric Group*, University
  Lecture Series **15**, Amer. Math. Soc., Providence, RI, 1999, `doi:10.1090/ulect/015`.

## Tags

symmetric group, Murphy basis, two-sided ideal, orthogonal complement, antisymmetrizer
-/

public section

open Equiv TauCeti TauCeti.YoungTableau
open RepresentationTheory.SymmetricGroup
open MonoidAlgebra (single invLinearEquiv)
open YoungDiagram (ofPartition card_ofPartition)

namespace PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Part 1: Non-Dominance Criteria and Murphy Partition-Set Submodules -/

section PartitionSplitDefs

/-- Non-dominance `¬ μ.Dominates lam` is equivalent to the existence of a prefix length `k`
where the sum of the first `k` row lengths of `μ` is strictly less than that of `lam`. -/
theorem not_dominates_iff_exists_sum_rowLen_lt {n : ℕ} {lam μ : n.Partition} :
    ¬ μ.Dominates lam ↔
      ∃ k : ℕ, ∑ j ∈ Finset.range k, (ofPartition μ).rowLen j <
        ∑ j ∈ Finset.range k, (ofPartition lam).rowLen j := by
  have hsum (p : n.Partition) (k : ℕ) :
      ∑ j ∈ Finset.range k, (ofPartition p).rowLen j = ((p.parts.sort (· ≥ ·)).take k).sum := by
    rw [YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
      ← YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  rw [Nat.Partition.dominates_iff]; push Not
  exact exists_congr fun k ↦ by rw [hsum μ k, hsum lam k]

/-- If `lam` has strictly fewer parts than `μ`, then `μ` does not dominate `lam`. -/
theorem not_dominates_of_parts_card_lt {n : ℕ} {lam μ : n.Partition}
    (h : lam.parts.card < μ.parts.card) : ¬ μ.Dominates lam := by
  rw [Nat.Partition.dominates_iff]; push Not; refine ⟨lam.parts.card, ?_⟩
  have hlam : ((lam.parts.sort (· ≥ ·)).take lam.parts.card).sum = n := by
    rw [List.take_of_length_le (Multiset.length_sort _).le, Nat.Partition.sum_sort_parts]
  have hdrop_ne : (μ.parts.sort (· ≥ ·)).drop lam.parts.card ≠ [] := fun hemp ↦ by
    have := congrArg List.length hemp
    simp only [List.length_drop, Multiset.length_sort, List.length_nil] at this; omega
  obtain ⟨a, l, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have ha_pos : 0 < a := μ.parts_pos <| (Multiset.mem_sort (· ≥ ·)).mp <|
    List.mem_of_mem_drop (hdrop_eq ▸ List.mem_cons_self)
  have hsplit : ((μ.parts.sort (· ≥ ·)).take lam.parts.card).sum +
      ((μ.parts.sort (· ≥ ·)).drop lam.parts.card).sum = n := by
    rw [← List.sum_append, List.take_append_drop, Nat.Partition.sum_sort_parts]
  rw [hdrop_eq, List.sum_cons] at hsplit; omega

/-- The `R`-submodule spanned by standard row Murphy elements with shapes in `X`. -/
noncomputable def murphyStdRowSet (R : Type*) [CommRing R] {n : ℕ} (X : Set n.Partition) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  Submodule.span R {x | ∃ B : StdBitableau n, B.shape ∈ X ∧ x = murphyRowElem R B.toBitableau}

/-- Definitional unfolding of `murphyStdRowSet`. -/
theorem murphyStdRowSet_def (R : Type*) [CommRing R] {n : ℕ} (X : Set n.Partition) :
    murphyStdRowSet R X = Submodule.span R
      {x | ∃ B : StdBitableau n, B.shape ∈ X ∧ x = murphyRowElem R B.toBitableau} := by
  rw [murphyStdRowSet]

/-- The `R`-submodule spanned by standard column Murphy elements with shapes in `Y`. -/
noncomputable def murphyStdColSet (R : Type*) [CommRing R] {n : ℕ} (Y : Set n.Partition) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  Submodule.span R {x | ∃ B : StdBitableau n, B.shape ∈ Y ∧ x = murphyColElem R B.toBitableau}

/-- Definitional unfolding of `murphyStdColSet`. -/
theorem murphyStdColSet_def (R : Type*) [CommRing R] {n : ℕ} (Y : Set n.Partition) :
    murphyStdColSet R Y = Submodule.span R
      {x | ∃ B : StdBitableau n, B.shape ∈ Y ∧ x = murphyColElem R B.toBitableau} := by
  rw [murphyStdColSet]

/-- The `R`-submodule spanned by all row Murphy elements with shapes in `X`. -/
noncomputable def murphyAllRowSet (R : Type*) [CommRing R] {n : ℕ} (X : Set n.Partition) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  Submodule.span R {x | ∃ B : Bitableau n, B.shape ∈ X ∧ x = murphyRowElem R B}

/-- Definitional unfolding of `murphyAllRowSet`. -/
theorem murphyAllRowSet_def (R : Type*) [CommRing R] {n : ℕ} (X : Set n.Partition) :
    murphyAllRowSet R X =
      Submodule.span R {x | ∃ B : Bitableau n, B.shape ∈ X ∧ x = murphyRowElem R B} := by
  rw [murphyAllRowSet]

/-- The `R`-submodule spanned by all column Murphy elements with shapes in `Y`. -/
noncomputable def murphyAllColSet (R : Type*) [CommRing R] {n : ℕ} (Y : Set n.Partition) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  Submodule.span R {x | ∃ B : Bitableau n, B.shape ∈ Y ∧ x = murphyColElem R B}

/-- Definitional unfolding of `murphyAllColSet`. -/
theorem murphyAllColSet_def (R : Type*) [CommRing R] {n : ℕ} (Y : Set n.Partition) :
    murphyAllColSet R Y =
      Submodule.span R {x | ∃ B : Bitableau n, B.shape ∈ Y ∧ x = murphyColElem R B} := by
  rw [murphyAllColSet]

/-- Standard row Murphy elements with shapes in `X` span a submodule of the full row span. -/
theorem murphyStdRowSet_le_murphyAllRowSet (R : Type*) [CommRing R] {n : ℕ}
    (X : Set n.Partition) : murphyStdRowSet R X ≤ murphyAllRowSet R X := by
  rw [murphyStdRowSet_def, murphyAllRowSet_def]
  exact Submodule.span_mono fun _ ⟨B, hB, h⟩ ↦
    ⟨B.toBitableau, by simpa [StdBitableau.toBitableau_def] using hB, h⟩

/-- Standard column Murphy elements with shapes in `Y` span a submodule of the full column span. -/
theorem murphyStdColSet_le_murphyAllColSet (R : Type*) [CommRing R] {n : ℕ}
    (Y : Set n.Partition) : murphyStdColSet R Y ≤ murphyAllColSet R Y := by
  rw [murphyStdColSet_def, murphyAllColSet_def]
  exact Submodule.span_mono fun _ ⟨B, hB, h⟩ ↦
    ⟨B.toBitableau, by simpa [StdBitableau.toBitableau_def] using hB, h⟩

end PartitionSplitDefs

/-! ### Part 2: Orthogonality, Two-Sided Closure, and Partition-Split Duality -/

section TwoSidedOrth
variable {R : Type*} [CommRing R]

/-- **Non-dominance orthogonality on bitableaux**: if `¬ C.shape.Dominates B.shape`, then the
column Murphy element of `C` is orthogonal to the row Murphy element of `B`. -/
theorem groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_not_dominates {n : ℕ}
    {B C : Bitableau n} (h : ¬ C.shape.Dominates B.shape) :
    MonoidAlgebra.groupDotBilin R (Perm (Fin n)) (murphyColElem R C) (murphyRowElem R B) = 0 := by
  rw [murphyColElem_def, murphyRowElem_def, MonoidAlgebra.groupDotBilin_eq_coeff_one_mul_inv_swap,
    invLinearEquiv_murphyRow, murphyCol_eq_mul_symm R (relabel_relabelPerm C.left C.right).symm,
    murphyRow_eq_symm_mul R (relabel_relabelPerm B.right B.left).symm, smul_mul_assoc, mul_assoc,
    ← mul_assoc (murphyColSymm R C.left)]
  have hzero : murphyColSymm R C.left * murphyRowSymm R B.left = 0 := by
    simpa using murphyColSymm_mul_mul_murphyRowSymm_eq_zero_of_not_dominates R h C.left B.left 1
  rw [hzero, zero_mul, mul_zero, smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- **Non-dominance orthogonality on full spans**: if no partition in `Y` dominates any partition
in `X`, then `murphyAllColSet R Y` and `murphyAllRowSet R X` are orthogonal under `groupDotBilin`.
-/
theorem groupDotBilin_eq_zero_of_mem_murphyAllColSet_mem_murphyAllRowSet {n : ℕ}
    {X Y : Set n.Partition} (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam)
    {a b : MonoidAlgebra R (Perm (Fin n))}
    (ha : a ∈ murphyAllColSet R Y) (hb : b ∈ murphyAllRowSet R X) :
    MonoidAlgebra.groupDotBilin R (Perm (Fin n)) a b = 0 := by
  rw [murphyAllColSet_def] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨C, hC, rfl⟩; rw [murphyAllRowSet_def] at hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨B, hB, rfl⟩
      exact groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_not_dominates
        (hnd B.shape hB C.shape hC)
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [map_smul, ih, smul_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]

private theorem mul_mem_span_left_of_single {G : Type*} [Group G] (S : Set (MonoidAlgebra R G))
    (hS : ∀ (g : G) (y : MonoidAlgebra R G), y ∈ S → single g (1 : R) * y ∈ Submodule.span R S)
    (a : MonoidAlgebra R G) {x : MonoidAlgebra R G} (hx : x ∈ Submodule.span R S) :
    a * x ∈ Submodule.span R S := by
  have hsingle (g : G) : single g (1 : R) * x ∈ Submodule.span R S := by
    induction hx using Submodule.span_induction with
    | mem y hy => exact hS g y hy
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  induction a using MonoidAlgebra.induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | single_add g r b _ _ ih =>
    rw [add_mul, show single g r = r • single g (1 : R) by simp [MonoidAlgebra.smul_single],
      smul_mul_assoc]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r (hsingle g)) ih

private theorem mul_mem_span_right_of_single {G : Type*} [Group G] (S : Set (MonoidAlgebra R G))
    (hS : ∀ (g : G) (y : MonoidAlgebra R G), y ∈ S → y * single g (1 : R) ∈ Submodule.span R S)
    {x : MonoidAlgebra R G} (a : MonoidAlgebra R G) (hx : x ∈ Submodule.span R S) :
    x * a ∈ Submodule.span R S := by
  have hsingle (g : G) : x * single g (1 : R) ∈ Submodule.span R S := by
    induction hx using Submodule.span_induction with
    | mem y hy => exact hS g y hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  induction a using MonoidAlgebra.induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | single_add g r b _ _ ih =>
    rw [mul_add, show single g r = r • single g (1 : R) by simp [MonoidAlgebra.smul_single],
      mul_smul_comm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r (hsingle g)) ih

/-- `murphyAllRowSet R X` is closed under left multiplication by `MonoidAlgebra R (Perm (Fin n))`.
-/
theorem mul_mem_murphyAllRowSet_left {n : ℕ} (X : Set n.Partition)
    (a : MonoidAlgebra R (Perm (Fin n))) {x : MonoidAlgebra R (Perm (Fin n))}
    (hx : x ∈ murphyAllRowSet R X) : a * x ∈ murphyAllRowSet R X := by
  rw [murphyAllRowSet_def] at hx ⊢
  refine mul_mem_span_left_of_single _ (fun g _ hy ↦ ?_) a hx
  rcases hy with ⟨B, hB, rfl⟩; rw [murphyRowElem_def, single_mul_murphyRow]
  exact Submodule.subset_span ⟨⟨B.shape, B.left,
    relabel ((finCongr (card_ofPartition B.shape).symm).permCongr g) B.right⟩, hB,
    by rw [murphyRowElem_def]⟩

/-- `murphyAllRowSet R X` is closed under right multiplication by
`MonoidAlgebra R (Perm (Fin n))`. -/
theorem mul_mem_murphyAllRowSet_right {n : ℕ} (X : Set n.Partition)
    {x : MonoidAlgebra R (Perm (Fin n))} (a : MonoidAlgebra R (Perm (Fin n)))
    (hx : x ∈ murphyAllRowSet R X) : x * a ∈ murphyAllRowSet R X := by
  rw [murphyAllRowSet_def] at hx ⊢
  refine mul_mem_span_right_of_single _ (fun g _ hy ↦ ?_) a hx
  rcases hy with ⟨B, hB, rfl⟩; rw [murphyRowElem_def, murphyRow_mul_single]
  exact Submodule.subset_span ⟨⟨B.shape,
    relabel ((finCongr (card_ofPartition B.shape).symm).permCongr g)⁻¹ B.left, B.right⟩, hB,
    by rw [murphyRowElem_def]⟩

/-- `murphyAllColSet R Y` is closed under left multiplication by `MonoidAlgebra R (Perm (Fin n))`.
-/
theorem mul_mem_murphyAllColSet_left {n : ℕ} (Y : Set n.Partition)
    (a : MonoidAlgebra R (Perm (Fin n))) {x : MonoidAlgebra R (Perm (Fin n))}
    (hx : x ∈ murphyAllColSet R Y) : a * x ∈ murphyAllColSet R Y := by
  rw [murphyAllColSet_def] at hx ⊢
  refine mul_mem_span_left_of_single _ (fun g _ hy ↦ ?_) a hx
  rcases hy with ⟨B, hB, rfl⟩; rw [murphyColElem_def, single_mul_murphyCol]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨B.shape, B.left,
    relabel ((finCongr (card_ofPartition B.shape).symm).permCongr g) B.right⟩, hB,
    by rw [murphyColElem_def]⟩)

/-- `murphyAllColSet R Y` is closed under right multiplication by
`MonoidAlgebra R (Perm (Fin n))`. -/
theorem mul_mem_murphyAllColSet_right {n : ℕ} (Y : Set n.Partition)
    {x : MonoidAlgebra R (Perm (Fin n))} (a : MonoidAlgebra R (Perm (Fin n)))
    (hx : x ∈ murphyAllColSet R Y) : x * a ∈ murphyAllColSet R Y := by
  rw [murphyAllColSet_def] at hx ⊢
  refine mul_mem_span_right_of_single _ (fun g _ hy ↦ ?_) a hx
  rcases hy with ⟨B, hB, rfl⟩; rw [murphyColElem_def, murphyCol_mul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨B.shape,
    relabel ((finCongr (card_ofPartition B.shape).symm).permCongr g)⁻¹ B.left, B.right⟩, hB,
    by rw [murphyColElem_def]⟩)

end TwoSidedOrth

/-- `murphyAllRowSet R X` packaged as a `TwoSidedIdeal` of `MonoidAlgebra R (Perm (Fin n))`. -/
noncomputable def murphyAllRowIdeal (R : Type*) [CommRing R] {n : ℕ} (X : Set n.Partition) :
    TwoSidedIdeal (MonoidAlgebra R (Perm (Fin n))) :=
  TwoSidedIdeal.mk' (murphyAllRowSet R X : Set _) (murphyAllRowSet R X).zero_mem
    (fun ha hb ↦ (murphyAllRowSet R X).add_mem ha hb) (fun ha ↦ (murphyAllRowSet R X).neg_mem ha)
    (fun hy ↦ mul_mem_murphyAllRowSet_left X _ hy) (fun hx ↦ mul_mem_murphyAllRowSet_right X _ hx)

/-- Membership in `murphyAllRowIdeal R X` coincides with membership in `murphyAllRowSet R X`. -/
@[simp] theorem mem_murphyAllRowIdeal_iff (R : Type*) [CommRing R] {n : ℕ} (X : Set n.Partition)
    (a : MonoidAlgebra R (Perm (Fin n))) : a ∈ murphyAllRowIdeal R X ↔ a ∈ murphyAllRowSet R X := by
  rw [murphyAllRowIdeal, TwoSidedIdeal.mem_mk']; rfl

/-- `murphyAllColSet R Y` packaged as a `TwoSidedIdeal` of `MonoidAlgebra R (Perm (Fin n))`. -/
noncomputable def murphyAllColIdeal (R : Type*) [CommRing R] {n : ℕ} (Y : Set n.Partition) :
    TwoSidedIdeal (MonoidAlgebra R (Perm (Fin n))) :=
  TwoSidedIdeal.mk' (murphyAllColSet R Y : Set _) (murphyAllColSet R Y).zero_mem
    (fun ha hb ↦ (murphyAllColSet R Y).add_mem ha hb) (fun ha ↦ (murphyAllColSet R Y).neg_mem ha)
    (fun hy ↦ mul_mem_murphyAllColSet_left Y _ hy) (fun hx ↦ mul_mem_murphyAllColSet_right Y _ hx)

/-- Membership in `murphyAllColIdeal R Y` coincides with membership in `murphyAllColSet R Y`. -/
@[simp] theorem mem_murphyAllColIdeal_iff (R : Type*) [CommRing R] {n : ℕ} (Y : Set n.Partition)
    (a : MonoidAlgebra R (Perm (Fin n))) : a ∈ murphyAllColIdeal R Y ↔ a ∈ murphyAllColSet R Y := by
  rw [murphyAllColIdeal, TwoSidedIdeal.mem_mk']; rfl

section TwoSidedOrth
variable {R : Type*} [CommRing R]

/-- Under non-dominance, `murphyAllColSet R Y` lies in `(murphyStdRowSet R X)⊥`. -/
theorem murphyAllColSet_le_groupDotOrth_murphyStdRowSet {n : ℕ} {X Y : Set n.Partition}
    (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam) :
    murphyAllColSet R Y ≤ MonoidAlgebra.groupDotOrth R
      (murphyStdRowSet R X : Set (MonoidAlgebra R (Perm (Fin n)))) := fun _ ha ↦
  (MonoidAlgebra.mem_groupDotOrth_iff _ _ _).mpr fun _ hb ↦
    groupDotBilin_eq_zero_of_mem_murphyAllColSet_mem_murphyAllRowSet hnd ha
      (murphyStdRowSet_le_murphyAllRowSet R X hb)

/-- Under non-dominance, `murphyAllRowSet R X` lies in `(murphyStdColSet R Y)⊥`. -/
theorem murphyAllRowSet_le_groupDotOrth_murphyStdColSet {n : ℕ} {X Y : Set n.Partition}
    (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam) :
    murphyAllRowSet R X ≤ MonoidAlgebra.groupDotOrth R
      (murphyStdColSet R Y : Set (MonoidAlgebra R (Perm (Fin n)))) := fun _ ha ↦
  (MonoidAlgebra.mem_groupDotOrth_iff _ _ _).mpr fun _ hb ↦ by
    rw [MonoidAlgebra.groupDotBilin_symm]
    exact groupDotBilin_eq_zero_of_mem_murphyAllColSet_mem_murphyAllRowSet hnd
      (murphyStdColSet_le_murphyAllColSet R Y hb) ha

private theorem not_mem_iff_mem_of_disjoint_union {α : Type*} {X Y : Set α}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Set.univ) (a : α) : a ∉ Y ↔ a ∈ X :=
  ⟨fun haY ↦ (hunion.symm ▸ Set.mem_univ a : a ∈ X ∪ Y).resolve_right haY,
   fun haX haY ↦ Set.disjoint_left.mp hdisj haX haY⟩

private theorem murphyStdRowSet_eq_span_not_mem {n : ℕ} {X Y : Set n.Partition}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Set.univ) :
    murphyStdRowSet R X = Submodule.span R
      {x | ∃ B : StdBitableau n, B.shape ∉ Y ∧ x = murphyRowElem R B.toBitableau} := by
  rw [murphyStdRowSet_def]; congr 1; ext x
  exact exists_congr fun B ↦
    and_congr_left fun _ ↦ (not_mem_iff_mem_of_disjoint_union hdisj hunion B.shape).symm

/-- Under a non-dominated partition split `X ⊔ Y = univ`, `(murphyStdRowSet R X)⊥` is contained
in `murphyStdColSet R Y`. -/
theorem groupDotOrth_murphyStdRowSet_le_murphyStdColSet {n : ℕ} {X Y : Set n.Partition}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Set.univ)
    (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam) :
    MonoidAlgebra.groupDotOrth R (murphyStdRowSet R X : Set (MonoidAlgebra R (Perm (Fin n)))) ≤
      murphyStdColSet R Y := by
  rw [murphyStdRowSet_eq_span_not_mem hdisj hunion, murphyStdColSet_def]
  refine groupDotOrth_span_murphyRow_le_span_murphyCol (fun B : StdBitableau n ↦ B.shape ∈ Y)
    fun B C hPB hnPC _ ↦ groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_not_dominates <| by
      simpa [StdBitableau.toBitableau_def] using
        hnd C.shape ((not_mem_iff_mem_of_disjoint_union hdisj hunion C.shape).mp hnPC) B.shape hPB

/-- Under a non-dominated partition split `X ⊔ Y = univ`, `(murphyStdColSet R Y)⊥` is contained
in `murphyStdRowSet R X`. -/
theorem groupDotOrth_murphyStdColSet_le_murphyStdRowSet {n : ℕ} {X Y : Set n.Partition}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Set.univ)
    (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam) :
    MonoidAlgebra.groupDotOrth R (murphyStdColSet R Y : Set (MonoidAlgebra R (Perm (Fin n)))) ≤
      murphyStdRowSet R X := by
  rw [murphyStdRowSet_eq_span_not_mem hdisj hunion, murphyStdColSet_def]
  refine groupDotOrth_span_murphyCol_le_span_murphyRow (fun B : StdBitableau n ↦ B.shape ∈ Y)
    fun B C hPB hnPC _ ↦ groupDotBilin_murphyColElem_murphyRowElem_eq_zero_of_not_dominates <| by
      simpa [StdBitableau.toBitableau_def] using
        hnd C.shape ((not_mem_iff_mem_of_disjoint_union hdisj hunion C.shape).mp hnPC) B.shape hPB

/-- **Two-sided Murphy ideal theorem (row part)**: for a disjoint cover `X ∪ Y = univ` with no
partition in `Y` dominating any partition in `X`, `murphyStdRowSet R X` is a two-sided ideal of
`MonoidAlgebra R (Perm (Fin n))` equal to `murphyAllRowSet R X` and to `(murphyStdColSet R Y)⊥`.
-/
theorem murphyStdRowSet_twoSided_orth {n : ℕ} {X Y : Set n.Partition}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Set.univ)
    (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam) :
    (∀ a x, x ∈ murphyStdRowSet R X → a * x ∈ murphyStdRowSet R X) ∧
    (∀ a x, x ∈ murphyStdRowSet R X → x * a ∈ murphyStdRowSet R X) ∧
    murphyStdRowSet R X = murphyAllRowSet R X ∧
    murphyStdRowSet R X = MonoidAlgebra.groupDotOrth R
      (murphyStdColSet R Y : Set (MonoidAlgebra R (Perm (Fin n)))) := by
  have heqAll : murphyStdRowSet R X = murphyAllRowSet R X :=
    le_antisymm (murphyStdRowSet_le_murphyAllRowSet R X)
      ((murphyAllRowSet_le_groupDotOrth_murphyStdColSet hnd).trans
        (groupDotOrth_murphyStdColSet_le_murphyStdRowSet hdisj hunion hnd))
  exact ⟨fun a x hx ↦ heqAll ▸ mul_mem_murphyAllRowSet_left X a (heqAll ▸ hx),
    fun a x hx ↦ heqAll ▸ mul_mem_murphyAllRowSet_right X a (heqAll ▸ hx), heqAll,
    le_antisymm ((murphyStdRowSet_le_murphyAllRowSet R X).trans
      (murphyAllRowSet_le_groupDotOrth_murphyStdColSet hnd))
      (groupDotOrth_murphyStdColSet_le_murphyStdRowSet hdisj hunion hnd)⟩

/-- **Two-sided Murphy ideal theorem (column part)**: for a disjoint cover `X ∪ Y = univ` with no
partition in `Y` dominating any partition in `X`, `murphyStdColSet R Y` is a two-sided ideal of
`MonoidAlgebra R (Perm (Fin n))` equal to `murphyAllColSet R Y` and to `(murphyStdRowSet R X)⊥`.
-/
theorem murphyStdColSet_twoSided_orth {n : ℕ} {X Y : Set n.Partition}
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = Set.univ)
    (hnd : ∀ lam ∈ X, ∀ μ ∈ Y, ¬ μ.Dominates lam) :
    (∀ a x, x ∈ murphyStdColSet R Y → a * x ∈ murphyStdColSet R Y) ∧
    (∀ a x, x ∈ murphyStdColSet R Y → x * a ∈ murphyStdColSet R Y) ∧
    murphyStdColSet R Y = murphyAllColSet R Y ∧
    murphyStdColSet R Y = MonoidAlgebra.groupDotOrth R
      (murphyStdRowSet R X : Set (MonoidAlgebra R (Perm (Fin n)))) := by
  have heqAll : murphyStdColSet R Y = murphyAllColSet R Y :=
    le_antisymm (murphyStdColSet_le_murphyAllColSet R Y)
      ((murphyAllColSet_le_groupDotOrth_murphyStdRowSet hnd).trans
        (groupDotOrth_murphyStdRowSet_le_murphyStdColSet hdisj hunion hnd))
  exact ⟨fun a x hx ↦ heqAll ▸ mul_mem_murphyAllColSet_left Y a (heqAll ▸ hx),
    fun a x hx ↦ heqAll ▸ mul_mem_murphyAllColSet_right Y a (heqAll ▸ hx), heqAll,
    le_antisymm ((murphyStdColSet_le_murphyAllColSet R Y).trans
      (murphyAllColSet_le_groupDotOrth_murphyStdRowSet hnd))
      (groupDotOrth_murphyStdRowSet_le_murphyStdColSet hdisj hunion hnd)⟩

end TwoSidedOrth

/-! ### Part 3: Length-Filtered Two-Sided Ideals -/

section LengthFiltered

/-- The `R`-submodule spanned by standard row Murphy elements of shape length `≤ k`. -/
noncomputable def murphyStdRowLenLe (R : Type*) [CommRing R] (n k : ℕ) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  murphyStdRowSet R {lam : n.Partition | lam.parts.card ≤ k}

/-- Definitional unfolding of `murphyStdRowLenLe`. -/
theorem murphyStdRowLenLe_def (R : Type*) [CommRing R] (n k : ℕ) :
    murphyStdRowLenLe R n k = murphyStdRowSet R {lam : n.Partition | lam.parts.card ≤ k} := by
  rw [murphyStdRowLenLe]

/-- The `R`-submodule spanned by standard column Murphy elements of shape length `> k`. -/
noncomputable def murphyStdColLenGt (R : Type*) [CommRing R] (n k : ℕ) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  murphyStdColSet R {lam : n.Partition | k < lam.parts.card}

/-- Definitional unfolding of `murphyStdColLenGt`. -/
theorem murphyStdColLenGt_def (R : Type*) [CommRing R] (n k : ℕ) :
    murphyStdColLenGt R n k = murphyStdColSet R {lam : n.Partition | k < lam.parts.card} := by
  rw [murphyStdColLenGt]

/-- The `R`-submodule spanned by all row Murphy elements of shape length `≤ k`. -/
noncomputable def murphyAllRowLenLe (R : Type*) [CommRing R] (n k : ℕ) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  murphyAllRowSet R {lam : n.Partition | lam.parts.card ≤ k}

/-- Definitional unfolding of `murphyAllRowLenLe`. -/
theorem murphyAllRowLenLe_def (R : Type*) [CommRing R] (n k : ℕ) :
    murphyAllRowLenLe R n k = murphyAllRowSet R {lam : n.Partition | lam.parts.card ≤ k} := by
  rw [murphyAllRowLenLe]

/-- The `R`-submodule spanned by all column Murphy elements of shape length `> k`. -/
noncomputable def murphyAllColLenGt (R : Type*) [CommRing R] (n k : ℕ) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  murphyAllColSet R {lam : n.Partition | k < lam.parts.card}

/-- Definitional unfolding of `murphyAllColLenGt`. -/
theorem murphyAllColLenGt_def (R : Type*) [CommRing R] (n k : ℕ) :
    murphyAllColLenGt R n k = murphyAllColSet R {lam : n.Partition | k < lam.parts.card} := by
  rw [murphyAllColLenGt]

private theorem disjoint_lenLe_lenGt (n k : ℕ) :
    Disjoint {lam : n.Partition | lam.parts.card ≤ k} {lam : n.Partition | k < lam.parts.card} :=
  Set.disjoint_left.mpr fun _ (hle : _ ≤ k) (hgt : k < _) ↦ Nat.not_lt_of_ge hle hgt

private theorem union_lenLe_lenGt (n k : ℕ) :
    {lam : n.Partition | lam.parts.card ≤ k} ∪ {lam : n.Partition | k < lam.parts.card} =
      Set.univ := by ext lam; exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt lam.parts.card k⟩

variable {R : Type*} [CommRing R]

/-- **Length-filtered two-sided Murphy ideal theorem (row part)**: `murphyStdRowLenLe R n k` is a
two-sided ideal equal to `murphyAllRowLenLe R n k` and to `(murphyStdColLenGt R n k)⊥`. -/
theorem murphyStdRowLenLe_twoSided_orth (n k : ℕ) :
    (∀ a x, x ∈ murphyStdRowLenLe R n k → a * x ∈ murphyStdRowLenLe R n k) ∧
    (∀ a x, x ∈ murphyStdRowLenLe R n k → x * a ∈ murphyStdRowLenLe R n k) ∧
    murphyStdRowLenLe R n k = murphyAllRowLenLe R n k ∧
    murphyStdRowLenLe R n k = MonoidAlgebra.groupDotOrth R
      (murphyStdColLenGt R n k : Set (MonoidAlgebra R (Perm (Fin n)))) := by
  rw [murphyStdRowLenLe_def, murphyAllRowLenLe_def, murphyStdColLenGt_def]
  exact murphyStdRowSet_twoSided_orth (disjoint_lenLe_lenGt n k) (union_lenLe_lenGt n k)
    fun _ hlam _ hμ ↦ not_dominates_of_parts_card_lt (lt_of_le_of_lt hlam hμ)

/-- **Length-filtered two-sided Murphy ideal theorem (column part)**: `murphyStdColLenGt R n k` is
a two-sided ideal equal to `murphyAllColLenGt R n k` and to `(murphyStdRowLenLe R n k)⊥`. -/
theorem murphyStdColLenGt_twoSided_orth (n k : ℕ) :
    (∀ a x, x ∈ murphyStdColLenGt R n k → a * x ∈ murphyStdColLenGt R n k) ∧
    (∀ a x, x ∈ murphyStdColLenGt R n k → x * a ∈ murphyStdColLenGt R n k) ∧
    murphyStdColLenGt R n k = murphyAllColLenGt R n k ∧
    murphyStdColLenGt R n k = MonoidAlgebra.groupDotOrth R
      (murphyStdRowLenLe R n k : Set (MonoidAlgebra R (Perm (Fin n)))) := by
  rw [murphyStdColLenGt_def, murphyAllColLenGt_def, murphyStdRowLenLe_def]
  exact murphyStdColSet_twoSided_orth (disjoint_lenLe_lenGt n k) (union_lenLe_lenGt n k)
    fun _ hlam _ hμ ↦ not_dominates_of_parts_card_lt (lt_of_le_of_lt hlam hμ)

end LengthFiltered

/-! ### Part 4: Subset Antisymmetrizers and Generation of Length-Filtered Ideals -/

section SignIntegralCharacterization
variable {R : Type*} [CommRing R]

/-- Transport of `TauCeti.antisymmetrizerOn` along `permAlgCongr R h`. -/
theorem permAlgCongr_antisymmetrizerOn {m n : ℕ} (h : m = n) (X : Finset (Fin m)) :
    permAlgCongr R h (TauCeti.antisymmetrizerOn R X) =
      TauCeti.antisymmetrizerOn R (X.map (finCongr h).toEmbedding) := by
  ext σ
  rw [coeff_permAlgCongr, TauCeti.antisymmetrizerOn_coeff, TauCeti.antisymmetrizerOn_coeff,
    Perm.sign_permCongr]
  have hiff : (∀ k ∉ X, ((finCongr h.symm).permCongr σ) k = k) ↔
      (∀ k ∉ X.map (finCongr h).toEmbedding, σ k = k) :=
    ⟨fun hfix k hk ↦ (finCongr h).symm.injective (by
        have hpre : (finCongr h).symm k ∉ X := fun hm ↦
          hk (Finset.mem_map.mpr ⟨_, hm, by simp⟩)
        simpa [Equiv.permCongr_apply] using hfix _ hpre),
     fun hfix k hk ↦ by
       change (finCongr h).symm (σ (finCongr h k)) = k
       rw [hfix (finCongr h k) (by simpa using hk), Equiv.symm_apply_apply]⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- The number of entries in column `j` of a Young tableau `t` of shape `μ` equals `μ.colLen j`. -/
theorem card_colEntries_eq_colLen {μ : YoungDiagram} (t : YoungTableau μ) (j : ℕ) :
    (colEntries t j).card = μ.colLen j := by
  rw [colEntries_def, YoungTableau.card_filter_colIndex_eq]

private theorem coeff_sum_filter_sign {α : Type*} [DecidableEq α] [Fintype α]
    (p : Perm α → Prop) [DecidablePred p] (σ : Perm α) :
    (∑ τ ∈ Finset.univ.filter p, single τ ((Perm.sign τ : ℤ) : R)).coeff σ =
      if p σ then ((Perm.sign σ : ℤ) : R) else 0 := by
  classical
  rw [MonoidAlgebra.coeff_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single σ (fun _ _ hτσ ↦ ite_eq_right_iff.mpr fun e ↦ absurd e hτσ)
      (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩) hm)]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn
  · exact Finset.sum_eq_zero fun τ hτ ↦
      ite_eq_right_iff.mpr fun e ↦ absurd (e ▸ (Finset.mem_filter.mp hτ).2) h

private theorem fix_of_notMem_colZero {μ : YoungDiagram} {t : YoungTableau μ}
    {a : Perm (Fin μ.card)} (ha : ∀ k ∉ colEntries t 0, a k = k)
    {k : Fin μ.card} (hk : colIndex t k ≠ 0) : a k = k :=
  ha k (by simpa [mem_colEntries_iff] using hk)

private theorem mem_colSubgroup_of_fix_compl_colZero {μ : YoungDiagram} {t : YoungTableau μ}
    {a : Perm (Fin μ.card)} (ha : ∀ k ∉ colEntries t 0, a k = k) : a ∈ colSubgroup t :=
  mem_colSubgroup.mpr fun k ↦ by
    by_cases hk : colIndex t k = 0
    · by_contra hne
      exact hne (congrArg (colIndex t) (a.injective (fix_of_notMem_colZero ha (hk ▸ hne))))
    · rw [fix_of_notMem_colZero ha hk]

private theorem commute_colZero_colPos {μ : YoungDiagram} {t : YoungTableau μ}
    {a b : Perm (Fin μ.card)} (ha : ∀ k ∉ colEntries t 0, a k = k)
    (hb_col : b ∈ colSubgroup t) (hb_fix : ∀ k, colIndex t k = 0 → b k = k) :
    a * b = b * a := by
  ext k; simp only [Perm.coe_mul, Function.comp_apply]
  by_cases hk : colIndex t k = 0
  · have hak : colIndex t (a k) = 0 := by
      by_contra hne
      exact hne (hk ▸ congrArg (colIndex t) (a.injective (fix_of_notMem_colZero ha hne)))
    rw [hb_fix k hk, hb_fix (a k) hak]
  · rw [fix_of_notMem_colZero ha hk,
    fix_of_notMem_colZero ha (by rwa [mem_colSubgroup.mp hb_col k])]

private def restrictColPerm {μ : YoungDiagram} (t : YoungTableau μ) (σ : Perm (Fin μ.card))
    (hσ : σ ∈ colSubgroup t) (isZero : Bool) : Perm (Fin μ.card) :=
  have hcol : ∀ k, colIndex t (σ k) = colIndex t k := mem_colSubgroup.mp hσ
  have hinv : ∀ k, colIndex t (σ.symm k) = colIndex t k :=
    mem_colSubgroup.mp (Subgroup.inv_mem _ hσ)
  ⟨fun k ↦ if decide (colIndex t k = 0) = isZero then σ k else k,
   fun k ↦ if decide (colIndex t k = 0) = isZero then σ.symm k else k,
   fun k ↦ by by_cases h : decide (colIndex t k = 0) = isZero <;> simp [h, hcol k],
   fun k ↦ by by_cases h : decide (colIndex t k = 0) = isZero <;> simp [h, hinv k]⟩

/-- **First-column factorization of `columnAntisymmetrizer`**: for any Young tableau `t`, there
exists `r` in the group algebra commuting with `TauCeti.antisymmetrizerOn R (colEntries t 0)`
whose product with it equals `columnAntisymmetrizer (R := R) t`. -/
theorem exists_columnAntisymmetrizer_eq_antisymmetrizerOn_zero_mul {μ : YoungDiagram}
    (t : YoungTableau μ) :
    ∃ r : MonoidAlgebra R (Perm (Fin μ.card)),
      columnAntisymmetrizer (R := R) t = TauCeti.antisymmetrizerOn R (colEntries t 0) * r ∧
      columnAntisymmetrizer (R := R) t = r * TauCeti.antisymmetrizerOn R (colEntries t 0) := by
  classical
  -- Step 1: Decompose `colSubgroup t` into first-column permutations `F₁` and complement `F₂`.
  let F₁ := Finset.univ.filter fun a : Perm (Fin μ.card) ↦ ∀ k ∉ colEntries t 0, a k = k
  let F₂ := Finset.univ.filter fun b : Perm (Fin μ.card) ↦
    b ∈ colSubgroup t ∧ ∀ k, colIndex t k = 0 → b k = k
  let F₁₂ := Finset.univ.filter fun σ : Perm (Fin μ.card) ↦ σ ∈ colSubgroup t
  let r : MonoidAlgebra R (Perm (Fin μ.card)) := ∑ b ∈ F₂, single b ((Perm.sign b : ℤ) : R)
  have hA : TauCeti.antisymmetrizerOn R (colEntries t 0) =
      ∑ a ∈ F₁, single a ((Perm.sign a : ℤ) : R) := by
    ext σ; rw [TauCeti.antisymmetrizerOn_coeff, coeff_sum_filter_sign]; split_ifs <;> rfl
  have hC : columnAntisymmetrizer (R := R) t = ∑ σ ∈ F₁₂, single σ ((Perm.sign σ : ℤ) : R) := by
    ext σ; rw [columnAntisymmetrizer_coeff, coeff_sum_filter_sign]
  -- Step 2: Prove `columnAntisymmetrizer t = antisymmetrizerOn (colEntries t 0) * r` by bijection.
  have hleft : columnAntisymmetrizer (R := R) t =
      TauCeti.antisymmetrizerOn R (colEntries t 0) * r := by
    rw [hA, hC]; dsimp only [r]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    rw [← Finset.sum_product']; symm
    refine Finset.sum_nbij (fun p : Perm (Fin μ.card) × Perm (Fin μ.card) ↦ p.1 * p.2)
      (fun ⟨a, b⟩ hp ↦ ?_) (fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq ↦ ?_)
      (fun σ hσ ↦ ?_) (fun ⟨a, b⟩ _ ↦ by rw [map_mul, Units.val_mul, Int.cast_mul])
    · rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      have ha_col := mem_colSubgroup_of_fix_compl_colZero (Finset.mem_filter.mp ha).2
      exact Finset.mem_coe.mpr <| Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subgroup.mul_mem _ ha_col (Finset.mem_filter.mp hb).2.1⟩
    · rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
      have ha_eq : a₁ = a₂ := Equiv.ext fun k ↦ by
        by_cases hk : colIndex t k = 0
        · have hval := congrFun (congrArg DFunLike.coe heq) k
          simp only [Perm.coe_mul, Function.comp_apply] at hval
          rwa [(Finset.mem_filter.mp hb₁).2.2 k hk, (Finset.mem_filter.mp hb₂).2.2 k hk] at hval
        · rw [fix_of_notMem_colZero (Finset.mem_filter.mp ha₁).2 hk,
            fix_of_notMem_colZero (Finset.mem_filter.mp ha₂).2 hk]
      subst ha_eq; exact Prod.ext rfl (mul_left_cancel heq)
    · have hσ_col := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
      have hcol_σ := mem_colSubgroup.mp hσ_col
      refine ⟨(restrictColPerm t σ hσ_col true, restrictColPerm t σ hσ_col false),
        Finset.mem_coe.mpr <| Finset.mem_product.mpr ⟨?_, ?_⟩, Equiv.ext fun k ↦ ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩
        simp [restrictColPerm, show colIndex t k ≠ 0 by simpa [mem_colEntries_iff] using hk]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_colSubgroup.mpr fun k ↦ by
          by_cases hk : colIndex t k = 0 <;> simp [restrictColPerm, hk, hcol_σ k],
          fun k hk ↦ by simp [restrictColPerm, hk]⟩
      · change restrictColPerm t σ hσ_col true (restrictColPerm t σ hσ_col false k) = σ k
        by_cases hk : colIndex t k = 0 <;> simp [restrictColPerm, hk, hcol_σ k]
  -- Step 3: Deduce the opposite order using disjoint-support commutation between `F₁` and `F₂`.
  refine ⟨r, hleft, hleft.trans ?_⟩
  rw [hA]; dsimp only [r]
  rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  have hb2 := (Finset.mem_filter.mp hb).2
  rw [commute_colZero_colPos (Finset.mem_filter.mp ha).2 hb2.1 hb2.2, mul_comm]

/-- If every column `j ≥ 1` of `μ` has length at most `1`, then the column antisymmetrizer of any
tableau `t` of shape `μ` equals the antisymmetrizer of its first column `colEntries t 0`. -/
theorem columnAntisymmetrizer_eq_antisymmetrizerOn_zero_of_colLen_le_one {μ : YoungDiagram}
    (t : YoungTableau μ) (hcol : ∀ j, 1 ≤ j → μ.colLen j ≤ 1) :
    columnAntisymmetrizer (R := R) t = TauCeti.antisymmetrizerOn R (colEntries t 0) := by
  ext σ
  rw [columnAntisymmetrizer_coeff, TauCeti.antisymmetrizerOn_coeff]
  have hiff : σ ∈ colSubgroup t ↔ ∀ k ∉ colEntries t 0, σ k = k := by
    constructor
    · intro hσ k hk
      have hne : colIndex t k ≠ 0 := by simpa [mem_colEntries_iff] using hk
      have hle : (colEntries t (colIndex t k)).card ≤ 1 := by
        rw [card_colEntries_eq_colLen]; exact hcol _ (Nat.pos_of_ne_zero hne)
      exact Finset.card_le_one.mp hle (σ k)
        (mem_colEntries_iff.mpr (mem_colSubgroup.mp hσ k)) k (mem_colEntries_iff.mpr rfl)
    · intro hfix
      refine mem_colSubgroup.mpr fun k ↦ ?_
      by_cases hk : colIndex t k = 0
      · by_contra hne
        have hne' : colIndex t (σ k) ≠ 0 := by rwa [hk] at hne
        have hfix' : σ (σ k) = σ k := hfix (σ k) (by simpa [mem_colEntries_iff] using hne')
        exact hne (congrArg (colIndex t) (σ.injective hfix'))
      · rw [hfix k (by simpa [mem_colEntries_iff] using hk)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

end SignIntegralCharacterization

/-- The `R`-submodule of `MonoidAlgebra R (Perm (Fin n))` spanned by subset antisymmetrizers
`TauCeti.antisymmetrizerOn R X` over subsets `X : Finset (Fin n)` with `k < X.card`. -/
noncomputable def signIntegralSpan (R : Type*) [CommRing R] (n k : ℕ) :
    Submodule R (MonoidAlgebra R (Perm (Fin n))) :=
  Submodule.span R {x | ∃ X : Finset (Fin n), k < X.card ∧ x = TauCeti.antisymmetrizerOn R X}

/-- Definitional unfolding of `signIntegralSpan`. -/
theorem signIntegralSpan_def (R : Type*) [CommRing R] (n k : ℕ) :
    signIntegralSpan R n k = Submodule.span R
      {x | ∃ X : Finset (Fin n), k < X.card ∧ x = TauCeti.antisymmetrizerOn R X} := by
  rw [signIntegralSpan]

section SignIntegralCharacterization
variable {R : Type*} [CommRing R]

private theorem murphyStdColLenGt_le_top_mul_signIntegralSpan (n k : ℕ) :
    murphyStdColLenGt R n k ≤ ⊤ * signIntegralSpan R n k := by
  rw [murphyStdColLenGt_def, murphyStdColSet_def, Submodule.span_le]; rintro _ ⟨B, hB, rfl⟩
  rw [SetLike.mem_coe, murphyColElem_def, StdBitableau.toBitableau_def,
    murphyCol_eq_mul_symm R (relabel_relabelPerm B.left.toTableau B.right.toTableau).symm,
    murphyColSymm_def]
  rcases exists_columnAntisymmetrizer_eq_antisymmetrizerOn_zero_mul (R := R) B.left.toTableau with
    ⟨l, _, hl⟩
  rw [hl, map_mul, permAlgCongr_antisymmetrizerOn, ← mul_assoc, ← smul_mul_assoc]
  refine Submodule.mul_mem_mul trivial (signIntegralSpan_def R n k ▸ Submodule.subset_span
    ⟨(colEntries B.left.toTableau 0).map
      (finCongr (card_ofPartition B.shape)).toEmbedding, ?_, rfl⟩)
  rw [Finset.card_map, card_colEntries_eq_colLen, YoungDiagram.colLen_zero_ofPartition]; exact hB

private theorem murphyStdColLenGt_le_signIntegralSpan_mul_top (n k : ℕ) :
    murphyStdColLenGt R n k ≤ signIntegralSpan R n k * ⊤ := by
  rw [murphyStdColLenGt_def, murphyStdColSet_def, Submodule.span_le]; rintro _ ⟨B, hB, rfl⟩
  rw [SetLike.mem_coe, murphyColElem_def, StdBitableau.toBitableau_def,
    murphyCol_eq_symm_mul R (relabel_relabelPerm B.left.toTableau B.right.toTableau).symm,
    murphyColSymm_def]
  rcases exists_columnAntisymmetrizer_eq_antisymmetrizerOn_zero_mul (R := R) B.right.toTableau with
    ⟨r, hr, _⟩
  rw [hr, map_mul, permAlgCongr_antisymmetrizerOn, mul_assoc, ← mul_smul_comm]
  refine Submodule.mul_mem_mul (signIntegralSpan_def R n k ▸ Submodule.subset_span
    ⟨(colEntries B.right.toTableau 0).map
      (finCongr (card_ofPartition B.shape)).toEmbedding, ?_, rfl⟩) trivial
  rw [Finset.card_map, card_colEntries_eq_colLen, YoungDiagram.colLen_zero_ofPartition]; exact hB

private theorem exists_perm_map_eq {α : Type*} [Finite α] {A B : Finset α} (h : A.card = B.card) :
    ∃ σ : Perm α, A.map σ.toEmbedding = B := by
  classical
  let e : {x : α // x ∈ A} ≃ {x : α // x ∈ B} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h])
  refine ⟨Equiv.extendSubtype e, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp [h])⟩
  rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
  change Equiv.extendSubtype e x ∈ B
  rw [Equiv.extendSubtype_apply_of_mem e x hx]; exact (e ⟨x, hx⟩).2

private theorem antisymmetrizerOn_mem_murphyStdColLenGt {n k : ℕ} (X : Finset (Fin n))
    (hX : k < X.card) : TauCeti.antisymmetrizerOn R X ∈ murphyStdColLenGt R n k := by
  classical
  -- Step 1: Build the hook partition `μ = (n - p, 1^p)` of length `|X| > k`.
  have hX_le : X.card ≤ n := by simpa [Fintype.card_fin] using X.card_le_univ
  let p : ℕ := X.card - 1
  have hp_add : p + 1 = X.card := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))
  let μ : n.Partition :=
    ⟨(n - p) ::ₘ Multiset.replicate p 1, fun {i} hi ↦ (Multiset.mem_cons.mp hi).elim
      (fun _ ↦ by omega)
      (fun hi' ↦ by rw [Multiset.eq_of_mem_replicate hi']; exact Nat.zero_lt_one),
      by simp [Multiset.sum_replicate, smul_eq_mul]; omega⟩
  have hμ_card : μ.parts.card = X.card := by simp [μ, hp_add]
  -- Step 2: Transport a tableau `T` of shape `μ` so its first column entry set equals `X`.
  let e : Fin (ofPartition μ).card ≃ Fin n := finCongr (card_ofPartition μ)
  let X' : Finset (Fin (ofPartition μ).card) := X.map e.symm.toEmbedding
  let t₀ := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq (A := colEntries t₀ 0) (B := X') <| by
    rw [card_colEntries_eq_colLen, YoungDiagram.colLen_zero_ofPartition, hμ_card, Finset.card_map]
  let T : YoungTableau (ofPartition μ) := relabel σ t₀
  have hantisym : columnAntisymmetrizer (R := R) T = TauCeti.antisymmetrizerOn R X' := by
    rw [columnAntisymmetrizer_eq_antisymmetrizerOn_zero_of_colLen_le_one T fun j hj ↦ by
      rw [YoungDiagram.colLen_ofPartition]
      have hfilt : (Multiset.replicate p 1).filter (j < ·) = 0 := by
        rw [Multiset.filter_eq_nil]; intro a ha; rw [Multiset.eq_of_mem_replicate ha]; omega
      change (((n - p) ::ₘ Multiset.replicate p 1).filter (j < ·)).card ≤ 1
      rw [Multiset.filter_cons]; split_ifs <;> simp [hfilt]]
    rw [colEntries_relabel, hσ]
  -- Step 3: Identify `TauCeti.antisymmetrizerOn R X` with `murphyColSymm R T` in
  -- `murphyAllColLenGt`.
  have htrans : murphyColSymm R T = TauCeti.antisymmetrizerOn R X := by
    rw [murphyColSymm_def, hantisym, permAlgCongr_antisymmetrizerOn]; congr 1; ext z; simp [X', e]
  rw [← htrans, ← murphyCol_self, (murphyStdColLenGt_twoSided_orth (R := R) n k).2.2.1,
    murphyAllColLenGt_def, murphyAllColSet_def]
  exact Submodule.subset_span ⟨⟨μ, T, T⟩, by simpa [hμ_card] using hX, by rw [murphyColElem_def]⟩

private theorem top_mul_signIntegralSpan_mul_top_le_murphyStdColLenGt (n k : ℕ) :
    ⊤ * signIntegralSpan R n k * ⊤ ≤ murphyStdColLenGt R n k := by
  have hU : signIntegralSpan R n k ≤ murphyStdColLenGt R n k := by
    rw [signIntegralSpan_def, Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩; exact antisymmetrizerOn_mem_murphyStdColLenGt X hX
  have hleft : ⊤ * signIntegralSpan R n k ≤ murphyStdColLenGt R n k :=
    Submodule.mul_le.mpr fun a _ u hu ↦ (murphyStdColLenGt_twoSided_orth n k).1 a u (hU hu)
  exact Submodule.mul_le.mpr fun x hx b _ ↦
    (murphyStdColLenGt_twoSided_orth n k).2.1 b x (hleft hx)

/-- **Left-ideal generation of `murphyStdColLenGt`**: `murphyStdColLenGt R n k = ⊤ * U_k`. -/
theorem murphyStdColLenGt_eq_top_mul_signIntegralSpan (n k : ℕ) :
    murphyStdColLenGt R n k = ⊤ * signIntegralSpan R n k :=
  le_antisymm (murphyStdColLenGt_le_top_mul_signIntegralSpan n k) <|
    le_trans (fun x hx ↦ mul_one x ▸ Submodule.mul_mem_mul hx trivial)
      (top_mul_signIntegralSpan_mul_top_le_murphyStdColLenGt n k)

/-- **Right-ideal generation of `murphyStdColLenGt`**: `murphyStdColLenGt R n k = U_k * ⊤`. -/
theorem murphyStdColLenGt_eq_signIntegralSpan_mul_top (n k : ℕ) :
    murphyStdColLenGt R n k = signIntegralSpan R n k * ⊤ :=
  le_antisymm (murphyStdColLenGt_le_signIntegralSpan_mul_top n k) <|
    le_trans (Submodule.mul_le.mpr fun u hu _ _ ↦
        Submodule.mul_mem_mul (one_mul u ▸ Submodule.mul_mem_mul trivial hu) trivial)
      (top_mul_signIntegralSpan_mul_top_le_murphyStdColLenGt n k)

/-- **Two-sided ideal generation of `murphyStdColLenGt`**:
`murphyStdColLenGt R n k = ⊤ * U_k * ⊤`. -/
theorem murphyStdColLenGt_eq_top_mul_signIntegralSpan_mul_top (n k : ℕ) :
    murphyStdColLenGt R n k = ⊤ * signIntegralSpan R n k * ⊤ :=
  le_antisymm
    (by rw [murphyStdColLenGt_eq_top_mul_signIntegralSpan]
        exact fun x hx ↦ mul_one x ▸ Submodule.mul_mem_mul hx trivial)
    (top_mul_signIntegralSpan_mul_top_le_murphyStdColLenGt n k)

end SignIntegralCharacterization

end PaperLib.RepresentationTheory.SymmetricGroup
