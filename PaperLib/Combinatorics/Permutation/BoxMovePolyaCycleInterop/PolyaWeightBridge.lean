/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConvex.Basic
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Polya
public import TauCeti.Combinatorics.Enumerative.Partition.BoxMove

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Analysis.Convex.StrictMajorization
import PaperLib.Combinatorics.Enumerative.CycleIndex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Multiset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.GroupTheory.Perm.Partition

/-!
# Partition Box Moves, Majorization, Cycle Quotients, and Pólya Coloring Weight Monotonicity

This module bridges integer-partition dominance and single-box moves (`Nat.Partition.Dominates`,
`Nat.Partition.IsBoxMove` from `TauCeti.Combinatorics.Enumerative.Partition`), tuple majorization
and Schur convexity (`TauCeti.MajorizedBy`, `TauCeti.IsAntitoneRobinHoodStep`,
`PaperLib.SchurConvex.SchurConvexOn`, `PaperLib.SchurConvex.SchurConcaveOn` from
`PaperLib.Analysis.Convex.SchurConvex.Basic`), and Pólya's domain-action coloring weights on
permutation cycle quotients (`MulAction.coloringWeight`, `MulAction.fixedFunEquivSameCycleQuotient`
from `PaperLib.Combinatorics.Enumerative.CycleIndex.Polya`).

## Main declarations

* **Cycle quotients and fixed-coloring counts**: `sameCycleQuotientEquivOrbitQuotient`,
  `card_sameCycleQuotient_eq_card_parts_partition`,
  `natCard_sameCycleQuotient_eq_card_parts_partition`, `fixedFunEquiv_cyclePartition_card`,
  `fixedFunEquiv_cyclePartition_natCard`, `fixedBy_cyclePartition_card`,
  `partitionColoringWeightSum` (`_def`, `_one`),
  `sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum`,
  `finsum_fixedBy_coloringWeight_eq_partitionColoringWeightSum`.
* **Padded partition vectors and majorization**: `paddedParts` (`_def`, `_apply_lt`, `_apply_ge`,
  `_antitone`, `_nonneg`, `_injective`), `prefixSum_paddedParts`, `sum_paddedParts`,
  `dominates_iff_majorizedBy_paddedParts`, `isBoxMove_majorizedBy_paddedParts`,
  `isBoxMove_exists_antitoneRobinHoodStep`, `isBoxMove_schurConvexOn_le`,
  `dominates_schurConvexOn_le`, `isBoxMove_schurConcaveOn_le`, `dominates_schurConcaveOn_le`.
* **Coloring-weight majorization**: `isBoxMove_card_parts_le`, `dominates_card_parts_le`,
  `isBoxMove_fixedFun_card_le`, `dominates_fixedFun_card_le`, `sum_pow_succ_mul_sum_pow_ge_of_le`,
  `isBoxMove_partitionColoringWeightSum_mul_le`,
  `isBoxMove_partitionColoringWeightSum_le_of_card_parts_eq`,
  `dominates_partitionColoringWeightSum_mul_le`, `isBoxMove_coloringWeight_majorization`,
  `dominates_coloringWeight_majorization`, `isBoxMove_meanFixedColoringWeight_le`,
  `dominates_meanFixedColoringWeight_le`.
* **Cycle-partition Shannon entropy**: `cycleEntropy` (`_def`, `_nonneg`, `_indiscrete`, `_ones`,
  `_le_log`, `_eq_log_sub_sum_paddedParts`), `dominates_reflTransBoxMove_entropy_anti`,
  `reflTransGen_isBoxMove_cycleEntropy_anti`, `strictlyDominates_cycleEntropy_lt`,
  `isBoxMove_cycleEntropy_lt`.
* **Examples and counterexamples**: `symThree_boxMove_coloringWeight_entropy_witness`,
  `exists_incomparable_partition_six_not_dominates`,
  `exists_boxMove_raw_coloringWeight_sum_decreases`, `exists_nonConvex_sum_not_monotone_boxMove`.
-/

public section

namespace Combinatorics.PartitionBoxPolyaInterop

open Finset MulAction

/-! ### 1. Cycle quotients and monochromatic cycle-fixed coloring counts -/

section CycleQuotients

/-- Equivalence between the same-cycle quotient of `σ : Equiv.Perm α` and the orbit quotient of
`Subgroup.zpowers σ` acting on `α`. -/
def sameCycleQuotientEquivOrbitQuotient {α : Type*} (σ : Equiv.Perm α) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃
      orbitRel.Quotient (Subgroup.zpowers σ) α :=
  Quotient.congrRight fun _ _ ↦ σ.orbitRel_zpowers_apply.symm

/-- Applying `sameCycleQuotientEquivOrbitQuotient σ` to a cycle class recovers the `zpowers σ`
orbit class. -/
@[simp]
theorem sameCycleQuotientEquivOrbitQuotient_mk {α : Type*} (σ : Equiv.Perm α) (x : α) :
    sameCycleQuotientEquivOrbitQuotient σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) =
      Quotient.mk'' x := by rfl

/-- Applying `(sameCycleQuotientEquivOrbitQuotient σ).symm` to an orbit class recovers the
same-cycle class. -/
@[simp]
theorem sameCycleQuotientEquivOrbitQuotient_symm_mk'' {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (sameCycleQuotientEquivOrbitQuotient σ).symm (Quotient.mk'' x) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x := by rfl

/-- `Nat.card` version of `card_sameCycleQuotient_eq_card_parts_partition`, requiring no
`Fintype` instance on the quotient. -/
theorem natCard_sameCycleQuotient_eq_card_parts_partition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = σ.partition.parts.card := by
  classical
  have hcard :
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
        Nat.card (orbitRel.Quotient (Subgroup.zpowers σ) α) :=
    Nat.card_congr (sameCycleQuotientEquivOrbitQuotient σ)
  have hmult := congrArg Multiset.card σ.fullCycleType_eq_map_card_orbit
  rw [Equiv.Perm.fullCycleType_def, Multiset.card_map, Finset.card_val, Finset.card_univ] at hmult
  exact hcard.trans (Nat.card_eq_fintype_card.trans hmult.symm)

/-- The cardinality of the cycle quotient of `σ : Equiv.Perm α` equals the number of parts of
the cycle partition `σ.partition`. -/
theorem card_sameCycleQuotient_eq_card_parts_partition {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = σ.partition.parts.card := by
  rw [← Nat.card_eq_fintype_card, natCard_sameCycleQuotient_eq_card_parts_partition]

/-- The number of colorings `φ : α → C` fixed by `DomMulAct.mk g` equals
`Fintype.card C ^ (toPerm g : Equiv.Perm α).partition.parts.card`. -/
theorem fixedFunEquiv_cyclePartition_card {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] (g : G)
    [Fintype {φ : α → C // DomMulAct.mk g • φ = φ}] :
    Fintype.card {φ : α → C // DomMulAct.mk g • φ = φ} =
      Fintype.card C ^ (toPerm g : Equiv.Perm α).partition.parts.card := by
  classical
  let _ := Fintype.ofFinite
    (Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)))
  rw [Fintype.card_congr (fixedFunEquivSameCycleQuotient g), Fintype.card_fun,
    card_sameCycleQuotient_eq_card_parts_partition]

/-- `Nat.card` version of `fixedFunEquiv_cyclePartition_card`. -/
theorem fixedFunEquiv_cyclePartition_natCard {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] (g : G) :
    Nat.card {φ : α → C // DomMulAct.mk g • φ = φ} =
      Fintype.card C ^ (toPerm g : Equiv.Perm α).partition.parts.card := by
  classical
  let _ := Fintype.ofFinite {φ : α → C // DomMulAct.mk g • φ = φ}
  rw [Nat.card_eq_fintype_card, fixedFunEquiv_cyclePartition_card]

/-- `MulAction.fixedBy` cardinality formula in terms of the cycle partition of `toPerm g`. -/
theorem fixedBy_cyclePartition_card {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] (g : G)
    [Fintype (fixedBy (α → C) (DomMulAct.mk g))] :
    Fintype.card (fixedBy (α → C) (DomMulAct.mk g)) =
      Fintype.card C ^ (toPerm g : Equiv.Perm α).partition.parts.card := by
  classical
  let _ := Fintype.ofFinite {φ : α → C // DomMulAct.mk g • φ = φ}
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fixedBy),
    fixedFunEquiv_cyclePartition_card]

/-- The cycle-partition coloring weight sum $\prod_{k \in \mu} \sum_{c \in C} w(c)^k$ associated
to a color weight `w : C → S` and a partition `μ : n.Partition`. -/
def partitionColoringWeightSum {C S : Type*} [Fintype C] [CommSemiring S] {n : ℕ}
    (w : C → S) (μ : n.Partition) : S :=
  (μ.parts.map fun k ↦ ∑ c : C, w c ^ k).prod

/-- Definitional unfolding of `partitionColoringWeightSum`. -/
theorem partitionColoringWeightSum_def {C S : Type*} [Fintype C] [CommSemiring S] {n : ℕ}
    (w : C → S) (μ : n.Partition) :
    partitionColoringWeightSum w μ = (μ.parts.map fun k ↦ ∑ c : C, w c ^ k).prod := by rfl

/-- Under the constant weight `1`, `partitionColoringWeightSum` equals
`(Fintype.card C : S) ^ μ.parts.card`. -/
@[simp]
theorem partitionColoringWeightSum_one {C S : Type*} [Fintype C] [CommSemiring S] {n : ℕ}
    (μ : n.Partition) :
    partitionColoringWeightSum (fun _ : C ↦ (1 : S)) μ =
      (Fintype.card C : S) ^ μ.parts.card := by
  rw [partitionColoringWeightSum_def]
  have hmap :
      (μ.parts.map fun k ↦ ∑ _ : C, (1 : S) ^ k) =
        μ.parts.map (fun _ ↦ (Fintype.card C : S)) :=
    Multiset.map_congr rfl fun _ _ ↦ by simp
  rw [hmap, Multiset.map_const', Multiset.prod_replicate]

/-- Summing `MulAction.coloringWeight w` over all colorings fixed by `DomMulAct.mk g` equals
`partitionColoringWeightSum w (toPerm g : Equiv.Perm α).partition`. -/
theorem sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum {G α C S : Type*} [Group G]
    [MulAction G α] [Fintype α] [DecidableEq α] [Fintype C] [CommSemiring S] (w : C → S)
    (g : G) [Fintype (fixedBy (α → C) (DomMulAct.mk g))] :
    ∑ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.1 =
      partitionColoringWeightSum w (toPerm g : Equiv.Perm α).partition := by
  rw [sum_fixedBy_domMulAct_coloringWeight]
  change (MvPolynomial.eval₂Hom (Nat.castRingHom S) (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ)))
      (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) =
    partitionColoringWeightSum w (toPerm g : Equiv.Perm α).partition
  rw [Equiv.Perm.cycleMonomial_eq_prod_parts, map_multiset_prod, Multiset.map_map,
    partitionColoringWeightSum_def]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun k hk ↦ ?_)
  have hkpos : 0 < k := (toPerm g : Equiv.Perm α).partition.parts_pos hk
  dsimp [Function.comp_def]
  rw [dite_eq_left hkpos, MvPolynomial.eval₂_X]
  rfl

/-- `finsum` version of `sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum`, requiring no
`Fintype` instance on `fixedBy (α → C) (DomMulAct.mk g)`. -/
theorem finsum_fixedBy_coloringWeight_eq_partitionColoringWeightSum {G α C S : Type*} [Group G]
    [MulAction G α] [Fintype α] [DecidableEq α] [Fintype C] [CommSemiring S] (w : C → S)
    (g : G) :
    ∑ᶠ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.1 =
      partitionColoringWeightSum w (toPerm g : Equiv.Perm α).partition := by
  classical
  let _ := Fintype.ofFinite (fixedBy (α → C) (DomMulAct.mk g))
  rw [finsum_eq_sum_of_fintype, sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum]

end CycleQuotients

/-! ### 2. Padded partition vectors, dominance majorization, and Schur convexity -/

section PaddedPartsAndMajorization

private def listAt (L : List ℕ) (j : ℕ) : ℕ :=
  if h : j < L.length then L[j] else 0

@[simp] private theorem listAt_cons_zero (a : ℕ) (L : List ℕ) : listAt (a :: L) 0 = a := by
  simp [listAt]

@[simp] private theorem listAt_cons_succ (a : ℕ) (L : List ℕ) (j : ℕ) :
    listAt (a :: L) (j + 1) = listAt L j := by simp [listAt]

private theorem sum_take_eq_sum_range (L : List ℕ) (k : ℕ) :
    (L.take k).sum = ∑ j ∈ Finset.range (min k L.length), listAt L j := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.length_cons, Nat.succ_min_succ,
        Finset.sum_range_succ', listAt_cons_zero, listAt_cons_succ]
      rw [ih k, add_comm]

private theorem map_range_listAt {α : Type*} (f : ℕ → α) (L : List ℕ) :
    (List.range L.length).map (fun j ↦ f (listAt L j)) = L.map f := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, listAt_cons_zero, listAt_cons_succ, ih]

private def paddedPartsNat {n : ℕ} (μ : n.Partition) (i : Fin n) : ℕ :=
  listAt (μ.parts.sort (· ≥ ·)) i.1

private theorem paddedPartsNat_antitone {n : ℕ} (μ : n.Partition) :
    Antitone (paddedPartsNat μ) := by
  intro i j hij
  have hlen : (μ.parts.sort (· ≥ ·)).length = μ.parts.card := Multiset.length_sort _
  rcases lt_or_ge (j : ℕ) μ.parts.card with hj | hj
  · have hi : (i : ℕ) < μ.parts.card := lt_of_le_of_lt hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpair := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.parts (· ≥ ·))
      simp only [paddedPartsNat, listAt, hlen, dite_eq_left hi, dite_eq_left hj]
      exact hpair i.1 j.1 (hlen ▸ hi) (hlen ▸ hj) hlt
  · have hnot : ¬ (j : ℕ) < (μ.parts.sort (· ≥ ·)).length := by omega
    simp only [paddedPartsNat, listAt, dite_eq_right hnot]
    exact Nat.zero_le _

/-- The `n`-tuple obtained by sorting the parts of `μ : n.Partition` in nonincreasing order and
padding trailing entries with `0` up to length `n`. -/
def paddedParts {n : ℕ} (μ : n.Partition) : Fin n → ℝ :=
  fun i ↦ (paddedPartsNat μ i : ℝ)

/-- Definitional unfolding of `paddedParts`. -/
theorem paddedParts_def {n : ℕ} (μ : n.Partition) :
    paddedParts μ = fun i : Fin n ↦
      if h : (i : ℕ) < μ.parts.card then
        ((μ.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact h) : ℝ)
      else 0 := by
  ext i
  have hlen : (μ.parts.sort (· ≥ ·)).length = μ.parts.card := Multiset.length_sort _
  by_cases h : (i : ℕ) < μ.parts.card
  · have h' : (i : ℕ) < (μ.parts.sort (· ≥ ·)).length := hlen ▸ h
    simp only [paddedParts, paddedPartsNat, listAt, dite_eq_left h, dite_eq_left h']
  · have h' : ¬ (i : ℕ) < (μ.parts.sort (· ≥ ·)).length := hlen ▸ h
    simp only [paddedParts, paddedPartsNat, listAt, dite_eq_right h, dite_eq_right h',
      Nat.cast_zero]

/-- Inside the active length `(i : ℕ) < μ.parts.card`, `paddedParts μ i` equals the `i`-th
decreasingly sorted part of `μ`. -/
theorem paddedParts_apply_lt {n : ℕ} (μ : n.Partition) {i : Fin n} (hi : (i : ℕ) < μ.parts.card) :
    paddedParts μ i =
      ((μ.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact hi) : ℝ) := by
  rw [paddedParts_def]
  dsimp only
  rw [dite_eq_left hi]

/-- Beyond the number of parts `μ.parts.card ≤ (i : ℕ)`, `paddedParts μ i` vanishes. -/
@[simp]
theorem paddedParts_apply_ge {n : ℕ} (μ : n.Partition) {i : Fin n} (hi : μ.parts.card ≤ (i : ℕ)) :
    paddedParts μ i = 0 := by
  rw [paddedParts_def]
  dsimp only
  rw [dite_eq_right (not_lt.mpr hi)]

/-- `paddedParts μ` is antitone (nonincreasing). -/
theorem paddedParts_antitone {n : ℕ} (μ : n.Partition) : Antitone (paddedParts μ) :=
  fun _ _ h ↦ Nat.cast_le.mpr (paddedPartsNat_antitone μ h)

/-- Every entry of `paddedParts μ` is nonnegative. -/
theorem paddedParts_nonneg {n : ℕ} (μ : n.Partition) (i : Fin n) : 0 ≤ paddedParts μ i :=
  Nat.cast_nonneg _

private theorem paddedParts_pos_of_lt {n : ℕ} (μ : n.Partition) {i : Fin n}
    (hi : (i : ℕ) < μ.parts.card) : 0 < paddedParts μ i := by
  rw [paddedParts_apply_lt μ hi]
  exact Nat.cast_pos.mpr
    (μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)))

/-- The map `μ ↦ paddedParts μ` is injective on `n.Partition`. -/
theorem paddedParts_injective {n : ℕ} : Function.Injective (paddedParts (n := n)) := by
  intro μ ν h
  have hcard_le : ∀ {p q : n.Partition}, paddedParts p = paddedParts q →
      p.parts.card ≤ q.parts.card := by
    intro p q hpq
    by_contra hlt
    have hq_lt : q.parts.card < p.parts.card := lt_of_not_ge hlt
    let i : Fin n := ⟨q.parts.card, lt_of_lt_of_le hq_lt p.card_parts_le⟩
    have hpos : 0 < paddedParts p i := paddedParts_pos_of_lt p hq_lt
    rw [hpq, paddedParts_apply_ge q le_rfl] at hpos
    exact lt_irrefl _ hpos
  have hcard : μ.parts.card = ν.parts.card := le_antisymm (hcard_le h) (hcard_le h.symm)
  apply Nat.Partition.sort_parts_injective
  refine List.ext_getElem (by simp [Multiset.length_sort, hcard]) fun j hj1 _ ↦ ?_
  have hjc : j < μ.parts.card := by rwa [Multiset.length_sort] at hj1
  have hval := congr_fun h ⟨j, lt_of_lt_of_le hjc μ.card_parts_le⟩
  rw [paddedParts_apply_lt μ hjc, paddedParts_apply_lt ν (hcard ▸ hjc)] at hval
  exact Nat.cast_injective hval

/-- Prefix sums of `paddedParts μ` match the partial sums of the decreasingly sorted parts
of `μ`. -/
theorem prefixSum_paddedParts {n : ℕ} (μ : n.Partition) (k : ℕ) :
    TauCeti.prefixSum k (paddedParts μ) = (((μ.parts.sort (· ≥ ·)).take k).sum : ℝ) := by
  rw [TauCeti.prefixSum_def]
  let L := μ.parts.sort (· ≥ ·)
  have hlen : L.length = μ.parts.card := Multiset.length_sort _
  let m := min k μ.parts.card
  have hm_le : m ≤ n := le_trans (min_le_right _ _) μ.card_parts_le
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k))
    (p := fun i : Fin n ↦ (i : ℕ) < μ.parts.card)]
  have hzero :
      ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).filter
          (fun i : Fin n ↦ ¬ (i : ℕ) < μ.parts.card), paddedParts μ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      paddedParts_apply_ge μ (not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [hzero, add_zero]
  have hbij :
      ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).filter
          (fun i : Fin n ↦ (i : ℕ) < μ.parts.card), paddedParts μ i =
        ∑ j ∈ Finset.range m, (listAt L j : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi'.1).2 hi'.2)
    · have hjm : j < m := Finset.mem_range.mp hj
      refine ⟨⟨j, lt_of_lt_of_le hjm hm_le⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨lt_of_lt_of_le hjm (min_le_left _ _), lt_of_lt_of_le hjm (min_le_right _ _)⟩
  rw [hbij, sum_take_eq_sum_range L k, hlen]
  norm_cast

/-- The entries of `paddedParts μ` sum to `n`. -/
@[simp]
theorem sum_paddedParts {n : ℕ} (μ : n.Partition) : ∑ i : Fin n, paddedParts μ i = (n : ℝ) := by
  have h := prefixSum_paddedParts μ n
  rw [TauCeti.prefixSum_of_le le_rfl] at h
  have hlen : (μ.parts.sort (· ≥ ·)).length ≤ n := by
    rw [Multiset.length_sort]; exact μ.card_parts_le
  rwa [List.take_of_length_le hlen, Nat.Partition.sum_sort_parts] at h

/-- Dominance on `n.Partition` is equivalent to majorization of padded part vectors. -/
theorem dominates_iff_majorizedBy_paddedParts {n : ℕ} {μ ν : n.Partition} :
    μ.Dominates ν ↔ TauCeti.MajorizedBy (paddedParts ν) (paddedParts μ) := by
  rw [Nat.Partition.dominates_iff, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone (paddedParts_antitone ν),
    TauCeti.decSort_eq_self_of_antitone (paddedParts_antitone μ)]
  have hsum : ∑ i : Fin n, paddedParts ν i = ∑ i : Fin n, paddedParts μ i := by
    rw [sum_paddedParts, sum_paddedParts]
  simp_rw [prefixSum_paddedParts, Nat.cast_le]
  exact ⟨fun h ↦ ⟨h, hsum⟩, fun h ↦ h.1⟩

/-- Every box move `ν.IsBoxMove μ` gives `TauCeti.MajorizedBy (paddedParts ν) (paddedParts μ)`. -/
theorem isBoxMove_majorizedBy_paddedParts {n : ℕ} {ν μ : n.Partition} (h : ν.IsBoxMove μ) :
    TauCeti.MajorizedBy (paddedParts ν) (paddedParts μ) :=
  dominates_iff_majorizedBy_paddedParts.mp h.dominates

private theorem filter_ne_zero_pair_zero (a : ℕ) :
    ({a + 1, 0} : Multiset ℕ).filter (· ≠ 0) = {a + 1} := by
  simp [Multiset.insert_eq_cons, Multiset.filter_singleton]

private theorem filter_ne_zero_pair {a b : ℕ} (hb : 0 < b) :
    ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) = {a + 1, b} := by
  simp [Multiset.insert_eq_cons, Multiset.filter_singleton, hb.ne']

private theorem multiset_map_paddedParts {n : ℕ} (μ : n.Partition) :
    Finset.univ.val.map (paddedParts μ) =
      μ.parts.map (Nat.cast : ℕ → ℝ) + Multiset.replicate (n - μ.parts.card) (0 : ℝ) := by
  classical
  let L := μ.parts.sort (· ≥ ·)
  have hlen : L.length = μ.parts.card := Multiset.length_sort _
  have hle : μ.parts.card ≤ n := μ.card_parts_le
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < μ.parts.card
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < μ.parts.card
  have hA_eq : A = (Finset.univ : Finset (Fin μ.parts.card)).map (Fin.castLEEmb hle) := by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hAB : A.card + B.card = n := by
    simpa only [A, B, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i : Fin n ↦ (i : ℕ) < μ.parts.card)
  have hBcard : B.card = n - μ.parts.card := by
    have hAcard : A.card = μ.parts.card := by rw [hA_eq, Finset.card_map, Finset.card_fin]
    omega
  have hsplit : Finset.univ.val = A.val + B.val := by
    rw [show A.val = (Finset.univ.val.filter (fun i : Fin n ↦ (i : ℕ) < μ.parts.card)) from rfl,
      show B.val = (Finset.univ.val.filter (fun i : Fin n ↦ ¬ (i : ℕ) < μ.parts.card)) from rfl]
    exact (Multiset.filter_add_not _ _).symm
  rw [hsplit, Multiset.map_add]
  congr 1
  · have hval_eq :
        (Finset.univ : Finset (Fin μ.parts.card)).map ⟨Fin.val, Fin.val_injective⟩ =
          Finset.range μ.parts.card := by
      ext j; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hj ↦ ⟨⟨j, hj⟩, rfl⟩⟩
    have hval_mult :
        ((Finset.univ : Finset (Fin μ.parts.card)).val.map Fin.val) =
          (Finset.range μ.parts.card).val := by
      simpa only [Finset.map_val, Function.Embedding.coeFn_mk] using congrArg Finset.val hval_eq
    have hA_map : A.val.map (paddedParts μ) =
        (Finset.range μ.parts.card).val.map (fun j ↦ (listAt L j : ℝ)) := by
      rw [hA_eq, Finset.map_val, Multiset.map_map, ← hval_mult, Multiset.map_map]; rfl
    rw [hA_map, ← hlen, Finset.range_val]
    change (↑(List.range L.length) : Multiset ℕ).map (fun j ↦ (listAt L j : ℝ)) = _
    rw [Multiset.map_coe, map_range_listAt, ← Multiset.map_coe, Multiset.sort_eq]
  · have hB_map : B.val.map (paddedParts μ) = B.val.map (fun _ ↦ (0 : ℝ)) :=
      Multiset.map_congr rfl fun i hi ↦
        paddedParts_apply_ge μ (not_lt.mp (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2)
    rw [hB_map, Multiset.map_const', Finset.card_val, hBcard]

private theorem sum_comp_paddedParts_eq_sum_parts {n : ℕ} (μ : n.Partition) (f : ℝ → ℝ)
    (hf0 : f 0 = 0) :
    ∑ i : Fin n, f (paddedParts μ i) = (μ.parts.map fun k : ℕ ↦ f (k : ℝ)).sum := by
  change (Finset.univ.val.map (f ∘ paddedParts μ)).sum = _
  rw [← Multiset.map_map, multiset_map_paddedParts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Multiset.map_replicate, Multiset.sum_replicate, hf0, smul_zero, add_zero]
  rfl

private theorem antitone_eq_of_map_univ_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hm : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have hle : ∀ {u v : Fin n → ℝ}, Antitone u → Antitone v →
      Finset.univ.val.map u = Finset.univ.val.map v → ∀ i, u i ≤ v i := by
    intro u v hu hv huv i
    set a := u i
    have hcount_eq : #{k : Fin n | a ≤ u k} = #{k : Fin n | a ≤ v k} := by
      have hflt := congrArg (fun m : Multiset ℝ ↦ (m.filter (a ≤ ·)).card) huv
      simp only [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val] at hflt
      rw [Finset.card_def, Finset.card_def]
      exact hflt
    have hi_le : (i : ℕ) + 1 ≤ #{k : Fin n | a ≤ u k} := by
      have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun k : Fin n ↦ a ≤ u k) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hu (Finset.mem_Iic.mp hk)
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    by_contra hlt
    have hvi : v i < a := lt_of_not_ge hlt
    have hsub : Finset.univ.filter (fun k : Fin n ↦ a ≤ v k) ⊆ Finset.Iio i := fun k hk ↦ by
      rw [Finset.mem_Iio, ← not_le]
      exact fun hik ↦ not_le.mpr hvi ((Finset.mem_filter.mp hk).2.trans (hv hik))
    have hcard_lt := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
    omega
  exact funext fun i ↦ le_antisymm (hle hf hg hm i) (hle hg hf hm.symm i)

private theorem boxMove_parts_decomposition {n : ℕ} {ν μ : n.Partition} {a b : ℕ}
    (hba : b < a)
    (heq : μ.parts + {a, b + 1} = ν.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)) :
    ∃ M : Multiset ℕ,
      μ.parts = M + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) ∧ ν.parts = M + {a, b + 1} := by
  have ha1_mem : a + 1 ∈ μ.parts := by
    have hmem : a + 1 ∈ ν.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨by simp, Nat.succ_ne_zero a⟩))
    rw [← heq, Multiset.mem_add] at hmem
    refine hmem.resolve_right ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    omega
  have hsub : ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) ≤ μ.parts := by
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · rw [filter_ne_zero_pair_zero]; exact Multiset.singleton_le.mpr ha1_mem
    · have hb_mem : b ∈ μ.parts := by
        have hmem : b ∈ ν.parts + ({a + 1, b} : Multiset ℕ).filter (· ≠ 0) :=
          Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨by simp, hbpos.ne'⟩))
        rw [← heq, Multiset.mem_add] at hmem
        refine hmem.resolve_right ?_
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        omega
      rw [filter_ne_zero_pair hbpos, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      have hle' : {a + 1} ≤ μ.parts := Multiset.singleton_le.mpr ha1_mem
      have hb_sub : b ∈ μ.parts - {a + 1} := by
        have hc : (μ.parts - {a + 1}).count b =
            μ.parts.count b - ({a + 1} : Multiset ℕ).count b := Multiset.count_sub _ _ _
        rw [Multiset.count_singleton, ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.sub_zero] at hc
        rw [← Multiset.count_pos, hc]
        exact Multiset.count_pos.mpr hb_mem
      calc
        ({a + 1} : Multiset ℕ) + {b} ≤ {a + 1} + (μ.parts - {a + 1}) :=
          add_le_add_right (Multiset.singleton_le.mpr hb_sub) _
        _ = μ.parts := by rw [add_comm, tsub_add_cancel_of_le hle']
  refine ⟨μ.parts - ({a + 1, b} : Multiset ℕ).filter (· ≠ 0),
    (tsub_add_cancel_of_le hsub).symm, ?_⟩
  have h1 := heq
  rw [(tsub_add_cancel_of_le hsub).symm, add_right_comm] at h1
  exact (add_right_cancel h1).symm

private theorem exists_fin_paddedPartsNat_eq_of_mem {n : ℕ} (μ : n.Partition) {m : ℕ}
    (hm : m ∈ μ.parts) : ∃ i : Fin n, paddedPartsNat μ i = m := by
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hm)
  have hjc : j < μ.parts.card := by rwa [← Multiset.length_sort (· ≥ ·)]
  refine ⟨⟨j, lt_of_lt_of_le hjc μ.card_parts_le⟩, ?_⟩
  simp only [paddedPartsNat, listAt, dite_eq_left hj_len]
  exact hj_eq

/-- Every single-box move `ν.IsBoxMove μ` induces an antitone Robin Hood step of size `1` from
`paddedParts μ` to `paddedParts ν`. -/
theorem isBoxMove_exists_antitoneRobinHoodStep {n : ℕ} {ν μ : n.Partition} (h : ν.IsBoxMove μ) :
    TauCeti.IsAntitoneRobinHoodStep (paddedParts μ) (paddedParts ν) ∧
      ∃ i j : Fin n, i < j ∧ 1 ≤ paddedParts μ i - paddedParts μ j ∧
        paddedParts ν = TauCeti.robinHood (paddedParts μ) i j 1 := by
  obtain ⟨a, b, hba, heq⟩ := Nat.Partition.isBoxMove_iff.mp h
  obtain ⟨M, hμM, hνM⟩ := boxMove_parts_decomposition hba heq
  obtain ⟨i₀, hi₀⟩ := exists_fin_paddedPartsNat_eq_of_mem μ (by
    rw [hμM]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨by simp, Nat.succ_ne_zero a⟩)))
  have hj₀_ex : ∃ j₀ : Fin n, paddedPartsNat μ j₀ = b := by
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have hcard_eq : μ.parts.card + 1 = ν.parts.card := by
        have hc := congrArg Multiset.card hμM
        have hc' := congrArg Multiset.card hνM
        rw [filter_ne_zero_pair_zero, Multiset.card_add, Multiset.card_singleton] at hc
        rw [Multiset.card_add, show ({a, 0 + 1} : Multiset ℕ).card = 2 by simp] at hc'
        omega
      refine ⟨⟨μ.parts.card, lt_of_lt_of_le (by omega) ν.card_parts_le⟩, ?_⟩
      simp [paddedPartsNat, listAt]
    · exact exists_fin_paddedPartsNat_eq_of_mem μ (by
        rw [hμM]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mpr ⟨by simp, hbpos.ne'⟩)))
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ paddedPartsNat μ k = a + 1
  let T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ paddedPartsNat μ k = b
  have hS : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
  have hT : T.Nonempty := ⟨j₀, by simp [T, hj₀]⟩
  let i : Fin n := S.max' hS
  let j : Fin n := T.min' hT
  have hi_val : paddedPartsNat μ i = a + 1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hj_val : paddedPartsNat μ j = b := (Finset.mem_filter.mp (T.min'_mem hT)).2
  have hij : i < j := by
    by_contra hnot
    have hnat := paddedPartsNat_antitone μ (not_lt.mp hnot)
    omega
  have hij_ne : i ≠ j := hij.ne
  let wNat : Fin n → ℕ := fun k ↦ if k = i then a else if k = j then b + 1 else paddedPartsNat μ k
  let w : Fin n → ℝ := TauCeti.robinHood (paddedParts μ) i j 1
  have hw_eq_nat : ∀ k : Fin n, w k = (wNat k : ℝ) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [w, wNat, TauCeti.robinHood_apply_left (paddedParts μ) hij_ne, paddedParts,
        hi_val]
    · by_cases hkj : k = j
      · subst hkj; simp [w, wNat, TauCeti.robinHood_apply_right (paddedParts μ) hij_ne, paddedParts,
          hj_val, hij_ne.symm]
      · simp [w, wNat, paddedParts, hki, hkj]
  have hw_i : wNat i = a := by simp [wNat]
  have hw_j : wNat j = b + 1 := by simp [wNat, hij_ne.symm]
  have hw_other : ∀ {k : Fin n}, k ≠ i → k ≠ j → wNat k = paddedPartsNat μ k := fun hki hkj ↦ by
    simp [wNat, hki, hkj]
  have hw_anti : Antitone w := fun x y hxy ↦ by
    rw [hw_eq_nat x, hw_eq_nat y, Nat.cast_le]
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    have h_gt_i : ∀ k : Fin n, i < k → paddedPartsNat μ k ≤ a := fun k hik ↦ by
      have hk_ne : paddedPartsNat μ k ≠ a + 1 := fun hk ↦
        not_le.mpr hik (S.le_max' k (by simp [S, hk]))
      have hk_le := paddedPartsNat_antitone μ hik.le
      omega
    have h_lt_j : ∀ k : Fin n, k < j → b + 1 ≤ paddedPartsNat μ k := fun k hkj ↦ by
      have hk_ne : paddedPartsNat μ k ≠ b := fun hk ↦
        not_le.mpr hkj (T.min'_le k (by simp [T, hk]))
      have hk_ge := paddedPartsNat_antitone μ hkj.le
      omega
    have hle_nat := paddedPartsNat_antitone μ hxy_lt.le
    by_cases hxi : x = i
    · subst hxi
      by_cases hyj : y = j
      · rw [hyj, hw_i, hw_j]; omega
      · rw [hw_i, hw_other hxy_lt.ne' hyj]; exact h_gt_i y hxy_lt
    · by_cases hxj : x = j
      · subst hxj; rw [hw_j, hw_other (hij.trans hxy_lt).ne' hxy_lt.ne']; omega
      · by_cases hyi : y = i
        · have := paddedPartsNat_antitone μ (hyi ▸ hxy_lt.le)
          rw [hyi, hw_i, hw_other hxi hxj]; omega
        · by_cases hyj : y = j
          · rw [hyj, hw_j, hw_other hxi hxj]; exact h_lt_j x (hyj ▸ hxy_lt)
          · rw [hw_other hxi hxj, hw_other hyi hyj]; exact hle_nat
  have hmap_w_eq : Finset.univ.val.map w = Finset.univ.val.map (paddedParts ν) := by
    let R : Finset (Fin n) := (Finset.univ.erase j).erase i
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
      Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ i⟩
    have huniv_eq : (Finset.univ : Finset (Fin n)) = insert i (insert j R) := by
      dsimp only [R]
      rw [Finset.insert_comm, Finset.insert_erase hi_mem, Finset.insert_erase (Finset.mem_univ j)]
    have hi_notin : i ∉ insert j R := by simp [R, hij_ne]
    have hj_notin : j ∉ R := fun hmem ↦
      Finset.notMem_erase j _ (Finset.mem_of_mem_erase hmem)
    have hmap_decomp : ∀ f : Fin n → ℝ,
        Finset.univ.val.map f = f i ::ₘ f j ::ₘ R.val.map f := fun f ↦ by
      conv_lhs => rw [huniv_eq]
      rw [Finset.insert_val_of_notMem hi_notin, Finset.insert_val_of_notMem hj_notin,
        Multiset.map_cons, Multiset.map_cons]
    have hrest : R.val.map w = R.val.map (paddedParts μ) :=
      Multiset.map_congr rfl fun k hk ↦ by
        have hk' : k ∈ (Finset.univ.erase j).erase i := Finset.mem_val.mp hk
        exact TauCeti.robinHood_apply_of_ne (paddedParts μ)
          (Finset.mem_erase.mp hk').1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk').2).1 _
    have hwi : w i = (a : ℝ) := by rw [hw_eq_nat i, hw_i]
    have hwj : w j = (b : ℝ) + 1 := by rw [hw_eq_nat j, hw_j, Nat.cast_add, Nat.cast_one]
    have hui : paddedParts μ i = (a : ℝ) + 1 := by simp [paddedParts, hi_val]
    have huj : paddedParts μ j = (b : ℝ) := by simp [paddedParts, hj_val]
    have hw_rel :
        Finset.univ.val.map w + {(a : ℝ) + 1, (b : ℝ)} =
          Finset.univ.val.map (paddedParts μ) + {(a : ℝ), (b : ℝ) + 1} := by
      rw [hmap_decomp w, hmap_decomp (paddedParts μ), hrest, hwi, hwj, hui, huj]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    have hμν_rel :
        Finset.univ.val.map (paddedParts μ) + {(a : ℝ), (b : ℝ) + 1} =
          Finset.univ.val.map (paddedParts ν) + {(a : ℝ) + 1, (b : ℝ)} := by
      rw [multiset_map_paddedParts μ, multiset_map_paddedParts ν, hμM, hνM]
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · have hcard_eq : (M + {a + 1}).card + 1 = (M + {a, 0 + 1}).card := by
          rw [Multiset.card_add, Multiset.card_singleton, Multiset.card_add,
            show ({a, 0 + 1} : Multiset ℕ).card = 2 by simp]
        have hle_ν : (M + {a, 0 + 1}).card ≤ n := hνM ▸ ν.card_parts_le
        have hrep :
            Multiset.replicate (n - (M + {a + 1}).card) (0 : ℝ) =
              (0 : ℝ) ::ₘ Multiset.replicate (n - (M + {a, 0 + 1}).card) (0 : ℝ) := by
          rw [show n - (M + {a + 1}).card = (n - (M + {a, 0 + 1}).card) + 1 by omega,
            Multiset.replicate_succ]
        rw [filter_ne_zero_pair_zero, hrep]
        simp only [Multiset.map_add, Multiset.insert_eq_cons, ← Multiset.singleton_add,
          Multiset.map_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
        abel
      · have hcard_eq : (M + {a + 1, b}).card = (M + {a, b + 1}).card := by
          simp [Multiset.card_add]
        rw [filter_ne_zero_pair hbpos, hcard_eq]
        simp only [Multiset.map_add, Multiset.insert_eq_cons, ← Multiset.singleton_add,
          Multiset.map_singleton, Nat.cast_add, Nat.cast_one]
        abel
    exact add_right_cancel (hw_rel.trans hμν_rel)
  have hui : paddedParts μ i = (a : ℝ) + 1 := by simp [paddedParts, hi_val]
  have huj : paddedParts μ j = (b : ℝ) := by simp [paddedParts, hj_val]
  have hba' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
  have hdiff : 1 ≤ paddedParts μ i - paddedParts μ j := by rw [hui, huj]; linarith
  have hstep : paddedParts ν = TauCeti.robinHood (paddedParts μ) i j 1 :=
    (antitone_eq_of_map_univ_eq hw_anti (paddedParts_antitone ν) hmap_w_eq).symm
  refine ⟨TauCeti.isAntitoneRobinHoodStep_iff.mpr ⟨paddedParts_antitone μ, paddedParts_antitone ν,
    i, j, 1, hij, zero_le_one, hdiff, hstep⟩, i, j, hij, hdiff, hstep⟩

/-- Schur-convex functions on `Ω` are monotone along single-box moves `ν.IsBoxMove μ`. -/
theorem isBoxMove_schurConvexOn_le {n : ℕ} {Ω : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : PaperLib.SchurConvex.SchurConvexOn Ω φ) {ν μ : n.Partition} (h : ν.IsBoxMove μ)
    (hν : paddedParts ν ∈ Ω) (hμ : paddedParts μ ∈ Ω) :
    φ (paddedParts ν) ≤ φ (paddedParts μ) :=
  hφ.le hν hμ (isBoxMove_majorizedBy_paddedParts h)

/-- Schur-convex functions on `Ω` are monotone along partition dominance `μ.Dominates ν`. -/
theorem dominates_schurConvexOn_le {n : ℕ} {Ω : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : PaperLib.SchurConvex.SchurConvexOn Ω φ) {μ ν : n.Partition} (hμν : μ.Dominates ν)
    (hν : paddedParts ν ∈ Ω) (hμ : paddedParts μ ∈ Ω) :
    φ (paddedParts ν) ≤ φ (paddedParts μ) :=
  hφ.le hν hμ (dominates_iff_majorizedBy_paddedParts.mp hμν)

/-- Schur-concave functions on `Ω` are antitone along single-box moves `ν.IsBoxMove μ`. -/
theorem isBoxMove_schurConcaveOn_le {n : ℕ} {Ω : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : PaperLib.SchurConvex.SchurConcaveOn Ω φ) {ν μ : n.Partition} (h : ν.IsBoxMove μ)
    (hν : paddedParts ν ∈ Ω) (hμ : paddedParts μ ∈ Ω) :
    φ (paddedParts μ) ≤ φ (paddedParts ν) :=
  hφ.le hν hμ (isBoxMove_majorizedBy_paddedParts h)

/-- Schur-concave functions on `Ω` are antitone along partition dominance `μ.Dominates ν`. -/
theorem dominates_schurConcaveOn_le {n : ℕ} {Ω : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : PaperLib.SchurConvex.SchurConcaveOn Ω φ) {μ ν : n.Partition} (hμν : μ.Dominates ν)
    (hν : paddedParts ν ∈ Ω) (hμ : paddedParts μ ∈ Ω) :
    φ (paddedParts μ) ≤ φ (paddedParts ν) :=
  hφ.le hν hμ (dominates_iff_majorizedBy_paddedParts.mp hμν)

end PaddedPartsAndMajorization

/-! ### 3. Monochromatic fixed-coloring count and coloring-weight majorization -/

section ColoringWeightMajorization

/-- A single-box move `ν.IsBoxMove μ` cannot increase the number of parts. -/
theorem isBoxMove_card_parts_le {n : ℕ} {ν μ : n.Partition} (h : ν.IsBoxMove μ) :
    μ.parts.card ≤ ν.parts.card := by
  obtain ⟨a, b, _, heq⟩ := Nat.Partition.isBoxMove_iff.mp h
  have hcard := congrArg Multiset.card heq
  simp only [Multiset.card_add] at hcard
  have hfilt : (({a + 1, b} : Multiset ℕ).filter (· ≠ 0)).card ≤ 2 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (by simp)
  have h2 : ({a, b + 1} : Multiset ℕ).card = 2 := by simp
  omega

/-- Partition dominance `μ.Dominates ν` implies `μ.parts.card ≤ ν.parts.card`. -/
theorem dominates_card_parts_le {n : ℕ} {μ ν : n.Partition} (h : μ.Dominates ν) :
    μ.parts.card ≤ ν.parts.card := by
  have hrt := Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp h
  clear h
  induction hrt with
  | refl => exact le_rfl
  | tail _ hmove ih => exact le_trans (isBoxMove_card_parts_le hmove) ih

private theorem pow_card_parts_le_of_card_parts_le {n : ℕ} {μ ν : n.Partition}
    (hle : μ.parts.card ≤ ν.parts.card) (m : ℕ) :
    m ^ μ.parts.card ≤ m ^ ν.parts.card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ ξ : (0 : ℕ).Partition, ξ.parts.card = 0 := fun ξ ↦
        Nat.eq_zero_of_le_zero ξ.card_parts_le
      rw [h0 μ, h0 ν]
    · have hpos : ∀ ξ : n.Partition, 0 < ξ.parts.card := fun ξ ↦
        Multiset.card_pos.mpr fun hemp ↦ by have hsum := ξ.parts_sum; simp [hemp] at hsum; omega
      rw [zero_pow (hpos μ).ne', zero_pow (hpos ν).ne']
  · exact Nat.pow_le_pow_right hm hle

/-- Monochromatic cycle-fixed coloring counts are monotone in reverse along a single-box move. -/
theorem isBoxMove_fixedFun_card_le {G α C : Type*} [Group G] [MulAction G α] [Fintype α]
    [DecidableEq α] [Finite C] {g₁ g₂ : G}
    (h : (toPerm g₁ : Equiv.Perm α).partition.IsBoxMove (toPerm g₂ : Equiv.Perm α).partition)
    [Fintype {φ : α → C // DomMulAct.mk g₁ • φ = φ}]
    [Fintype {φ : α → C // DomMulAct.mk g₂ • φ = φ}] :
    Fintype.card {φ : α → C // DomMulAct.mk g₂ • φ = φ} ≤
      Fintype.card {φ : α → C // DomMulAct.mk g₁ • φ = φ} := by
  classical
  let _ := Fintype.ofFinite C
  rw [fixedFunEquiv_cyclePartition_card, fixedFunEquiv_cyclePartition_card]
  exact pow_card_parts_le_of_card_parts_le (isBoxMove_card_parts_le h) (Fintype.card C)

/-- Monochromatic cycle-fixed coloring counts are monotone in reverse under partition dominance. -/
theorem dominates_fixedFun_card_le {G α C : Type*} [Group G] [MulAction G α] [Fintype α]
    [DecidableEq α] [Finite C] {g₁ g₂ : G}
    (h : (toPerm g₂ : Equiv.Perm α).partition.Dominates (toPerm g₁ : Equiv.Perm α).partition)
    [Fintype {φ : α → C // DomMulAct.mk g₁ • φ = φ}]
    [Fintype {φ : α → C // DomMulAct.mk g₂ • φ = φ}] :
    Fintype.card {φ : α → C // DomMulAct.mk g₂ • φ = φ} ≤
      Fintype.card {φ : α → C // DomMulAct.mk g₁ • φ = φ} := by
  classical
  let _ := Fintype.ofFinite C
  rw [fixedFunEquiv_cyclePartition_card, fixedFunEquiv_cyclePartition_card]
  exact pow_card_parts_le_of_card_parts_le (dominates_card_parts_le h) (Fintype.card C)

/-- **Power-sum log-convexity inequality** (`p_a p_{b+1} ≤ p_{a+1} p_b` for `b ≤ a` and
nonnegative weights `w`), proved by double-sum symmetrization. Works for `b = 0` as well. -/
theorem sum_pow_succ_mul_sum_pow_ge_of_le {C S : Type*} [Fintype C] [CommRing S]
    [LinearOrder S] [IsStrictOrderedRing S] {w : C → S} (hw : ∀ c, 0 ≤ w c)
    {a b : ℕ} (hba : b ≤ a) :
    (∑ c : C, w c ^ a) * (∑ c : C, w c ^ (b + 1)) ≤
      (∑ c : C, w c ^ (a + 1)) * (∑ c : C, w c ^ b) := by
  have hnonneg :
      0 ≤ ∑ c : C, ∑ d : C, (w c ^ a * w d ^ b - w c ^ b * w d ^ a) * (w c - w d) := by
    refine Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d _ ↦ ?_
    have ha : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
    have hfac :
        w c ^ a * w d ^ b - w c ^ b * w d ^ a =
          (w c ^ b * w d ^ b) * (w c ^ (a - b) - w d ^ (a - b)) := by
      conv_lhs => rw [ha, pow_add, pow_add]
      ring
    rw [hfac, mul_assoc]
    refine mul_nonneg (mul_nonneg (pow_nonneg (hw c) _) (pow_nonneg (hw d) _)) ?_
    rcases le_total (w c) (w d) with hcd | hdc
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (hw c) hcd _)) (sub_nonpos.mpr hcd)
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (hw d) hdc _)) (sub_nonneg.mpr hdc)
  have hident :
      ∑ c : C, ∑ d : C, (w c ^ a * w d ^ b - w c ^ b * w d ^ a) * (w c - w d) =
        2 * ((∑ c : C, w c ^ (a + 1)) * (∑ c : C, w c ^ b) -
          (∑ c : C, w c ^ a) * (∑ c : C, w c ^ (b + 1))) := by
    have hterm : ∀ c d : C,
        (w c ^ a * w d ^ b - w c ^ b * w d ^ a) * (w c - w d) =
          w c ^ (a + 1) * w d ^ b - w c ^ a * w d ^ (b + 1) -
            w c ^ (b + 1) * w d ^ a + w c ^ b * w d ^ (a + 1) := fun c d ↦ by
      simp only [pow_succ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hident] at hnonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left two_pos).mp hnonneg)

/-- Normalized coloring-weight monotonicity along a single-box move `ν.IsBoxMove μ`. -/
theorem isBoxMove_partitionColoringWeightSum_mul_le {C S : Type*} [Fintype C] [CommRing S]
    [LinearOrder S] [IsStrictOrderedRing S] {n : ℕ} {w : C → S} (hw : ∀ c, 0 ≤ w c)
    {ν μ : n.Partition} (h : ν.IsBoxMove μ) :
    (Fintype.card C : S) ^ μ.parts.card * partitionColoringWeightSum w ν ≤
      (Fintype.card C : S) ^ ν.parts.card * partitionColoringWeightSum w μ := by
  obtain ⟨a, b, hba, heq⟩ := Nat.Partition.isBoxMove_iff.mp h
  obtain ⟨M, hμM, hνM⟩ := boxMove_parts_decomposition hba heq
  let p : ℕ → S := fun k ↦ ∑ c : C, w c ^ k
  let q : S := (Fintype.card C : S)
  let WM : S := (M.map p).prod
  have hWM : 0 ≤ WM := Multiset.prod_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
    exact Finset.sum_nonneg fun c _ ↦ pow_nonneg (hw c) k
  have hC : 0 ≤ q := Nat.cast_nonneg _
  rw [partitionColoringWeightSum_def, partitionColoringWeightSum_def, hμM, hνM]
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · rw [filter_ne_zero_pair_zero, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
      show ({a, 0 + 1} : Multiset ℕ).card = 2 by simp, Multiset.map_add, Multiset.map_add,
      Multiset.prod_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    change q ^ (M.card + 1) * (WM * (p a * p 1)) ≤ q ^ (M.card + 2) * (WM * p (a + 1))
    have hpow := sum_pow_succ_mul_sum_pow_ge_of_le hw (Nat.zero_le a)
    change p a * p 1 ≤ p (a + 1) * p 0 at hpow
    rw [show p 0 = q by simp [p, q]] at hpow
    rw [show q ^ (M.card + 2) * (WM * p (a + 1)) =
      q ^ (M.card + 1) * (WM * (p (a + 1) * q)) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hWM) (pow_nonneg hC _)
  · rw [filter_ne_zero_pair hbpos, Multiset.card_add, Multiset.card_add,
      show ({a + 1, b} : Multiset ℕ).card = 2 by simp,
      show ({a, b + 1} : Multiset ℕ).card = 2 by simp, Multiset.map_add, Multiset.map_add,
      Multiset.prod_add, Multiset.prod_add, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    change q ^ (M.card + 2) * (WM * (p a * p (b + 1))) ≤
      q ^ (M.card + 2) * (WM * (p (a + 1) * p b))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_pow_succ_mul_sum_pow_ge_of_le hw hba.le) hWM)
        (pow_nonneg hC _)

/-- Unnormalized coloring-weight monotonicity along a length-preserving single-box move. -/
theorem isBoxMove_partitionColoringWeightSum_le_of_card_parts_eq {C S : Type*} [Fintype C]
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {n : ℕ} {w : C → S}
    (hw : ∀ c, 0 ≤ w c) {ν μ : n.Partition} (h : ν.IsBoxMove μ)
    (hcard : μ.parts.card = ν.parts.card) :
    partitionColoringWeightSum w ν ≤ partitionColoringWeightSum w μ := by
  obtain ⟨a, b, hba, heq⟩ := Nat.Partition.isBoxMove_iff.mp h
  obtain ⟨M, hμM, hνM⟩ := boxMove_parts_decomposition hba heq
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · rw [hμM, hνM, filter_ne_zero_pair_zero, Multiset.card_add, Multiset.card_add,
      Multiset.card_singleton] at hcard
    have h2 : ({a, 0 + 1} : Multiset ℕ).card = 2 := by simp
    omega
  · let p : ℕ → S := fun k ↦ ∑ c : C, w c ^ k
    let WM : S := (M.map p).prod
    have hWM : 0 ≤ WM := Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
      exact Finset.sum_nonneg fun c _ ↦ pow_nonneg (hw c) k
    rw [partitionColoringWeightSum_def, partitionColoringWeightSum_def, hμM, hνM,
      filter_ne_zero_pair hbpos, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
      Multiset.prod_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    change WM * (p a * p (b + 1)) ≤ WM * (p (a + 1) * p b)
    exact mul_le_mul_of_nonneg_left (sum_pow_succ_mul_sum_pow_ge_of_le hw hba.le) hWM

/-- Normalized coloring-weight monotonicity along partition dominance `μ.Dominates ν`. -/
theorem dominates_partitionColoringWeightSum_mul_le {C S : Type*} [Fintype C] [CommRing S]
    [LinearOrder S] [IsStrictOrderedRing S] {n : ℕ} {w : C → S} (hw : ∀ c, 0 ≤ w c)
    {μ ν : n.Partition} (h : μ.Dominates ν) :
    (Fintype.card C : S) ^ μ.parts.card * partitionColoringWeightSum w ν ≤
      (Fintype.card C : S) ^ ν.parts.card * partitionColoringWeightSum w μ := by
  have hrt := Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp h
  clear h
  induction hrt with
  | refl => exact le_rfl
  | @tail ξ η _ hstep ih =>
    rcases Nat.eq_zero_or_pos (Fintype.card C) with hC0 | hCpos
    · have hCe : IsEmpty C := Fintype.card_eq_zero_iff.mp hC0
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 : ∀ ζ : (0 : ℕ).Partition, ζ.parts = 0 := fun ζ ↦
          Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ζ.card_parts_le)
        rw [partitionColoringWeightSum_def, partitionColoringWeightSum_def, h0 η, h0 ν]
      · have hzero : ∀ ζ : n.Partition, partitionColoringWeightSum w ζ = 0 := fun ζ ↦ by
          rw [partitionColoringWeightSum_def]
          have hne : ζ.parts ≠ 0 := fun hemp ↦ by
            have hsum := ζ.parts_sum; simp [hemp] at hsum; omega
          obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
          exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨k, hk, by simp⟩)
        rw [hzero ν, hzero η, mul_zero, mul_zero]
    · let q : S := (Fintype.card C : S)
      have hstep_mul := isBoxMove_partitionColoringWeightSum_mul_le hw hstep
      have hξ_pos : 0 < q ^ ξ.parts.card := pow_pos (Nat.cast_pos.mpr hCpos) _
      have hη_nn : 0 ≤ q ^ η.parts.card := pow_nonneg (Nat.cast_nonneg _) _
      have hν_nn : 0 ≤ q ^ ν.parts.card := pow_nonneg (Nat.cast_nonneg _) _
      have hcomb : q ^ ξ.parts.card * (q ^ η.parts.card * partitionColoringWeightSum w ν) ≤
          q ^ ξ.parts.card * (q ^ ν.parts.card * partitionColoringWeightSum w η) := by
        calc
          _ = q ^ η.parts.card * (q ^ ξ.parts.card * partitionColoringWeightSum w ν) := by ring
          _ ≤ q ^ η.parts.card * (q ^ ν.parts.card * partitionColoringWeightSum w ξ) :=
              mul_le_mul_of_nonneg_left ih hη_nn
          _ = q ^ ν.parts.card * (q ^ η.parts.card * partitionColoringWeightSum w ξ) := by ring
          _ ≤ q ^ ν.parts.card * (q ^ ξ.parts.card * partitionColoringWeightSum w η) :=
              mul_le_mul_of_nonneg_left hstep_mul hν_nn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hcomb hξ_pos

/-- **Coloring-weight majorization under single-box moves**: if
`(toPerm g₁ : Equiv.Perm α).partition.IsBoxMove (toPerm g₂ : Equiv.Perm α).partition` and
`0 ≤ w c` for all `c`, then `paddedParts (toPerm g₁).partition` is majorized by
`paddedParts (toPerm g₂).partition` and the `|C| ^ parts.card`-normalized fixed-coloring weight
sum increases from `g₁` to `g₂`. -/
theorem isBoxMove_coloringWeight_majorization {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] {g₁ g₂ : G} {w : C → ℝ}
    (h : (toPerm g₁ : Equiv.Perm α).partition.IsBoxMove
      (toPerm g₂ : Equiv.Perm α).partition)
    (hw : ∀ c, 0 ≤ w c)
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₁))]
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₂))] :
    TauCeti.MajorizedBy
        (paddedParts (toPerm g₁ : Equiv.Perm α).partition)
        (paddedParts (toPerm g₂ : Equiv.Perm α).partition) ∧
      (Fintype.card C : ℝ) ^ (toPerm g₂ : Equiv.Perm α).partition.parts.card *
          ∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1 ≤
        (Fintype.card C : ℝ) ^ (toPerm g₁ : Equiv.Perm α).partition.parts.card *
          ∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1 := by
  refine ⟨isBoxMove_majorizedBy_paddedParts h, ?_⟩
  rw [sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum,
    sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum]
  exact isBoxMove_partitionColoringWeightSum_mul_le hw h

/-- Coloring-weight majorization under partition dominance. -/
theorem dominates_coloringWeight_majorization {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] {g₁ g₂ : G} {w : C → ℝ}
    (h : (toPerm g₂ : Equiv.Perm α).partition.Dominates
      (toPerm g₁ : Equiv.Perm α).partition)
    (hw : ∀ c, 0 ≤ w c)
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₁))]
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₂))] :
    TauCeti.MajorizedBy
        (paddedParts (toPerm g₁ : Equiv.Perm α).partition)
        (paddedParts (toPerm g₂ : Equiv.Perm α).partition) ∧
      (Fintype.card C : ℝ) ^ (toPerm g₂ : Equiv.Perm α).partition.parts.card *
          ∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1 ≤
        (Fintype.card C : ℝ) ^ (toPerm g₁ : Equiv.Perm α).partition.parts.card *
          ∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1 := by
  refine ⟨dominates_iff_majorizedBy_paddedParts.mp h, ?_⟩
  rw [sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum,
    sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum]
  exact dominates_partitionColoringWeightSum_mul_le hw h

private theorem meanFixedColoringWeight_le_of_mul_le {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] [Nonempty C] {g₁ g₂ : G} {w : C → ℝ}
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₁))]
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₂))]
    (hmul : (Fintype.card C : ℝ) ^ (toPerm g₂ : Equiv.Perm α).partition.parts.card *
          ∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1 ≤
        (Fintype.card C : ℝ) ^ (toPerm g₁ : Equiv.Perm α).partition.parts.card *
          ∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1) :
    (∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1) /
        (Fintype.card (fixedBy (α → C) (DomMulAct.mk g₁)) : ℝ) ≤
      (∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1) /
        (Fintype.card (fixedBy (α → C) (DomMulAct.mk g₂)) : ℝ) := by
  rw [fixedBy_cyclePartition_card, fixedBy_cyclePartition_card]
  push_cast
  have h1 : 0 < (Fintype.card C : ℝ) ^ (toPerm g₁ : Equiv.Perm α).partition.parts.card := by
    positivity
  have h2 : 0 < (Fintype.card C : ℝ) ^ (toPerm g₂ : Equiv.Perm α).partition.parts.card := by
    positivity
  rw [div_le_div_iff₀ h1 h2,
    mul_comm (∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1),
    mul_comm (∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1)]
  exact hmul

/-- Along a single-box move, the mean coloring weight over `DomMulAct.mk g`-fixed colorings is
monotone nondecreasing when `C` is nonempty and `0 ≤ w`. -/
theorem isBoxMove_meanFixedColoringWeight_le {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Finite C] [Nonempty C] {g₁ g₂ : G} {w : C → ℝ}
    (h : (toPerm g₁ : Equiv.Perm α).partition.IsBoxMove
      (toPerm g₂ : Equiv.Perm α).partition)
    (hw : ∀ c, 0 ≤ w c)
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₁))]
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₂))] :
    (∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1) /
        (Fintype.card (fixedBy (α → C) (DomMulAct.mk g₁)) : ℝ) ≤
      (∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1) /
        (Fintype.card (fixedBy (α → C) (DomMulAct.mk g₂)) : ℝ) := by
  classical
  let _ := Fintype.ofFinite C
  exact meanFixedColoringWeight_le_of_mul_le (isBoxMove_coloringWeight_majorization h hw).2

/-- Along partition dominance, the mean coloring weight over `DomMulAct.mk g`-fixed colorings is
monotone nondecreasing when `C` is nonempty and `0 ≤ w`. -/
theorem dominates_meanFixedColoringWeight_le {G α C : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Finite C] [Nonempty C] {g₁ g₂ : G} {w : C → ℝ}
    (h : (toPerm g₂ : Equiv.Perm α).partition.Dominates
      (toPerm g₁ : Equiv.Perm α).partition)
    (hw : ∀ c, 0 ≤ w c)
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₁))]
    [Fintype (fixedBy (α → C) (DomMulAct.mk g₂))] :
    (∑ φ : fixedBy (α → C) (DomMulAct.mk g₁), coloringWeight w φ.1) /
        (Fintype.card (fixedBy (α → C) (DomMulAct.mk g₁)) : ℝ) ≤
      (∑ φ : fixedBy (α → C) (DomMulAct.mk g₂), coloringWeight w φ.1) /
        (Fintype.card (fixedBy (α → C) (DomMulAct.mk g₂)) : ℝ) := by
  classical
  let _ := Fintype.ofFinite C
  exact meanFixedColoringWeight_le_of_mul_le (dominates_coloringWeight_majorization h hw).2

end ColoringWeightMajorization

/-! ### 4. Cycle-partition Shannon entropy and antitonicity -/

section CycleEntropy

/-- The Shannon entropy $H(\mu) = -\sum_{k \in \mu} \frac{k}{n} \log \frac{k}{n}$ of the
cycle-length distribution of a partition `μ : n.Partition`. -/
noncomputable def cycleEntropy {n : ℕ} (μ : n.Partition) : ℝ :=
  -((μ.parts.map fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * Real.log ((k : ℝ) / (n : ℝ))).sum)

/-- Definitional unfolding of `cycleEntropy`. -/
theorem cycleEntropy_def {n : ℕ} (μ : n.Partition) :
    cycleEntropy μ =
      -((μ.parts.map fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * Real.log ((k : ℝ) / (n : ℝ))).sum) := by
  rfl

/-- Cycle-partition Shannon entropy is always nonnegative. -/
theorem cycleEntropy_nonneg {n : ℕ} (μ : n.Partition) : 0 ≤ cycleEntropy μ := by
  have hsum_nonpos : ∀ m : Multiset ℝ, (∀ x ∈ m, x ≤ 0) → m.sum ≤ 0 := fun m hm ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.sum_cons]
      exact add_nonpos (hm a (Multiset.mem_cons_self _ _))
        (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
  rw [cycleEntropy_def, neg_nonneg]
  refine hsum_nonpos _ fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨k, hk, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hkle : k ≤ n := (Multiset.le_sum_of_mem hk).trans_eq μ.parts_sum
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact Real.mul_log_nonpos (div_nonneg (Nat.cast_nonneg k) hn'.le)
      ((div_le_one hn').mpr (Nat.cast_le.mpr hkle))

/-- The indiscrete (single-cycle) partition `(n)` has zero Shannon entropy. -/
@[simp]
theorem cycleEntropy_indiscrete (n : ℕ) : cycleEntropy (Nat.Partition.indiscrete n) = 0 := by
  rw [cycleEntropy_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.Partition.indiscrete_parts hn.ne', Multiset.map_singleton, Multiset.sum_singleton,
      div_self (Nat.cast_ne_zero.mpr hn.ne'), Real.log_one, mul_zero, neg_zero]

/-- The all-ones (identity) partition `(1^n)` has Shannon entropy `Real.log n`. -/
@[simp]
theorem cycleEntropy_ones (n : ℕ) :
    cycleEntropy (TauCeti.Nat.Partition.ones n) = Real.log n := by
  rw [cycleEntropy_def, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Nat.cast_one, one_div, Real.log_inv, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, neg_neg]

private theorem multiset_sum_cast_real (s : Multiset ℕ) :
    (s.map (Nat.cast : ℕ → ℝ)).sum = (s.sum : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Nat.cast_add]

/-- Expressing `cycleEntropy μ` in terms of `Real.log n` and the convex Karamata sum of
`x ↦ x * Real.log x` evaluated at `paddedParts μ`. -/
theorem cycleEntropy_eq_log_sub_sum_paddedParts {n : ℕ} (μ : n.Partition) :
    cycleEntropy μ =
      Real.log n - (∑ i : Fin n, paddedParts μ i * Real.log (paddedParts μ i)) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cycleEntropy_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [sum_comp_paddedParts_eq_sum_parts μ (fun x ↦ x * Real.log x) (by simp), cycleEntropy_def]
    have hlog_eq :
        (μ.parts.map fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * Real.log ((k : ℝ) / (n : ℝ))).sum =
          (μ.parts.map fun k : ℕ ↦
            ((k : ℝ) * Real.log k) / (n : ℝ) - ((k : ℝ) / (n : ℝ)) * Real.log n).sum := by
      congr 1; refine Multiset.map_congr rfl fun k hk ↦ ?_
      rw [Real.log_div (Nat.cast_ne_zero.mpr (μ.parts_pos hk).ne') hn0]; ring
    have hsplit : ∀ m : Multiset ℕ, (m.map fun k : ℕ ↦
        ((k : ℝ) * Real.log k) / (n : ℝ) - ((k : ℝ) / (n : ℝ)) * Real.log n).sum =
        (m.map fun k : ℕ ↦ ((k : ℝ) * Real.log k) / (n : ℝ)).sum -
          (m.map fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * Real.log n).sum := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    have h1 : (μ.parts.map fun k : ℕ ↦ ((k : ℝ) * Real.log k) / (n : ℝ)).sum =
        (μ.parts.map fun k : ℕ ↦ (k : ℝ) * Real.log k).sum / (n : ℝ) := by
      simp_rw [div_eq_mul_inv]; rw [Multiset.sum_map_mul_right]
    have h2 : (μ.parts.map fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * Real.log n).sum = Real.log n := by
      have hfac : (μ.parts.map fun k : ℕ ↦ ((k : ℝ) / (n : ℝ)) * Real.log n).sum =
          (μ.parts.map (Nat.cast : ℕ → ℝ)).sum * ((n : ℝ)⁻¹ * Real.log n) := by
        simp_rw [div_eq_mul_inv, mul_assoc]; rw [Multiset.sum_map_mul_right]
      rw [hfac, multiset_sum_cast_real, μ.parts_sum, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    rw [hlog_eq, hsplit, h1, h2]; ring

/-- **Dominance–box-move–entropy antitonicity**: if `μ.Dominates ν`, then `μ` is reachable from
`ν` by finite single-box moves and `cycleEntropy μ ≤ cycleEntropy ν`. -/
theorem dominates_reflTransBoxMove_entropy_anti {n : ℕ} {μ ν : n.Partition}
    (h : μ.Dominates ν) :
    Relation.ReflTransGen Nat.Partition.IsBoxMove ν μ ∧ cycleEntropy μ ≤ cycleEntropy ν := by
  refine ⟨Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp h, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : ∀ ξ : (0 : ℕ).Partition, ξ.parts = 0 := fun ξ ↦
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ξ.card_parts_le)
    rw [cycleEntropy_def, cycleEntropy_def, hz μ, hz ν]
  · rw [cycleEntropy_eq_log_sub_sum_paddedParts, cycleEntropy_eq_log_sub_sum_paddedParts]
    have hkar :
        ∑ i : Fin n, paddedParts ν i * Real.log (paddedParts ν i) ≤
          ∑ i : Fin n, paddedParts μ i * Real.log (paddedParts μ i) :=
      (dominates_iff_majorizedBy_paddedParts.mp h).sum_comp_le_of_convexOn
        Real.convexOn_mul_log (fun i ↦ paddedParts_nonneg μ i)
    have hdiv := div_le_div_of_nonneg_right hkar (Nat.cast_nonneg n)
    linarith

/-- Cycle-partition Shannon entropy is antitone along any sequence of single-box moves. -/
theorem reflTransGen_isBoxMove_cycleEntropy_anti {n : ℕ} {ν μ : n.Partition}
    (h : Relation.ReflTransGen Nat.Partition.IsBoxMove ν μ) :
    cycleEntropy μ ≤ cycleEntropy ν :=
  (dominates_reflTransBoxMove_entropy_anti
    (Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mpr h)).2

/-- Strict dominance strictly decreases cycle-partition Shannon entropy. -/
theorem strictlyDominates_cycleEntropy_lt {n : ℕ} {μ ν : n.Partition}
    (h : μ.StrictlyDominates ν) : cycleEntropy μ < cycleEntropy ν := by
  obtain ⟨hdom, hne⟩ := Nat.Partition.strictlyDominates_iff.mp h
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    subst hn0; apply hne; exact Nat.Partition.ext (by
      have hz : ∀ ξ : (0 : ℕ).Partition, ξ.parts = 0 := fun ξ ↦
        Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ξ.card_parts_le)
      rw [hz μ, hz ν])
  rw [cycleEntropy_eq_log_sub_sum_paddedParts, cycleEntropy_eq_log_sub_sum_paddedParts]
  have hkar :
      ∑ i : Fin n, paddedParts ν i * Real.log (paddedParts ν i) <
        ∑ i : Fin n, paddedParts μ i * Real.log (paddedParts μ i) :=
    (dominates_iff_majorizedBy_paddedParts.mp hdom).sum_comp_lt_of_antitone_strictConvexOn
      (paddedParts_antitone ν) (paddedParts_antitone μ) Real.strictConvexOn_mul_log
      (fun i ↦ paddedParts_nonneg μ i) (paddedParts_injective.ne hne.symm)
  have hdiv := div_lt_div_of_pos_right hkar (Nat.cast_pos.mpr hn)
  linarith

/-- Every single-box move strictly decreases cycle-partition Shannon entropy. -/
theorem isBoxMove_cycleEntropy_lt {n : ℕ} {ν μ : n.Partition} (h : ν.IsBoxMove μ) :
    cycleEntropy μ < cycleEntropy ν :=
  strictlyDominates_cycleEntropy_lt h.strictlyDominates

private theorem dominates_ones {n : ℕ} (μ : n.Partition) :
    μ.Dominates (TauCeti.Nat.Partition.ones n) := by
  rw [Nat.Partition.dominates_iff]
  intro k
  set L1 := (TauCeti.Nat.Partition.ones n).parts.sort (· ≥ ·)
  have hL1_len : L1.length = n := by
    simp [L1, Multiset.length_sort, TauCeti.Nat.Partition.ones_parts]
  have hL1_le : (L1.take k).sum ≤ min k n := by
    have hmem : ∀ x ∈ L1.take k, x ≤ 1 := fun x hx ↦ by
      have hx' := (Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_take hx)
      rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate] at hx'
      exact hx'.2.le
    calc
      (L1.take k).sum ≤ (L1.take k).length * 1 := by
        simpa using List.sum_le_length_nsmul (L1.take k) 1 hmem
      _ = min k n := by simp [List.length_take, hL1_len]
  refine hL1_le.trans ?_
  set Lμ := μ.parts.sort (· ≥ ·)
  rcases le_or_gt k Lμ.length with hk | hk
  · have hmem : ∀ x ∈ Lμ.take k, 1 ≤ x := fun x hx ↦
      μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_take hx))
    have hsum_ge : (Lμ.take k).length * 1 ≤ (Lμ.take k).sum := by
      simpa using List.length_nsmul_le_sum (Lμ.take k) 1 hmem
    rw [List.length_take_of_le hk, mul_one] at hsum_ge
    exact (min_le_left k n).trans hsum_ge
  · rw [List.take_of_length_le hk.le, Nat.Partition.sum_sort_parts]
    exact min_le_right k n

/-- Cycle-partition Shannon entropy is bounded above by `Real.log n`. -/
theorem cycleEntropy_le_log {n : ℕ} (μ : n.Partition) : cycleEntropy μ ≤ Real.log n :=
  (dominates_reflTransBoxMove_entropy_anti (dominates_ones μ)).2.trans_eq (cycleEntropy_ones n)

end CycleEntropy

/-! ### 5. Concrete positive and negative sharpness witnesses -/

section Witnesses

private theorem toPerm_self_eq {α : Type*} (g : Equiv.Perm α) :
    (toPerm g : Equiv.Perm α) = g :=
  Equiv.ext fun _ ↦ rfl

private theorem isBoxMove_append_one_zero {n : ℕ} {ν μ : n.Partition} {a : ℕ} (ha : 0 < a)
    (h : μ.parts + {a, 1} = ν.parts + {a + 1}) : ν.IsBoxMove μ := by
  refine Nat.Partition.isBoxMove_iff.mpr ⟨a, 0, ha, ?_⟩
  rw [Nat.zero_add, filter_ne_zero_pair_zero]
  exact h

private theorem sum_fixedBy_fin2_eval {n : ℕ} (g : Equiv.Perm (Fin n)) (s : Multiset ℕ)
    (hs : g.partition.parts = s) :
    ∑ φ : fixedBy (Fin n → Fin 2) (DomMulAct.mk g),
        coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 =
      (s.map fun k : ℕ ↦ 1 + (2 : ℝ) ^ k).prod := by
  rw [sum_fixedBy_coloringWeight_eq_partitionColoringWeightSum, toPerm_self_eq,
    partitionColoringWeightSum_def, hs]
  congr 1; refine Multiset.map_congr rfl fun k _ ↦ ?_; simp [Fin.sum_univ_two]

/-- Concrete positive witness on `Equiv.Perm (Fin 3)` with `2` colors weighted `w = ![1, 2]` along
the box-move chain `(1, 1, 1) → (2, 1) → (3)`: majorization holds at every step, normalized
fixed-coloring weight sums strictly increase (`27/8 < 15/4 < 9/2`), and cycle entropy strictly
decreases (`Real.log 3 > H(2,1) > 0`). -/
theorem symThree_boxMove_coloringWeight_entropy_witness :
    (1 : Equiv.Perm (Fin 3)).partition.IsBoxMove (Equiv.swap (0 : Fin 3) 1).partition ∧
      (Equiv.swap (0 : Fin 3) 1).partition.IsBoxMove (finRotate 3).partition ∧
      TauCeti.MajorizedBy (paddedParts (1 : Equiv.Perm (Fin 3)).partition)
        (paddedParts (Equiv.swap (0 : Fin 3) 1).partition) ∧
      TauCeti.MajorizedBy (paddedParts (Equiv.swap (0 : Fin 3) 1).partition)
        (paddedParts (finRotate 3).partition) ∧
      (∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (1 : Equiv.Perm (Fin 3))),
        coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 27) ∧
      (∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 3) 1)),
        coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 15) ∧
      (∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (finRotate 3)),
        coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 9) ∧
      (Fintype.card (Fin 2) : ℝ) ^ (Equiv.swap (0 : Fin 3) 1).partition.parts.card *
          ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (1 : Equiv.Perm (Fin 3))),
            coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 <
        (Fintype.card (Fin 2) : ℝ) ^ (1 : Equiv.Perm (Fin 3)).partition.parts.card *
          ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 3) 1)),
            coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 ∧
      (Fintype.card (Fin 2) : ℝ) ^ (finRotate 3).partition.parts.card *
          ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 3) 1)),
            coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 <
        (Fintype.card (Fin 2) : ℝ) ^ (Equiv.swap (0 : Fin 3) 1).partition.parts.card *
          ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (finRotate 3)),
            coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 ∧
      cycleEntropy (finRotate 3).partition <
        cycleEntropy (Equiv.swap (0 : Fin 3) 1).partition ∧
      cycleEntropy (Equiv.swap (0 : Fin 3) 1).partition <
        cycleEntropy (1 : Equiv.Perm (Fin 3)).partition := by
  have hp1 : (1 : Equiv.Perm (Fin 3)).partition.parts = {1, 1, 1} := by
    rw [Equiv.Perm.parts_partition_one]; rfl
  have hp2 : (Equiv.swap (0 : Fin 3) 1).partition.parts = {2, 1} := by
    rw [Equiv.Perm.parts_partition_swap (by decide : (0 : Fin 3) ≠ 1)]; rfl
  have hp3 : (finRotate 3).partition.parts = {3} := by
    rw [Equiv.Perm.parts_partition_eq_cycleType (support_finRotate_of_le (by decide)),
      cycleType_finRotate_of_le (by decide)]
  have hm12 : (1 : Equiv.Perm (Fin 3)).partition.IsBoxMove
      (Equiv.swap (0 : Fin 3) 1).partition :=
    isBoxMove_append_one_zero (a := 1) Nat.one_pos (by
      rw [hp1, hp2, show (1 + 1 : ℕ) = 2 by rfl]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
  have hm23 : (Equiv.swap (0 : Fin 3) 1).partition.IsBoxMove (finRotate 3).partition :=
    isBoxMove_append_one_zero (a := 2) (by decide) (by
      rw [hp2, hp3, show (2 + 1 : ℕ) = 3 by rfl]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
  have hc1 : (1 : Equiv.Perm (Fin 3)).partition.parts.card = 3 := by rw [hp1]; simp
  have hc2p : (Equiv.swap (0 : Fin 3) 1).partition.parts.card = 2 := by rw [hp2]; simp
  have hc3 : (finRotate 3).partition.parts.card = 1 := by rw [hp3]; simp
  have hs1 : ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (1 : Equiv.Perm (Fin 3))),
      coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 27 := by
    rw [sum_fixedBy_fin2_eval 1 {1, 1, 1} hp1]; norm_num
  have hs2 : ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 3) 1)),
      coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 15 := by
    rw [sum_fixedBy_fin2_eval (Equiv.swap 0 1) {2, 1} hp2]; norm_num
  have hs3 : ∑ φ : fixedBy (Fin 3 → Fin 2) (DomMulAct.mk (finRotate 3)),
      coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 9 := by
    rw [sum_fixedBy_fin2_eval (finRotate 3) {3} hp3]; norm_num
  have hc2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨hm12, hm23, isBoxMove_majorizedBy_paddedParts hm12,
    isBoxMove_majorizedBy_paddedParts hm23, hs1, hs2, hs3,
    by rw [hc2, hc1, hc2p, hs1, hs2]; norm_num, by rw [hc2, hc2p, hc3, hs2, hs3]; norm_num,
    isBoxMove_cycleEntropy_lt hm23, isBoxMove_cycleEntropy_lt hm12⟩

/-- Incomparability witness on `6.Partition`: `(4, 1, 1)` and `(3, 3)` are incomparable in both
`Nat.Partition.Dominates` and `TauCeti.MajorizedBy` on `paddedParts`. -/
theorem exists_incomparable_partition_six_not_dominates :
    ∃ μ ν : (6 : ℕ).Partition,
      μ.parts = {4, 1, 1} ∧ ν.parts = {3, 3} ∧
      ¬ μ.Dominates ν ∧ ¬ ν.Dominates μ ∧
      ¬ TauCeti.MajorizedBy (paddedParts ν) (paddedParts μ) ∧
      ¬ TauCeti.MajorizedBy (paddedParts μ) (paddedParts ν) := by
  let μ : (6 : ℕ).Partition := Nat.Partition.ofSums 6 {4, 1, 1} (by simp)
  let ν : (6 : ℕ).Partition := Nat.Partition.ofSums 6 {3, 3} (by simp)
  have hμ : μ.parts = {4, 1, 1} := by simp [μ, Multiset.filter_eq_self]
  have hν : ν.parts = {3, 3} := by simp [ν, Multiset.filter_eq_self]
  have hsμ : μ.parts.sort (· ≥ ·) = [4, 1, 1] := by
    rw [hμ, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  have hsν : ν.parts.sort (· ≥ ·) = [3, 3] := by
    rw [hν, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  have hμ_not_ν : ¬ μ.Dominates ν := fun h ↦ by
    have h2 := Nat.Partition.dominates_iff.mp h 2; rw [hsμ, hsν] at h2; simp at h2
  have hν_not_μ : ¬ ν.Dominates μ := fun h ↦ by
    have h1 := Nat.Partition.dominates_iff.mp h 1; rw [hsμ, hsν] at h1; simp at h1
  exact ⟨μ, ν, hμ, hν, hμ_not_ν, hν_not_μ,
    fun h ↦ hμ_not_ν (dominates_iff_majorizedBy_paddedParts.mpr h),
    fun h ↦ hν_not_μ (dominates_iff_majorizedBy_paddedParts.mpr h)⟩

/-- Sharpness witness for normalization by `|C| ^ parts.card`: along the `b = 0` box move
`(1, 1) → (2)` on `Equiv.Perm (Fin 2)` with `2` colors weighted `w = ![1, 2]`, the unnormalized
fixed-coloring weight sum strictly decreases (`9 → 5`), whereas the normalized comparison holds
(`2 ^ 1 * 9 ≤ 2 ^ 2 * 5`). -/
theorem exists_boxMove_raw_coloringWeight_sum_decreases :
    (1 : Equiv.Perm (Fin 2)).partition.IsBoxMove (Equiv.swap (0 : Fin 2) 1).partition ∧
      (∀ c : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) c) ∧
      (∑ φ : fixedBy (Fin 2 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 2) 1)),
          coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 <
        ∑ φ : fixedBy (Fin 2 → Fin 2) (DomMulAct.mk (1 : Equiv.Perm (Fin 2))),
          coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1) ∧
      (Fintype.card (Fin 2) : ℝ) ^ (Equiv.swap (0 : Fin 2) 1).partition.parts.card *
          ∑ φ : fixedBy (Fin 2 → Fin 2) (DomMulAct.mk (1 : Equiv.Perm (Fin 2))),
            coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 ≤
        (Fintype.card (Fin 2) : ℝ) ^ (1 : Equiv.Perm (Fin 2)).partition.parts.card *
          ∑ φ : fixedBy (Fin 2 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 2) 1)),
            coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 := by
  have hp1 : (1 : Equiv.Perm (Fin 2)).partition.parts = {1, 1} := by
    rw [Equiv.Perm.parts_partition_one]; rfl
  have hp2 : (Equiv.swap (0 : Fin 2) 1).partition.parts = {2} := by
    rw [Equiv.Perm.parts_partition_swap (by decide : (0 : Fin 2) ≠ 1)]; rfl
  have hm : (1 : Equiv.Perm (Fin 2)).partition.IsBoxMove
      (Equiv.swap (0 : Fin 2) 1).partition :=
    isBoxMove_append_one_zero (a := 1) Nat.one_pos (by
      rw [hp1, hp2, show (1 + 1 : ℕ) = 2 by rfl]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
  have hw : ∀ c : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) c := fun c ↦ by fin_cases c <;> norm_num
  have hc1 : (1 : Equiv.Perm (Fin 2)).partition.parts.card = 2 := by rw [hp1]; simp
  have hc2p : (Equiv.swap (0 : Fin 2) 1).partition.parts.card = 1 := by rw [hp2]; simp
  have hs1 : ∑ φ : fixedBy (Fin 2 → Fin 2) (DomMulAct.mk (1 : Equiv.Perm (Fin 2))),
      coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 9 := by
    rw [sum_fixedBy_fin2_eval 1 {1, 1} hp1]; norm_num
  have hs2 : ∑ φ : fixedBy (Fin 2 → Fin 2) (DomMulAct.mk (Equiv.swap (0 : Fin 2) 1)),
      coloringWeight (![1, 2] : Fin 2 → ℝ) φ.1 = 5 := by
    rw [sum_fixedBy_fin2_eval (Equiv.swap 0 1) {2} hp2]; norm_num
  have hc2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨hm, hw, by rw [hs1, hs2]; norm_num, by rw [hc2, hc1, hc2p, hs1, hs2]; norm_num⟩

/-- Convexity sharpness witness: for the non-convex (strictly concave) map `g t = -(t ^ 2)` on
`[0, ∞)`, the box move `(1, 1) → (2)` strictly decreases `∑ i, g (paddedParts · i)` from `-2` to
`-4`. -/
theorem exists_nonConvex_sum_not_monotone_boxMove :
    let g : ℝ → ℝ := fun t ↦ -(t ^ 2)
    let ν : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
    let μ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) g ∧
      ν.IsBoxMove μ ∧
      ∑ i : Fin 2, g (paddedParts μ i) < ∑ i : Fin 2, g (paddedParts ν i) := by
  dsimp only
  let g : ℝ → ℝ := fun t ↦ -(t ^ 2)
  let ν : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
  let μ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
  have hnc : ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) g := fun hconv ↦ by
    have hmid := hconv.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ici 0 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, g] at hmid; norm_num at hmid
  have hm : ν.IsBoxMove μ := isBoxMove_append_one_zero (a := 1) Nat.one_pos (by
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts,
      show (1 + 1 : ℕ) = 2 by rfl, show Multiset.replicate 2 1 = ({1, 1} : Multiset ℕ) by rfl]
    exact add_comm _ _)
  have hν_parts : ν.parts.sort (· ≥ ·) = [1, 1] := by
    rw [TauCeti.Nat.Partition.ones_parts, show Multiset.replicate 2 1 =
      ({1, 1} : Multiset ℕ) by rfl,
      Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  have hμ_parts : μ.parts.sort (· ≥ ·) = [2] := by
    rw [Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
  have hν_sum : ∑ i : Fin 2, g (paddedParts ν i) = -2 := by
    rw [Fin.sum_univ_two, paddedParts_apply_lt ν (by rw [TauCeti.Nat.Partition.ones_parts]; decide),
      paddedParts_apply_lt ν (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]
    simp_rw [hν_parts]; norm_num [g]
  have hμ_sum : ∑ i : Fin 2, g (paddedParts μ i) = -4 := by
    rw [Fin.sum_univ_two,
      paddedParts_apply_lt μ (by rw [Nat.Partition.indiscrete_parts (by decide)]; decide),
      paddedParts_apply_ge μ (by rw [Nat.Partition.indiscrete_parts (by decide)]; decide)]
    simp_rw [hμ_parts]; norm_num [g]
  exact ⟨hnc, hm, by rw [hμ_sum, hν_sum]; norm_num⟩

end Witnesses

end Combinatorics.PartitionBoxPolyaInterop
