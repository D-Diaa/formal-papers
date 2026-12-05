/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Geodesic
import PaperLib.Data.Tree.CatalanDyckRaneyBijection.RaneyCatalanRotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.NoncrossingPartition.FormPerm
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.FormPerm

/-!
# Noncrossing Partitions, Kreweras Duality, and the Birman–Ko–Lee Dual Braid Presentation

Combinatorial and group-theoretic foundations of the Birman–Ko–Lee (BKL) dual Garside
presentation of `TauCeti.BraidGroup n` via `TauCeti.NoncrossingPartition`:
1. **Catalan enumeration & rank (`NC(n)`)**: `noncrossingPartitionLattice_catalanCard_eq`
   proves `Fintype.card (NC(n)) = catalan n`, boundedness, and rank.
2. **Kreweras duality (`kreweras`)**: `krewerasComplement_antiAut_orderTwoN`, `orderOf = 2 * n`
   sharpness (`n ≥ 3`), and the decreasing-cycle model `ncpCyclePerm` (`c * π⁻¹`).
3. **BKL presentation & Garside `δ`**: `BKLBandIndex n`, `BKLBandDisjoint`, `BKLRelators n`,
   `BKLBraidGroup n`, `bklBandInArtin`, `bklDelta n`, and `BKLBraidGroup n ≃* TauCeti.BraidGroup n`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.{BKLBandIndex, BKLBandDisjoint, BKLRelators, BKLBraidGroup}`
* `PaperLib.KnotTheory.BKLDowkerPolyak.{bklBandInArtin, bklDelta, bklDeltaBKL, bklEquivArtin}`

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.noncrossingPartitionLattice_catalanCard_eq`
* `PaperLib.KnotTheory.BKLDowkerPolyak.krewerasComplement_antiAut_orderTwoN`
* `PaperLib.KnotTheory.BKLDowkerPolyak.bklBandRelation_artinPresentation_groupEquiv`

## References

* J. Birman, K. H. Ko, and S. J. Lee, *A new approach to the word and conjugacy problems in the
  braid groups*, Adv. Math. 139 (1998), 322–353.
* G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Math. 1 (1972), 333–350.
-/

public section

namespace PaperLib.KnotTheory.BKLDowkerPolyak

open Finset
open TauCeti.NoncrossingPartition
open PaperLib.NoncrossingPartition

/-! ### 1. Noncrossing Partition Lattice, Catalan Enumeration, Boundedness, and Rank -/

section NoncrossingLattice

/-- **Catalan enumeration of `NC(n)`**: `Fintype.card (NC(n)) = catalan n`. -/
theorem noncrossingPartitionLattice_catalanCard_eq (n : ℕ) :
    Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) = catalan n := by
  rw [Data.WContainerTreeWilf.card_noncrossingPartition_eq_binaryTrees_card,
    (Data.WContainerTreeWilf.binaryTreesSizeN_card_eq_catalan n).2]

/-- Cardinality of `NC(0)` is `1`. -/
theorem ncp_card_zero : Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 0))) = 1 :=
  by rw [noncrossingPartitionLattice_catalanCard_eq, catalan_zero]

/-- Cardinality of `NC(1)` is `1`. -/
theorem ncp_card_one : Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 1))) = 1 := by
  rw [noncrossingPartitionLattice_catalanCard_eq, catalan_one]

/-- Cardinality of `NC(2)` is `2`. -/
theorem ncp_card_two : Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 2))) = 2 := by
  rw [noncrossingPartitionLattice_catalanCard_eq, catalan_two]

/-- Cardinality of `NC(3)` is `5`. -/
theorem ncp_card_three : Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 3))) = 5 :=
  by rw [noncrossingPartitionLattice_catalanCard_eq, catalan_three]

/-- Cardinality of `NC(4)` is `14`. -/
theorem ncp_card_four : Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) = 14 :=
  by rw [noncrossingPartitionLattice_catalanCard_eq, catalan_eq_centralBinom_div]; decide

private theorem ncp_catalan_small_witnesses :
    Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 0))) = 1 ∧
      Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 1))) = 1 ∧
      Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 2))) = 2 ∧
      Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 3))) = 5 ∧
      Fintype.card (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4))) = 14 :=
  ⟨ncp_card_zero, ncp_card_one, ncp_card_two, ncp_card_three, ncp_card_four⟩

/-- Every `π : NC(n)` satisfies `⊥ ≤ π ∧ π ≤ ⊤`. -/
theorem ncp_bounded_order (n : ℕ) (π : TauCeti.NoncrossingPartition (univ : Finset (Fin n))) :
    ⊥ ≤ π ∧ π ≤ ⊤ := ⟨bot_le, le_top⟩

/-- For `n ≥ 2`, `⊥ ≠ ⊤` in `NC(n)`. -/
theorem ncp_bot_ne_top_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (⊥ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) ≠ ⊤ :=
  bot_ne_top_of_one_lt_card (by simpa [Fintype.card_fin] using Nat.lt_of_lt_of_le Nat.one_lt_two hn)

/-- `⊥ = ⊤` in `NC(n)` iff `n ≤ 1`. -/
theorem ncp_bot_eq_top_iff_le_one {n : ℕ} :
    (⊥ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) = ⊤ ↔ n ≤ 1 := by
  simpa [Fintype.card_fin] using (bot_eq_top_iff_card_le_one (s := (Finset.univ : Finset (Fin n))))

/-- The discrete partition `⊥ : NC(n)` has `n` parts. -/
theorem ncp_card_parts_bot (n : ℕ) :
    #(⊥ : TauCeti.NoncrossingPartition (univ : Finset (Fin n))).1.parts = n := by simp [coe_bot]

/-- For `0 < n`, the indiscrete partition `⊤ : NC(n)` has `1` part. -/
theorem ncp_card_parts_top {n : ℕ} (hn : 0 < n) :
    #(⊤ : TauCeti.NoncrossingPartition (univ : Finset (Fin n))).1.parts = 1 := by
  classical
  have hne : (univ : Finset (Fin n)) ≠ ⊥ := (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty
  rw [coe_top]; convert (congrArg card (Finpartition.parts_top hne)).trans (card_singleton _)

/-- For every `π : NC(n)`, `(n - #π.1.parts) + #π.1.parts = n`. -/
theorem ncp_rank_add_card_parts {n : ℕ} (π : TauCeti.NoncrossingPartition (univ : Finset (Fin n))) :
    (n - #π.1.parts) + #π.1.parts = n := by
  simpa [rank_def, Fintype.card_fin] using rank_add_card_parts π

/-- For `0 < n`, the ranks of `π` and `kreweras π` sum to `n - 1`. -/
theorem ncp_rank_add_kreweras {n : ℕ} (hn : 0 < n)
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin n))) :
    (n - #π.1.parts) + (n - #(kreweras π).1.parts) = n - 1 := by
  simpa [rank_def, Fintype.card_fin] using rank_add_rank_kreweras π (univ_nonempty_iff.mpr ⟨⟨0,
    hn⟩⟩)

/-- Strict coarsening in `NC(n)` strictly increases lattice rank `n - #π.1.parts`. -/
theorem ncp_rank_strictMono {n : ℕ} {σ π : TauCeti.NoncrossingPartition (univ : Finset (Fin n))}
    (h : σ < π) : n - #σ.1.parts < n - #π.1.parts := by
  simpa [rank_def, Fintype.card_fin] using rank_strictMono h

/-- Covering in `NC(n)`: `σ ⋖ π` iff `σ ≤ π` and `#σ.1.parts = #π.1.parts + 1`. -/
theorem ncp_covBy_iff_card_parts_eq {n : ℕ}
    {σ π : TauCeti.NoncrossingPartition (univ : Finset (Fin n))} :
    σ ⋖ π ↔ σ ≤ π ∧ #σ.1.parts = #π.1.parts + 1 := covBy_iff_card_parts_eq

end NoncrossingLattice

/-! ### 2. Kreweras Complement Anti-Automorphism, Order `2n` Sharpness, and Cycle Permutations -/

section KrewerasDuality

/-- The Kreweras complement reverses refinement in both directions on `NC(n)`. -/
theorem kreweras_antiAut_iff {n : ℕ}
    (π σ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    kreweras π ≤ kreweras σ ↔ σ ≤ π := kreweras_le_kreweras_iff

/-- Applying `kreweras` twice equals inverse cyclic rotation `(rotate n).symm`. -/
theorem kreweras_sq_eq_rotate_symm {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    kreweras^[2] π = (rotate n).symm π := kreweras_kreweras π

/-- Conjugation by `finRotate n` on parts realizes `kreweras^[2]`. -/
theorem parts_kreweras_sq_eq_image_finRotate_symm {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    (kreweras^[2] π).1.parts =
      π.1.parts.image fun B ↦ B.map (finRotate n).symm.toEmbedding := by
  rw [kreweras_sq_eq_rotate_symm, parts_rotate_symm]

/-- **Kreweras anti-automorphism and `2n`-periodicity**: `krewerasOrderIso n` is an
anti-automorphism on `NC(n)` whose square is `(rotate n).symm` and `(2 * n)`-th iterate is `id`. -/
theorem krewerasComplement_antiAut_orderTwoN (n : ℕ) :
    (∀ π σ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)),
      (krewerasOrderIso n π ≤ krewerasOrderIso n σ ↔ π ≤ σ) ∧
        (kreweras π ≤ kreweras σ ↔ σ ≤ π)) ∧
      (∀ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)),
        kreweras^[2] π = (rotate n).symm π) ∧
      (∀ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)),
        kreweras^[2 * n] π = π) :=
  ⟨fun _ _ ↦ ⟨(krewerasOrderIso n).map_rel_iff, kreweras_le_kreweras_iff⟩,
    kreweras_kreweras, kreweras_iterate_two_mul_self⟩

/-- The Kreweras complement on `NC(n)` packaged as `Equiv.Perm (NC(n))`. -/
noncomputable def krewerasEquiv (n : ℕ) :
    Equiv.Perm (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) where
  toFun := kreweras
  invFun π := rotate n (kreweras π)
  left_inv π := by simp
  right_inv π := by simp [kreweras_rotate]

/-- Application rule for `krewerasEquiv n`. -/
@[simp] theorem krewerasEquiv_apply {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    krewerasEquiv n π = kreweras π := by rw [krewerasEquiv]; rfl

/-- Inverse application rule for `krewerasEquiv n`. -/
@[simp] theorem krewerasEquiv_symm_apply {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    (krewerasEquiv n).symm π = rotate n (kreweras π) := by rw [krewerasEquiv]; rfl

/-- Natural-number powers of `krewerasEquiv n` act as iterates of `kreweras`. -/
@[simp] theorem krewerasEquiv_pow_apply {n k : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    (krewerasEquiv n ^ k) π = kreweras^[k] π := by
  induction k generalizing π <;>
    simp_all [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']

/-- Pair noncrossing partition `{{a, b}, singletons}` in `NC(n)`. -/
noncomputable def ncpPair {n : ℕ} (a b : Fin n) :
    TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) :=
  ⟨Finpartition.pairPartition Finset.univ a b (Finset.subset_univ _),
    Finpartition.isNoncrossing_pairPartition (Finset.subset_univ _)⟩

private theorem part_ncpPair_fst {n : ℕ} (a b : Fin n) : (ncpPair a b).1.part a = {a, b} :=
  Finpartition.part_pairPartition (Finset.subset_univ _)

private theorem part_ncpPair_singleton {n : ℕ} {a b x : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) :
    (ncpPair a b).1.part x = {x} :=
  Finpartition.part_eq_of_mem _ (Finpartition.mem_parts_pairPartition.mpr (Or.inr
    ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxa, hxb]⟩, rfl⟩))
    (Finset.mem_singleton_self x)

private theorem card_parts_ncpPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    #(ncpPair a b).1.parts = n - 1 := by
  classical
  have heq : (ncpPair a b).1.parts = insert ({a, b} : Finset (Fin n))
      (((Finset.univ : Finset (Fin n)) \ {a, b}).image singleton) := by
    ext B; simp [ncpPair, Finpartition.mem_parts_pairPartition]
  have hnot : ({a, b} : Finset (Fin n)) ∉ ((univ : Finset (Fin n)) \ {a, b}).image singleton := by
    intro h; obtain ⟨k, _, hkb⟩ := Finset.mem_image.mp h
    have := congrArg Finset.card hkb; simp [Finset.card_pair hab] at this
  have h2 : 2 ≤ n := by simpa [Finset.card_pair hab] using card_le_univ ({a, b} : Finset (Fin n))
  rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ singleton_injective,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]; omega

/-- Decreasing-cycle permutation `(π.1.formPerm)⁻¹ : Equiv.Perm (Fin n)` of `π : NC(n)`. -/
def ncpCyclePerm {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) : Equiv.Perm (Fin n) :=
  (π.1.formPerm)⁻¹

private theorem ncpCyclePerm_eq_inv {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    ncpCyclePerm π = (π.1.formPerm)⁻¹ := rfl

/-- Decreasing-cycle characterization of `ncpCyclePerm π x = z`. -/
theorem ncpCyclePerm_apply_eq_iff {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) {x z : Fin n} :
    ncpCyclePerm π x = z ↔
      z ∈ π.1.part x ∧ (z < x → ∀ w ∈ π.1.part x, w < x → w ≤ z) ∧
        (x ≤ z → ∀ w ∈ π.1.part x, x ≤ w ∧ w ≤ z) := by
  rw [ncpCyclePerm_eq_inv]; exact π.1.formPerm_symm_apply_eq_iff (Finset.mem_univ x)

/-- Increasing-cycle characterization of `(ncpCyclePerm π)⁻¹ x = z`. -/
theorem ncpCyclePerm_inv_apply_eq_iff {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) {x z : Fin n} :
    (ncpCyclePerm π)⁻¹ x = z ↔
      z ∈ π.1.part x ∧ (x < z → ∀ w ∈ π.1.part x, x < w → z ≤ w) ∧
        (z ≤ x → ∀ w ∈ π.1.part x, z ≤ w ∧ w ≤ x) := by
  rw [ncpCyclePerm_eq_inv, inv_inv]; exact π.1.formPerm_apply_eq_iff (Finset.mem_univ x)

/-- Two indices share a cycle of `ncpCyclePerm π` iff they lie in the same block of `π`. -/
theorem ncpCyclePerm_sameCycle_iff {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) {x y : Fin n} :
    (ncpCyclePerm π).SameCycle x y ↔ y ∈ π.1.part x := by
  rw [ncpCyclePerm_eq_inv, Equiv.Perm.sameCycle_inv]; exact π.1.sameCycle_formPerm_iff (mem_univ x)

/-- `ncpCyclePerm` is injective on `NC(n)`. -/
theorem ncpCyclePerm_injective (n : ℕ) : Function.Injective (ncpCyclePerm (n := n)) := by
  intro π σ h; rw [ncpCyclePerm_eq_inv, ncpCyclePerm_eq_inv, inv_inj] at h
  exact Subtype.ext (Finpartition.formPerm_injective h)

/-- Two noncrossing partitions have equal cycle permutations iff they are equal. -/
@[simp] theorem ncpCyclePerm_inj {n : ℕ}
    {π σ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))} :
    ncpCyclePerm π = ncpCyclePerm σ ↔ π = σ := (ncpCyclePerm_injective n).eq_iff

/-- `⊥ : NC(n)` maps to `1 : Equiv.Perm (Fin n)`. -/
@[simp] theorem ncpCyclePerm_bot (n : ℕ) :
    ncpCyclePerm (⊥ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) = 1 := by
  rw [ncpCyclePerm_eq_inv, coe_bot, Finpartition.formPerm_bot, inv_one]

/-- `⊤ : NC(n)` maps to `(finRotate n)⁻¹`. -/
@[simp] theorem ncpCyclePerm_top (n : ℕ) :
    ncpCyclePerm (⊤ : TauCeti.NoncrossingPartition (univ : Finset (Fin n))) = (finRotate n)⁻¹ := by
  rw [ncpCyclePerm_eq_inv, coe_top, Finpartition.formPerm_top_eq_finRotate]

/-- Cycle-composition Kreweras identity: `ncpCyclePerm (kreweras π) = c * (ncpCyclePerm π)⁻¹`. -/
@[simp] theorem ncpCyclePerm_kreweras {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    ncpCyclePerm (kreweras π) = (finRotate n)⁻¹ * (ncpCyclePerm π)⁻¹ := by
  rw [ncpCyclePerm_eq_inv, ncpCyclePerm_eq_inv, inv_inv, formPerm_kreweras, mul_inv_rev, inv_inv]

/-- Intrinsic `c * π⁻¹` identity with `c = ncpCyclePerm ⊤`. -/
theorem ncpCyclePerm_kreweras_eq_top_mul_inv {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    ncpCyclePerm (kreweras π) = ncpCyclePerm ⊤ * (ncpCyclePerm π)⁻¹ := by
  rw [ncpCyclePerm_kreweras, ncpCyclePerm_top]

/-- Increasing-cycle identity: `(ncpCyclePerm (kreweras π))⁻¹ = ncpCyclePerm π * finRotate n`. -/
theorem ncpCyclePerm_inv_kreweras {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    (ncpCyclePerm (kreweras π))⁻¹ = ncpCyclePerm π * finRotate n := by
  rw [ncpCyclePerm_kreweras, mul_inv_rev, inv_inv, inv_inv]

/-- Conjugation by `(finRotate n)⁻¹` realizes `(rotate n).symm π`. -/
theorem ncpCyclePerm_rotate_symm {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    ncpCyclePerm ((rotate n).symm π) = (finRotate n)⁻¹ * ncpCyclePerm π * finRotate n := by
  rw [← kreweras_kreweras, ncpCyclePerm_kreweras, ncpCyclePerm_inv_kreweras, mul_assoc]

/-- Conjugation by `finRotate n` realizes `rotate n π`. -/
theorem ncpCyclePerm_rotate {n : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    ncpCyclePerm (rotate n π) = finRotate n * ncpCyclePerm π * (finRotate n)⁻¹ := by
  have h := ncpCyclePerm_rotate_symm (rotate n π); rw [OrderIso.symm_apply_apply] at h; rw [h]
  group

/-- The cycle permutation of the pair partition `{{a, b}, singletons}` is `Equiv.swap a b`. -/
theorem ncpCyclePerm_pairPartition {n : ℕ} (a b : Fin n) :
    ncpCyclePerm (ncpPair a b) = Equiv.swap a b := by
  by_cases hab : a = b
  · subst hab
    have hbot : ncpPair a a = ⊥ := Subtype.ext <| Finpartition.ext_of_part fun x _ ↦ by
      by_cases hxa : x = a
      · subst hxa; simp [coe_bot, Finpartition.part_bot, part_ncpPair_fst]
      · rw [coe_bot, Finpartition.part_bot (Finset.mem_univ x), part_ncpPair_singleton hxa hxa]
    rw [hbot, ncpCyclePerm_bot, Equiv.swap_self]; rfl
  · have hpa : (ncpPair a b).1.part b = {a, b} := by
      rw [(ncpPair a b).1.part_eq_of_mem ((ncpPair a b).1.part_mem.2 (Finset.mem_univ a))
        (by rw [part_ncpPair_fst]; simp), part_ncpPair_fst]
    refine Equiv.Perm.ext fun x ↦ ?_
    rcases eq_or_ne x a with rfl | hxa
    · rw [Equiv.swap_apply_left, ncpCyclePerm_apply_eq_iff, part_ncpPair_fst]
      refine ⟨by simp, fun _ w hw _ ↦ ?_, fun _ w hw ↦ ?_⟩ <;>
        rcases Finset.mem_insert.mp hw with rfl | hw <;> simp_all
    · rcases eq_or_ne x b with rfl | hxb
      · rw [Equiv.swap_apply_right, ncpCyclePerm_apply_eq_iff, hpa]
        refine ⟨by simp, fun _ w hw _ ↦ ?_, fun _ w hw ↦ ?_⟩ <;>
          rcases Finset.mem_insert.mp hw with rfl | hw <;> simp_all
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, ncpCyclePerm_apply_eq_iff,
          part_ncpPair_singleton hxa hxb]; simp

private theorem kreweras_fin_three_sq_ne_witness :
    ∃ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 3)), kreweras^[2] π ≠ π := by
  refine ⟨ncpPair (0 : Fin 3) 1, fun h ↦ ?_⟩
  have hc := congrArg ncpCyclePerm h
  rw [kreweras_sq_eq_rotate_symm, ncpCyclePerm_rotate_symm, ncpCyclePerm_pairPartition] at hc
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hc; revert h0; decide

private theorem kreweras_fin_three_cube_ne_witness :
    ∃ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 3)), kreweras^[3] π ≠ π := by
  refine ⟨⊥, fun h ↦ (ncp_bot_ne_top_of_two_le (n := 3) (by decide)) (h.symm.trans ?_)⟩
  rw [show (3 : ℕ) = 1 + 2 by rfl, Function.iterate_add_apply, kreweras_sq_eq_rotate_symm]; simp

/-- On `NC(3)`, `krewerasEquiv 3` has exact group order `6 = 2 * 3`. -/
theorem krewerasEquiv_three_orderOf : orderOf (krewerasEquiv 3) = 6 := by
  have hdvd : orderOf (krewerasEquiv 3) ∣ 6 := orderOf_dvd_of_pow_eq_one <| by
    ext1 π; exact kreweras_iterate_two_mul_self π
  have hpow := pow_orderOf_eq_one (krewerasEquiv 3)
  have h1 : orderOf (krewerasEquiv 3) ≠ 1 := fun h1 ↦ (ncp_bot_ne_top_of_two_le (n := 3)
    (by decide)) (by simpa using (DFunLike.congr_fun (orderOf_eq_one_iff.mp h1) ⊥).symm)
  have h2 : orderOf (krewerasEquiv 3) ≠ 2 := fun h2 ↦ let ⟨π, hπ⟩ :=
    kreweras_fin_three_sq_ne_witness; hπ <| by simpa [h2] using DFunLike.congr_fun hpow π
  have h3 : orderOf (krewerasEquiv 3) ≠ 3 := fun h3 ↦ let ⟨π, hπ⟩ :=
    kreweras_fin_three_cube_ne_witness; hπ <| by simpa [h3] using DFunLike.congr_fun hpow π
  have hpos := Nat.pos_of_dvd_of_pos hdvd (by decide); have hle := Nat.le_of_dvd (by decide) hdvd
  by_contra hne6; have : orderOf (krewerasEquiv 3) = 4 ∨ orderOf (krewerasEquiv 3) = 5 := by omega
  rcases this with h | h <;> rw [h] at hdvd <;> revert hdvd <;> decide

private theorem card_parts_rotate_symm_iterate {n : ℕ} (m : ℕ)
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    #(((rotate n).symm^[m]) π).1.parts = #π.1.parts := by
  induction m <;> simp_all [Function.iterate_succ_apply']

private theorem dvd_of_rotate_symm_iterate_ncpPair {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ((rotate n).symm^[m]) (ncpPair ⟨0, by omega⟩ ⟨1, by omega⟩) =
      ncpPair ⟨0, by omega⟩ ⟨1, by omega⟩ → n ∣ m := by
  intro hm; let a0 : Fin n := ⟨0, by omega⟩; let a1 : Fin n := ⟨1, by omega⟩
  have hfwd : ((rotate n)^[m]) (ncpPair a0 a1) = ncpPair a0 a1 := (congrArg ((rotate n)^[m])
    hm).symm.trans (Function.RightInverse.iterate (rotate n).apply_symm_apply m _)
  have hcyc : ∀ k π, ncpCyclePerm ((rotate n)^[k] π) =
      (finRotate n ^ k) * ncpCyclePerm π * (finRotate n ^ k)⁻¹ := fun k π ↦ by
    induction k generalizing π <;>
      simp_all [Function.iterate_succ_apply', ncpCyclePerm_rotate, pow_succ', mul_assoc]
  have hswap := congrArg ncpCyclePerm hfwd; rw [hcyc, ncpCyclePerm_pairPartition] at hswap
  let m' := m % n; have hm'_lt : m' < n := Nat.mod_lt m (by omega)
  have hord : finRotate n ^ n = 1 := by
    simpa [TauCeti.orderOf_finRotate (by omega : n ≠ 0)] using pow_orderOf_eq_one (finRotate n)
  rw [show finRotate n ^ m = finRotate n ^ m' from by
    rw [← Nat.div_add_mod m n, pow_add, pow_mul, hord, one_pow, one_mul]] at hswap
  have hev := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ a0) (mul_inv_eq_iff_eq_mul.mp hswap)
  have hadd : ∀ x : Fin n, (finRotate n ^ m') x = x + ⟨m', hm'_lt⟩ := fun x ↦ by
    simpa [Equiv.Perm.coe_pow, finCycle] using
      congrFun (finCycle_eq_finRotate_iterate (k := ⟨m', hm'_lt⟩)).symm x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hadd] at hev
  by_cases hm0' : m' = 0; · exact Nat.dvd_of_mod_eq_zero hm0'
  exfalso; rcases eq_or_ne (a0 + ⟨m', hm'_lt⟩) a0 with h0 | h0
  · exact hm0' <| by simpa [a0, Fin.val_add, Nat.mod_eq_of_lt hm'_lt] using congrArg Fin.val h0
  · rcases eq_or_ne (a0 + ⟨m', hm'_lt⟩) a1 with h1 | h1
    · rw [h1, Equiv.swap_apply_right] at hev
      have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val hev
      simp only [a0, a1, Fin.val_add, zero_add, Nat.mod_eq_of_lt hm'_lt] at hv1
      simp only [a0, a1, Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv2; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1] at hev
      exact absurd (add_right_cancel hev) (by simp [a0, a1, Fin.ext_iff])

/-- Exact single-orbit sharpness for `n ≥ 4`: `ncpPair 0 1` has minimal period `2 * n`. -/
theorem kreweras_minimalPeriod_pairZeroOne_eq_two_mul {n : ℕ} (hn : 4 ≤ n) :
    Function.minimalPeriod
        (kreweras : TauCeti.NoncrossingPartition (univ : Finset (Fin n)) → _)
        (ncpPair ⟨0, by omega⟩ ⟨1, by omega⟩) = 2 * n := by
  let a0 : Fin n := ⟨0, by omega⟩; let a1 : Fin n := ⟨1, by omega⟩; let π := ncpPair a0 a1
  have hdvd : Function.minimalPeriod kreweras π ∣ 2 * n :=
    Function.IsPeriodicPt.minimalPeriod_dvd (kreweras_iterate_two_mul_self π)
  have hcardπ : #π.1.parts = n - 1 := card_parts_ncpPair (by simp [a0, a1, Fin.ext_iff])
  have hne_odd : ∀ k : ℕ, k % 2 = 1 → kreweras^[k] π ≠ π := fun k hk heq ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [Nat.add_comm (2 * m) 1, Function.iterate_add_apply, kreweras_iterate_two_mul,
      Function.iterate_one] at heq
    have hparts := congrArg (fun σ : TauCeti.NoncrossingPartition _ ↦ #σ.1.parts) heq
    have hsum := card_parts_add_card_parts_kreweras (((rotate n).symm^[m]) π)
      (univ_nonempty_iff.mpr ⟨a0⟩)
    rw [card_parts_rotate_symm_iterate, hcardπ, card_univ, Fintype.card_fin] at hsum
    rw [hcardπ] at hparts; omega
  obtain ⟨m, hm⟩ : Even (Function.minimalPeriod kreweras π) := by
    by_contra hodd; exact hne_odd _ (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd))
      (Function.isPeriodicPt_minimalPeriod kreweras π)
  have hm_eq : Function.minimalPeriod kreweras π = 2 * m := by omega
  have hrot_fix : ((rotate n).symm^[m]) π = π := by
    have hp := Function.isPeriodicPt_minimalPeriod kreweras π
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, hm_eq, kreweras_iterate_two_mul] at hp
  exact Nat.dvd_antisymm hdvd
    (hm_eq ▸ Nat.mul_dvd_mul_left 2 (dvd_of_rotate_symm_iterate_ncpPair hn m hrot_fix))

private theorem kreweras_fin_four_exact_period_witness :
    ∃ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)),
      Function.minimalPeriod kreweras π = 8 ∧ kreweras^[2] π ≠ π ∧ kreweras^[4] π ≠ π := by
  have hper := kreweras_minimalPeriod_pairZeroOne_eq_two_mul (n := 4) (by decide)
  refine ⟨ncpPair ⟨0, by decide⟩ ⟨1, by decide⟩, hper, ?_, ?_⟩ <;> intro h <;>
    have hd := Function.IsPeriodicPt.minimalPeriod_dvd h <;> rw [hper] at hd <;> omega

/-- For every `n ≥ 3`, `krewerasEquiv n` has exact group order `2 * n`. -/
theorem krewerasEquiv_orderOf_eq_two_mul {n : ℕ} (hn : 3 ≤ n) :
    orderOf (krewerasEquiv n) = 2 * n := by
  rcases eq_or_lt_of_le hn with rfl | hn4; · exact krewerasEquiv_three_orderOf
  have hpow : krewerasEquiv n ^ (2 * n) = 1 := by ext1 π; exact kreweras_iterate_two_mul_self π
  have hpt : Function.IsPeriodicPt (kreweras : TauCeti.NoncrossingPartition
      (univ : Finset (Fin n)) → _) (orderOf (krewerasEquiv n))
      (ncpPair ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← krewerasEquiv_pow_apply,
      pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hdvd2 := Function.IsPeriodicPt.minimalPeriod_dvd hpt
  rw [kreweras_minimalPeriod_pairZeroOne_eq_two_mul hn4] at hdvd2
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) hdvd2

end KrewerasDuality

/-! ### 3. BKL Band Indices, Noncrossing Disjointness, and Dual Braid Presentation -/

section BKLPresentation

/-- Band generator index `p = (upper, lower)` with `lower < upper` in `Fin n`. -/
@[ext]
structure BKLBandIndex (n : ℕ) : Type where
  /-- Upper strand endpoint `t` of the band generator `a_{t, s}`. -/
  upper : Fin n
  /-- Lower strand endpoint `s` of the band generator `a_{t, s}`. -/
  lower : Fin n
  /-- Strict ordering `s < t`. -/
  lt : lower < upper
  deriving DecidableEq

/-- `Fintype` instance on `BKLBandIndex n`. -/
instance instFintypeBKLBandIndex (n : ℕ) : Fintype (BKLBandIndex n) :=
  Fintype.ofEquiv (Σ t : Fin n, Fin t.1)
    { toFun := fun x ↦ ⟨x.1, ⟨x.2.1, lt_trans x.2.2 x.1.isLt⟩, x.2.2⟩
      invFun := fun p ↦ ⟨p.upper, ⟨p.lower.1, p.lt⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Construct a `BKLBandIndex n` from `t`, `s`, and a proof `s < t`. -/
@[expose] def bklBand {n : ℕ} (t s : Fin n) (hst : s < t) : BKLBandIndex n := ⟨t, s, hst⟩

/-- Upper index of `bklBand t s hst`. -/
@[simp] theorem bklBand_upper {n : ℕ} (t s : Fin n) (hst : s < t) :
    (bklBand t s hst).upper = t := rfl

/-- Lower index of `bklBand t s hst`. -/
@[simp] theorem bklBand_lower {n : ℕ} (t s : Fin n) (hst : s < t) :
    (bklBand t s hst).lower = s := rfl

/-- Extensionality for `BKLBandIndex n`. -/
theorem bklBandIndex_ext {n : ℕ} {p q : BKLBandIndex n}
    (h₁ : p.upper = q.upper) (h₂ : p.lower = q.lower) : p = q := BKLBandIndex.ext h₁ h₂

/-- Adjacent band generator `a_{i + 1, i}` for `i : Fin (n - 1)`. -/
@[expose] def bklAdjBand {n : ℕ} (i : Fin (n - 1)) : BKLBandIndex n :=
  ⟨⟨i.1 + 1, by have := i.isLt; omega⟩, ⟨i.1, by have := i.isLt; omega⟩, by simp⟩

/-- Upper strand index of `bklAdjBand i`. -/
@[simp] theorem val_bklAdjBand_upper {n : ℕ} (i : Fin (n - 1)) :
    ((bklAdjBand i).upper : ℕ) = i.1 + 1 := rfl

/-- Lower strand index of `bklAdjBand i`. -/
@[simp] theorem val_bklAdjBand_lower {n : ℕ} (i : Fin (n - 1)) :
    ((bklAdjBand i).lower : ℕ) = i.1 := rfl

/-- For `n ≤ 1`, there are no band generators. -/
theorem bklBandIndex_isEmpty_of_le_one {n : ℕ} (hn : n ≤ 1) : IsEmpty (BKLBandIndex n) :=
  ⟨fun p ↦ by have := p.lt; have := p.upper.isLt; omega⟩

/-- The number of BKL band generators on `n` strands is `n.choose 2`. -/
theorem bklBandIndex_card (n : ℕ) : Fintype.card (BKLBandIndex n) = Nat.choose n 2 := by
  rw [Fintype.card_congr (⟨fun p ↦ ⟨p.upper, ⟨p.lower.1, p.lt⟩⟩,
    fun x ↦ ⟨x.1, ⟨x.2.1, lt_trans x.2.2 x.1.isLt⟩, x.2.2⟩, fun ⟨_, _, _⟩ ↦ rfl,
    fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩ : BKLBandIndex n ≃ Σ t : Fin n, Fin t.1), Fintype.card_sigma]
  simp only [Fintype.card_fin]; rw [← Finset.sum_range (f := fun x : ℕ ↦ x), sum_range_id,
    Nat.choose_two_right]

/-- **Noncrossing disjointness of BKL band generators**: `p = (t, s)` and `q = (r, q')` satisfy
`(t - r)(t - q')(s - r)(s - q') > 0` in `ℤ`. -/
def BKLBandDisjoint {n : ℕ} (p q : BKLBandIndex n) : Prop :=
  (0 : ℤ) <
    (((p.upper : ℕ) : ℤ) - (q.upper : ℕ)) * (((p.upper : ℕ) : ℤ) - (q.lower : ℕ)) *
      (((p.lower : ℕ) : ℤ) - (q.upper : ℕ)) * (((p.lower : ℕ) : ℤ) - (q.lower : ℕ))

/-- Definitional formula for `BKLBandDisjoint`. -/
theorem bklBandDisjoint_def {n : ℕ} (p q : BKLBandIndex n) :
    BKLBandDisjoint p q =
      ((0 : ℤ) <
        (((p.upper : ℕ) : ℤ) - (q.upper : ℕ)) * (((p.upper : ℕ) : ℤ) - (q.lower : ℕ)) *
          (((p.lower : ℕ) : ℤ) - (q.upper : ℕ)) * (((p.lower : ℕ) : ℤ) - (q.lower : ℕ))) :=
  by rw [BKLBandDisjoint]

/-- **Four-case noncrossing characterization of `BKLBandDisjoint`**. -/
theorem bklBandDisjoint_iff {n : ℕ} (p q : BKLBandIndex n) :
    BKLBandDisjoint p q ↔
      p.upper < q.lower ∨ q.upper < p.lower ∨
        (p.lower < q.lower ∧ q.upper < p.upper) ∨ (q.lower < p.lower ∧ p.upper < q.upper) := by
  rw [bklBandDisjoint_def]
  have hst : ((p.lower : ℕ) : ℤ) < ((p.upper : ℕ) : ℤ) := Nat.cast_lt.mpr p.lt
  have hur : ((q.lower : ℕ) : ℤ) < ((q.upper : ℕ) : ℤ) := Nat.cast_lt.mpr q.lt
  set t : ℤ := ((p.upper : ℕ) : ℤ); set s : ℤ := ((p.lower : ℕ) : ℤ)
  set r : ℤ := ((q.upper : ℕ) : ℤ); set u : ℤ := ((q.lower : ℕ) : ℤ)
  have hprod : (t - r) * (t - u) * (s - r) * (s - u) = ((t - r) * (s - u)) * ((t - u) * (s - r)) :=
    by ring
  have hiff : (0 : ℤ) < ((t - r) * (s - u)) * ((t - u) * (s - r)) ↔
      t < u ∨ r < s ∨ (s < u ∧ r < t) ∨ (u < s ∧ t < r) := by
    constructor
    · intro hpos; by_contra hnot; simp only [not_or, not_and, not_lt] at hnot
      rcases hnot with ⟨h1, h2, h3, h4⟩
      have hA : 0 ≤ (t - r) * (s - u) := by
        rcases lt_trichotomy s u with hsu | hsu | hsu
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h3 hsu)) (sub_nonpos.mpr hsu.le)
        · rw [hsu, sub_self, mul_zero]
        · exact mul_nonneg (sub_nonneg.mpr (h4 hsu)) (sub_nonneg.mpr hsu.le)
      exact (mul_nonpos_of_nonneg_of_nonpos hA (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr h1) (sub_nonpos.mpr h2))).not_gt hpos
    · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans h hur)) (sub_neg.mpr
          (lt_trans hst h))) (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (by omega)))
      · exact mul_pos (mul_pos (sub_pos.mpr (lt_trans h hst)) (sub_pos.mpr (lt_trans hur h)))
          (mul_pos (sub_pos.mpr (by omega)) (sub_pos.mpr h))
      · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h2) (sub_neg.mpr h1))
          (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_trans hur h2)) (sub_neg.mpr (lt_trans h1 hur)))
      · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr h2) (sub_pos.mpr h1))
          (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_trans h1 hst)) (sub_neg.mpr (lt_trans hst h2)))
  rw [hprod]; simpa only [Fin.lt_def, t, s, r, u, Nat.cast_lt] using hiff

/-- Decidability of `BKLBandDisjoint`. -/
instance instDecidableRelBKLBandDisjoint {n : ℕ} : DecidableRel (BKLBandDisjoint (n := n)) :=
  fun p q ↦ decidable_of_iff' _ (iff_of_eq (bklBandDisjoint_def p q))

/-- `BKLBandDisjoint` is symmetric. -/
theorem bklBandDisjoint_symm {n : ℕ} {p q : BKLBandIndex n} (h : BKLBandDisjoint p q) :
    BKLBandDisjoint q p := by rw [bklBandDisjoint_iff] at h ⊢; tauto

/-- No band is disjoint from itself. -/
theorem not_bklBandDisjoint_self {n : ℕ} (p : BKLBandIndex n) : ¬ BKLBandDisjoint p p := by
  rw [bklBandDisjoint_def]; simp

/-- Cyclic forward rotation `(t, s) ↦ sort(finRotate n t, finRotate n s)` on `BKLBandIndex n`. -/
def bklRotateBand {n : ℕ} (p : BKLBandIndex n) : BKLBandIndex n :=
  if h : finRotate n p.lower < finRotate n p.upper then
    ⟨finRotate n p.upper, finRotate n p.lower, h⟩
  else ⟨finRotate n p.lower, finRotate n p.upper,
    lt_of_le_of_ne (not_lt.mp h) fun heq ↦ p.lt.ne ((finRotate n).injective heq.symm)⟩

/-- Cyclic backward rotation on `BKLBandIndex n`. -/
def bklRotateSymmBand {n : ℕ} (p : BKLBandIndex n) : BKLBandIndex n :=
  if h : (finRotate n).symm p.lower < (finRotate n).symm p.upper then
    ⟨(finRotate n).symm p.upper, (finRotate n).symm p.lower, h⟩
  else ⟨(finRotate n).symm p.lower, (finRotate n).symm p.upper,
    lt_of_le_of_ne (not_lt.mp h) fun heq ↦ p.lt.ne ((finRotate n).symm.injective heq.symm)⟩

/-- Backward rotation when `0 < s` shifts both endpoints by `-1`. -/
theorem bklRotateSymmBand_of_pos {n : ℕ} (p : BKLBandIndex n) (hp : 0 < (p.lower : ℕ)) :
    bklRotateSymmBand p =
      ⟨(finRotate n).symm p.upper, (finRotate n).symm p.lower, by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.upper.isLt; omega⟩
        rw [Fin.lt_def, coe_finRotate_symm_of_ne_zero (fun h ↦ by simp [h] at hp),
          coe_finRotate_symm_of_ne_zero (fun h ↦ absurd (h ▸ p.lt) (Fin.not_lt_zero _))]
        exact Nat.sub_lt_sub_right (Nat.succ_le_of_lt hp) p.lt⟩ := by
  rw [bklRotateSymmBand]; split_ifs with h1; · rfl
  · exfalso; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.upper.isLt; omega⟩
    rw [Fin.lt_def, coe_finRotate_symm_of_ne_zero (fun h ↦ by simp [h] at hp),
      coe_finRotate_symm_of_ne_zero (fun h ↦ absurd (h ▸ p.lt) (Fin.not_lt_zero _))] at h1
    exact absurd (Nat.sub_lt_sub_right (Nat.succ_le_of_lt hp) p.lt) h1

/-- Backward rotation when `s = 0` maps `(t, 0)` to `(n - 1, t - 1)`. -/
theorem bklRotateSymmBand_of_zero {n : ℕ} (p : BKLBandIndex n) (hp : (p.lower : ℕ) = 0) :
    bklRotateSymmBand p =
      ⟨(finRotate n).symm p.lower, (finRotate n).symm p.upper, by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.upper.isLt; omega⟩
        rw [show p.lower = 0 from Fin.ext (by simp [hp]), Fin.finRotate_symm_zero, Fin.lt_def,
          Fin.val_last, coe_finRotate_symm_of_ne_zero (fun h ↦ absurd (h ▸ p.lt)
            (Fin.not_lt_zero _))]
        have := p.lt; have := p.upper.isLt; omega⟩ := by
  rw [bklRotateSymmBand]; split_ifs with h1; swap; · rfl
  · exfalso; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.upper.isLt; omega⟩
    rw [show p.lower = 0 from Fin.ext (by simp [hp]), Fin.finRotate_symm_zero] at h1
    exact not_lt.mpr (Fin.le_last _) h1

/-- `bklRotateSymmBand (bklRotateBand p) = p`. -/
@[simp] theorem bklRotateSymmBand_bklRotateBand {n : ℕ} (p : BKLBandIndex n) :
    bklRotateSymmBand (bklRotateBand p) = p := by
  rw [bklRotateSymmBand, bklRotateBand]; split_ifs with h1 h2 h2
  · exact bklBandIndex_ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  · exact absurd (by simpa only [Equiv.symm_apply_apply] using p.lt) h2
  · exact absurd (by simpa only [Equiv.symm_apply_apply] using h2) (lt_asymm p.lt)
  · exact bklBandIndex_ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

/-- `bklRotateBand (bklRotateSymmBand p) = p`. -/
@[simp] theorem bklRotateBand_bklRotateSymmBand {n : ℕ} (p : BKLBandIndex n) :
    bklRotateBand (bklRotateSymmBand p) = p := by
  rw [bklRotateBand, bklRotateSymmBand]; split_ifs with h1 h2 h2
  · exact bklBandIndex_ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  · exact absurd (by simpa only [Equiv.apply_symm_apply] using p.lt) h2
  · exact absurd (by simpa only [Equiv.apply_symm_apply] using h2) (lt_asymm p.lt)
  · exact bklBandIndex_ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)

/-- **Defining relator set of the Birman–Ko–Lee dual braid presentation**. -/
def BKLRelators (n : ℕ) : Set (FreeGroup (BKLBandIndex n)) :=
  { x |
    (∃ p q : BKLBandIndex n, BKLBandDisjoint p q ∧
      x = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of q * FreeGroup.of p)⁻¹) ∨
    (∃ (r s t : Fin n) (hrs : r < s) (hst : s < t),
      let p : BKLBandIndex n := ⟨t, s, hst⟩
      let q : BKLBandIndex n := ⟨s, r, hrs⟩
      let u : BKLBandIndex n := ⟨t, r, hrs.trans hst⟩
      x = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of q * FreeGroup.of u)⁻¹ ∨
      x = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of u * FreeGroup.of p)⁻¹) }

/-- Membership characterization for `BKLRelators n`. -/
theorem mem_bklRelators {n : ℕ} {x : FreeGroup (BKLBandIndex n)} :
    x ∈ BKLRelators n ↔
      (∃ p q : BKLBandIndex n, BKLBandDisjoint p q ∧
        x = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of q * FreeGroup.of p)⁻¹) ∨
      (∃ (r s t : Fin n) (hrs : r < s) (hst : s < t),
        x = FreeGroup.of ⟨t, s, hst⟩ * FreeGroup.of ⟨s, r, hrs⟩ *
            (FreeGroup.of ⟨s, r, hrs⟩ * FreeGroup.of ⟨t, r, hrs.trans hst⟩)⁻¹ ∨
        x = FreeGroup.of ⟨t, s, hst⟩ * FreeGroup.of ⟨s, r, hrs⟩ *
            (FreeGroup.of ⟨t, r, hrs.trans hst⟩ * FreeGroup.of ⟨t, s, hst⟩)⁻¹) := Iff.rfl

/-- The Birman–Ko–Lee (BKL) dual presented braid group on `n` strands. -/
def BKLBraidGroup (n : ℕ) : Type := PresentedGroup (BKLRelators n)

/-- Group instance on `BKLBraidGroup n`. -/
instance instGroupBKLBraidGroup (n : ℕ) : Group (BKLBraidGroup n) :=
  inferInstanceAs (Group (PresentedGroup (BKLRelators n)))

/-- Inhabited instance on `BKLBraidGroup n`. -/
instance instInhabitedBKLBraidGroup (n : ℕ) : Inhabited (BKLBraidGroup n) :=
  inferInstanceAs (Inhabited (PresentedGroup (BKLRelators n)))

/-- The BKL band generator `a_{t, s}` in `BKLBraidGroup n`. -/
def bklGen {n : ℕ} (p : BKLBandIndex n) : BKLBraidGroup n := PresentedGroup.of p

/-- Noncrossing disjoint BKL band generators commute in `BKLBraidGroup n`. -/
theorem bklGen_disjoint_comm {n : ℕ} {p q : BKLBandIndex n} (h : BKLBandDisjoint p q) :
    bklGen p * bklGen q = bklGen q * bklGen p :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := BKLRelators n) (Or.inl ⟨p, q, h, rfl⟩)

/-- Left triangle absorption in `BKLBraidGroup n`. -/
theorem bklGen_triangle_left {n : ℕ} {r s t : Fin n} (hrs : r < s) (hst : s < t) :
    bklGen ⟨t, s, hst⟩ * bklGen ⟨s, r, hrs⟩ =
      bklGen ⟨s, r, hrs⟩ * bklGen ⟨t, r, hrs.trans hst⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := BKLRelators n)
    (Or.inr ⟨r, s, t, hrs, hst, Or.inl rfl⟩)

/-- Right triangle absorption in `BKLBraidGroup n`. -/
theorem bklGen_triangle_right {n : ℕ} {r s t : Fin n} (hrs : r < s) (hst : s < t) :
    bklGen ⟨t, s, hst⟩ * bklGen ⟨s, r, hrs⟩ =
      bklGen ⟨t, r, hrs.trans hst⟩ * bklGen ⟨t, s, hst⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := BKLRelators n)
    (Or.inr ⟨r, s, t, hrs, hst, Or.inr rfl⟩)

/-- The band generators generate `BKLBraidGroup n`. -/
@[simp] theorem closure_range_bklGen (n : ℕ) :
    Subgroup.closure (Set.range (bklGen (n := n))) = ⊤ :=
  PresentedGroup.closure_range_of (BKLRelators n)

/-- Induction principle on `BKLBraidGroup n`. -/
theorem bkl_induction_on {n : ℕ} {p : BKLBraidGroup n → Prop} (b : BKLBraidGroup n)
    (gen : ∀ a : BKLBandIndex n, p (bklGen a)) (one : p 1)
    (mul : ∀ x y : BKLBraidGroup n, p x → p y → p (x * y))
    (inv : ∀ x : BKLBraidGroup n, p x → p x⁻¹) : p b := by
  have hb : b ∈ Subgroup.closure (Set.range (bklGen (n := n))) := by
    rw [closure_range_bklGen]; exact Subgroup.mem_top b
  induction hb using Subgroup.closure_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact gen a
  | one => exact one | mul _ _ _ _ hx hy => exact mul _ _ hx hy | inv _ _ hx => exact inv _ hx

/-- **Universal property of `BKLBraidGroup n`**. -/
def bklLift {n : ℕ} {G : Type*} [Group G] (f : BKLBandIndex n → G)
    (hdisj : ∀ {p q : BKLBandIndex n}, BKLBandDisjoint p q → f p * f q = f q * f p)
    (htri₁ : ∀ (r s t : Fin n) (hrs : r < s) (hst : s < t),
      f ⟨t, s, hst⟩ * f ⟨s, r, hrs⟩ = f ⟨s, r, hrs⟩ * f ⟨t, r, hrs.trans hst⟩)
    (htri₂ : ∀ (r s t : Fin n) (hrs : r < s) (hst : s < t),
      f ⟨t, s, hst⟩ * f ⟨s, r, hrs⟩ = f ⟨t, r, hrs.trans hst⟩ * f ⟨t, s, hst⟩) :
    BKLBraidGroup n →* G :=
  PresentedGroup.toGroup (rels := BKLRelators n) (f := f) <| fun r hr ↦ by
    rcases mem_bklRelators.mp hr with ⟨p, q, hpq, rfl⟩ | ⟨a, b, c, hab, hbc, rfl | rfl⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    · exact hdisj hpq
    · exact htri₁ a b c hab hbc
    · exact htri₂ a b c hab hbc

/-- Evaluation of `bklLift` on `bklGen`. -/
@[simp] theorem bklLift_bklGen {n : ℕ} {G : Type*} [Group G] (f : BKLBandIndex n → G)
    (hdisj) (htri₁) (htri₂) (p : BKLBandIndex n) :
    bklLift f hdisj htri₁ htri₂ (bklGen p) = f p := PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `BKLBraidGroup n`. -/
@[ext] theorem bklHom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : BKLBraidGroup n →* G}
    (h : ∀ p : BKLBandIndex n, φ (bklGen p) = ψ (bklGen p)) : φ = ψ := PresentedGroup.ext h

/-- The dual Garside element `δ = a_{n-1, n-2} * ⋯ * a_{1, 0}` inside `BKLBraidGroup n`. -/
def bklDeltaBKL (n : ℕ) : BKLBraidGroup n :=
  (List.ofFn fun i : Fin (n - 1) ↦ bklGen (bklAdjBand i.rev)).prod

/-- `bklDeltaBKL 0 = 1`. -/
@[simp] theorem bklDeltaBKL_zero : bklDeltaBKL 0 = 1 := by simp [bklDeltaBKL]

/-- `bklDeltaBKL 1 = 1`. -/
@[simp] theorem bklDeltaBKL_one : bklDeltaBKL 1 = 1 := by simp [bklDeltaBKL]

/-- `bklDeltaBKL 2 = a_{1, 0}`. -/
@[simp] theorem bklDeltaBKL_two : bklDeltaBKL 2 = bklGen (bklAdjBand (0 : Fin 1)) := by
  simp [bklDeltaBKL, List.ofFn_succ]

/-- `bklDeltaBKL 3 = a_{2, 1} * a_{1, 0}`. -/
theorem bklDeltaBKL_three :
    bklDeltaBKL 3 = bklGen (bklAdjBand (1 : Fin 2)) * bklGen (bklAdjBand (0 : Fin 2)) := by
  simp [bklDeltaBKL, List.ofFn_succ, Fin.rev]

end BKLPresentation

/-! ### 4. Artin Realization, Dual Garside Element `δ`, and Group Isomorphism -/

section ArtinRealization

private def sigmaNat (n k : ℕ) : TauCeti.BraidGroup n :=
  if hk : k < n - 1 then TauCeti.BraidGroup.sigma ⟨k, hk⟩ else 1

@[simp] private theorem sigmaNat_eq_sigma {n k : ℕ} (hk : k < n - 1) :
    sigmaNat n k = TauCeti.BraidGroup.sigma ⟨k, hk⟩ := by rw [sigmaNat]; split_ifs; rfl

private theorem sigmaNat_mul_sigmaNat_comm {n i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    sigmaNat n i * sigmaNat n j = sigmaNat n j * sigmaNat n i := by
  by_cases hi : i < n - 1 <;> by_cases hj : j < n - 1
  · simp only [sigmaNat_eq_sigma hi, sigmaNat_eq_sigma hj]
    exact TauCeti.BraidGroup.sigma_mul_sigma_comm h
  all_goals simp [sigmaNat, hi, hj]

private theorem sigmaNat_braid {n k : ℕ} (hk : k + 1 < n - 1) :
    sigmaNat n k * sigmaNat n (k + 1) * sigmaNat n k =
      sigmaNat n (k + 1) * sigmaNat n k * sigmaNat n (k + 1) := by
  rw [sigmaNat_eq_sigma (by omega), sigmaNat_eq_sigma hk]
  exact TauCeti.BraidGroup.sigma_braid (Or.inl rfl)

private def descSweep (n i : ℕ) : ℕ → TauCeti.BraidGroup n
  | 0 => 1
  | len + 1 => sigmaNat n (i + len) * descSweep n i len

@[simp] private theorem descSweep_zero (n i : ℕ) : descSweep n i 0 = 1 := rfl

private theorem descSweep_succ (n i len : ℕ) :
    descSweep n i (len + 1) = sigmaNat n (i + len) * descSweep n i len := rfl

@[simp] private theorem descSweep_one (n i : ℕ) : descSweep n i 1 = sigmaNat n i := by
  rw [descSweep_succ, descSweep_zero, mul_one, add_zero]

private theorem descSweep_add (n i l₁ l₂ : ℕ) :
    descSweep n i (l₁ + l₂) = descSweep n (i + l₁) l₂ * descSweep n i l₁ := by
  induction l₂ with | zero => simp | succ l₂ ih =>
    rw [← add_assoc, descSweep_succ, ih, descSweep_succ, add_assoc, mul_assoc]

private theorem exponentSum_descSweep {n i len : ℕ} (h : i + len ≤ n - 1) :
    TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (descSweep n i len) =
      Multiplicative.ofAdd (len : ℤ) := by
  induction len with | zero => simp | succ len ih =>
    rw [descSweep_succ, map_mul, sigmaNat_eq_sigma (by omega), TauCeti.BraidGroup.exponentSum_sigma,
      ih (by omega), ← ofAdd_add]; congr 1; omega

private theorem sigmaNat_comm_descSweep_of_gt {n i len j : ℕ} (h : i + len < j) :
    Commute (sigmaNat n j) (descSweep n i len) := by
  induction len with | zero => simp | succ len ih =>
    rw [descSweep_succ]; exact ((commute_iff_eq _ _).mpr
      (sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)))).mul_right (ih (by omega))

private theorem sigmaNat_comm_descSweep_of_lt {n i len j : ℕ} (h : j + 1 < i) :
    Commute (sigmaNat n j) (descSweep n i len) := by
  induction len with | zero => simp | succ len ih =>
    rw [descSweep_succ]; exact ((commute_iff_eq _ _).mpr
      (sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)))).mul_right ih

private theorem descSweep_comm_descSweep {n i₁ l₁ i₂ l₂ : ℕ} (h : i₁ + l₁ < i₂) :
    Commute (descSweep n i₁ l₁) (descSweep n i₂ l₂) := by
  induction l₁ with | zero => simp | succ l₁ ih =>
    rw [descSweep_succ]; exact (sigmaNat_comm_descSweep_of_lt (by omega)).mul_left (ih (by omega))

private theorem sigmaNat_mul_descSweep_step {n i k len : ℕ} (hk : k + 1 < len)
    (hlen : i + len < n) :
    sigmaNat n (i + k) * descSweep n i len = descSweep n i len * sigmaNat n (i + k + 1) := by
  induction len with | zero => omega | succ len ih =>
    obtain hlt | rfl : k + 1 < len ∨ k + 1 = len := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · rw [descSweep_succ, ← mul_assoc, sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)), mul_assoc,
        ih hlt (by omega), ← mul_assoc]
    · have hc := (sigmaNat_comm_descSweep_of_gt (n := n) (i := i) (j := i + k + 1) (len := k)
        (by omega)).eq
      rw [descSweep_succ, descSweep_succ, show sigmaNat n (i + k) * (sigmaNat n (i + (k + 1)) *
        (sigmaNat n (i + k) * descSweep n i k)) = (sigmaNat n (i + k) * sigmaNat n (i + k + 1) *
        sigmaNat n (i + k)) * descSweep n i k by simp only [mul_assoc, Nat.add_assoc],
        sigmaNat_braid (by omega)]; simp only [mul_assoc, ← Nat.add_assoc, hc]

private def bandArtinAux (n s t : ℕ) : TauCeti.BraidGroup n :=
  descSweep n (s + 1) (t - s - 1) * sigmaNat n s * (descSweep n (s + 1) (t - s - 1))⁻¹

private theorem bandArtinAux_step {n s t : ℕ} (hst : s + 1 < t) :
    bandArtinAux n s t =
      sigmaNat n (t - 1) * bandArtinAux n s (t - 1) * (sigmaNat n (t - 1))⁻¹ := by
  rw [bandArtinAux, show t - s - 1 = (t - 1 - s - 1) + 1 by omega, descSweep_succ,
    show s + 1 + (t - 1 - s - 1) = t - 1 by omega]; simp only [bandArtinAux, mul_inv_rev]; group

private theorem bandArtinAux_eq_ascInv {n s t : ℕ} (hst : s < t) (ht : t < n) :
    bandArtinAux n s t =
      (descSweep n s (t - s - 1))⁻¹ * sigmaNat n (t - 1) * descSweep n s (t - s - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k + 1 := ⟨t - s - 1, by omega⟩
  induction k with | zero => simp [bandArtinAux] | succ k ih =>
    have hstep := bandArtinAux_step (n := n) (s := s) (t := s + (k + 1) + 1) (by omega)
    rw [show s + (k + 1) + 1 - 1 = s + k + 1 by omega] at hstep
    have ih' := ih (by omega) (by omega)
    rw [show s + k + 1 - s - 1 = k by omega, show s + k + 1 - 1 = s + k by omega] at ih'
    rw [hstep, ih', show s + (k + 1) + 1 - s - 1 = k + 1 by omega, descSweep_succ, mul_inv_rev]
    have hc := sigmaNat_comm_descSweep_of_gt (n := n) (i := s) (len := k) (j := s + k + 1)
      (by omega)
    have hb := sigmaNat_braid (n := n) (k := s + k) (by omega)
    rw [show sigmaNat n (s + k + 1) * ((descSweep n s k)⁻¹ * sigmaNat n (s + k) * descSweep n s k) *
        (sigmaNat n (s + k + 1))⁻¹ = (sigmaNat n (s + k + 1) * (descSweep n s k)⁻¹) *
        sigmaNat n (s + k) * (descSweep n s k * (sigmaNat n (s + k + 1))⁻¹) by group,
      hc.inv_right.eq, ← hc.inv_left.eq, show (descSweep n s k)⁻¹ * sigmaNat n (s + k + 1) *
        sigmaNat n (s + k) * ((sigmaNat n (s + k + 1))⁻¹ * descSweep n s k) = (descSweep n s k)⁻¹ *
        ((sigmaNat n (s + k))⁻¹ * (sigmaNat n (s + k) * sigmaNat n (s + k + 1) *
        sigmaNat n (s + k)) * (sigmaNat n (s + k + 1))⁻¹) * descSweep n s k by group,
      hb, show s + (k + 1) + 1 - 1 = s + k + 1 by omega]; group

private theorem sigmaNat_comm_bandArtinAux {n s i t : ℕ} (hsi : s < i) (hit : i + 1 < t)
    (ht : t < n) : Commute (sigmaNat n i) (bandArtinAux n s t) := by
  set U := descSweep n (i + 2) (t - i - 2); set V := descSweep n (s + 1) (i - s - 1)
  set W := descSweep n s (i - s - 1); set A := sigmaNat n (i + 1) * sigmaNat n i
  have hsplit : descSweep n (s + 1) (t - s - 1) = U * A * V := by
    rw [show t - s - 1 = (i - s - 1 + 2) + (t - i - 2) by omega, descSweep_add,
      show s + 1 + (i - s - 1 + 2) = i + 2 by omega, descSweep_succ, descSweep_succ,
      show s + 1 + (i - s - 1 + 1) = i + 1 by omega, show s + 1 + (i - s - 1) = i by omega]
    simp only [U, V, A, mul_assoc]
  have hWA : Commute W A := (sigmaNat_comm_descSweep_of_gt (by omega)).symm.mul_right
    (sigmaNat_comm_descSweep_of_gt (by omega)).symm
  have hband : bandArtinAux n s t = (U * W⁻¹) * (A * sigmaNat n (i - 1) * A⁻¹) * (W * U⁻¹) := by
    have haux : bandArtinAux n s t = U * A * bandArtinAux n s i * A⁻¹ * U⁻¹ := by
      conv_lhs => rw [bandArtinAux, hsplit]
      rw [show bandArtinAux n s i = V * sigmaNat n s * V⁻¹ from rfl]
      simp only [A, mul_inv_rev]; group
    rw [haux, bandArtinAux_eq_ascInv hsi (by omega), show descSweep n s (i - s - 1) = W from rfl,
      show U * A * (W⁻¹ * sigmaNat n (i - 1) * W) * A⁻¹ * U⁻¹ =
        U * (A * W⁻¹) * sigmaNat n (i - 1) * (W * A⁻¹) * U⁻¹ by group,
      hWA.symm.inv_right.eq, hWA.inv_right.eq]; group
  have hAi : sigmaNat n i * A = A * sigmaNat n (i + 1) := by
    simpa [A, mul_assoc] using sigmaNat_braid (n := n) (k := i) (by omega)
  have hAi' : sigmaNat n (i + 1) * A⁻¹ = A⁻¹ * sigmaNat n i := by
    rw [eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hAi]; group
  have h2 := sigmaNat_mul_sigmaNat_comm (n := n) (i := i + 1) (j := i - 1) (Or.inr (by omega))
  have hmid : Commute (sigmaNat n i) (A * sigmaNat n (i - 1) * A⁻¹) := by
    rw [commute_iff_eq, ← mul_assoc, ← mul_assoc (sigmaNat n i), hAi, mul_assoc A, h2, ← mul_assoc,
      mul_assoc (A * _), hAi']; group
  have hc : Commute (sigmaNat n i) (U * W⁻¹) := (sigmaNat_comm_descSweep_of_lt
    (by omega)).mul_right (sigmaNat_comm_descSweep_of_gt (by omega)).inv_right
  rw [hband]; simpa [mul_assoc] using (hc.mul_right hmid).mul_right hc.inv_right

private theorem bandArtinAux_comm_disjoint {n s t q r : ℕ} (hst : s < t) (htq : t < q) :
    Commute (bandArtinAux n s t) (bandArtinAux n q r) := by
  have h1 : ∀ j, q ≤ j → Commute (bandArtinAux n s t) (sigmaNat n j) := fun j hj ↦
    ((sigmaNat_comm_descSweep_of_gt (n := n) (i := s + 1) (len := t - s - 1) (j := j)
        (by omega)).symm.mul_left ((commute_iff_eq _ _).mpr (sigmaNat_mul_sigmaNat_comm (i := s)
      (j := j) (Or.inl (by omega))))).mul_left (sigmaNat_comm_descSweep_of_gt (n := n)
      (i := s + 1) (len := t - s - 1) (j := j) (by omega)).symm.inv_left
  have h2 : ∀ len, Commute (bandArtinAux n s t) (descSweep n (q + 1) len) := fun len ↦ by
    induction len with | zero => simp | succ len ih =>
      rw [descSweep_succ]; exact (h1 (q + 1 + len) (by omega)).mul_right ih
  exact ((h2 (r - q - 1)).mul_right (h1 q le_rfl)).mul_right (h2 (r - q - 1)).inv_right

private theorem bandArtinAux_comm_nested {n s t q r : ℕ} (hsq : s < q) (hqr : q < r)
    (hrt : r < t) (ht : t < n) : Commute (bandArtinAux n s t) (bandArtinAux n q r) := by
  have h1 : ∀ i, q ≤ i → i + 1 < t → Commute (bandArtinAux n s t) (sigmaNat n i) :=
    fun i _ hit ↦ (sigmaNat_comm_bandArtinAux (by omega) hit ht).symm
  have h2 : ∀ len, q + 1 + len ≤ r → Commute (bandArtinAux n s t) (descSweep n (q + 1) len) :=
    fun len hlen ↦ by induction len with | zero => simp | succ len ih =>
      rw [descSweep_succ]; exact (h1 (q + 1 + len) (by omega) (by omega)).mul_right (ih (by omega))
  exact ((h2 (r - q - 1) (by omega)).mul_right (h1 q le_rfl (by omega))).mul_right
    (h2 (r - q - 1) (by omega)).inv_right

private theorem bandArtinAux_triangle {n r s t : ℕ} (hrs : r < s) (hst : s < t) (ht : t < n) :
    bandArtinAux n s t * bandArtinAux n r s = bandArtinAux n r s * bandArtinAux n r t ∧
      bandArtinAux n s t * bandArtinAux n r s = bandArtinAux n r t * bandArtinAux n s t := by
  set U := descSweep n (s + 1) (t - s - 1); set V := descSweep n (r + 1) (s - r - 1)
  set W := descSweep n r (s - r - 1)
  have hsplit : descSweep n (r + 1) (t - r - 1) = U * sigmaNat n s * V := by
    rw [show t - r - 1 = (s - r - 1 + 1) + (t - s - 1) by omega, descSweep_add,
      show r + 1 + (s - r - 1 + 1) = s + 1 by omega, descSweep_succ,
      show r + 1 + (s - r - 1) = s by omega]; simp only [U, V, mul_assoc]
  have hWs : Commute W (sigmaNat n s) := (sigmaNat_comm_descSweep_of_gt (by omega)).symm
  have hUW : Commute W U := descSweep_comm_descSweep (by omega)
  have hUs : Commute U (sigmaNat n (s - 1)) := (sigmaNat_comm_descSweep_of_lt (by omega)).symm
  have hsub : bandArtinAux n r s = W⁻¹ * sigmaNat n (s - 1) * W :=
    bandArtinAux_eq_ascInv hrs (by omega)
  have hst_eq : bandArtinAux n s t = (U * W⁻¹) * sigmaNat n s * (W * U⁻¹) := by
    change U * sigmaNat n s * U⁻¹ = _; rw [show U * sigmaNat n s * U⁻¹ =
      U * (W⁻¹ * (W * sigmaNat n s)) * U⁻¹ by group, hWs.eq]; group
  have hUc : Commute U (W⁻¹ * sigmaNat n (s - 1) * W) :=
    (hUW.symm.inv_right.mul_right hUs).mul_right hUW.symm
  have hrs_eq : bandArtinAux n r s = (U * W⁻¹) * sigmaNat n (s - 1) * (W * U⁻¹) := by
    rw [hsub, show U * W⁻¹ * sigmaNat n (s - 1) * (W * U⁻¹) =
      U * (W⁻¹ * sigmaNat n (s - 1) * W) * U⁻¹ by group, hUc.eq]; group
  have hrt_eq : bandArtinAux n r t =
      (U * W⁻¹) * (sigmaNat n s * sigmaNat n (s - 1) * (sigmaNat n s)⁻¹) * (W * U⁻¹) := by
    have hstep : bandArtinAux n r t = U * sigmaNat n s * bandArtinAux n r s *
        (sigmaNat n s)⁻¹ * U⁻¹ := by
      conv_lhs => rw [bandArtinAux, hsplit]
      rw [show bandArtinAux n r s = V * sigmaNat n r * V⁻¹ from rfl]; group
    rw [hstep, hsub, show U * sigmaNat n s * (W⁻¹ * sigmaNat n (s - 1) * W) * (sigmaNat n s)⁻¹ *
        U⁻¹ = U * (sigmaNat n s * W⁻¹) * sigmaNat n (s - 1) * (W * (sigmaNat n s)⁻¹) * U⁻¹ by
        group, hWs.symm.inv_right.eq, hWs.inv_right.eq]; group
  have hb3 := sigmaNat_braid (n := n) (k := s - 1) (by omega)
  rw [show (s - 1) + 1 = s by omega] at hb3
  have hrel : sigmaNat n s * sigmaNat n (s - 1) =
      sigmaNat n (s - 1) * (sigmaNat n s * sigmaNat n (s - 1) * (sigmaNat n s)⁻¹) := by
    rw [show sigmaNat n s * sigmaNat n (s - 1) =
        (sigmaNat n s * sigmaNat n (s - 1) * sigmaNat n s) * (sigmaNat n s)⁻¹ by group]
    (conv_lhs => rw [← hb3]); group
  rw [hst_eq, hrs_eq, hrt_eq]; refine ⟨?_, by group⟩
  rw [show (U * W⁻¹) * sigmaNat n s * (W * U⁻¹) * ((U * W⁻¹) * sigmaNat n (s - 1) * (W * U⁻¹)) =
      (U * W⁻¹) * (sigmaNat n s * sigmaNat n (s - 1)) * (W * U⁻¹) by group]
  (conv_lhs => rw [hrel]); group

/-- **Artin realization of BKL band generators**. -/
def bklBandInArtin {n : ℕ} (p : BKLBandIndex n) : TauCeti.BraidGroup n :=
  bandArtinAux n p.lower.1 p.upper.1

/-- On an adjacent band `a_{i + 1, i}`, `bklBandInArtin` equals `TauCeti.BraidGroup.sigma i`. -/
@[simp] theorem bklBandInArtin_adj {n : ℕ} (i : Fin (n - 1)) :
    bklBandInArtin (bklAdjBand i) = TauCeti.BraidGroup.sigma i := by
  simp [bklBandInArtin, bandArtinAux]

/-- Inductive step formula for `bklBandInArtin`. -/
theorem bklBandInArtin_step {n : ℕ} {s t : Fin n} (hst : (s : ℕ) + 1 < t) :
    let hst' : s < t := Fin.lt_def.mpr (by omega)
    let t' : Fin n := ⟨t.1 - 1, by omega⟩
    let hst'' : s < t' := Fin.lt_def.mpr (by simp [t']; omega)
    let j : Fin (n - 1) := ⟨t.1 - 1, by have := t.isLt; omega⟩
    bklBandInArtin (bklBand t s hst') = TauCeti.BraidGroup.sigma j *
      bklBandInArtin (bklBand t' s hst'') * (TauCeti.BraidGroup.sigma j)⁻¹ := by
  intro _ _ _ j; have h := bandArtinAux_step (n := n) (s := s.1) (t := t.1) hst
  rw [sigmaNat_eq_sigma j.isLt] at h; exact h

/-- Underlying strand permutation of `bklBandInArtin p`: `Equiv.swap p.lower p.upper`. -/
@[simp] theorem permHom_bklBandInArtin {n : ℕ} (p : BKLBandIndex n) :
    TauCeti.BraidGroup.permHom n (bklBandInArtin p) = Equiv.swap p.lower p.upper := by
  rcases p with ⟨t, s, hst⟩
  obtain ⟨k, hk⟩ : ∃ k, t.1 = s.1 + k + 1 := ⟨t.1 - s.1 - 1, by have : s.1 < t.1 := hst; omega⟩
  induction k generalizing t with
  | zero =>
    let i : Fin (n - 1) := ⟨s.1, by have := t.isLt; omega⟩
    rw [show (⟨t, s, hst⟩ : BKLBandIndex n) = bklAdjBand i from by ext <;> simp [i]; omega,
      bklBandInArtin_adj, TauCeti.BraidGroup.permHom_sigma,
        TauCeti.BraidGroup.transposition_eq_swap]
    congr 1 <;> exact Fin.ext (by simp [TauCeti.BraidGroup.val_strand,
      TauCeti.BraidGroup.val_strandSucc, i])
  | succ k ih =>
    have hlt1 : s.1 + 1 < t.1 := by omega
    let t' : Fin n := ⟨t.1 - 1, by omega⟩
    have hst'' : s < t' := Fin.lt_def.mpr (by simp [t']; omega)
    let j : Fin (n - 1) := ⟨t.1 - 1, by have := t.isLt; omega⟩
    have hjt : TauCeti.BraidGroup.transposition j = Equiv.swap t' t := by
      rw [TauCeti.BraidGroup.transposition_eq_swap]; congr 1 <;> apply Fin.ext
      · simp [TauCeti.BraidGroup.val_strand, j, t']
      · simp [TauCeti.BraidGroup.val_strandSucc, j]; omega
    rw [show bklBandInArtin ⟨t, s, hst⟩ = bklBandInArtin (bklBand t s hst) from rfl,
      bklBandInArtin_step hlt1, map_mul, map_mul, map_inv, TauCeti.BraidGroup.permHom_sigma, hjt,
      show bklBand t' s hst'' = ⟨t', s, hst''⟩ from rfl, ih t' hst'' (by simp [t']; omega)]
    have hne_st : s ≠ t := hst.ne
    have hne_t't : t' ≠ t := Fin.ne_of_lt (Fin.lt_def.mpr (by simp [t']; omega))
    ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_def]
    split_ifs <;> simp_all

/-- Every `bklBandInArtin p` has Artin exponent sum `1`. -/
@[simp] theorem exponentSum_bklBandInArtin {n : ℕ} (p : BKLBandIndex n) :
    TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (bklBandInArtin p) =
      Multiplicative.ofAdd 1 := by
  simp only [bklBandInArtin, bandArtinAux, map_mul, map_inv, mul_inv_cancel_comm]
  rw [sigmaNat_eq_sigma (by have := Fin.lt_def.mp p.lt; have := p.upper.isLt; omega),
    TauCeti.BraidGroup.exponentSum_sigma]

/-- Every `bklBandInArtin p` is nontrivial. -/
theorem bklBandInArtin_ne_one {n : ℕ} (p : BKLBandIndex n) : bklBandInArtin p ≠ 1 := by
  intro h; have hs := congrArg (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) h
  rw [exponentSum_bklBandInArtin, MonoidHom.map_one] at hs
  exact one_ne_zero (congrArg (Multiplicative.toAdd (α := ℤ)) hs)

/-- Noncrossing disjoint BKL band generators commute in `TauCeti.BraidGroup n`. -/
theorem bklBandInArtin_disjoint_comm {n : ℕ} {p q : BKLBandIndex n} (h : BKLBandDisjoint p q) :
    bklBandInArtin p * bklBandInArtin q = bklBandInArtin q * bklBandInArtin p := by
  rw [bklBandDisjoint_iff] at h
  rcases h with h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact (bandArtinAux_comm_disjoint p.lt h1).eq
  · exact (bandArtinAux_comm_disjoint q.lt h2).symm.eq
  · exact (bandArtinAux_comm_nested h3 q.lt h4 p.upper.isLt).eq
  · exact (bandArtinAux_comm_nested h3 p.lt h4 q.upper.isLt).symm.eq

/-- Left triangle absorption in `TauCeti.BraidGroup n`. -/
theorem bklBandInArtin_triangle_left {n : ℕ} {r s t : Fin n} (hrs : r < s) (hst : s < t) :
    bklBandInArtin ⟨t, s, hst⟩ * bklBandInArtin ⟨s, r, hrs⟩ =
      bklBandInArtin ⟨s, r, hrs⟩ * bklBandInArtin ⟨t, r, hrs.trans hst⟩ :=
  (bandArtinAux_triangle hrs hst t.isLt).1

/-- Right triangle absorption in `TauCeti.BraidGroup n`. -/
theorem bklBandInArtin_triangle_right {n : ℕ} {r s t : Fin n} (hrs : r < s) (hst : s < t) :
    bklBandInArtin ⟨t, s, hst⟩ * bklBandInArtin ⟨s, r, hrs⟩ =
      bklBandInArtin ⟨t, r, hrs.trans hst⟩ * bklBandInArtin ⟨t, s, hst⟩ :=
  (bandArtinAux_triangle hrs hst t.isLt).2

/-- **Dual Coxeter Garside element `δ = σ_{n-2} * ⋯ * σ_1 * σ_0` in `TauCeti.BraidGroup n`**. -/
def bklDelta (n : ℕ) : TauCeti.BraidGroup n := descSweep n 0 (n - 1)

/-- Expansion of `bklDelta n` as the list product of descending elementary generators. -/
theorem bklDelta_eq_prod_fin (n : ℕ) :
    bklDelta n = (List.ofFn fun i : Fin (n - 1) ↦ TauCeti.BraidGroup.sigma i.rev).prod := by
  suffices h : ∀ k (hk : k ≤ n - 1),
      descSweep n 0 k =
        (List.ofFn fun i : Fin k ↦ TauCeti.BraidGroup.sigma ⟨k - 1 - i.1, by omega⟩).prod by
    rw [show bklDelta n = descSweep n 0 (n - 1) from rfl, h (n - 1) le_rfl]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ congrArg TauCeti.BraidGroup.sigma
      (Fin.ext (by have := i.isLt; simp [Fin.val_rev]; omega))))
  intro k hk; induction k with | zero => simp | succ k ih =>
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma (by omega), ih (by omega),
      List.ofFn_succ, List.prod_cons]
    congr 1; exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦
      congrArg TauCeti.BraidGroup.sigma (Fin.ext (by have := i.isLt; simp; omega))))

/-- `bklDelta 0 = 1`. -/
@[simp] theorem bklDelta_zero : bklDelta 0 = 1 := by simp [bklDelta]

/-- `bklDelta 1 = 1`. -/
@[simp] theorem bklDelta_one : bklDelta 1 = 1 := by simp [bklDelta]

/-- `bklDelta 2 = σ_0`. -/
@[simp] theorem bklDelta_two : bklDelta 2 = TauCeti.BraidGroup.sigma 0 := by simp [bklDelta]

/-- `bklDelta 3 = σ_1 * σ_0`. -/
theorem bklDelta_three :
    bklDelta 3 = TauCeti.BraidGroup.sigma 1 * TauCeti.BraidGroup.sigma 0 := by
  simp [bklDelta, descSweep_succ]

/-- `bklDelta 4 = σ_2 * σ_1 * σ_0`. -/
theorem bklDelta_four :
    bklDelta 4 =
      TauCeti.BraidGroup.sigma 2 * TauCeti.BraidGroup.sigma 1 * TauCeti.BraidGroup.sigma 0 := by
  simp [bklDelta, descSweep_succ, mul_assoc]

/-- The strand permutation of `bklDelta n` is `(finRotate n)⁻¹`. -/
@[simp] theorem permHom_bklDelta (n : ℕ) :
    TauCeti.BraidGroup.permHom n (bklDelta n) = (finRotate n)⁻¹ := by
  cases n with | zero => exact Equiv.Perm.ext fun x ↦ x.elim0 | succ m =>
    have hval : ∀ k (hk : k ≤ m) (x : Fin (m + 1)),
        (TauCeti.BraidGroup.permHom (m + 1) (descSweep (m + 1) 0 k) x : ℕ) =
          if (x : ℕ) = 0 then k else if (x : ℕ) ≤ k then (x : ℕ) - 1 else (x : ℕ) := by
      intro k hk x; induction k generalizing x with
      | zero => simp only [descSweep_zero, map_one, Equiv.Perm.one_apply]; split_ifs <;> omega
      | succ k ih =>
        rw [descSweep_succ, zero_add, sigmaNat_eq_sigma (by omega), map_mul, Equiv.Perm.mul_apply,
          TauCeti.BraidGroup.permHom_sigma, TauCeti.BraidGroup.val_transposition_apply,
          ih (by omega)]
        dsimp only; split_ifs <;> omega
    refine Equiv.Perm.ext fun x ↦ Fin.ext ?_
    rw [show bklDelta (m + 1) = descSweep (m + 1) 0 m from rfl, hval m le_rfl x, Equiv.Perm.inv_def]
    by_cases hx0 : x = 0; · subst hx0; simp
    · rw [coe_finRotate_symm_of_ne_zero hx0]
      have : (x : ℕ) ≤ m := Nat.lt_succ_iff.mp x.isLt; simp [hx0, this]

/-- `permHom n (bklDelta n) = ncpCyclePerm ⊤`. -/
theorem permHom_bklDelta_eq_ncpCyclePerm_top (n : ℕ) :
    TauCeti.BraidGroup.permHom n (bklDelta n) =
      ncpCyclePerm (⊤ : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n))) := by
  rw [permHom_bklDelta, ncpCyclePerm_top]

/-- `bklDelta n` has Artin exponent sum `(n - 1 : ℕ)`. -/
@[simp] theorem exponentSum_bklDelta (n : ℕ) :
    TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (bklDelta n) =
      Multiplicative.ofAdd ((n - 1 : ℕ) : ℤ) :=
  exponentSum_descSweep (i := 0) (len := n - 1) (by omega)

/-- For `n ≥ 1`, `bklDelta n` has Artin exponent sum `(n : ℤ) - 1`. -/
theorem exponentSum_bklDelta_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (bklDelta n) =
      Multiplicative.ofAdd ((n : ℤ) - 1) := by
  rw [exponentSum_bklDelta]; congr 1; omega

/-- Cyclic conjugation of `bklDelta`: `δ * a_{t, s} * δ⁻¹ = a_{bklRotateSymmBand (t, s)}`. -/
theorem bklDelta_mul_band_mul_bklDelta_inv {n : ℕ} (p : BKLBandIndex n) :
    bklDelta n * bklBandInArtin p * (bklDelta n)⁻¹ = bklBandInArtin (bklRotateSymmBand p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.upper.isLt; omega⟩
  have hfst : ((finRotate (m + 1)).symm p.upper : ℕ) = p.upper.1 - 1 :=
    coe_finRotate_symm_of_ne_zero (fun h ↦ absurd (h ▸ p.lt) (Fin.not_lt_zero _))
  by_cases hs0 : (p.lower : ℕ) = 0
  · have ht_pos : 0 < p.upper.1 := lt_of_le_of_lt (Nat.zero_le _) p.lt
    have hdelta : bklDelta (m + 1) = descSweep (m + 1) p.upper.1 (m - p.upper.1) *
        sigmaNat (m + 1) (p.upper.1 - 1) * descSweep (m + 1) 0 (p.upper.1 - 1) := by
      rw [show bklDelta (m + 1) =
            descSweep (m + 1) 0 ((p.upper.1 - 1 + 1) + (m - p.upper.1)) from by
          change descSweep (m + 1) 0 m = _; congr 1; omega,
        descSweep_add, show 0 + (p.upper.1 - 1 + 1) = p.upper.1 by omega, descSweep_succ, zero_add,
        mul_assoc]
    have hband : bklBandInArtin p = (descSweep (m + 1) 0 (p.upper.1 - 1))⁻¹ *
        sigmaNat (m + 1) (p.upper.1 - 1) * descSweep (m + 1) 0 (p.upper.1 - 1) := by
      simpa only [bklBandInArtin, hs0, Nat.sub_zero] using
        bandArtinAux_eq_ascInv (n := m + 1) (s := 0) (t := p.upper.1) ht_pos p.upper.isLt
    have hsnd : ((finRotate (m + 1)).symm p.lower : ℕ) = m := by
      rw [show p.lower = 0 from Fin.ext (by simp [hs0]), Fin.finRotate_symm_zero, Fin.val_last]
    rw [bklRotateSymmBand_of_zero p hs0, hdelta, hband]
    simp only [bklBandInArtin, bandArtinAux, hsnd, hfst, Nat.sub_add_cancel ht_pos,
      show m - (p.upper.1 - 1) - 1 = m - p.upper.1 by omega]; group
  · have hs_pos : 0 < (p.lower : ℕ) := Nat.pos_of_ne_zero hs0
    have hsnd : ((finRotate (m + 1)).symm p.lower : ℕ) = p.lower.1 - 1 :=
      coe_finRotate_symm_of_ne_zero (fun h ↦ by simp [h] at hs_pos)
    have hlt_pt := p.lt; have hlt_tm := p.upper.isLt
    set k := p.lower.1 - 1; set len := p.upper.1 - p.lower.1 - 1
    have hsig : ∀ j, j + 1 < m → sigmaNat (m + 1) j * bklDelta (m + 1) =
        bklDelta (m + 1) * sigmaNat (m + 1) (j + 1) := fun j hj ↦ by
      simpa only [bklDelta, Nat.add_sub_cancel, zero_add] using
        sigmaNat_mul_descSweep_step (n := m + 1) (i := 0) (k := j) (len := m) hj (by omega)
    have hstep : ∀ l, (k + 1) + l < m → descSweep (m + 1) (k + 1) l * bklDelta (m + 1) =
        bklDelta (m + 1) * descSweep (m + 1) (k + 2) l := fun l hl ↦ by
      induction l with | zero => simp | succ l ih =>
        rw [descSweep_succ, mul_assoc, ih (by omega), ← mul_assoc, hsig (k + 1 + l) (by omega),
          mul_assoc, show k + 1 + l + 1 = (k + 2) + l by omega, ← descSweep_succ]
    set D1 := descSweep (m + 1) (k + 1) len; set D2 := descSweep (m + 1) (k + 2) len
    have hD : D1 * bklDelta (m + 1) = bklDelta (m + 1) * D2 := hstep len (by omega)
    have hD_inv : D1⁻¹ * bklDelta (m + 1) = bklDelta (m + 1) * D2⁻¹ := by
      rw [eq_comm, mul_inv_eq_iff_eq_mul, mul_assoc, ← hD]; group
    have hconj : (D1 * sigmaNat (m + 1) k * D1⁻¹) * bklDelta (m + 1) =
        bklDelta (m + 1) * (D2 * sigmaNat (m + 1) (k + 1) * D2⁻¹) := by
      rw [mul_assoc (D1 * sigmaNat (m + 1) k), hD_inv, ← mul_assoc _ (bklDelta (m + 1)),
        mul_assoc D1, hsig k (by omega), ← mul_assoc D1, hD]; group
    rw [bklRotateSymmBand_of_pos p hs_pos, show bklBandInArtin p = D2 * sigmaNat (m + 1) (k + 1) *
        D2⁻¹ from by simp only [bklBandInArtin, bandArtinAux, D2, len, show p.lower.1 = k + 1 by
          omega], show bklBandInArtin (⟨(finRotate (m + 1)).symm p.upper,
          (finRotate (m + 1)).symm p.lower, by rw [Fin.lt_def, hfst, hsnd]; omega⟩ :
          BKLBandIndex (m + 1)) = D1 * sigmaNat (m + 1) k * D1⁻¹ from by
          simp only [bklBandInArtin, bandArtinAux, hfst, hsnd, D1, k, len,
            show p.upper.1 - 1 - (p.lower.1 - 1) - 1 = len by omega], ← hconj]; group

/-- Forward conjugation: `(bklDelta n)⁻¹ * a_p * bklDelta n = a_{bklRotateBand p}`. -/
theorem bklDelta_inv_mul_band_mul_bklDelta {n : ℕ} (p : BKLBandIndex n) :
    (bklDelta n)⁻¹ * bklBandInArtin p * bklDelta n = bklBandInArtin (bklRotateBand p) := by
  have h := bklDelta_mul_band_mul_bklDelta_inv (bklRotateBand p)
  rw [bklRotateSymmBand_bklRotateBand] at h; rw [← h]; group

/-- `bklDelta n` equals the product of root-0 bands `a_{1,0} * a_{2,0} * ⋯ * a_{n-1, 0}`. -/
theorem bklDelta_eq_prod_bands (n : ℕ) :
    bklDelta n =
      (List.ofFn fun k : Fin (n - 1) ↦
        bklBandInArtin (bklBand ⟨k.1 + 1, by have := k.isLt; omega⟩ ⟨0, by have := k.isLt; omega⟩
          (Fin.lt_def.mpr (Nat.succ_pos _)))).prod := by
  suffices h : ∀ m ≤ n - 1,
      descSweep n 0 m = (List.ofFn fun k : Fin m ↦ bandArtinAux n 0 (k.1 + 1)).prod from
    h (n - 1) le_rfl
  intro m hm; induction m with | zero => simp | succ m ih =>
    rw [List.ofFn_succ', List.prod_concat]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega), descSweep_succ, zero_add]
    cases m with | zero => simp [bandArtinAux] | succ m =>
      have hc := (sigmaNat_comm_descSweep_of_gt (n := n) (i := 0) (len := m) (j := m + 1)
        (by omega)).eq
      have htri := (bandArtinAux_triangle (n := n) (r := 0) (s := m + 1) (t := m + 2)
        (by omega) (by omega) (by omega)).1
      have hasc : bandArtinAux n 0 (m + 1) =
          (descSweep n 0 m)⁻¹ * sigmaNat n m * descSweep n 0 m := by
        simpa using bandArtinAux_eq_ascInv (n := n) (s := 0) (t := m + 1) (by omega) (by omega)
      rw [descSweep_succ, zero_add, show sigmaNat n m * descSweep n 0 m =
          descSweep n 0 m * bandArtinAux n 0 (m + 1) from by rw [hasc]; group,
        ← mul_assoc (sigmaNat n (m + 1)), hc, mul_assoc, ← show bandArtinAux n (m + 1) (m + 2) =
          sigmaNat n (m + 1) by simp [bandArtinAux], htri, mul_assoc]

private theorem bklRotateBand_iterate_self {n : ℕ} (p : BKLBandIndex n) :
    ((bklRotateBand)^[n]) p = p := by
  have heq : ∀ k, ((bklRotateBand)^[k] p).upper = ((finRotate n)^[k]) p.upper ∧
      ((bklRotateBand)^[k] p).lower = ((finRotate n)^[k]) p.lower ∨
      ((bklRotateBand)^[k] p).upper = ((finRotate n)^[k]) p.lower ∧
      ((bklRotateBand)^[k] p).lower = ((finRotate n)^[k]) p.upper := fun k ↦ by
    induction k with | zero => left; simp | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [bklRotateBand] <;> split_ifs <;>
        first | exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
              | exact Or.inr ⟨congrArg _ h2, congrArg _ h1⟩
              | exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩
              | exact Or.inl ⟨congrArg _ h2, congrArg _ h1⟩
  have hord : finRotate n ^ n = 1 := by
    simpa [TauCeti.orderOf_finRotate (by have := p.upper.isLt; omega : n ≠ 0)] using
      pow_orderOf_eq_one (finRotate n)
  have hpow : ((finRotate n)^[n]) = id := by
    ext1 x; simpa [Equiv.Perm.coe_pow] using DFunLike.congr_fun hord x
  rcases heq n with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply bklBandIndex_ext <;> [rw [h1, hpow]; rw [h2, hpow]] <;> rfl
  · exact absurd (by have hlt := ((bklRotateBand)^[n] p).lt; rwa [h1, h2, hpow] at hlt)
      (lt_asymm p.lt)

/-- `bklDelta n ^ n` commutes with every braid in `TauCeti.BraidGroup n` (`δ^n` is central). -/
theorem bklDelta_pow_comm (n : ℕ) (b : TauCeti.BraidGroup n) :
    Commute (bklDelta n ^ n) b := by
  have hiter : ∀ k (p : BKLBandIndex n), (bklDelta n)⁻¹ ^ k * bklBandInArtin p * bklDelta n ^ k =
      bklBandInArtin ((bklRotateBand^[k]) p) := fun k p ↦ by
    induction k generalizing p with | zero => simp | succ k ih =>
      rw [pow_succ, pow_succ', Function.iterate_succ_apply,
        show (bklDelta n)⁻¹ ^ k * (bklDelta n)⁻¹ * bklBandInArtin p *
            (bklDelta n * bklDelta n ^ k) = (bklDelta n)⁻¹ ^ k * ((bklDelta n)⁻¹ *
            bklBandInArtin p * bklDelta n) * bklDelta n ^ k by group,
        bklDelta_inv_mul_band_mul_bklDelta, ih]
  have hsig : ∀ i : Fin (n - 1), Commute (bklDelta n ^ n) (TauCeti.BraidGroup.sigma i) := by
    intro i; have h := hiter n (bklAdjBand i)
    rw [bklRotateBand_iterate_self, bklBandInArtin_adj] at h
    have hpow1 : bklDelta n ^ n * (bklDelta n)⁻¹ ^ n = 1 := by
      rw [← (Commute.refl (bklDelta n)).inv_right.mul_pow, mul_inv_cancel, one_pow]
    rw [commute_iff_eq, show bklDelta n ^ n * TauCeti.BraidGroup.sigma i =
        bklDelta n ^ n * ((bklDelta n)⁻¹ ^ n * TauCeti.BraidGroup.sigma i * bklDelta n ^ n) by
        rw [h], show bklDelta n ^ n * ((bklDelta n)⁻¹ ^ n * TauCeti.BraidGroup.sigma i *
        bklDelta n ^ n) = (bklDelta n ^ n * (bklDelta n)⁻¹ ^ n) * TauCeti.BraidGroup.sigma i *
        bklDelta n ^ n by group, hpow1, one_mul]
  exact TauCeti.BraidGroup.sigma_induction_on b hsig (Commute.one_right _)
    (fun _ _ hx hy ↦ hx.mul_right hy) (fun _ hx ↦ hx.inv_right)

/-- `bklDelta n ^ n` lies in `Subgroup.center (TauCeti.BraidGroup n)`. -/
theorem bklDelta_pow_mem_center (n : ℕ) :
    bklDelta n ^ n ∈ Subgroup.center (TauCeti.BraidGroup n) :=
  Subgroup.mem_center_iff.mpr fun b ↦ (bklDelta_pow_comm n b).symm.eq

/-- Canonical homomorphism `BKLBraidGroup n →* TauCeti.BraidGroup n`. -/
def bklToArtinHom (n : ℕ) : BKLBraidGroup n →* TauCeti.BraidGroup n :=
  bklLift bklBandInArtin bklBandInArtin_disjoint_comm
    (fun _ _ _ hrs hst ↦ bklBandInArtin_triangle_left hrs hst)
    (fun _ _ _ hrs hst ↦ bklBandInArtin_triangle_right hrs hst)

/-- Evaluation of `bklToArtinHom` on `bklGen p`. -/
@[simp] theorem bklToArtinHom_bklGen {n : ℕ} (p : BKLBandIndex n) :
    bklToArtinHom n (bklGen p) = bklBandInArtin p := bklLift_bklGen _ _ _ _ p

private theorem bklGen_adj_braid {n : ℕ} {i j : Fin (n - 1)} (h : i.1 + 1 = j.1) :
    bklGen (bklAdjBand i) * bklGen (bklAdjBand j) * bklGen (bklAdjBand i) =
      bklGen (bklAdjBand j) * bklGen (bklAdjBand i) * bklGen (bklAdjBand j) := by
  let a0 : Fin n := ⟨i.1, by have := i.isLt; omega⟩
  let a1 : Fin n := ⟨i.1 + 1, by have := i.isLt; omega⟩
  let a2 : Fin n := ⟨i.1 + 2, by have := j.isLt; omega⟩
  have h01 : a0 < a1 := Fin.lt_def.mpr (by simp [a0, a1])
  have h12 : a1 < a2 := Fin.lt_def.mpr (by simp [a1, a2])
  rw [show bklAdjBand i = ⟨a1, a0, h01⟩ from rfl,
    show bklAdjBand j = ⟨a2, a1, h12⟩ from by ext <;> simp [a1, a2, h]]
  (conv_lhs => rw [mul_assoc, bklGen_triangle_right h01 h12, ← mul_assoc,
    ← bklGen_triangle_left h01 h12])

/-- Canonical homomorphism `TauCeti.BraidGroup n →* BKLBraidGroup n`. -/
def artinToBKLHom (n : ℕ) : TauCeti.BraidGroup n →* BKLBraidGroup n :=
  TauCeti.BraidGroup.lift (fun i : Fin (n - 1) ↦ bklGen (bklAdjBand i))
    (fun {i j} h ↦ bklGen_disjoint_comm <| bklBandDisjoint_iff _ _ |>.mpr <|
      h.elim (fun _ ↦ Or.inl (Fin.lt_def.mpr (by simp; omega)))
        (fun _ ↦ Or.inr (Or.inl (Fin.lt_def.mpr (by simp; omega)))))
    (fun h ↦ h.elim bklGen_adj_braid fun h2 ↦ (bklGen_adj_braid h2).symm)

/-- Evaluation of `artinToBKLHom` on `TauCeti.BraidGroup.sigma i`. -/
@[simp] theorem artinToBKLHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    artinToBKLHom n (TauCeti.BraidGroup.sigma i) = bklGen (bklAdjBand i) :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

private theorem artinToBKLHom_bklBandInArtin {n : ℕ} (p : BKLBandIndex n) :
    artinToBKLHom n (bklBandInArtin p) = bklGen p := by
  rcases p with ⟨t, s, hst⟩
  obtain ⟨k, hk⟩ : ∃ k, t.1 = s.1 + k + 1 := ⟨t.1 - s.1 - 1, by have : s.1 < t.1 := hst; omega⟩
  induction k generalizing t with
  | zero =>
    let i : Fin (n - 1) := ⟨s.1, by have := t.isLt; omega⟩
    rw [show (⟨t, s, hst⟩ : BKLBandIndex n) = bklAdjBand i from by ext <;> simp [i]; omega,
      bklBandInArtin_adj, artinToBKLHom_sigma]
  | succ k ih =>
    have hlt1 : s.1 + 1 < t.1 := by omega
    let t' : Fin n := ⟨t.1 - 1, by omega⟩
    have hst' : s < t' := Fin.lt_def.mpr (by simp [t']; omega)
    let j : Fin (n - 1) := ⟨t.1 - 1, by have := t.isLt; omega⟩
    rw [show bklBandInArtin ⟨t, s, hst⟩ = bklBandInArtin (bklBand t s hst) from rfl,
      bklBandInArtin_step hlt1, map_mul, map_mul, map_inv, artinToBKLHom_sigma,
      show bklBand t' s hst' = ⟨t', s, hst'⟩ from rfl, ih t' hst' (by simp [t']; omega),
      show bklAdjBand j = ⟨t, t', Fin.lt_def.mpr (by simp [t']; omega)⟩ from by
        ext <;> simp [j, t']; omega,
      bklGen_triangle_right hst' (Fin.lt_def.mpr (by simp [t']; omega))]; group

/-- **Birman–Ko–Lee Presentation Isomorphism**: `BKLBraidGroup n ≃* TauCeti.BraidGroup n`. -/
def bklEquivArtin (n : ℕ) :
    BKLBraidGroup n ≃* TauCeti.BraidGroup n where
  toFun := bklToArtinHom n
  invFun := artinToBKLHom n
  left_inv b := DFunLike.congr_fun (bklHom_ext fun p ↦ by simp [artinToBKLHom_bklBandInArtin] :
    (artinToBKLHom n).comp (bklToArtinHom n) = MonoidHom.id (BKLBraidGroup n)) b
  right_inv b := DFunLike.congr_fun (TauCeti.BraidGroup.hom_ext fun i ↦ by simp :
    (bklToArtinHom n).comp (artinToBKLHom n) = MonoidHom.id (TauCeti.BraidGroup n)) b
  map_mul' := (bklToArtinHom n).map_mul

/-- Forward evaluation of `bklEquivArtin n` on `bklGen p`. -/
@[simp] theorem bklEquiv_apply_bklGen (n : ℕ) (p : BKLBandIndex n) :
    bklEquivArtin n (bklGen p) = bklBandInArtin p :=
  bklToArtinHom_bklGen p

/-- Inverse evaluation of `bklEquivArtin n` on `sigma i`. -/
@[simp] theorem bklEquiv_symm_apply_sigma (n : ℕ) (i : Fin (n - 1)) :
    (bklEquivArtin n).symm (TauCeti.BraidGroup.sigma i) =
      bklGen (bklAdjBand i) := artinToBKLHom_sigma i

/-- Compatibility of the BKL–Artin isomorphism with `bklDeltaBKL` and `bklDelta`. -/
@[simp] theorem bklEquiv_apply_bklDeltaBKL (n : ℕ) :
    bklEquivArtin n (bklDeltaBKL n) = bklDelta n := by
  rw [bklDelta_eq_prod_fin, bklDeltaBKL, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, bklEquiv_apply_bklGen, bklBandInArtin_adj]

/-- Inverse compatibility on `bklDelta n`. -/
@[simp] theorem bklEquiv_symm_apply_bklDelta (n : ℕ) :
    (bklEquivArtin n).symm (bklDelta n) = bklDeltaBKL n :=
  (bklEquivArtin n).symm_apply_eq.mpr
    (bklEquiv_apply_bklDeltaBKL n).symm

/-- **Birman–Ko–Lee Presentation Isomorphism**: existence of
`BKLBraidGroup n ≃* TauCeti.BraidGroup n` respecting band generators, Artin generators, and
`bklDeltaBKL ↔ bklDelta`. -/
theorem bklBandRelation_artinPresentation_groupEquiv (n : ℕ) :
    ∃ e : BKLBraidGroup n ≃* TauCeti.BraidGroup n,
      (∀ p : BKLBandIndex n, e (bklGen p) = bklBandInArtin p) ∧
      (∀ i : Fin (n - 1), e.symm (TauCeti.BraidGroup.sigma i) = bklGen (bklAdjBand i)) ∧
      e (bklDeltaBKL n) = bklDelta n :=
  ⟨bklEquivArtin n, bklEquiv_apply_bklGen n, bklEquiv_symm_apply_sigma n,
    bklEquiv_apply_bklDeltaBKL n⟩

/-- Cyclic conjugation of `bklDeltaBKL n` on `bklGen p`. -/
theorem bklDeltaBKL_mul_gen_mul_bklDeltaBKL_inv {n : ℕ} (p : BKLBandIndex n) :
    bklDeltaBKL n * bklGen p * (bklDeltaBKL n)⁻¹ = bklGen (bklRotateSymmBand p) := by
  apply (bklEquivArtin n).injective
  simpa [map_mul, map_inv] using bklDelta_mul_band_mul_bklDelta_inv p

/-- Forward cyclic conjugation of `(bklDeltaBKL n)⁻¹` on `bklGen p`. -/
theorem bklDeltaBKL_inv_mul_gen_mul_bklDeltaBKL {n : ℕ} (p : BKLBandIndex n) :
    (bklDeltaBKL n)⁻¹ * bklGen p * bklDeltaBKL n = bklGen (bklRotateBand p) := by
  apply (bklEquivArtin n).injective
  simpa [map_mul, map_inv] using bklDelta_inv_mul_band_mul_bklDelta p

/-- `bklDeltaBKL n ^ n` lies in `Subgroup.center (BKLBraidGroup n)`. -/
theorem bklDeltaBKL_pow_mem_center (n : ℕ) :
    bklDeltaBKL n ^ n ∈ Subgroup.center (BKLBraidGroup n) := by
  rw [Subgroup.mem_center_iff]; intro b
  apply (bklEquivArtin n).injective
  simpa [map_mul, map_pow] using
    (bklDelta_pow_comm n (bklEquivArtin n b)).symm.eq

end ArtinRealization

/-! ### 5. Private Non-Vacuity Checks on `B_3` and `B_4` -/

section Witnesses

private theorem bklBandIndex_nonempty_witness :
    Nonempty (BKLBandIndex 3) ∧ Fintype.card (BKLBandIndex 3) = 3 ∧
      Fintype.card (BKLBandIndex 4) = 6 :=
  ⟨⟨bklBand (1 : Fin 3) 0 (by decide)⟩, by rw [bklBandIndex_card]; decide,
    by rw [bklBandIndex_card]; decide⟩

private theorem bklBandDisjoint_four_witnesses :
    BKLBandDisjoint (bklBand (1 : Fin 4) 0 (by decide)) (bklBand (3 : Fin 4) 2 (by decide)) ∧
      BKLBandDisjoint (bklBand (3 : Fin 4) 0 (by decide)) (bklBand (2 : Fin 4) 1 (by decide)) ∧
      ¬ BKLBandDisjoint (bklBand (2 : Fin 4) 0 (by decide)) (bklBand (3 : Fin 4) 1 (by decide)) ∧
      ¬ BKLBandDisjoint (bklBand (2 : Fin 4) 1 (by decide)) (bklBand (1 : Fin 4) 0 (by decide))
        := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [bklBandDisjoint_iff]
  · left; decide
  · right; right; left; decide
  all_goals decide

private theorem bklThree_triangle_witnesses :
    let a10 := bklBandInArtin (bklBand (1 : Fin 3) 0 (by decide))
    let a21 := bklBandInArtin (bklBand (2 : Fin 3) 1 (by decide))
    let a20 := bklBandInArtin (bklBand (2 : Fin 3) 0 (by decide))
    a21 * a10 = bklDelta 3 ∧ a10 * a20 = bklDelta 3 ∧ a20 * a21 = bklDelta 3 := by
  have hd : bklBandInArtin (bklBand (2 : Fin 3) 1 (by decide)) *
      bklBandInArtin (bklBand (1 : Fin 3) 0 (by decide)) = bklDelta 3 := by
    rw [show bklBand (2 : Fin 3) 1 (by decide) = bklAdjBand (1 : Fin 2) from by ext <;> decide,
      show bklBand (1 : Fin 3) 0 (by decide) = bklAdjBand (0 : Fin 2) from by ext <;> decide,
      bklBandInArtin_adj, bklBandInArtin_adj, bklDelta_three]
  exact ⟨hd, (bklBandInArtin_triangle_left (n := 3) (r := 0) (s := 1) (t := 2) (by decide)
    (by decide)).symm.trans hd, (bklBandInArtin_triangle_right (n := 3) (r := 0) (s := 1) (t := 2)
    (by decide) (by decide)).symm.trans hd⟩

private theorem bklThree_not_commute_witnesses :
    ¬ Commute (bklGen (bklBand (1 : Fin 3) 0 (by decide)))
        (bklGen (bklBand (2 : Fin 3) 1 (by decide))) ∧
      ¬ Commute (bklGen (bklBand (2 : Fin 3) 0 (by decide)))
        (bklGen (bklBand (2 : Fin 3) 1 (by decide))) ∧
      bklDelta 3 ∉ Subgroup.center (TauCeti.BraidGroup 3) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc' := congrArg (bklEquivArtin 3) hc.eq
    simp only [map_mul, bklEquiv_apply_bklGen] at hc'
    rw [show bklBand (1 : Fin 3) 0 (by decide) = bklAdjBand (0 : Fin 2) from by ext <;> decide,
      show bklBand (2 : Fin 3) 1 (by decide) = bklAdjBand (1 : Fin 2) from by ext <;> decide,
      bklBandInArtin_adj, bklBandInArtin_adj] at hc'
    exact TauCeti.BraidGroup.not_commute_sigma (n := 3) (i := 0) (j := 1) (Or.inl rfl)
      ((commute_iff_eq _ _).mpr hc')
  · have hp := congrArg (fun x ↦ TauCeti.BraidGroup.permHom 3 (bklEquivArtin 3 x)) hc.eq
    simp only [map_mul, bklEquiv_apply_bklGen, permHom_bklBandInArtin, bklBand_upper,
      bklBand_lower] at hp
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hp; revert h0; decide
  · have hp := congrArg (fun b ↦ TauCeti.BraidGroup.permHom 3 b 0)
      (Subgroup.mem_center_iff.mp hc (TauCeti.BraidGroup.sigma 0)).symm
    simp only [map_mul, permHom_bklDelta, TauCeti.BraidGroup.permHom_sigma, Equiv.Perm.mul_apply,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ] at hp; revert hp; decide

private theorem bklThree_trefoil_witness :
    bklDelta 3 ^ 3 ∈ Subgroup.center (TauCeti.BraidGroup 3) ∧
      TauCeti.BraidGroup.permHom 3 (bklDelta 3 ^ 2) = finRotate 3 ∧
      (TauCeti.BraidGroup.permHom 3 (bklDelta 3 ^ 2)).IsCycle ∧
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) (bklDelta 3 ^ 2) =
        Multiplicative.ofAdd 4 ∧ bklDelta 3 ≠ 1 := by
  have hperm : TauCeti.BraidGroup.permHom 3 (bklDelta 3 ^ 2) = finRotate 3 := by
    rw [map_pow, permHom_bklDelta]; ext1 x; fin_cases x <;> decide
  refine ⟨bklDelta_pow_mem_center 3, hperm, hperm ▸ isCycle_finRotate (n := 1),
    by rw [map_pow, exponentSum_bklDelta_of_one_le (n := 3) (by decide)]; decide, fun h ↦ ?_⟩
  have he := congrArg (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2)) h
  rw [exponentSum_bklDelta_of_one_le (n := 3) (by decide), map_one] at he
  exact absurd (congrArg Multiplicative.toAdd he) (by simp)

private theorem bklFour_band_relations_witness :
    Commute (bklBandInArtin (bklBand (1 : Fin 4) 0 (by decide)))
        (bklBandInArtin (bklBand (3 : Fin 4) 2 (by decide))) ∧
      Commute (bklBandInArtin (bklBand (3 : Fin 4) 0 (by decide)))
        (bklBandInArtin (bklBand (2 : Fin 4) 1 (by decide))) ∧
      (bklBandInArtin (bklBand (3 : Fin 4) 1 (by decide)) *
          bklBandInArtin (bklBand (1 : Fin 4) 0 (by decide)) =
        bklBandInArtin (bklBand (1 : Fin 4) 0 (by decide)) *
          bklBandInArtin (bklBand (3 : Fin 4) 0 (by decide))) ∧
      (bklBandInArtin (bklBand (3 : Fin 4) 1 (by decide)) *
          bklBandInArtin (bklBand (1 : Fin 4) 0 (by decide)) =
        bklBandInArtin (bklBand (3 : Fin 4) 0 (by decide)) *
          bklBandInArtin (bklBand (3 : Fin 4) 1 (by decide))) :=
  ⟨bklBandInArtin_disjoint_comm bklBandDisjoint_four_witnesses.1,
    bklBandInArtin_disjoint_comm bklBandDisjoint_four_witnesses.2.1,
    bklBandInArtin_triangle_left (by decide) (by decide),
    bklBandInArtin_triangle_right (by decide) (by decide)⟩

end Witnesses

end PaperLib.KnotTheory.BKLDowkerPolyak
