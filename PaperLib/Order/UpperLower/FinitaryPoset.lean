/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.MobiusInversion.DifferentialPoset.FinLowerSet
public import PaperLib.Order.Lattice.ResiduatedSpectrum.UniqueDecomposition
public import PaperLib.Order.UpperLower.NoetherianPoset

import Mathlib.Order.WellFoundedSet

/-!
# Finitary Posets, Finite Covering Relations, and Finite Lower Sets

This module develops the order-theoretic theory of **finitary posets** (preorders and partially
ordered sets in which every principal closed downset `{q | q ≤ p}` is finite) and **finite
covering relations** (posets in which every element has finitely many lower covers and/or finitely
many upper covers), following Stanley (*Enumerative Combinatorics*, Vol. 1, Section 3.4) and
Fomin (*Duality of graded graphs*, 1994, Section 2). All public declarations live in
`namespace PaperLib` (`PaperLib.Order.*`, `PaperLib.OrderEmbedding.*`, `PaperLib.OrderIso.*`,
`PaperLib.Prod.*`, and `PaperLib.FinLowerSet.*`) and are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finitary posets, finite covers, and chain conditions**: `PaperLib.Order.IsFinitaryPoset`,
   `PaperLib.Order.HasFiniteLowerCovers`, `PaperLib.Order.HasFiniteUpperCovers`,
   `PaperLib.Order.HasFiniteCovers`, and `PaperLib.Order.HasNoBoundedInfiniteAscendingChain`,
   together with bridges to `LocallyFiniteOrderBot`, `LocallyFiniteOrder`, `WellFoundedLT`,
   `_root_.Order.HasNoInfiniteDescendingChain`, and `OrderDual` duality for covering finiteness.
2. **Chain-condition characterization of finitary posets**: under
   `PaperLib.Order.HasFiniteLowerCovers P` (and in particular under
   `PaperLib.Order.HasFiniteCovers P`) on a partial order `P`,
   `PaperLib.Order.IsFinitaryPoset P` holds if and only if `P` has neither an infinite strictly
   descending chain nor a bounded infinite strictly ascending chain
   (`PaperLib.Order.HasFiniteLowerCovers.isFinitaryPoset_iff`,
   `PaperLib.Order.HasFiniteCovers.isFinitaryPoset_iff`), together with invariance under
   `OrderIso` and heredity under `OrderEmbedding`.
3. **Finite covers on `FinLowerSet P`**: `FinLowerSet P` is unconditionally finitary
   (`PaperLib.FinLowerSet.isFinitaryPoset`) and has finite lower covers
   (`PaperLib.FinLowerSet.hasFiniteLowerCovers`). When `P` is a finitary partial order with finite
   upper covers and finitely many minimal elements, every `I : FinLowerSet P` has finitely many
   insertion points (`PaperLib.FinLowerSet.finite_isInsertionPoint_of_isFinitaryPoset`), so
   `FinLowerSet P` has finite upper covers
   (`PaperLib.FinLowerSet.hasFiniteUpperCovers_of_isFinitaryPoset`) and finite covers
   (`PaperLib.FinLowerSet.hasFiniteCovers_of_isFinitaryPoset`).
4. **Canonical constructions and sharpness separations**: closure under products
   (`PaperLib.Prod.isFinitaryPoset`, `PaperLib.Prod.hasFiniteLowerCovers`,
   `PaperLib.Prod.hasFiniteUpperCovers`, `PaperLib.Prod.hasFiniteCovers`), positive results on
   `ℕ`, `ℕ × ℕ`, and `FinLowerSet (ℕ × ℕ)`, and separation results distinguishing every hypothesis
   via `WithBot (Order.DiscreteAntichain ℕ)`, `FinLowerSet (Order.DiscreteAntichain ℕ)`,
   `WithTop ℕ`, and `ℕᵒᵈ`.

## Main definitions

- `PaperLib.Order.IsFinitaryPoset`: predicate asserting `(Set.Iic p).Finite` for all `p : P`.
- `PaperLib.Order.HasFiniteLowerCovers`, `PaperLib.Order.HasFiniteUpperCovers`,
  `PaperLib.Order.HasFiniteCovers`: finite lower, upper, and two-sided covering predicates.
- `PaperLib.Order.HasNoBoundedInfiniteAscendingChain`: absence of strictly increasing sequences
  strictly bounded above.
- `PaperLib.Order.IsFinitaryPoset.toLocallyFiniteOrderBot`,
  `PaperLib.Order.IsFinitaryPoset.locallyFiniteOrder`: interval structures from finitary
  preorders.

## Main results

- `PaperLib.Order.isFinitaryPoset_iff_nonempty_locallyFiniteOrderBot`,
  `PaperLib.Order.IsFinitaryPoset.wellFoundedLT`,
  `PaperLib.Order.IsFinitaryPoset.hasFiniteLowerCovers`,
  `PaperLib.Order.IsFinitaryPoset.hasNoInfiniteDescendingChain`,
  `PaperLib.Order.IsFinitaryPoset.hasNoBoundedInfiniteAscendingChain`,
  `PaperLib.Order.hasNoBoundedInfiniteAscendingChain_iff_forall_wellFoundedGT_Iio`: basic interval,
  covering, and chain-condition properties of finitary posets.
- `PaperLib.Order.hasFiniteLowerCovers_dual_iff`,
  `PaperLib.Order.hasFiniteUpperCovers_dual_iff`, `PaperLib.Order.hasFiniteCovers_dual_iff`:
  `OrderDual` covering duality.
- `PaperLib.Order.HasFiniteLowerCovers.isFinitaryPoset_iff`,
  `PaperLib.Order.HasFiniteCovers.isFinitaryPoset_iff`: chain-condition characterization of
  finitary posets with finite lower covers.
- `PaperLib.OrderEmbedding.isFinitaryPoset`, `PaperLib.OrderIso.isFinitaryPoset_iff`,
  `PaperLib.OrderIso.hasFiniteLowerCovers_iff`, `PaperLib.OrderIso.hasFiniteUpperCovers_iff`,
  `PaperLib.OrderIso.hasFiniteCovers_iff`, `PaperLib.Prod.isFinitaryPoset`,
  `PaperLib.Prod.hasFiniteLowerCovers`, `PaperLib.Prod.hasFiniteUpperCovers`,
  `PaperLib.Prod.hasFiniteCovers`: functoriality and product closure.
- `PaperLib.FinLowerSet.isFinitaryPoset`, `PaperLib.FinLowerSet.hasFiniteLowerCovers`,
  `PaperLib.FinLowerSet.finite_isInsertionPoint_of_isFinitaryPoset`,
  `PaperLib.FinLowerSet.hasFiniteUpperCovers_of_isFinitaryPoset`,
  `PaperLib.FinLowerSet.hasFiniteCovers_of_isFinitaryPoset`: finite covering degrees on
  `FinLowerSet P`.
- `PaperLib.Order.isFinitaryPoset_nat`, `PaperLib.Order.hasFiniteCovers_nat`,
  `PaperLib.Order.isFinitaryPoset_natProd`, `PaperLib.Order.hasFiniteCovers_natProd`,
  `PaperLib.FinLowerSet.hasFiniteCovers_natProd`,
  `PaperLib.Order.isFinitaryPoset_withBot_discreteAntichain_nat`,
  `PaperLib.Order.not_hasFiniteUpperCovers_withBot_discreteAntichain_nat`,
  `PaperLib.FinLowerSet.not_hasFiniteUpperCovers_discreteAntichain_nat`,
  `PaperLib.Order.hasFiniteCovers_withTop_nat`,
  `PaperLib.Order.not_hasNoBoundedInfiniteAscendingChain_withTop_nat`,
  `PaperLib.Order.not_isFinitaryPoset_withTop_nat`,
  `PaperLib.Order.hasFiniteCovers_orderDual_nat`,
  `PaperLib.Order.hasNoBoundedInfiniteAscendingChain_orderDual_nat`,
  `PaperLib.Order.not_hasNoInfiniteDescendingChain_orderDual_nat`,
  `PaperLib.Order.not_isFinitaryPoset_orderDual_nat`: canonical positive and separation results.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, Section 3.4, ISBN 978-1-107-60262-5.
* S. Fomin, *Duality of Graded Graphs*, Journal of Algebraic Combinatorics **3** (1994),
  357–404, Section 2, `doi:10.1023/a:1022412010826`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.

## Tags

finitary poset, locally finite below, covering relation, chain condition, finite lower sets
-/

public section

open OrderDual Set

namespace PaperLib

/-! ### 1. Finitary Posets, Finite Covers, and Chain Conditions -/

namespace Order

section CoreDefs

/-- A preordered type `P` is a **finitary poset** (locally finite below) if every principal closed
downset `Set.Iic p = {q : P | q ≤ p}` is finite. -/
@[expose] def IsFinitaryPoset (P : Type*) [Preorder P] : Prop :=
  ∀ p : P, (Set.Iic p).Finite

/-- Definitional unfolding of `PaperLib.Order.IsFinitaryPoset`. -/
lemma isFinitaryPoset_def (P : Type*) [Preorder P] :
    IsFinitaryPoset P = (∀ p : P, (Set.Iic p).Finite) := rfl

/-- Characterization of `PaperLib.Order.IsFinitaryPoset` via finiteness of principal closed
downsets. -/
lemma isFinitaryPoset_iff (P : Type*) [Preorder P] :
    IsFinitaryPoset P ↔ ∀ p : P, (Set.Iic p).Finite := Iff.rfl

/-- A preordered type `P` has **finite lower covers** if every `p : P` covers only finitely many
elements `q ⋖ p`. -/
@[expose] def HasFiniteLowerCovers (P : Type*) [Preorder P] : Prop :=
  ∀ p : P, {q : P | q ⋖ p}.Finite

/-- Definitional unfolding of `PaperLib.Order.HasFiniteLowerCovers`. -/
lemma hasFiniteLowerCovers_def (P : Type*) [Preorder P] :
    HasFiniteLowerCovers P = (∀ p : P, {q : P | q ⋖ p}.Finite) := rfl

/-- Characterization of `PaperLib.Order.HasFiniteLowerCovers` via finiteness of lower cover
sets. -/
lemma hasFiniteLowerCovers_iff (P : Type*) [Preorder P] :
    HasFiniteLowerCovers P ↔ ∀ p : P, {q : P | q ⋖ p}.Finite := Iff.rfl

/-- A preordered type `P` has **finite upper covers** if every `p : P` is covered by only finitely
many elements `p ⋖ q`. -/
@[expose] def HasFiniteUpperCovers (P : Type*) [Preorder P] : Prop :=
  ∀ p : P, {q : P | p ⋖ q}.Finite

/-- Definitional unfolding of `PaperLib.Order.HasFiniteUpperCovers`. -/
lemma hasFiniteUpperCovers_def (P : Type*) [Preorder P] :
    HasFiniteUpperCovers P = (∀ p : P, {q : P | p ⋖ q}.Finite) := rfl

/-- Characterization of `PaperLib.Order.HasFiniteUpperCovers` via finiteness of upper cover
sets. -/
lemma hasFiniteUpperCovers_iff (P : Type*) [Preorder P] :
    HasFiniteUpperCovers P ↔ ∀ p : P, {q : P | p ⋖ q}.Finite := Iff.rfl

/-- A preordered type `P` has **finite covers** if every element has both finitely many lower
covers and finitely many upper covers. -/
@[expose] def HasFiniteCovers (P : Type*) [Preorder P] : Prop :=
  HasFiniteLowerCovers P ∧ HasFiniteUpperCovers P

/-- Definitional unfolding of `PaperLib.Order.HasFiniteCovers`. -/
lemma hasFiniteCovers_def (P : Type*) [Preorder P] :
    HasFiniteCovers P = (HasFiniteLowerCovers P ∧ HasFiniteUpperCovers P) := rfl

/-- Characterization of `PaperLib.Order.HasFiniteCovers` as the conjunction of finite lower and
upper covers. -/
lemma hasFiniteCovers_iff (P : Type*) [Preorder P] :
    HasFiniteCovers P ↔ HasFiniteLowerCovers P ∧ HasFiniteUpperCovers P := Iff.rfl

/-- A preordered type `P` satisfies `PaperLib.Order.HasNoBoundedInfiniteAscendingChain P` if
there is no strictly increasing sequence `f : ℕ → P` strictly bounded above by some `q : P`. -/
@[expose] def HasNoBoundedInfiniteAscendingChain (P : Type*) [Preorder P] : Prop :=
  ¬ ∃ (f : ℕ → P) (q : P), (∀ n : ℕ, f n < f (n + 1)) ∧ (∀ n : ℕ, f n < q)

/-- Definitional unfolding of `PaperLib.Order.HasNoBoundedInfiniteAscendingChain`. -/
lemma hasNoBoundedInfiniteAscendingChain_def (P : Type*) [Preorder P] :
    HasNoBoundedInfiniteAscendingChain P =
      ¬ ∃ (f : ℕ → P) (q : P), (∀ n : ℕ, f n < f (n + 1)) ∧ (∀ n : ℕ, f n < q) := rfl

/-- Characterization of `PaperLib.Order.HasNoBoundedInfiniteAscendingChain`. -/
lemma hasNoBoundedInfiniteAscendingChain_iff (P : Type*) [Preorder P] :
    HasNoBoundedInfiniteAscendingChain P ↔
      ¬ ∃ (f : ℕ → P) (q : P), (∀ n : ℕ, f n < f (n + 1)) ∧ (∀ n : ℕ, f n < q) := Iff.rfl

end CoreDefs

section PreorderAPI

variable {P : Type*} [Preorder P]

/-- Every principal closed downset `Set.Iic p` in a finitary poset is finite. -/
@[simp] lemma IsFinitaryPoset.finite_Iic (h : IsFinitaryPoset P) (p : P) : (Set.Iic p).Finite :=
  h p

/-- Every strict principal downset `Set.Iio p` in a finitary poset is finite. -/
@[simp] lemma IsFinitaryPoset.finite_Iio (h : IsFinitaryPoset P) (p : P) : (Set.Iio p).Finite :=
  (h.finite_Iic p).subset Set.Iio_subset_Iic_self

/-- Every closed interval `Set.Icc a b` in a finitary poset is finite. -/
@[simp] lemma IsFinitaryPoset.finite_Icc (h : IsFinitaryPoset P) (a b : P) : (Set.Icc a b).Finite :=
  (h.finite_Iic b).subset Set.Icc_subset_Iic_self

/-- Every finite preorder is finitary. -/
theorem IsFinitaryPoset.of_finite [Finite P] : IsFinitaryPoset P :=
  fun p ↦ Set.toFinite (Set.Iic p)

/-- A finitary preorder admits a `LocallyFiniteOrderBot` structure. -/
@[expose, instance_reducible]
noncomputable def IsFinitaryPoset.toLocallyFiniteOrderBot (h : IsFinitaryPoset P) :
    LocallyFiniteOrderBot P where
  finsetIic p := (h.finite_Iic p).toFinset
  finsetIio p := (h.finite_Iio p).toFinset
  finset_mem_Iic _ _ := (Set.Finite.mem_toFinset _).trans Set.mem_Iic
  finset_mem_Iio _ _ := (Set.Finite.mem_toFinset _).trans Set.mem_Iio

/-- A finitary preorder admits a `LocallyFiniteOrder` structure. -/
@[expose, instance_reducible]
noncomputable def IsFinitaryPoset.locallyFiniteOrder (h : IsFinitaryPoset P) :
    LocallyFiniteOrder P where
  finsetIcc a b := (h.finite_Icc a b).toFinset
  finsetIco a b := ((h.finite_Iic b).subset (t := Set.Ico a b) fun _ hx ↦ hx.2.le).toFinset
  finsetIoc a b := ((h.finite_Iic b).subset (t := Set.Ioc a b) fun _ hx ↦ hx.2).toFinset
  finsetIoo a b := ((h.finite_Iic b).subset (t := Set.Ioo a b) fun _ hx ↦ hx.2.le).toFinset
  finset_mem_Icc _ _ _ := (Set.Finite.mem_toFinset _).trans Set.mem_Icc
  finset_mem_Ico _ _ _ := (Set.Finite.mem_toFinset _).trans Set.mem_Ico
  finset_mem_Ioc _ _ _ := (Set.Finite.mem_toFinset _).trans Set.mem_Ioc
  finset_mem_Ioo _ _ _ := (Set.Finite.mem_toFinset _).trans Set.mem_Ioo

/-- Any preorder equipped with `LocallyFiniteOrderBot P` is a finitary poset. -/
theorem isFinitaryPoset_of_locallyFiniteOrderBot [LocallyFiniteOrderBot P] : IsFinitaryPoset P :=
  fun p ↦ Set.finite_Iic p

/-- `PaperLib.Order.IsFinitaryPoset P` is equivalent to the existence of a
`LocallyFiniteOrderBot P` instance. -/
theorem isFinitaryPoset_iff_nonempty_locallyFiniteOrderBot :
    IsFinitaryPoset P ↔ Nonempty (LocallyFiniteOrderBot P) :=
  ⟨fun h ↦ ⟨h.toLocallyFiniteOrderBot⟩, fun ⟨_⟩ ↦ isFinitaryPoset_of_locallyFiniteOrderBot⟩

/-- In a preorder with finite lower covers, `{q : P | q ⋖ p}` is finite for every `p : P`. -/
@[simp] lemma HasFiniteLowerCovers.finite_covBy (h : HasFiniteLowerCovers P) (p : P) :
    {q : P | q ⋖ p}.Finite := h p

/-- Every finitary preorder has finite lower covers, since `{q | q ⋖ p} ⊆ Set.Iic p`. -/
theorem IsFinitaryPoset.hasFiniteLowerCovers (h : IsFinitaryPoset P) : HasFiniteLowerCovers P :=
  fun p ↦ (h.finite_Iic p).subset fun _ hq ↦ hq.le

/-- In a preorder with finite upper covers, `{q : P | p ⋖ q}` is finite for every `p : P`. -/
@[simp] lemma HasFiniteUpperCovers.finite_covBy (h : HasFiniteUpperCovers P) (p : P) :
    {q : P | p ⋖ q}.Finite := h p

/-- Projection from `PaperLib.Order.HasFiniteCovers` to `PaperLib.Order.HasFiniteLowerCovers`. -/
lemma HasFiniteCovers.hasFiniteLowerCovers (h : HasFiniteCovers P) : HasFiniteLowerCovers P :=
  h.1

/-- Projection from `PaperLib.Order.HasFiniteCovers` to `PaperLib.Order.HasFiniteUpperCovers`. -/
lemma HasFiniteCovers.hasFiniteUpperCovers (h : HasFiniteCovers P) : HasFiniteUpperCovers P :=
  h.2

/-- Every finite preorder has finite lower covers. -/
theorem HasFiniteLowerCovers.of_finite [Finite P] : HasFiniteLowerCovers P :=
  fun p ↦ Set.toFinite {q : P | q ⋖ p}

/-- Every finite preorder has finite upper covers. -/
theorem HasFiniteUpperCovers.of_finite [Finite P] : HasFiniteUpperCovers P :=
  fun p ↦ Set.toFinite {q : P | p ⋖ q}

/-- Every finite preorder has finite covers. -/
theorem HasFiniteCovers.of_finite [Finite P] : HasFiniteCovers P :=
  ⟨HasFiniteLowerCovers.of_finite, HasFiniteUpperCovers.of_finite⟩

/-- Lower covers in `Pᵒᵈ` correspond bijectively to upper covers in `P`. -/
@[simp] theorem hasFiniteLowerCovers_dual_iff :
    HasFiniteLowerCovers Pᵒᵈ ↔ HasFiniteUpperCovers P := by
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hsub : {q : P | p ⋖ q} = toDual ⁻¹' {r : Pᵒᵈ | r ⋖ toDual p} := by
      ext q
      exact toDual_covBy_toDual_iff.symm
    rw [hsub]
    exact (h.finite_covBy (toDual p)).preimage toDual.injective.injOn
  · have hsub : {q : Pᵒᵈ | q ⋖ p} = ofDual ⁻¹' {r : P | ofDual p ⋖ r} := by
      ext q
      exact ofDual_covBy_ofDual_iff.symm
    rw [hsub]
    exact (h.finite_covBy (ofDual p)).preimage ofDual.injective.injOn

/-- Upper covers in `Pᵒᵈ` correspond bijectively to lower covers in `P`. -/
@[simp] theorem hasFiniteUpperCovers_dual_iff :
    HasFiniteUpperCovers Pᵒᵈ ↔ HasFiniteLowerCovers P := by
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hsub : {q : P | q ⋖ p} = toDual ⁻¹' {r : Pᵒᵈ | toDual p ⋖ r} := by
      ext q
      exact toDual_covBy_toDual_iff.symm
    rw [hsub]
    exact (h.finite_covBy (toDual p)).preimage toDual.injective.injOn
  · have hsub : {q : Pᵒᵈ | p ⋖ q} = ofDual ⁻¹' {r : P | r ⋖ ofDual p} := by
      ext q
      exact ofDual_covBy_ofDual_iff.symm
    rw [hsub]
    exact (h.finite_covBy (ofDual p)).preimage ofDual.injective.injOn

/-- `PaperLib.Order.HasFiniteCovers` is self-dual under passing to `Pᵒᵈ`. -/
@[simp] theorem hasFiniteCovers_dual_iff : HasFiniteCovers Pᵒᵈ ↔ HasFiniteCovers P := by
  rw [hasFiniteCovers_iff, hasFiniteCovers_iff, hasFiniteLowerCovers_dual_iff,
    hasFiniteUpperCovers_dual_iff, and_comm]

/-- Having no bounded infinite strictly ascending chain is equivalent to
`WellFoundedGT (Set.Iio q)` holding for every `q : P`. -/
theorem hasNoBoundedInfiniteAscendingChain_iff_forall_wellFoundedGT_Iio :
    HasNoBoundedInfiniteAscendingChain P ↔ ∀ q : P, WellFoundedGT (Set.Iio q) := by
  rw [hasNoBoundedInfiniteAscendingChain_iff]
  constructor
  · intro h q
    rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
    exact ⟨fun f ↦ h ⟨fun n ↦ (f n).1, q,
      fun n ↦ f.map_rel_iff.mpr (Nat.lt_succ_self n), fun n ↦ (f n).2⟩⟩
  · intro h ⟨f, q, hf, hq⟩
    have hwf := h q
    have hmono : StrictMono (fun n : ℕ ↦ (⟨f n, hq n⟩ : Set.Iio q)) :=
      strictMono_nat_of_lt_succ fun n ↦ hf n
    exact not_strictMono_of_wellFoundedGT _ hmono

/-- Every finitary preorder has no bounded infinite strictly ascending chain. -/
theorem IsFinitaryPoset.hasNoBoundedInfiniteAscendingChain (h : IsFinitaryPoset P) :
    HasNoBoundedInfiniteAscendingChain P := by
  rintro ⟨f, q, hf, hq⟩
  have hmono : StrictMono f := strictMono_nat_of_lt_succ hf
  have hsub : Set.range f ⊆ Set.Iic q := by
    rintro _ ⟨n, rfl⟩
    exact (hq n).le
  exact ((h.finite_Iic q).subset hsub).not_infinite
    (Set.infinite_range_of_injective hmono.injective)

end PreorderAPI

section PartialOrderResults

variable {P : Type*} [PartialOrder P]

/-- Every finitary partial order satisfies `WellFoundedLT`. -/
theorem IsFinitaryPoset.wellFoundedLT (h : IsFinitaryPoset P) : WellFoundedLT P := by
  let _ := h.toLocallyFiniteOrderBot
  exact PaperLib.Order.wellFoundedLT_of_locallyFiniteOrderBot P

/-- Every finitary partial order has no infinite strictly descending chain. -/
theorem IsFinitaryPoset.hasNoInfiniteDescendingChain (h : IsFinitaryPoset P) :
    _root_.Order.HasNoInfiniteDescendingChain P :=
  (_root_.Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT P).mpr h.wellFoundedLT

/-! ### 2. Chain-Condition Characterization of Finitary Posets -/

private lemma exists_le_covBy_of_hasNoBoundedInfiniteAscendingChain
    (hasc : HasNoBoundedInfiniteAscendingChain P) {x p : P} (hxp : x < p) :
    ∃ m : P, x ≤ m ∧ m ⋖ p := by
  have hwf : WellFoundedGT (Set.Iio p) :=
    hasNoBoundedInfiniteAscendingChain_iff_forall_wellFoundedGT_Iio.mp hasc p
  let S : Set (Set.Iio p) := {z | x ≤ z.1}
  have hSne : S.Nonempty := ⟨⟨x, hxp⟩, le_rfl⟩
  obtain ⟨⟨m, hmp⟩, hxm, hmax⟩ := exists_maximal_of_wellFoundedGT (· ∈ S) hSne
  refine ⟨m, hxm, hmp, fun z hmz hzp ↦ ?_⟩
  have hmem : (⟨z, hzp⟩ : Set.Iio p) ∈ S := hxm.trans hmz.le
  exact hmz.not_ge (hmax hmem hmz.le)

/-- **Characterization of finitary posets with finite lower covers**: a partial order `P` with
finite lower covers is finitary if and only if it contains neither an infinite strictly descending
chain nor a bounded infinite strictly ascending chain. -/
theorem HasFiniteLowerCovers.isFinitaryPoset_iff (hdown : HasFiniteLowerCovers P) :
    IsFinitaryPoset P ↔
      _root_.Order.HasNoInfiniteDescendingChain P ∧ HasNoBoundedInfiniteAscendingChain P := by
  refine ⟨fun hfin ↦ ⟨hfin.hasNoInfiniteDescendingChain, hfin.hasNoBoundedInfiniteAscendingChain⟩,
    fun ⟨hdesc, hasc⟩ p ↦ ?_⟩
  have hwf : WellFoundedLT P :=
    (_root_.Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT P).mp hdesc
  induction p using hwf.induction with
  | ind p ih =>
    have hsub : Set.Iic p ⊆ {p} ∪ ⋃ m ∈ {m : P | m ⋖ p}, Set.Iic m := by
      intro x hxp
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hxp) with rfl | hlt
      · exact Set.mem_union_left _ rfl
      · obtain ⟨m, hxm, hmp⟩ := exists_le_covBy_of_hasNoBoundedInfiniteAscendingChain hasc hlt
        exact Set.mem_union_right _ (Set.mem_biUnion hmp hxm)
    have hunion : (⋃ m ∈ {m : P | m ⋖ p}, Set.Iic m).Finite :=
      (hdown.finite_covBy p).biUnion fun m hm ↦ ih m hm.lt
    exact ((Set.finite_singleton p).union hunion).subset hsub

/-- **Characterization of finitary posets with finite covers**: a partial order `P` with finite
covers is finitary if and only if it contains neither an infinite strictly descending chain nor a
bounded infinite strictly ascending chain. -/
theorem HasFiniteCovers.isFinitaryPoset_iff (hcov : HasFiniteCovers P) :
    IsFinitaryPoset P ↔
      _root_.Order.HasNoInfiniteDescendingChain P ∧ HasNoBoundedInfiniteAscendingChain P :=
  hcov.hasFiniteLowerCovers.isFinitaryPoset_iff

end PartialOrderResults

end Order

/-! ### 3. Order Embeddings, Order Isomorphisms, and Products -/

namespace OrderEmbedding

/-- Being a finitary poset is hereditary along order embeddings `e : P ↪o Q`. -/
theorem isFinitaryPoset {P Q : Type*} [Preorder P] [Preorder Q] (e : P ↪o Q)
    (hQ : Order.IsFinitaryPoset Q) : Order.IsFinitaryPoset P := by
  intro p
  refine ((hQ.finite_Iic (e p)).subset ?_).of_finite_image e.injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  exact e.monotone hx

end OrderEmbedding

namespace OrderIso

section Preorder

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- `PaperLib.Order.IsFinitaryPoset` is invariant under order isomorphisms. -/
theorem isFinitaryPoset_iff (e : P ≃o Q) :
    Order.IsFinitaryPoset P ↔ Order.IsFinitaryPoset Q :=
  ⟨fun hP ↦ OrderEmbedding.isFinitaryPoset e.symm.toOrderEmbedding hP,
    fun hQ ↦ OrderEmbedding.isFinitaryPoset e.toOrderEmbedding hQ⟩

private lemma map_covBy_iff_aux (e : P ≃o Q) {a b : P} : e a ⋖ e b ↔ a ⋖ b := by
  constructor
  · intro h
    exact ⟨e.lt_iff_lt.mp h.1, fun c hac hcb ↦
      h.2 (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩
  · intro h
    refine ⟨e.lt_iff_lt.mpr h.1, fun c hac hcb ↦ ?_⟩
    have hac' : a < e.symm c := by simpa using e.symm.lt_iff_lt.mpr hac
    have hcb' : e.symm c < b := by simpa using e.symm.lt_iff_lt.mpr hcb
    exact h.2 hac' hcb'

/-- `PaperLib.Order.HasFiniteLowerCovers` is invariant under order isomorphisms. -/
theorem hasFiniteLowerCovers_iff (e : P ≃o Q) :
    Order.HasFiniteLowerCovers P ↔ Order.HasFiniteLowerCovers Q := by
  refine ⟨fun hP q ↦ ?_, fun hQ p ↦ ?_⟩
  · have hpre : {r : Q | r ⋖ q} = e.symm ⁻¹' {x : P | x ⋖ e.symm q} := by
      ext r
      have hiff : e (e.symm r) ⋖ e (e.symm q) ↔ e.symm r ⋖ e.symm q := map_covBy_iff_aux e
      rw [e.apply_symm_apply, e.apply_symm_apply] at hiff
      exact hiff
    rw [hpre]
    exact (hP.finite_covBy (e.symm q)).preimage e.symm.injective.injOn
  · have hpre : {x : P | x ⋖ p} = e ⁻¹' {r : Q | r ⋖ e p} := by
      ext x
      exact (map_covBy_iff_aux e (a := x) (b := p)).symm
    rw [hpre]
    exact (hQ.finite_covBy (e p)).preimage e.injective.injOn

/-- `PaperLib.Order.HasFiniteUpperCovers` is invariant under order isomorphisms. -/
theorem hasFiniteUpperCovers_iff (e : P ≃o Q) :
    Order.HasFiniteUpperCovers P ↔ Order.HasFiniteUpperCovers Q := by
  refine ⟨fun hP q ↦ ?_, fun hQ p ↦ ?_⟩
  · have hpre : {r : Q | q ⋖ r} = e.symm ⁻¹' {x : P | e.symm q ⋖ x} := by
      ext r
      have hiff : e (e.symm q) ⋖ e (e.symm r) ↔ e.symm q ⋖ e.symm r := map_covBy_iff_aux e
      rw [e.apply_symm_apply, e.apply_symm_apply] at hiff
      exact hiff
    rw [hpre]
    exact (hP.finite_covBy (e.symm q)).preimage e.symm.injective.injOn
  · have hpre : {x : P | p ⋖ x} = e ⁻¹' {r : Q | e p ⋖ r} := by
      ext x
      exact (map_covBy_iff_aux e (a := p) (b := x)).symm
    rw [hpre]
    exact (hQ.finite_covBy (e p)).preimage e.injective.injOn

/-- `PaperLib.Order.HasFiniteCovers` is invariant under order isomorphisms. -/
theorem hasFiniteCovers_iff (e : P ≃o Q) :
    Order.HasFiniteCovers P ↔ Order.HasFiniteCovers Q :=
  and_congr (hasFiniteLowerCovers_iff e) (hasFiniteUpperCovers_iff e)

end Preorder

end OrderIso

namespace Prod

/-- The Cartesian product of two finitary preorders is finitary. -/
theorem isFinitaryPoset {P Q : Type*} [Preorder P] [Preorder Q]
    (hP : Order.IsFinitaryPoset P) (hQ : Order.IsFinitaryPoset Q) :
    Order.IsFinitaryPoset (P × Q) := by
  rintro ⟨p, q⟩
  have hsub : Set.Iic (p, q) ⊆ Set.Iic p ×ˢ Set.Iic q := fun _ h ↦ h
  exact ((hP.finite_Iic p).prod (hQ.finite_Iic q)).subset hsub

/-- The Cartesian product of two partial orders with finite lower covers has finite lower covers. -/
theorem hasFiniteLowerCovers {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (hP : Order.HasFiniteLowerCovers P) (hQ : Order.HasFiniteLowerCovers Q) :
    Order.HasFiniteLowerCovers (P × Q) := by
  rintro ⟨p, q⟩
  have heq : {x : P × Q | x ⋖ (p, q)} =
      ({a : P | a ⋖ p} ×ˢ {q}) ∪ ({p} ×ˢ {b : Q | b ⋖ q}) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Prod.covBy_iff]
    tauto
  rw [heq]
  exact ((hP.finite_covBy p).prod (Set.finite_singleton q)).union
    ((Set.finite_singleton p).prod (hQ.finite_covBy q))

/-- The Cartesian product of two partial orders with finite upper covers has finite upper covers. -/
theorem hasFiniteUpperCovers {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (hP : Order.HasFiniteUpperCovers P) (hQ : Order.HasFiniteUpperCovers Q) :
    Order.HasFiniteUpperCovers (P × Q) := by
  rintro ⟨p, q⟩
  have heq : {x : P × Q | (p, q) ⋖ x} =
      ({a : P | p ⋖ a} ×ˢ {q}) ∪ ({p} ×ˢ {b : Q | q ⋖ b}) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Prod.covBy_iff, eq_comm]
    tauto
  rw [heq]
  exact ((hP.finite_covBy p).prod (Set.finite_singleton q)).union
    ((Set.finite_singleton p).prod (hQ.finite_covBy q))

/-- The Cartesian product of two partial orders with finite covers has finite covers. -/
theorem hasFiniteCovers {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (hP : Order.HasFiniteCovers P) (hQ : Order.HasFiniteCovers Q) :
    Order.HasFiniteCovers (P × Q) :=
  ⟨Prod.hasFiniteLowerCovers hP.hasFiniteLowerCovers hQ.hasFiniteLowerCovers,
    Prod.hasFiniteUpperCovers hP.hasFiniteUpperCovers hQ.hasFiniteUpperCovers⟩

end Prod

/-! ### 4. Finite Covers on `FinLowerSet P` -/

namespace FinLowerSet

/-- For every preordered type `P`, `FinLowerSet P` is a finitary poset. -/
theorem isFinitaryPoset {P : Type*} [Preorder P] :
    Order.IsFinitaryPoset (PaperLib.FinLowerSet P) :=
  Order.isFinitaryPoset_of_locallyFiniteOrderBot

/-- For every partially ordered type `P`, `FinLowerSet P` has finite lower covers. -/
theorem hasFiniteLowerCovers {P : Type*} [PartialOrder P] :
    Order.HasFiniteLowerCovers (PaperLib.FinLowerSet P) :=
  FinLowerSet.isFinitaryPoset.hasFiniteLowerCovers

/-- If `P` is a finitary partial order with finite upper covers and finitely many minimal elements,
then every `I : FinLowerSet P` has finitely many insertion points. -/
theorem finite_isInsertionPoint_of_isFinitaryPoset {P : Type*} [PartialOrder P]
    (hfin : Order.IsFinitaryPoset P) (hup : Order.HasFiniteUpperCovers P)
    (hmin : {p : P | IsMin p}.Finite) (I : PaperLib.FinLowerSet P) :
    {q : P | I.IsInsertionPoint q}.Finite := by
  have hsub : {q : P | I.IsInsertionPoint q} ⊆
      {p : P | IsMin p} ∪ ⋃ y ∈ (I : Set P), {q : P | y ⋖ q} := by
    intro q hq
    by_cases hqmin : IsMin q
    · exact Set.mem_union_left _ hqmin
    · obtain ⟨x, hxq⟩ := not_isMin_iff.mp hqmin
      obtain ⟨y, hy⟩ := (hfin.finite_Iio q).exists_maximal ⟨x, hxq⟩
      have hyI : y ∈ (I : Set P) := hq.mem_of_lt hy.prop
      have hyq : y ⋖ q :=
        ⟨hy.prop, fun z hyz hzq ↦ hyz.not_ge (hy.le_of_ge hzq hyz.le)⟩
      exact Set.mem_union_right _ (Set.mem_biUnion hyI hyq)
  have hunion : (⋃ y ∈ (I : Set P), {q : P | y ⋖ q}).Finite :=
    I.carrier.finite_toSet.biUnion fun y _ ↦ hup.finite_covBy y
  exact (hmin.union hunion).subset hsub

/-- If `P` is a finitary partial order with finite upper covers and finitely many minimal elements,
then `FinLowerSet P` has finite upper covers. -/
theorem hasFiniteUpperCovers_of_isFinitaryPoset {P : Type*} [PartialOrder P]
    (hfin : Order.IsFinitaryPoset P) (hup : Order.HasFiniteUpperCovers P)
    (hmin : {p : P | IsMin p}.Finite) :
    Order.HasFiniteUpperCovers (PaperLib.FinLowerSet P) := by
  intro I
  have hIns : Finite {x : P // I.IsInsertionPoint x} :=
    (finite_isInsertionPoint_of_isFinitaryPoset hfin hup hmin I).to_subtype
  have hCov : Finite {K : PaperLib.FinLowerSet P // I ⋖ K} :=
    Finite.of_equiv _ I.upperCoverEquivInsertionPoints.symm
  exact Set.finite_coe_iff.mp hCov

/-- If `P` is a finitary partial order with finite upper covers and finitely many minimal elements,
then `FinLowerSet P` has finite covers. -/
theorem hasFiniteCovers_of_isFinitaryPoset {P : Type*} [PartialOrder P]
    (hfin : Order.IsFinitaryPoset P) (hup : Order.HasFiniteUpperCovers P)
    (hmin : {p : P | IsMin p}.Finite) :
    Order.HasFiniteCovers (PaperLib.FinLowerSet P) :=
  ⟨FinLowerSet.hasFiniteLowerCovers,
    FinLowerSet.hasFiniteUpperCovers_of_isFinitaryPoset hfin hup hmin⟩

end FinLowerSet

/-! ### 5. Canonical Positive Cases and Sharpness Separations -/

namespace Order

/-- The natural numbers `ℕ` form a finitary poset. -/
theorem isFinitaryPoset_nat : IsFinitaryPoset ℕ :=
  isFinitaryPoset_of_locallyFiniteOrderBot

/-- Every natural number has finitely many lower covers in `ℕ`. -/
theorem hasFiniteLowerCovers_nat : HasFiniteLowerCovers ℕ :=
  isFinitaryPoset_nat.hasFiniteLowerCovers

/-- Every natural number `n` has a unique upper cover `n + 1`, so `ℕ` has finite upper covers. -/
theorem hasFiniteUpperCovers_nat : HasFiniteUpperCovers ℕ := fun n ↦
  (Set.finite_singleton (n + 1)).subset fun _ hm ↦
    Set.mem_singleton_iff.mpr (Nat.covBy_iff_add_one_eq.mp hm).symm

/-- The natural numbers `ℕ` have finite covers. -/
theorem hasFiniteCovers_nat : HasFiniteCovers ℕ :=
  ⟨hasFiniteLowerCovers_nat, hasFiniteUpperCovers_nat⟩

/-- The grid `ℕ × ℕ` is a finitary poset. -/
theorem isFinitaryPoset_natProd : IsFinitaryPoset (ℕ × ℕ) :=
  Prod.isFinitaryPoset isFinitaryPoset_nat isFinitaryPoset_nat

/-- The grid `ℕ × ℕ` has finite covers. -/
theorem hasFiniteCovers_natProd : HasFiniteCovers (ℕ × ℕ) :=
  Prod.hasFiniteCovers hasFiniteCovers_nat hasFiniteCovers_nat

namespace DiscreteAntichain

/-- Every discrete antichain `Order.DiscreteAntichain α` is finitary (`Set.Iic x = {x}`). -/
theorem isFinitaryPoset {α : Type*} : IsFinitaryPoset (_root_.Order.DiscreteAntichain α) := by
  intro x
  have hsub : Set.Iic x ⊆ {x} := fun y hy ↦
    Set.mem_singleton_iff.mpr (_root_.Order.DiscreteAntichain.le_iff_eq.mp hy)
  exact (Set.finite_singleton x).subset hsub

/-- Every discrete antichain has finite lower covers (in fact no covers at all). -/
theorem hasFiniteLowerCovers {α : Type*} :
    HasFiniteLowerCovers (_root_.Order.DiscreteAntichain α) :=
  isFinitaryPoset.hasFiniteLowerCovers

/-- Every discrete antichain has finite upper covers (in fact no covers at all). -/
theorem hasFiniteUpperCovers {α : Type*} :
    HasFiniteUpperCovers (_root_.Order.DiscreteAntichain α) := by
  intro x
  have hempty : {y : _root_.Order.DiscreteAntichain α | x ⋖ y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ _root_.Order.DiscreteAntichain.not_lt x y hy.lt
  rw [hempty]
  exact Set.finite_empty

/-- Every discrete antichain has finite covers. -/
theorem hasFiniteCovers {α : Type*} : HasFiniteCovers (_root_.Order.DiscreteAntichain α) :=
  ⟨hasFiniteLowerCovers, hasFiniteUpperCovers⟩

end DiscreteAntichain

/-! #### Separation 1: `WithBot (Order.DiscreteAntichain ℕ)` -/

/-- `WithBot (Order.DiscreteAntichain ℕ)` is a finitary poset (every principal closed downset
has at most two elements). -/
theorem isFinitaryPoset_withBot_discreteAntichain_nat :
    IsFinitaryPoset (WithBot (_root_.Order.DiscreteAntichain ℕ)) := by
  intro p
  cases p with
  | bot =>
    have hsub : Set.Iic (⊥ : WithBot (_root_.Order.DiscreteAntichain ℕ)) ⊆ {⊥} := fun _ h ↦
      Set.mem_singleton_iff.mpr (le_bot_iff.mp h)
    exact (Set.finite_singleton ⊥).subset hsub
  | coe x =>
    have hsub : Set.Iic (x : WithBot (_root_.Order.DiscreteAntichain ℕ)) ⊆ {⊥, (x : WithBot _)} :=
      by
        intro y hy
        cases y with
        | bot => exact Set.mem_insert _ _
        | coe z =>
          have hzx : z = x :=
            _root_.Order.DiscreteAntichain.le_iff_eq.mp (WithBot.coe_le_coe.mp hy)
          exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (congrArg _ hzx))
    exact ((Set.finite_singleton _).insert ⊥).subset hsub

/-- `WithBot (Order.DiscreteAntichain ℕ)` has finite lower covers. -/
theorem hasFiniteLowerCovers_withBot_discreteAntichain_nat :
    HasFiniteLowerCovers (WithBot (_root_.Order.DiscreteAntichain ℕ)) :=
  isFinitaryPoset_withBot_discreteAntichain_nat.hasFiniteLowerCovers

/-- `WithBot (Order.DiscreteAntichain ℕ)` is finitary (and hence has finite lower covers), yet `⊥`
is covered by infinitely many elements, so `PaperLib.Order.HasFiniteUpperCovers` fails. -/
theorem not_hasFiniteUpperCovers_withBot_discreteAntichain_nat :
    ¬ HasFiniteUpperCovers (WithBot (_root_.Order.DiscreteAntichain ℕ)) := by
  intro hup
  let f : ℕ → WithBot (_root_.Order.DiscreteAntichain ℕ) :=
    fun n ↦ (_root_.Order.DiscreteAntichain.ofVal n : WithBot _)
  have hfinj : Function.Injective f := fun m n h ↦
    congrArg _root_.Order.DiscreteAntichain.val (WithBot.coe_injective h)
  have hsub : Set.range f ⊆ {q : WithBot (_root_.Order.DiscreteAntichain ℕ) | ⊥ ⋖ q} := by
    rintro _ ⟨n, rfl⟩
    exact WithBot.bot_covBy_coe.mpr fun z hz ↦
      (_root_.Order.DiscreteAntichain.le_iff_eq.mp hz).ge
  exact ((hup.finite_covBy ⊥).subset hsub).not_infinite (Set.infinite_range_of_injective hfinj)

/-! #### Separation 3: `WithTop ℕ` -/

/-- Every element of `WithTop ℕ` has at most one lower cover (`⊤` has none, `0` has none, and
`n + 1` covers only `n`). -/
theorem hasFiniteLowerCovers_withTop_nat : HasFiniteLowerCovers (WithTop ℕ) := by
  intro p
  cases p with
  | top =>
    have hempty : {q : WithTop ℕ | q ⋖ (⊤ : WithTop ℕ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun q hq ↦ ?_
      cases q with
      | top => exact lt_irrefl _ hq.lt
      | coe n => exact not_isMax n (WithTop.coe_covBy_top.mp hq)
    rw [hempty]
    exact Set.finite_empty
  | coe n =>
    cases n with
    | zero =>
      have hempty : {q : WithTop ℕ | q ⋖ (Nat.zero : WithTop ℕ)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun q hq ↦ ?_
        cases q with
        | top => exact not_lt_of_ge le_top hq.lt
        | coe m => exact Nat.not_lt_zero m (WithTop.coe_lt_coe.mp hq.lt)
      exact hempty ▸ Set.finite_empty
    | succ k =>
      have hsub : {q : WithTop ℕ | q ⋖ ((k + 1 : ℕ) : WithTop ℕ)} ⊆ {(k : WithTop ℕ)} := by
        intro q hq
        cases q with
        | top => exact False.elim (not_lt_of_ge le_top hq.lt)
        | coe m =>
          have hmk : m + 1 = k + 1 := Nat.covBy_iff_add_one_eq.mp (WithTop.coe_covBy_coe.mp hq)
          exact Set.mem_singleton_iff.mpr (congrArg _ (Nat.succ.inj hmk))
      exact (Set.finite_singleton _).subset hsub

/-- Every element of `WithTop ℕ` has at most one upper cover (`⊤` has none, and `n` is covered
only by `n + 1`). -/
theorem hasFiniteUpperCovers_withTop_nat : HasFiniteUpperCovers (WithTop ℕ) := by
  intro p
  cases p with
  | top =>
    have hempty : {q : WithTop ℕ | (⊤ : WithTop ℕ) ⋖ q} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hq ↦ not_lt_of_ge le_top hq.lt
    rw [hempty]
    exact Set.finite_empty
  | coe n =>
    have hsub : {q : WithTop ℕ | (n : WithTop ℕ) ⋖ q} ⊆ {((n + 1 : ℕ) : WithTop ℕ)} := by
      intro q hq
      cases q with
      | top => exact False.elim (not_isMax n (WithTop.coe_covBy_top.mp hq))
      | coe m =>
        have hnm : n + 1 = m := Nat.covBy_iff_add_one_eq.mp (WithTop.coe_covBy_coe.mp hq)
        exact Set.mem_singleton_iff.mpr (congrArg _ hnm.symm)
    exact (Set.finite_singleton _).subset hsub

/-- `WithTop ℕ` has finite covers. -/
theorem hasFiniteCovers_withTop_nat : HasFiniteCovers (WithTop ℕ) :=
  ⟨hasFiniteLowerCovers_withTop_nat, hasFiniteUpperCovers_withTop_nat⟩

/-- `WithTop ℕ` has no infinite strictly descending chain. -/
theorem hasNoInfiniteDescendingChain_withTop_nat :
    _root_.Order.HasNoInfiniteDescendingChain (WithTop ℕ) :=
  (_root_.Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT (WithTop ℕ)).mpr inferInstance

/-- `WithTop ℕ` admits the bounded infinite strictly ascending chain `n ↦ (n : WithTop ℕ)`
bounded above by `⊤`. -/
theorem not_hasNoBoundedInfiniteAscendingChain_withTop_nat :
    ¬ HasNoBoundedInfiniteAscendingChain (WithTop ℕ) := by
  rw [hasNoBoundedInfiniteAscendingChain_iff, not_not]
  exact ⟨fun n : ℕ ↦ (n : WithTop ℕ), ⊤,
    fun n ↦ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n),
    fun n ↦ WithTop.coe_lt_top n⟩

/-- `WithTop ℕ` has finite covers and no infinite descending chain, yet fails
`PaperLib.Order.IsFinitaryPoset` (separating `PaperLib.Order.HasNoBoundedInfiniteAscendingChain`
in `PaperLib.Order.HasFiniteLowerCovers.isFinitaryPoset_iff`). -/
theorem not_isFinitaryPoset_withTop_nat : ¬ IsFinitaryPoset (WithTop ℕ) := fun hfin ↦
  not_hasNoBoundedInfiniteAscendingChain_withTop_nat hfin.hasNoBoundedInfiniteAscendingChain

/-! #### Separation 4: `ℕᵒᵈ` -/

/-- `ℕᵒᵈ` has finite covers (by duality from `ℕ`). -/
theorem hasFiniteCovers_orderDual_nat : HasFiniteCovers ℕᵒᵈ :=
  hasFiniteCovers_dual_iff.mpr hasFiniteCovers_nat

/-- `ℕᵒᵈ` has no bounded infinite strictly ascending chain (in fact `WellFoundedGT ℕᵒᵈ` holds). -/
theorem hasNoBoundedInfiniteAscendingChain_orderDual_nat :
    HasNoBoundedInfiniteAscendingChain ℕᵒᵈ := by
  rintro ⟨f, _, hf, _⟩
  exact not_strictMono_of_wellFoundedGT f (strictMono_nat_of_lt_succ hf)

/-- `ℕᵒᵈ` admits the infinite strictly descending chain `n ↦ toDual n`. -/
theorem not_hasNoInfiniteDescendingChain_orderDual_nat :
    ¬ _root_.Order.HasNoInfiniteDescendingChain ℕᵒᵈ := by
  rw [_root_.Order.hasNoInfiniteDescendingChain_iff, not_not]
  exact ⟨fun n : ℕ ↦ toDual n, fun n ↦ Nat.lt_succ_self n⟩

/-- `ℕᵒᵈ` has finite covers and no bounded infinite ascending chain, yet fails
`PaperLib.Order.IsFinitaryPoset` (separating `_root_.Order.HasNoInfiniteDescendingChain` in
`PaperLib.Order.HasFiniteLowerCovers.isFinitaryPoset_iff`). -/
theorem not_isFinitaryPoset_orderDual_nat : ¬ IsFinitaryPoset ℕᵒᵈ := fun hfin ↦
  not_hasNoInfiniteDescendingChain_orderDual_nat hfin.hasNoInfiniteDescendingChain

end Order

/-! #### `FinLowerSet (ℕ × ℕ)` and Separation 2: `FinLowerSet (Order.DiscreteAntichain ℕ)` -/

namespace FinLowerSet

/-- `FinLowerSet (ℕ × ℕ)` (isomorphic to Young's lattice) has finite covers. -/
theorem hasFiniteCovers_natProd :
    Order.HasFiniteCovers (PaperLib.FinLowerSet (ℕ × ℕ)) := by
  refine FinLowerSet.hasFiniteCovers_of_isFinitaryPoset
    Order.isFinitaryPoset_natProd Order.hasFiniteCovers_natProd.hasFiniteUpperCovers ?_
  have hsub : {p : ℕ × ℕ | IsMin p} ⊆ {(0, 0)} := fun p hp ↦
    Set.mem_singleton_iff.mpr hp.eq_bot
  exact (Set.finite_singleton (0, 0)).subset hsub

/-- `Order.DiscreteAntichain ℕ` is finitary and has finite covers, yet
`FinLowerSet (Order.DiscreteAntichain ℕ)` fails `PaperLib.Order.HasFiniteUpperCovers` (separating
finiteness of `{p | IsMin p}` in `PaperLib.FinLowerSet.hasFiniteUpperCovers_of_isFinitaryPoset`). -/
theorem not_hasFiniteUpperCovers_discreteAntichain_nat :
    ¬ Order.HasFiniteUpperCovers (PaperLib.FinLowerSet (_root_.Order.DiscreteAntichain ℕ)) := by
  intro hup
  have hins : ∀ n : ℕ,
      (⊥ : PaperLib.FinLowerSet (_root_.Order.DiscreteAntichain ℕ)).IsInsertionPoint
        (_root_.Order.DiscreteAntichain.ofVal n) := fun n ↦
    (PaperLib.FinLowerSet.isInsertionPoint_def _ _).mpr
      ⟨PaperLib.FinLowerSet.notMem_bot _,
        fun y hy ↦ False.elim (_root_.Order.DiscreteAntichain.not_lt y _ hy)⟩
  let f : ℕ → PaperLib.FinLowerSet (_root_.Order.DiscreteAntichain ℕ) :=
    fun n ↦ (⊥ : PaperLib.FinLowerSet (_root_.Order.DiscreteAntichain ℕ)).insertPoint (hins n)
  have hfinj : Function.Injective f := fun m n h ↦
    congrArg _root_.Order.DiscreteAntichain.val ((PaperLib.FinLowerSet.insertPoint_inj _ _).mp h)
  have hsub :
      Set.range f ⊆ {K : PaperLib.FinLowerSet (_root_.Order.DiscreteAntichain ℕ) | ⊥ ⋖ K} := by
    rintro _ ⟨n, rfl⟩
    exact (⊥ : PaperLib.FinLowerSet (_root_.Order.DiscreteAntichain ℕ)).covBy_insertPoint
      (hins n)
  exact ((hup.finite_covBy ⊥).subset hsub).not_infinite
    (Set.infinite_range_of_injective hfinj)

end FinLowerSet

end PaperLib
